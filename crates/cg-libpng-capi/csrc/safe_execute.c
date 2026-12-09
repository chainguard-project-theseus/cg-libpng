/*
 * crates/cg-libpng-capi/csrc/safe_execute.c: png_safe_execute for the
 * simplified API (design 5.3).
 *
 * libpng runs each step of png_image_* under a setjmp and its internal
 * struct's errors longjmp back to it (pngerror.c, png_safe_execute). Rust
 * cannot call setjmp, so this function does it: it points *error_buf at a
 * jmp_buf in its own frame, runs the Rust job, and puts the old value back.
 * An error in the job longjmps here through pngrs_safe_longjmp, over Rust
 * frames that hold nothing with a destructor.
 *
 * A C++ exception from the application's code inside the job (a stdio stream
 * from fopencookie) never reaches this frame: the fence calls that code
 * from csrc/call_out.c, where it stops (design 5.2, ABI-018).
 *
 * pngrs_jump is the longjmp a png_struct uses while its jump target is such
 * a jmp_buf (error.rs, catch_raise): a creator's allocation and the free of
 * a large application jump buffer, as png_create_png_struct and
 * png_free_jmpbuf set longjmp_fn = longjmp around theirs.
 *
 * pngrs_combine applies a row combine to the application's row (rows.rs,
 * combine): the core computes the pieces (interlace.rs, combine_plan), and
 * this function copies and merges the bytes. The row may never have been
 * written: an application mallocs its rows, and libpng's combine reads the
 * bytes it keeps part of (the last byte of a row whose bits end inside it,
 * the bytes an interlace pass fills in part). In C a read of indeterminate
 * bytes through unsigned char is harmless, as in libpng's own combine; Rust
 * makes no reference to the row, so it reads none of them. A piece is
 * inside the row: the core proves it (verus/theorems/CB1.md, item 6).
 */
#include <setjmp.h>
#include <stddef.h>
#include <string.h>

typedef int (*pngrs_job)(void *arg);

int pngrs_safe_execute(void **error_buf, pngrs_job job, void *arg)
{
   void *saved = *error_buf;
   jmp_buf jb;
   volatile int result = 0;

   if (setjmp(jb) == 0)
   {
      *error_buf = &jb;
      result = job(arg);
   }

   *error_buf = saved;
   return result != 0;
}

void pngrs_safe_longjmp(void *error_buf)
{
   longjmp(*(jmp_buf *)error_buf, 1);
}

void pngrs_jump(void *jb, int val)
{
   longjmp(*(jmp_buf *)jb, val);
}

/* interlace.rs, Piece: with mask 0xffffffff, len bytes at at are copied from
 * src; otherwise byte i of the row takes the bits byte i % 4 of mask (the low
 * byte first) sets from src and keeps its others. A short copy is a loop, as
 * in libpng's combine, rather than a call to memcpy. */
struct pngrs_piece
{
   size_t at;
   size_t len;
   unsigned int mask;
};

/* The same layout as interlace.rs, Piece, which rows.rs asserts of the Rust
 * side with the same formulas. */
_Static_assert(offsetof(struct pngrs_piece, at) == 0, "pngrs_piece.at");
_Static_assert(offsetof(struct pngrs_piece, len) == sizeof(size_t),
    "pngrs_piece.len");
_Static_assert(offsetof(struct pngrs_piece, mask) == 2 * sizeof(size_t),
    "pngrs_piece.mask");
_Static_assert(sizeof(struct pngrs_piece) == 3 * sizeof(size_t),
    "pngrs_piece size");
_Static_assert(_Alignof(struct pngrs_piece) == _Alignof(size_t),
    "pngrs_piece alignment");

void pngrs_combine(unsigned char *dst, const unsigned char *src,
    const struct pngrs_piece *pieces, size_t count)
{
   size_t k, i;

   for (k = 0; k < count; k++)
   {
      const struct pngrs_piece *p = &pieces[k];
      unsigned int m = p->mask;
      size_t end = p->at + p->len;

      if (m == 0xffffffffU)
      {
         if (p->len < 16)
            for (i = p->at; i < end; i++)
               dst[i] = src[i];

         else
            memcpy(dst + p->at, src + p->at, p->len);
      }

      else if (m != 0)
      {
         /* b[j] is the mask of byte at + j, and of every fourth after it. */
         unsigned char b[4];
         size_t j;

         for (j = 0; j < 4; j++)
            b[j] = (unsigned char)(m >> (((p->at + j) & 3) * 8));

         for (i = p->at; end - i >= 4; i += 4)
            for (j = 0; j < 4; j++)
               dst[i + j] = (unsigned char)((dst[i + j] & ~b[j]) |
                   (src[i + j] & b[j]));

         for (j = 0; i < end; i++, j++)
            dst[i] = (unsigned char)((dst[i] & ~b[j]) | (src[i] & b[j]));
      }
   }
}
