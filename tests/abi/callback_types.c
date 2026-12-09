/* tests/abi/callback_types.c: csrc/call_out.c calls each callback through
 * the type png.h gives it (design 5.2, #211).
 *
 * The callbacks below are defined as an application defines them, with
 * png.h's types, and handed to call_out.c's pngrs_call_* functions, as the
 * fence hands them. ci/sanitize.sh compiles call_out.c as its own unit and
 * links it in (SANITIZE_PROGRAMS), both with -fsanitize=undefined, whose
 * function check (clang 17 and later, in C) reports a call through a
 * pointer to a function type other than the callee's: "call to function
 * ... through pointer to incorrect function type". A call_out.c that calls
 * through types of its own (void * for png_structp, say) fails here.
 *
 * Each callback also checks the arguments it is given. Exits 0 when all
 * eleven ran with the expected arguments.
 */
#include <setjmp.h>
#include <stdio.h>
#include <string.h>

#include <png.h>

/* call_out.c's functions, as the fence calls them (src/call_out.rs). */
void pngrs_call_msg(png_error_ptr f, void *png, const char *message);
void *pngrs_call_malloc(png_malloc_ptr f, void *png, png_alloc_size_t size);
void pngrs_call_free(png_free_ptr f, void *png, void *block);
void pngrs_call_longjmp(png_longjmp_ptr f, void *buf, int val);
int pngrs_call_user_chunk(png_user_chunk_ptr f, void *png, void *chunk);
void pngrs_call_row_status(png_read_status_ptr f, void *png, png_uint_32 row, int pass);
void pngrs_call_user_transform(png_user_transform_ptr f, void *png, void *row_info, png_bytep row);
void pngrs_call_info(png_progressive_info_ptr f, void *png, void *info);
void pngrs_call_row(png_progressive_row_ptr f, void *png, png_bytep row, png_uint_32 number, int pass);
void pngrs_call_rw(png_rw_ptr f, void *png, png_bytep data, size_t length);
void pngrs_call_flush(png_flush_ptr f, void *png);

static int struct_tag, info_tag, row_info_tag, chunk_tag, block_tag;
static void *const png = &struct_tag;
static png_byte row[4];
static jmp_buf env;
static int called, wrong;

static void expect(int ok, const char *what)
{
   called++;
   if (!ok)
   {
      wrong++;
      fprintf(stderr, "callback_types: %s: wrong arguments\n", what);
   }
}

static void on_message(png_structp p, png_const_charp m)
{
   expect(p == png && strcmp(m, "message") == 0, "png_error_ptr");
}

static png_voidp on_malloc(png_structp p, png_alloc_size_t n)
{
   expect(p == png && n == 16, "png_malloc_ptr");
   return &block_tag;
}

static void on_free(png_structp p, png_voidp b)
{
   expect(p == png && b == &block_tag, "png_free_ptr");
}

static void on_longjmp(jmp_buf e, int v)
{
   expect(e == env && v == 7, "png_longjmp_ptr");
   longjmp(e, v);
}

static int on_user_chunk(png_structp p, png_unknown_chunkp c)
{
   expect(p == png && (void *)c == &chunk_tag, "png_user_chunk_ptr");
   return 1;
}

static void on_row_status(png_structp p, png_uint_32 r, int pass)
{
   expect(p == png && r == 3 && pass == 5, "png_read_status_ptr");
}

static void on_user_transform(png_structp p, png_row_infop i, png_bytep d)
{
   expect(p == png && (void *)i == &row_info_tag && d == row, "png_user_transform_ptr");
}

static void on_info(png_structp p, png_infop i)
{
   expect(p == png && (void *)i == &info_tag, "png_progressive_info_ptr");
}

static void on_row(png_structp p, png_bytep d, png_uint_32 n, int pass)
{
   expect(p == png && d == row && n == 2 && pass == 6, "png_progressive_row_ptr");
}

static void on_rw(png_structp p, png_bytep d, size_t n)
{
   expect(p == png && d == row && n == sizeof row, "png_rw_ptr");
}

static void on_flush(png_structp p)
{
   expect(p == png, "png_flush_ptr");
}

int main(void)
{
   pngrs_call_msg(on_message, png, "message");
   if (pngrs_call_malloc(on_malloc, png, 16) != &block_tag) wrong++;
   pngrs_call_free(on_free, png, &block_tag);
   if (setjmp(env) == 0) pngrs_call_longjmp(on_longjmp, env, 7);
   if (pngrs_call_user_chunk(on_user_chunk, png, &chunk_tag) != 1) wrong++;
   pngrs_call_row_status(on_row_status, png, 3, 5);
   pngrs_call_user_transform(on_user_transform, png, &row_info_tag, row);
   pngrs_call_info(on_info, png, &info_tag);
   pngrs_call_row(on_row, png, row, 2, 6);
   pngrs_call_rw(on_rw, png, row, sizeof row);
   pngrs_call_flush(on_flush, png);

   if (called != 11 || wrong != 0)
   {
      fprintf(stderr, "callback_types: %d of 11 callbacks ran, %d wrong\n", called, wrong);
      return 1;
   }
   printf("callback_types: 11 callbacks called through png.h's types\n");
   return 0;
}
