/*
 * tests/abi/encode.c — read PNG files and write them again, and print what
 * the writer produced: the length of the file and a checksum of its bytes,
 * and every warning or error on the way.
 *
 * Each file is read with png_read_png and written back
 *   - with png_write_png and each PNG_TRANSFORM_* flag alone, six fixed
 *     combinations of flags and 24 pseudo-random ones;
 *   - row by row, through png_write_info, png_write_rows and png_write_end,
 *     with png_set_interlace_handling when the image is interlaced;
 *   - through a write transform callback that counts what it is given;
 *   - through png_write_info_before_PLTE followed by png_write_info.
 *
 * ci/abi.sh runs it against cg-libpng and against Wolfi's libpng over the
 * vendored PNG corpus and requires the two outputs to be identical: the
 * writers have to produce the same bytes, not only valid PNG files.
 *
 * Set ENCODE_DUMP to a directory to also keep every file written.
 */
#include <png.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned long long fnv(const unsigned char *p, size_t n, unsigned long long h)
{ while (n--) { h ^= *p++; h *= 1099511628211ULL; } return h; }

static void warn(png_structp p, png_const_charp m) { (void)p; printf("  warning: %s\n", m); }
static void err(png_structp p, png_const_charp m) { printf("  error: %s\n", m); longjmp(png_jmpbuf(p), 1); }

static void read_file(png_structp p, png_bytep d, size_t n)
{ if (fread(d, 1, n, (FILE *)png_get_io_ptr(p)) != n) png_error(p, "Read Error"); }

struct sink { unsigned char *b; size_t n, cap; size_t calls; };

static void sink_write(png_structp p, png_bytep d, size_t n)
{
   struct sink *s = (struct sink *)png_get_io_ptr(p);
   if (s->n + n > s->cap) {
      s->cap = (s->n + n) * 2 + 4096;
      s->b = realloc(s->b, s->cap);
   }
   memcpy(s->b + s->n, d, n);
   s->n += n;
   s->calls++;
}
static void sink_flush(png_structp p) { (void)p; }

static unsigned long long samples_seen, zero_samples;
static void count_samples(png_structp p, png_row_infop ri, png_bytep row)
{
   size_t i;
   (void)p;
   if (ri->bit_depth == 8)
      for (i = 0; i < ri->rowbytes; i++) { samples_seen++; if (row[i] == 0) zero_samples++; }
}

static const char *dump_dir;
static int variant_no;
static const char *current_path;

static void report(const char *label, struct sink *s)
{
   printf("  %s: length %lu fnv %016llx\n", label, (unsigned long)s->n,
      fnv(s->b, s->n, 14695981039346656037ULL));
   if (dump_dir != NULL) {
      char name[1024];
      FILE *f;
      snprintf(name, sizeof name, "%s/%s.%03d.png", dump_dir, strrchr(current_path, '/') ?
         strrchr(current_path, '/') + 1 : current_path, variant_no);
      f = fopen(name, "wb");
      if (f) { fwrite(s->b, 1, s->n, f); fclose(f); }
   }
   variant_no++;
}

/* The padding bits at the end of a row of low-depth pixels are whatever
 * malloc left: clear them, or the compressed bytes would change per run. */
static void ihdr_of(png_structp p, png_infop i, png_uint_32 *w, png_uint_32 *h, int *depth, int *ct)
{
   png_get_IHDR(p, i, w, h, depth, ct, NULL, NULL, NULL);
}

static void scrub_rows(png_structp p, png_infop i)
{
   png_uint_32 w, h, y;
   int depth, ct;
   int ch;
   ihdr_of(p, i, &w, &h, &depth, &ct);
   ch = ct == PNG_COLOR_TYPE_PALETTE ? 1 : ct == PNG_COLOR_TYPE_GRAY ? 1 : ct == PNG_COLOR_TYPE_RGB ? 3 :
      ct == PNG_COLOR_TYPE_GRAY_ALPHA ? 2 : 4;
   unsigned valid;
   size_t rb = png_get_rowbytes(p, i);
   png_bytepp rows = png_get_rows(p, i);
   valid = (unsigned)(((unsigned long long)w * (unsigned)(depth * ch)) & 7);
   if (valid == 0 || rows == NULL || rb == 0) return;
   for (y = 0; y < h; y++) rows[y][rb - 1] &= (unsigned char)(0xff << (8 - valid));
}

/* Rows with a filler channel for png_write_png's STRIP_FILLER flags: each
 * pixel of a gray or RGB image of 8 or 16 bits grows one channel. Returns
 * 1 when the rows were replaced. */
static int add_filler(png_structp p, png_infop i, int before)
{
   png_uint_32 w, h, x, y;
   int depth, ct, bytes, ch, k;
   png_bytepp rows = png_get_rows(p, i);
   ihdr_of(p, i, &w, &h, &depth, &ct);
   bytes = depth / 8;
   ch = ct == PNG_COLOR_TYPE_RGB ? 3 : 1;
   if (!(ct == PNG_COLOR_TYPE_GRAY || ct == PNG_COLOR_TYPE_RGB) || depth < 8 || rows == NULL) return 0;
   for (y = 0; y < h; y++) {
      unsigned char *n = malloc((size_t)w * (size_t)(ch + 1) * (size_t)bytes), *o = rows[y];
      for (x = 0; x < w; x++) {
         unsigned char *d = n + (size_t)x * (size_t)(ch + 1) * (size_t)bytes;
         unsigned char *s = o + (size_t)x * (size_t)ch * (size_t)bytes;
         if (before) {
            for (k = 0; k < bytes; k++) d[k] = 0xab;
            memcpy(d + bytes, s, (size_t)ch * (size_t)bytes);
         } else {
            memcpy(d, s, (size_t)ch * (size_t)bytes);
            for (k = 0; k < bytes; k++) d[(size_t)ch * (size_t)bytes + (size_t)k] = 0xab;
         }
      }
      rows[y] = n; /* the originals are left to the allocator's exit */
   }
   return 1;
}

/* Rows with one sample to a byte, for png_write_png's PACKING flag: the
 * rows of a gray or palette image under 8 bits deep, unpacked. */
static int unpack_rows(png_structp p, png_infop i)
{
   png_uint_32 w, h, x, y;
   int depth, ct;
   png_bytepp rows = png_get_rows(p, i);
   ihdr_of(p, i, &w, &h, &depth, &ct);
   if (depth >= 8 || rows == NULL || (ct != PNG_COLOR_TYPE_GRAY && ct != PNG_COLOR_TYPE_PALETTE)) return 0;
   for (y = 0; y < h; y++) {
      unsigned char *n = malloc(w ? w : 1), *o = rows[y];
      for (x = 0; x < w; x++) {
         unsigned bit = (unsigned)x * (unsigned)depth;
         n[x] = (unsigned char)((o[bit >> 3] >> (8 - depth - (bit & 7))) & ((1u << depth) - 1));
      }
      rows[y] = n; /* the originals are left to the allocator's exit */
   }
   return 1;
}

static png_infop load(const char *path, png_structp *rp, int transforms, FILE **fp)
{
   png_infop ri;
   *fp = fopen(path, "rb");
   if (!*fp) return NULL;
   *rp = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   ri = png_create_info_struct(*rp);
   png_set_benign_errors(*rp, 1);
   if (setjmp(png_jmpbuf(*rp))) { png_destroy_read_struct(rp, &ri, NULL); fclose(*fp); return NULL; }
   png_set_read_fn(*rp, *fp, read_file);
   png_read_png(*rp, ri, transforms, NULL);
   return ri;
}

static void write_with_flags(const char *path, int flags)
{
   png_structp rp = NULL, wp;
   FILE *f;
   struct sink s = {0, 0, 0, 0};
   char label[64];
   png_infop ri = load(path, &rp, PNG_TRANSFORM_IDENTITY, &f);
   if (!ri) return;
   scrub_rows(rp, ri);
   if (flags & PNG_TRANSFORM_PACKING)
      unpack_rows(rp, ri);
   if (flags & PNG_TRANSFORM_STRIP_FILLER_BEFORE)
      add_filler(rp, ri, 1);
   else if (flags & PNG_TRANSFORM_STRIP_FILLER_AFTER)
      add_filler(rp, ri, 0);
   snprintf(label, sizeof label, "png_write_png %#x", flags);
   wp = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   if (setjmp(png_jmpbuf(wp)) == 0) {
      png_set_write_fn(wp, &s, sink_write, sink_flush);
      png_write_png(wp, ri, flags, NULL);
   }
   report(label, &s);
   free(s.b);
   png_destroy_write_struct(&wp, NULL);
   png_destroy_read_struct(&rp, &ri, NULL);
   fclose(f);
}

/* mode 0: png_write_info; 1: the same with a write transform callback; 2:
 * png_write_info_before_PLTE (twice: the second call does nothing) and then
 * png_write_info, which writes the rest; 3: png_write_info, then
 * png_set_shift with one significant bit fewer than the depth in each
 * channel (at least 1). */
static void write_rows_path(const char *path, int mode)
{
   int user_transform = mode == 1;
   png_structp rp = NULL, wp;
   FILE *f;
   struct sink s = {0, 0, 0, 0};
   png_infop ri = load(path, &rp, PNG_TRANSFORM_IDENTITY, &f);
   if (!ri) return;
   scrub_rows(rp, ri);
   wp = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   samples_seen = zero_samples = 0;
   if (setjmp(png_jmpbuf(wp)) == 0) {
      png_uint_32 w0, h, y;
      int d0, c0, pass, passes;
      png_bytepp rows = png_get_rows(rp, ri);
      ihdr_of(rp, ri, &w0, &h, &d0, &c0);
      png_set_write_fn(wp, &s, sink_write, sink_flush);
      if (user_transform) png_set_write_user_transform_fn(wp, count_samples);
      if (mode == 2) {
         png_write_info_before_PLTE(wp, ri);
         png_write_info_before_PLTE(wp, ri);
      }
      png_write_info(wp, ri);
      if (mode == 3) {
         png_color_8 sb;
         png_byte bits = (png_byte)(d0 > 1 ? d0 - 1 : 1);
         sb.red = sb.green = sb.blue = sb.gray = sb.alpha = bits;
         png_set_shift(wp, &sb);
      }
      passes = png_set_interlace_handling(wp);
      for (pass = 0; pass < passes; pass++)
         for (y = 0; y < h; y++)
            png_write_rows(wp, &rows[y], 1);
      png_write_end(wp, ri);
   }
   report(mode == 3 ? "rows+shift" : mode == 2 ? "rows+info_before_PLTE" : user_transform ? "rows+user transform" : "rows", &s);
   if (user_transform)
      printf("  user transform saw %llu samples, %llu zero\n", samples_seen, zero_samples);
   free(s.b);
   png_destroy_write_struct(&wp, NULL);
   png_destroy_read_struct(&rp, &ri, NULL);
   fclose(f);
}

static const int single[] = {
   PNG_TRANSFORM_PACKING, PNG_TRANSFORM_PACKSWAP, PNG_TRANSFORM_INVERT_MONO,
   PNG_TRANSFORM_SHIFT, PNG_TRANSFORM_BGR, PNG_TRANSFORM_SWAP_ALPHA,
   PNG_TRANSFORM_SWAP_ENDIAN, PNG_TRANSFORM_INVERT_ALPHA,
   PNG_TRANSFORM_STRIP_FILLER_BEFORE, PNG_TRANSFORM_STRIP_FILLER_AFTER
};

int main(int argc, char **argv)
{
   int a;
   unsigned long long rng = 88172645463325252ULL;
   dump_dir = getenv("ENCODE_DUMP");
   for (a = 1; a < argc; a++) {
      size_t k;
      int n;
      printf("%s\n", argv[a]);
      current_path = argv[a];
      variant_no = 0;
      write_with_flags(argv[a], 0);
      for (k = 0; k < sizeof single / sizeof single[0]; k++) write_with_flags(argv[a], single[k]);
      write_with_flags(argv[a], PNG_TRANSFORM_BGR | PNG_TRANSFORM_SWAP_ALPHA);
      write_with_flags(argv[a], PNG_TRANSFORM_PACKING | PNG_TRANSFORM_PACKSWAP | PNG_TRANSFORM_INVERT_MONO);
      write_with_flags(argv[a], PNG_TRANSFORM_SWAP_ENDIAN | PNG_TRANSFORM_INVERT_ALPHA | PNG_TRANSFORM_SHIFT);
      write_with_flags(argv[a], PNG_TRANSFORM_STRIP_FILLER_AFTER | PNG_TRANSFORM_BGR);
      write_with_flags(argv[a], PNG_TRANSFORM_STRIP_FILLER_BEFORE | PNG_TRANSFORM_SWAP_ALPHA);
      write_with_flags(argv[a], PNG_TRANSFORM_STRIP_FILLER_BEFORE | PNG_TRANSFORM_STRIP_FILLER_AFTER);
      /* A negative value: libpng tests the bits of the int, so every flag. */
      write_with_flags(argv[a], -1);
      for (n = 0; n < 24; n++) {
         int flags = 0;
         size_t i;
         for (i = 0; i < sizeof single / sizeof single[0]; i++) {
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            if (rng & 0x100) flags |= single[i];
         }
         write_with_flags(argv[a], flags);
      }
      write_rows_path(argv[a], 0);
      write_rows_path(argv[a], 1);
      write_rows_path(argv[a], 2);
      write_rows_path(argv[a], 3);
   }
   return 0;
}
