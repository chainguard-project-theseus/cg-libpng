/*
 * tests/abi/decode.c — decode PNG files and print what a reader sees: the
 * info, then a checksum of the rows of every pass, as the row and the
 * display row, then the chunks after the image data, and every warning or
 * error on the way.
 *
 * It then reads each file again with png_read_rows, three rows at a time,
 * with both row arrays, each alone and both NULL.
 *
 * It then reads each file again through png_read_png with each of the
 * PNG_TRANSFORM_* flags alone and with a fixed set of combinations, and
 * prints the description of the image after the transforms and a checksum
 * of the rows.
 *
 * It then reads each palette file with the info's palette and tRNS arrays
 * changed, to show that the decoder expands, and corrects the palette for a
 * gamma, from its own copy.
 *
 * ci/abi.sh runs it against cg-libpng and against Wolfi's libpng over the
 * vendored PNG corpus and requires the two outputs to be identical.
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

/* The rows png_read_png allocates are not initialised, so the bits of a
 * last byte past the last pixel hold whatever malloc left there: hash the
 * pixels only. A packswapped row starts its pixels at the low bits. */
static unsigned long long fnv_pixels(const unsigned char *row, size_t rowbytes, png_uint_32 width,
   int pixel_depth, int low_first, unsigned long long h)
{
   unsigned valid = (unsigned)(((unsigned long long)width * (unsigned)pixel_depth) & 7);
   if (valid == 0 || rowbytes == 0) return fnv(row, rowbytes, h);
   h = fnv(row, rowbytes - 1, h);
   {
      unsigned char last = row[rowbytes - 1];
      last &= low_first ? (unsigned char)(0xff >> (8 - valid)) : (unsigned char)(0xff << (8 - valid));
      return fnv(&last, 1, h);
   }
}

/* Read `path` with png_read_png and `transforms`, and print what came out. */
static void read_png_with(const char *path, int transforms)
{
   FILE *f = fopen(path, "rb");
   png_structp p; png_infop ri;
   png_uint_32 w, h, y; int depth, ct, il, comp, flt;
   png_bytepp rows; unsigned long long hh = 14695981039346656037ULL;
   if (!f) return;
   printf("  png_read_png %#x\n", transforms);
   p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   ri = png_create_info_struct(p);
   png_set_benign_errors(p, 1);
   if (setjmp(png_jmpbuf(p))) { png_destroy_read_struct(&p, &ri, NULL); fclose(f); return; }
   png_set_read_fn(p, f, read_file);
   png_read_png(p, ri, transforms, NULL);
   png_get_IHDR(p, ri, &w, &h, &depth, &ct, &il, &comp, &flt);
   printf("    ihdr %u %u %d %d %d channels %d rowbytes %zu valid %x\n", w, h, depth, ct, il,
      (ct == 3 || ct == 0) ? 1 : ct == 4 ? 2 : ct == 2 ? 3 : 4, png_get_rowbytes(p, ri), png_get_valid(p, ri, 0xffffffffu));
   rows = png_get_rows(p, ri);
   {
      int chans = (ct == 3 || ct == 0) ? 1 : ct == 4 ? 2 : ct == 2 ? 3 : 4;
      for (y = 0; y < h; y++)
         hh = fnv_pixels(rows[y], png_get_rowbytes(p, ri), w, depth * chans, (transforms & 0x8) != 0, hh);
   }
   printf("    rows %llx\n", hh);
   { png_colorp pal; int n; if (png_get_PLTE(p, ri, &pal, &n)) printf("    PLTE %llx\n", fnv((unsigned char *)pal, n * 3, 14695981039346656037ULL)); }
   png_destroy_read_struct(&p, &ri, NULL);
   fclose(f);
}

static void transform_sweep(const char *path)
{
   static const int singles[] = { 0, 0x1, 0x2, 0x4, 0x8, 0x10, 0x20, 0x40, 0x80, 0x100, 0x200, 0x400, 0x2000, 0x4000, 0x8000 };
   unsigned i, x = 12345;
   for (i = 0; i < sizeof singles / sizeof singles[0]; i++) read_png_with(path, singles[i]);
   read_png_with(path, 0x10 | 0x2000);
   read_png_with(path, 0x10 | 0x4000 | 0x80);
   read_png_with(path, 0x4 | 0x8 | 0x20);
   read_png_with(path, 0x2 | 0x100);
   read_png_with(path, 0x10 | 0x2);
   read_png_with(path, 0x10 | 0x2 | 0x2000);
   read_png_with(path, 0x10 | 0x2 | 0x4000);
   /* A negative value: libpng tests the bits of the int, so every flag. */
   read_png_with(path, -1);
   read_png_with(path, 0xe7ff);
   for (i = 0; i < 24; i++)
   {
      x = x * 1103515245u + 12345u;
      read_png_with(path, (int)((x >> 8) & 0xe7ff));
   }
}

/* The palette after png_set_gamma and png_read_update_info, for several
 * screen and file gammas. */
static void gamma_sweep(const char *path)
{
   static const double pairs[][2] = {
      { 2.2, 1.0 }, { 1.0, 2.2 }, { 2.2, 0.45455 }, { 2.5, 0.4 }, { 1.45, 0.45 },
      { 2.2, 0.45 }, { 0.5, 1.0 }, { 1.0, 1.0 }, { 3.0, 0.3 }, { 2.2, 0.0 }, { 0.0, 0.45455 }
   };
   unsigned i;
   for (i = 0; i < sizeof pairs / sizeof pairs[0]; i++)
   {
      FILE *f = fopen(path, "rb");
      png_structp p; png_infop ri;
      png_uint_32 w, h; int depth, ct;
      if (!f) return;
      p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      ri = png_create_info_struct(p);
      png_set_benign_errors(p, 1);
      if (setjmp(png_jmpbuf(p))) { png_destroy_read_struct(&p, &ri, NULL); fclose(f); continue; }
      png_set_read_fn(p, f, read_file);
      png_read_info(p, ri);
      png_get_IHDR(p, ri, &w, &h, &depth, &ct, NULL, NULL, NULL);
      printf("  gamma screen %.5f file %.5f\n", pairs[i][0], pairs[i][1]);
      if (pairs[i][1] != 0.0 || pairs[i][0] != 0.0) png_set_gamma(p, pairs[i][0], pairs[i][1]);
      png_read_update_info(p, ri);
      { png_colorp pal; int n; if (png_get_PLTE(p, ri, &pal, &n)) printf("    PLTE %d %llx\n", n, fnv((unsigned char *)pal, (size_t)n * 3, 14695981039346656037ULL)); }
      printf("    rowbytes %zu\n", png_get_rowbytes(p, ri));
      png_destroy_read_struct(&p, &ri, NULL);
      fclose(f);
   }
}

/* png_get_PLTE and png_get_tRNS hand out the info's own arrays; the decoder
 * expands palette rows, and corrects the palette for png_set_gamma, from its
 * own copy. Change the info's arrays, and what the decoder produces must not
 * change. */
static png_infop scribble_info;
static int scribbled;

static void scribble(png_structp p, png_infop ri)
{
   png_colorp pal; int n, nt, i; png_bytep ta; png_color_16p tc;
   if (png_get_PLTE(p, ri, &pal, &n))
      for (i = 0; i < n; i++) { pal[i].red ^= 0xff; pal[i].green ^= 0x5a; pal[i].blue ^= 0xa5; }
   if (png_get_tRNS(p, ri, &ta, &nt, &tc) && ta != NULL)
      for (i = 0; i < nt; i++) ta[i] ^= 0xff;
}

/* A user transform that changes the info's arrays once, after the first
 * row has been expanded. */
static void scribble_once(png_structp p, png_row_infop row_info, png_bytep data)
{
   (void)row_info; (void)data;
   if (!scribbled) { scribbled = 1; scribble(p, scribble_info); }
}

/* Expand a palette image to RGB with png_read_png, with and without the
 * info's arrays changed from a user transform during the first row. */
static void palette_expand(const char *path, int change)
{
   FILE *f = fopen(path, "rb");
   png_structp p; png_infop ri;
   png_uint_32 w, h, y; int depth, ct;
   png_bytepp rows; size_t rb; unsigned long long hr = 14695981039346656037ULL;
   if (!f) return;
   p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   ri = png_create_info_struct(p);
   png_set_benign_errors(p, 1);
   if (setjmp(png_jmpbuf(p))) { png_destroy_read_struct(&p, &ri, NULL); fclose(f); return; }
   png_set_read_fn(p, f, read_file);
   png_read_info(p, ri);
   png_get_IHDR(p, ri, &w, &h, &depth, &ct, NULL, NULL, NULL);
   if (ct != PNG_COLOR_TYPE_PALETTE) { png_destroy_read_struct(&p, &ri, NULL); fclose(f); return; }
   png_destroy_read_struct(&p, &ri, NULL);
   fclose(f);

   f = fopen(path, "rb");
   if (!f) return;
   p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   ri = png_create_info_struct(p);
   png_set_benign_errors(p, 1);
   if (setjmp(png_jmpbuf(p))) { png_destroy_read_struct(&p, &ri, NULL); fclose(f); return; }
   png_set_read_fn(p, f, read_file);
   scribble_info = ri; scribbled = 0;
   if (change) png_set_read_user_transform_fn(p, scribble_once);
   printf("  palette expand, info arrays %s\n", change ? "changed during row 0" : "untouched");
   png_read_png(p, ri, PNG_TRANSFORM_EXPAND, NULL);
   rows = png_get_rows(p, ri); rb = png_get_rowbytes(p, ri);
   for (y = 0; y < png_get_image_height(p, ri); y++) hr = fnv(rows[y], rb, hr);
   printf("    rowbytes %zu rows %llx\n", rb, hr);
   png_destroy_read_struct(&p, &ri, NULL);
   fclose(f);
}

/* The palette the info reports after png_set_gamma and png_read_update_info,
 * with the info's arrays changed before the update and not. */
static void palette_gamma(const char *path, int change)
{
   FILE *f = fopen(path, "rb");
   png_structp p; png_infop ri;
   png_uint_32 w, h; int depth, ct;
   if (!f) return;
   p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   ri = png_create_info_struct(p);
   png_set_benign_errors(p, 1);
   if (setjmp(png_jmpbuf(p))) { png_destroy_read_struct(&p, &ri, NULL); fclose(f); return; }
   png_set_read_fn(p, f, read_file);
   png_read_info(p, ri);
   png_get_IHDR(p, ri, &w, &h, &depth, &ct, NULL, NULL, NULL);
   if (ct != PNG_COLOR_TYPE_PALETTE) { png_destroy_read_struct(&p, &ri, NULL); fclose(f); return; }
   printf("  palette gamma, info arrays %s before the update\n", change ? "changed" : "untouched");
   png_set_gamma(p, 2.2, 1.0);
   if (change) scribble(p, ri);
   png_read_update_info(p, ri);
   { png_colorp pal; int n; if (png_get_PLTE(p, ri, &pal, &n)) printf("    PLTE %d %llx\n", n, fnv((unsigned char *)pal, (size_t)n * 3, 14695981039346656037ULL)); }
   { png_bytep ta; int n; png_color_16p tc; if (png_get_tRNS(p, ri, &ta, &n, &tc) && ta) printf("    tRNS %d %llx\n", n, fnv(ta, (size_t)n, 14695981039346656037ULL)); }
   png_destroy_read_struct(&p, &ri, NULL);
   fclose(f);
}

static void palette_scribble(const char *path)
{
   palette_expand(path, 0);
   palette_expand(path, 1);
   palette_gamma(path, 0);
   palette_gamma(path, 1);
}

/* Read `path` with png_read_rows, three rows at a time, and print a
 * checksum of the row and display buffers after each pass.
 * mode 0: both row arrays; 1: only the rows; 2: only the display rows;
 * 3: both arrays NULL, which reads nothing, and then the rows. */
static void read_rows_with(const char *path, int mode)
{
   FILE *f = fopen(path, "rb");
   png_structp p; png_infop ri, ei;
   png_uint_32 w, h; int depth, ct, il, comp, flt, passes, pass, i;
   size_t rb; unsigned char *row, *dsp; png_bytep rp[3], dp[3];
   unsigned long long hr, hd;
   if (!f) return;
   printf("  png_read_rows mode %d\n", mode);
   p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
   ri = png_create_info_struct(p); ei = png_create_info_struct(p);
   png_set_benign_errors(p, 1);
   if (setjmp(png_jmpbuf(p))) { png_destroy_read_struct(&p, &ri, &ei); fclose(f); return; }
   png_set_read_fn(p, f, read_file);
   png_read_info(p, ri);
   png_get_IHDR(p, ri, &w, &h, &depth, &ct, &il, &comp, &flt);
   passes = png_set_interlace_handling(p);
   png_read_update_info(p, ri);
   rb = png_get_rowbytes(p, ri);
   row = calloc(1, rb + 16); dsp = calloc(1, rb + 16);
   for (i = 0; i < 3; i++) { rp[i] = row; dp[i] = dsp; }
   hr = hd = 14695981039346656037ULL;
   for (pass = 0; pass < passes; pass++)
   {
      png_uint_32 y = 0;
      while (y < h)
      {
         png_uint_32 n = h - y < 3 ? h - y : 3;
         if (mode == 0) png_read_rows(p, rp, dp, n);
         else if (mode == 1) png_read_rows(p, rp, NULL, n);
         else if (mode == 2) png_read_rows(p, NULL, dp, n);
         else { png_read_rows(p, NULL, NULL, n); png_read_rows(p, rp, NULL, n); }
         hr = fnv(row, rb, hr); hd = fnv(dsp, rb, hd);
         y += n;
      }
      printf("  pass %d row %llx display %llx\n", pass, hr, hd);
   }
   png_read_end(p, ei);
   printf("  end valid %x\n", png_get_valid(p, ei, 0xffffffffu));
   png_destroy_read_struct(&p, &ri, &ei);
   free(row); free(dsp); fclose(f);
}

int main(int argc, char **argv)
{
   int a, mode;
   for (a = 1; a < argc; a++)
   {
      FILE *f = fopen(argv[a], "rb");
      png_structp p; png_infop ri, ei;
      png_uint_32 w, h; int depth, ct, il, comp, flt, passes, pass;
      size_t rb; unsigned char *row, *dsp; unsigned long long hr, hd;
      if (!f) continue;
      printf("%s\n", argv[a]);
      p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, err, warn);
      ri = png_create_info_struct(p); ei = png_create_info_struct(p);
      png_set_benign_errors(p, 1);
      if (setjmp(png_jmpbuf(p))) { png_destroy_read_struct(&p, &ri, &ei); fclose(f); continue; }
      png_set_read_fn(p, f, read_file);
      png_read_info(p, ri);
      png_get_IHDR(p, ri, &w, &h, &depth, &ct, &il, &comp, &flt);
      printf("  ihdr %u %u %d %d %d %d %d valid %x rowbytes %zu\n", w, h, depth, ct, il, comp, flt,
         png_get_valid(p, ri, 0xffffffffu), png_get_rowbytes(p, ri));
      { double g; if (png_get_gAMA(p, ri, &g)) printf("  gAMA %.5f\n", g); }
      { png_color_16p bg; if (png_get_bKGD(p, ri, &bg)) printf("  bKGD %u %u %u %u %u\n", bg->index, bg->red, bg->green, bg->blue, bg->gray); }
      { png_colorp pal; int n; if (png_get_PLTE(p, ri, &pal, &n)) { unsigned long long hh = fnv((unsigned char *)pal, n * 3, 14695981039346656037ULL); printf("  PLTE %d %llx\n", n, hh); } }
      { png_uint_32 rx, ry; int u; if (png_get_pHYs(p, ri, &rx, &ry, &u)) printf("  pHYs %u %u %d\n", rx, ry, u); }
      { png_color_8p sb; if (png_get_sBIT(p, ri, &sb)) printf("  sBIT %u %u %u %u %u\n", sb->red, sb->green, sb->blue, sb->gray, sb->alpha); }
      { png_timep t; if (png_get_tIME(p, ri, &t)) printf("  tIME %u %u %u %u %u %u\n", t->year, t->month, t->day, t->hour, t->minute, t->second); }
      { png_bytep ta; int n; png_color_16p tc; if (png_get_tRNS(p, ri, &ta, &n, &tc)) printf("  tRNS %d\n", n); }
      { png_uint_16p hist; if (png_get_hIST(p, ri, &hist)) printf("  hIST %u\n", hist[0]); }
      { int in; if (png_get_sRGB(p, ri, &in)) printf("  sRGB %d\n", in); }
      { png_textp t; int n = png_get_text(p, ri, &t, &n) , i; for (i = 0; i < n; i++) printf("  text %d %s=%s\n", t[i].compression, t[i].key, t[i].text ? t[i].text : ""); }
      passes = png_set_interlace_handling(p);
      png_read_update_info(p, ri);
      rb = png_get_rowbytes(p, ri);
      row = calloc(1, rb + 16); dsp = calloc(1, rb + 16);
      hr = hd = 14695981039346656037ULL;
      for (pass = 0; pass < passes; pass++)
      {
         png_uint_32 y;
         for (y = 0; y < h; y++)
         {
            png_read_row(p, row, dsp);
            hr = fnv(row, rb, hr); hd = fnv(dsp, rb, hd);
         }
         printf("  pass %d row %llx display %llx\n", pass, hr, hd);
      }
      png_read_end(p, ei);
      printf("  end valid %x\n", png_get_valid(p, ei, 0xffffffffu));
      png_destroy_read_struct(&p, &ri, &ei);
      free(row); free(dsp); fclose(f);
      for (mode = 0; mode < 4; mode++) read_rows_with(argv[a], mode);
      transform_sweep(argv[a]);
      gamma_sweep(argv[a]);
      palette_scribble(argv[a]);
   }
   return 0;
}
