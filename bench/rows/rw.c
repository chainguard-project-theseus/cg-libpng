/* bench/rows/rw.c: png_write_row's cost with filter selection running
   (#775). Each case is a 1024x512 image written row by row with
   png_set_filter, which is PNG_ALL_FILTERS but for the cases that name one
   filter, so that every row goes through libpng's png_write_find_filter (the
   default for a palette or sub-8-bit image is NONE, which would skip it). Compression level 0 stores the data, so the
   time is the filter search and the row copies, not zlib; level 1 is the
   cases that end "z1". The best of R writes, in microseconds, and a hash of
   the bytes written.

     rw [CASE [R]]

   CASE runs that case alone (default: all), R writes (default 20). The
   same bytes come out of both libraries, so a differing hash is a
   difference in what was written. The case names start with "write ",
   which keeps them apart from rr.c's in bench/rows/run.sh's table, which
   drives both. */
#include <png.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define W 1024
#define H 512

static unsigned long long hash;

static void wr(png_structp p, png_bytep d, size_t n)
{
   size_t k;
   (void)p;
   for (k = 0; k < n; k++) hash = hash * 31 + d[k];
}
static void fl(png_structp p) { (void)p; }

static double write_once(int ct, int bd, int level, int filters, const unsigned char *img, size_t rb)
{
   png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
   png_infop wi = png_create_info_struct(w);
   struct timespec a, b;
   png_color pal[256];
   int y, k;
   for (k = 0; k < 256; k++) { pal[k].red = (png_byte)k; pal[k].green = (png_byte)(255 - k); pal[k].blue = (png_byte)(k * 7); }
   if (setjmp(png_jmpbuf(w))) { fprintf(stderr, "write failed\n"); exit(2); }
   png_set_write_fn(w, NULL, wr, fl);
   png_set_compression_level(w, level);
   png_set_IHDR(w, wi, W, H, bd, ct, PNG_INTERLACE_NONE, 0, 0);
   if (ct == PNG_COLOR_TYPE_PALETTE) png_set_PLTE(w, wi, pal, 256);
   png_write_info(w, wi);
   png_set_filter(w, 0, filters);
   clock_gettime(CLOCK_MONOTONIC, &a);
   for (y = 0; y < H; y++) png_write_row(w, (png_bytep)(img + (size_t)y * rb));
   png_write_end(w, wi);
   clock_gettime(CLOCK_MONOTONIC, &b);
   png_destroy_write_struct(&w, &wi);
   return (b.tv_sec - a.tv_sec) * 1e6 + (b.tv_nsec - a.tv_nsec) / 1e3;
}

int main(int argc, char **argv)
{
   static const struct { const char *name; int ct, ch, bd, level, filters; } cases[] = {
      { "write RGB 8 bit", PNG_COLOR_TYPE_RGB, 3, 8, 0, PNG_ALL_FILTERS },
      { "write RGBA 8 bit", PNG_COLOR_TYPE_RGB_ALPHA, 4, 8, 0, PNG_ALL_FILTERS },
      { "write RGB 16 bit", PNG_COLOR_TYPE_RGB, 3, 16, 0, PNG_ALL_FILTERS },
      { "write palette 8 bit", PNG_COLOR_TYPE_PALETTE, 1, 8, 0, PNG_ALL_FILTERS },
      { "write gray 8 bit", PNG_COLOR_TYPE_GRAY, 1, 8, 0, PNG_ALL_FILTERS },
      { "write RGB 8 bit z1", PNG_COLOR_TYPE_RGB, 3, 8, 1, PNG_ALL_FILTERS },
      { "write RGBA 8 bit z1", PNG_COLOR_TYPE_RGB_ALPHA, 4, 8, 1, PNG_ALL_FILTERS },
      { "write RGB 8 bit, None only", PNG_COLOR_TYPE_RGB, 3, 8, 0, PNG_FILTER_NONE },
      { "write RGB 8 bit, Sub only", PNG_COLOR_TYPE_RGB, 3, 8, 0, PNG_FILTER_SUB },
      { "write RGB 8 bit, Paeth only", PNG_COLOR_TYPE_RGB, 3, 8, 0, PNG_FILTER_PAETH },
   };
   size_t c;
   for (c = 0; c < sizeof cases / sizeof cases[0]; c++)
   {
      double best = 1e30;
      size_t rb = (size_t)W * cases[c].ch * (cases[c].bd / 8);
      unsigned char *img;
      unsigned s = 12345;
      size_t i;
      int r;
      if (argc > 1 && strcmp(argv[1], cases[c].name) != 0) continue;
      img = malloc(rb * H);
      /* A gradient with noise: rows that Sub, Up, Average and Paeth predict
         unequally well, so the choice varies from row to row. */
      for (i = 0; i < rb * H; i++)
      {
         s = s * 1103515245u + 12345u;
         img[i] = (unsigned char)((i % rb) / 3 + (i / rb) * 2 + ((s >> 16) & ((i / rb) % 5 == 0 ? 63 : 3)));
      }
      for (r = 0; r < (argc > 2 ? atoi(argv[2]) : 20); r++)
      {
         double t;
         hash = 0;
         t = write_once(cases[c].ct, cases[c].bd, cases[c].level, cases[c].filters, img, rb);
         if (t < best) best = t;
      }
      printf("%-32s %9.1f us  hash %016llx\n", cases[c].name, best, hash);
      free(img);
   }
   return 0;
}
