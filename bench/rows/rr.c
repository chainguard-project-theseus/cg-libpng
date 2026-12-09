/* bench/rows/rr.c: png_read_row's cost (#622, #627). Each case is a
   512x512 image at zlib level 1, read row by row with
   png_set_interlace_handling (and into display rows for one case); the
   best of R reads, in microseconds, and a hash of the last pass's rows.

     rr [CASE [R [FILE]]]

   CASE runs that case alone (default: all), R reads (default 20). FILE
   holds the case's image: written by the first run given it, read by
   every run after, so two libraries read the same bytes and neither's
   writer is timed. bench/rows/run.sh drives it. */
#include <png.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static unsigned char *png_buf;
static size_t png_len, png_cap, png_pos;

static void wr(png_structp p, png_bytep d, size_t n)
{
   (void)p;
   if (png_len + n > png_cap) { png_cap = (png_len + n) * 2; png_buf = realloc(png_buf, png_cap); }
   memcpy(png_buf + png_len, d, n); png_len += n;
}
static void fl(png_structp p) { (void)p; }
static void rd(png_structp p, png_bytep d, size_t n)
{
   if (png_pos + n > png_len) png_error(p, "short");
   memcpy(d, png_buf + png_pos, n); png_pos += n;
}

static void make(int ct, int bd, int interlace, int zeros)
{
   png_structp w = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
   png_infop wi = png_create_info_struct(w);
   int ch = ct == PNG_COLOR_TYPE_RGB ? 3 : 1;
   size_t rb = (512 * (size_t)ch * bd + 7) / 8;
   unsigned char *row = malloc(rb);
   unsigned s = 12345;
   int y, pass, passes;
   png_len = 0;
   if (setjmp(png_jmpbuf(w))) { fprintf(stderr, "write failed\n"); exit(2); }
   png_set_write_fn(w, NULL, wr, fl);
   png_set_compression_level(w, 1);
   png_set_IHDR(w, wi, 512, 512, bd, ct, interlace, 0, 0);
   png_write_info(w, wi);
   passes = png_set_interlace_handling(w);
   for (pass = 0; pass < passes; pass++)
      for (y = 0; y < 512; y++)
      {
         size_t i;
         for (i = 0; i < rb; i++) { s = s * 1103515245u + 12345u; row[i] = zeros ? 0 : (unsigned char)(s >> 16) & ((y & 7) ? 0xf0 : 0xff); }
         png_write_row(w, row);
      }
   png_write_end(w, wi);
   png_destroy_write_struct(&w, &wi);
   free(row);
}

static unsigned long long hash;

static double read_once(int display)
{
   png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
   png_infop i = png_create_info_struct(p);
   struct timespec a, b;
   unsigned char *row;
   size_t rb, k;
   int y, pass, passes;
   png_pos = 0;
   if (setjmp(png_jmpbuf(p))) { fprintf(stderr, "read failed\n"); exit(2); }
   clock_gettime(CLOCK_MONOTONIC, &a);
   png_set_read_fn(p, NULL, rd);
   png_read_info(p, i);
   passes = png_set_interlace_handling(p);
   png_read_update_info(p, i);
   rb = png_get_rowbytes(p, i);
   row = calloc(rb, 1);
   for (pass = 0; pass < passes; pass++)
      for (y = 0; y < 512; y++)
      {
         if (display) png_read_row(p, NULL, row); else png_read_row(p, row, NULL);
         if (pass == passes - 1) for (k = 0; k < rb; k++) hash = hash * 31 + row[k];
      }
   png_read_end(p, NULL);
   clock_gettime(CLOCK_MONOTONIC, &b);
   png_destroy_read_struct(&p, &i, NULL);
   free(row);
   return (b.tv_sec - a.tv_sec) * 1e6 + (b.tv_nsec - a.tv_nsec) / 1e3;
}

int main(int argc, char **argv)
{
   static const struct { const char *name; int ct, bd, il, display, zeros; } cases[] = {
      { "gray 1 bit, plain, zeros", PNG_COLOR_TYPE_GRAY, 1, 0, 0, 1 },
      { "gray 8 bit, plain, zeros", PNG_COLOR_TYPE_GRAY, 8, 0, 0, 1 },
      { "gray 1 bit, Adam7, rows, zeros", PNG_COLOR_TYPE_GRAY, 1, 1, 0, 1 },
      { "gray 1 bit, plain", PNG_COLOR_TYPE_GRAY, 1, 0, 0, 0 },
      { "gray 8 bit, plain", PNG_COLOR_TYPE_GRAY, 8, 0, 0, 0 },
      { "RGB 8 bit, plain", PNG_COLOR_TYPE_RGB, 8, 0, 0, 0 },
      { "gray 1 bit, Adam7, rows", PNG_COLOR_TYPE_GRAY, 1, 1, 0, 0 },
      { "gray 8 bit, Adam7, rows", PNG_COLOR_TYPE_GRAY, 8, 1, 0, 0 },
      { "RGB 8 bit, Adam7, display rows", PNG_COLOR_TYPE_RGB, 8, 1, 1, 0 },
   };
   size_t c;
   for (c = 0; c < sizeof cases / sizeof cases[0]; c++)
   {
      double best = 1e30;
      int r;
      if (argc > 1 && strcmp(argv[1], cases[c].name) != 0) continue;
      if (argc > 3)
      {
         /* argv[3]: a file holding this case's image; written by the first
            binary run with it, read by every run after, so both libraries
            read the same bytes and neither write is counted. */
         FILE *f = fopen(argv[3], "rb");
         if (f) { fseek(f, 0, SEEK_END); png_len = (size_t)ftell(f); rewind(f); png_buf = realloc(png_buf, png_len); if (fread(png_buf, 1, png_len, f) != png_len) exit(3); fclose(f); }
         else { make(cases[c].ct, cases[c].bd, cases[c].il, cases[c].zeros); f = fopen(argv[3], "wb"); fwrite(png_buf, 1, png_len, f); fclose(f); }
      }
      else make(cases[c].ct, cases[c].bd, cases[c].il, cases[c].zeros);
      hash = 0;
      for (r = 0; r < (argc > 2 ? atoi(argv[2]) : 20); r++) { double t = read_once(cases[c].display); if (t < best) best = t; }
      printf("%-32s %9.1f us  hash %016llx\n", cases[c].name, best, hash);
   }
   return 0;
}
