/* speed FILE REPS: the best time in us of one png_read_info on FILE out of REPS rounds of 20 reads, with unknown chunks kept and the chunk limit lifted, then a hash of the unknown chunks the library stored (name, size, data, location), so that the two libraries can be compared on what they kept. Prints "<us> us hash <hex>". */
#include <png.h>
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static const unsigned char *buf;
static size_t len, pos;
static void rd(png_structp p, png_bytep b, size_t n) {
  if (pos + n > len) png_error(p, "Read Error");
  memcpy(b, buf + pos, n);
  pos += n;
}
static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + t.tv_nsec * 1e-9;
}
static png_structp mk(png_infop *i) {
  png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
  *i = png_create_info_struct(p);
  png_set_read_fn(p, NULL, rd);
  png_set_chunk_malloc_max(p, 0);
  png_set_chunk_cache_max(p, 0);
  png_set_keep_unknown_chunks(p, PNG_HANDLE_CHUNK_ALWAYS, NULL, 0);
  return p;
}
int main(int argc, char **argv) {
  if (argc != 3) return 2;
  FILE *f = fopen(argv[1], "rb");
  if (!f) return 2;
  fseek(f, 0, SEEK_END);
  len = ftell(f);
  rewind(f);
  unsigned char *m = malloc(len);
  if (fread(m, 1, len, f) != len) return 2;
  buf = m;
  int reps = atoi(argv[2]);
  double best = 1e9;
  for (int r = 0; r < reps; r++) {
    double t0 = now();
    for (int k = 0; k < 20; k++) {
      png_infop i;
      png_structp p = mk(&i);
      if (setjmp(png_jmpbuf(p))) return 1;
      pos = 0;
      png_read_info(p, i);
      png_destroy_read_struct(&p, &i, NULL);
    }
    double t = now() - t0;
    if (t < best) best = t;
  }
  png_infop i;
  png_structp p = mk(&i);
  if (setjmp(png_jmpbuf(p))) return 1;
  pos = 0;
  png_read_info(p, i);
  png_unknown_chunkp u;
  int n = png_get_unknown_chunks(p, i, &u);
  uint64_t h = 1469598103934665603ull;
#define MIX(b) (h = (h ^ (unsigned char)(b)) * 1099511628211ull)
  for (int k = 0; k < n; k++) {
    for (int j = 0; j < 5; j++) MIX(u[k].name[j]);
    for (size_t j = 0; j < u[k].size; j++) MIX(u[k].data[j]);
    for (size_t j = 0; j < sizeof u[k].size; j++) MIX(u[k].size >> (8 * j));
    MIX(u[k].location);
  }
  MIX(n);
  png_destroy_read_struct(&p, &i, NULL);
  printf("%.1f us hash %016llx\n", best / 20 * 1e6, (unsigned long long)h);
  return 0;
}
