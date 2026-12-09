/* gen DIR: writes DIR/many_large.png, DIR/few_small.png and DIR/one_huge.png, each a 1x1 gray image with N unknown chunks vpAg of SIZE bytes (64 x 256 KiB, 2000 x 100 B, 1 x 16 MiB) before an IDAT, from a fixed-seed generator so that every run reads the same bytes. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t table[256];
static void make_table(void) {
  for (uint32_t n = 0; n < 256; n++) {
    uint32_t c = n;
    for (int k = 0; k < 8; k++) c = c & 1 ? 0xedb88320u ^ (c >> 1) : c >> 1;
    table[n] = c;
  }
}
static uint32_t crc(uint32_t c, const unsigned char *b, size_t n) {
  c = ~c;
  while (n--) c = table[(c ^ *b++) & 0xff] ^ (c >> 8);
  return ~c;
}
static void be32(FILE *f, uint32_t v) {
  unsigned char b[4] = { v >> 24, v >> 16, v >> 8, v };
  fwrite(b, 1, 4, f);
}
static void chunk(FILE *f, const char *name, const unsigned char *d, size_t n) {
  be32(f, (uint32_t)n);
  fwrite(name, 1, 4, f);
  fwrite(d, 1, n, f);
  be32(f, crc(crc(0, (const unsigned char *)name, 4), d, n));
}
static uint64_t state = 88172645463325252ull;
static uint8_t next(void) {
  state ^= state << 13; state ^= state >> 7; state ^= state << 17;
  return (uint8_t)(state >> 24);
}
static void write_file(const char *dir, const char *name, size_t size, int count) {
  char path[4096];
  snprintf(path, sizeof path, "%s/%s.png", dir, name);
  FILE *f = fopen(path, "wb");
  if (!f) { perror(path); exit(1); }
  static const unsigned char sig[8] = { 0x89, 'P', 'N', 'G', '\r', '\n', 0x1a, '\n' };
  const unsigned char ihdr[13] = { 0, 0, 0, 1, 0, 0, 0, 1, 8, 0, 0, 0, 0 };
  const unsigned char idat[2] = { 0, 0 };
  unsigned char *body = malloc(size);
  fwrite(sig, 1, 8, f);
  chunk(f, "IHDR", ihdr, 13);
  for (int i = 0; i < count; i++) {
    for (size_t k = 0; k < size; k++) body[k] = next();
    chunk(f, "vpAg", body, size);
  }
  chunk(f, "IDAT", idat, 2);
  chunk(f, "IEND", idat, 0);
  fclose(f);
  free(body);
}
int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: gen DIR\n"); return 2; }
  make_table();
  write_file(argv[1], "many_large", 256u << 10, 64);
  write_file(argv[1], "few_small", 100, 2000);
  write_file(argv[1], "one_huge", 16u << 20, 1);
  return 0;
}
