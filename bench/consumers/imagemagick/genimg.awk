# bench/consumers/imagemagick/genimg.awk: a size x size plain PNM image
# (P3, or P2 with gray=1), the same bytes on every machine and awk:
# integer arithmetic only, and a Park-Miller generator (seed 7) whose
# products stay below 2^53. Each channel is a triangle wave over the
# pixel's position plus noise of up to +-8 levels, so the image is
# neither flat nor random.
#
#   awk -v size=2048 [-v depth=16] [-v gray=1] -f genimg.awk > out.pnm
#
# depth=16 scales each value by 257 and adds noise of up to +-2048 to
# the low bits; gray=1 writes one channel (the alpha mask of the RGBA
# input).
function rnd() { seed = (seed * 16807) % 2147483647; return seed }
function tri(v) { v %= 512; return v < 256 ? v : 511 - v }
function clamp(v, m) { return v < 0 ? 0 : (v > m ? m : v) }
BEGIN {
  size = size ? size : 2048
  max = (depth == 16) ? 65535 : 255
  seed = 7
  d[0] = 1; d[1] = 17; d[2] = 289
  print (gray ? "P2" : "P3")
  print size, size
  print max
  for (y = 0; y < size; y++) {
    line = ""
    for (x = 0; x < size; x++) {
      s = rnd()
      if (gray) {
        v[0] = tri(int((x * x + y * y) / 4096))
        n = 1
      } else {
        v[0] = tri(x + 2 * y)
        v[1] = tri(int((3 * x + y) / 2))
        v[2] = tri(int(x * y / 1024))
        n = 3
      }
      for (c = 0; c < n; c++) {
        r = int(s / d[c]) % 17 - 8
        if (depth == 16)
          o = clamp(v[c] * 257 + int(s / d[c]) % 4097 - 2048, max)
        else
          o = clamp(v[c] + r, max)
        line = line (x || c ? " " : "") o
      }
    }
    print line
  }
}
