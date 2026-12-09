# bench/consumers/rrdtool/series.awk: rrdtool update arguments for 10 hours
# of one-minute samples from 1000000060, the same on every machine and
# awk: a slow triangle wave plus noise from a Park-Miller generator
# (seed 7), integer arithmetic only.
BEGIN {
  seed = 7
  for (i = 1; i <= 600; i++) {
    seed = (seed * 16807) % 2147483647
    t = i % 240
    v = (t < 120 ? t : 240 - t) + seed % 31
    print (1000000000 + i * 60) ":" v
  }
}
