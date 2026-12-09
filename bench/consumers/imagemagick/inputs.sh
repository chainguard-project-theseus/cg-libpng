# shellcheck shell=sh
# bench/consumers/imagemagick/inputs.sh: sourced, after lib.sh, by the
# workloads that time imagemagick's inputs (imagemagick.sh, pngcrush.sh).
#
# im_inputs: print the directory holding rgb.png (8-bit RGB), rgba.png,
# rgb16.png (16-bit RGB) and adam7.png (8-bit RGB, interlaced), 2048x2048
# images of genimg.awk's pixels that magick encodes on Wolfi's libpng,
# without the date and time chunks ImageMagick would stamp. They are made
# once per generator in $CB_WORK and shared by the workloads.
im_inputs() {
  _gen=$CB_DIR/imagemagick/genimg.awk
  _in=$CB_WORK/imagemagick-$(sha256sum "$_gen" | cut -c1-12)
  if [ ! -f "$_in/done" ]; then
    echo "imagemagick: generating the inputs in $_in" >&2
    rm -rf "$_in"
    mkdir -p "$_in"
    awk -v size=2048 -f "$_gen" > "$_in/rgb.ppm"
    awk -v size=2048 -v depth=16 -f "$_gen" > "$_in/rgb16.ppm"
    awk -v size=2048 -v gray=1 -f "$_gen" > "$_in/mask.pgm"
    _nodate="-define png:exclude-chunks=date,time"
    # shellcheck disable=SC2086 # _nodate is two words
    {
      on reference magick "$_in/rgb.ppm" $_nodate PNG24:"$_in/rgb.png"
      on reference magick "$_in/rgb.ppm" "$_in/mask.pgm" -alpha off \
        -compose copyopacity -composite $_nodate PNG32:"$_in/rgba.png"
      on reference magick "$_in/rgb16.ppm" $_nodate PNG48:"$_in/rgb16.png"
      on reference magick "$_in/rgb.ppm" -interlace PNG $_nodate \
        PNG24:"$_in/adam7.png"
    } >&2
    rm -f "$_in"/*.ppm "$_in"/*.pgm
    touch "$_in/done"
  fi
  echo "$_in"
}
