#!/bin/sh
# tests/consumers/gstreamer/run.sh: GStreamer's png plugin, through
# gst-launch-1.0, on each corpus file: pngdec decodes it and pngenc encodes
# the frame again (README.md). pngdec reads through png_process_data, the
# progressive reader. libgstpng.so links libpng16.so.16; gst-launch-1.0
# does not. Each call keeps its own plugin registry in the work directory,
# so the run does not depend on the cache in $HOME, and removes it first:
# GStreamer rescans a plugin only when the plugin's file changes, so a
# registry left by an earlier run would keep what that run's library made
# of the plugins. The fenced call thus scans them on the library under
# test; oracle-again reuses the registry of the oracle run before it.
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

GST_REGISTRY=$CONSUMER_WORK/gst-registry-$CONSUMER_RUN.bin
export GST_REGISTRY
rm -f "$GST_REGISTRY"

elves() { echo /usr/lib/gstreamer-1.0/libgstpng.so; }
work() {
  cmd transcode gst-launch-1.0 -q filesrc location=in.png ! pngdec \
    ! videoconvert ! pngenc ! filesink location=out.png
}

consumer_run
