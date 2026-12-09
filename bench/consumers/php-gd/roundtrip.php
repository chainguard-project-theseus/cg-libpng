<?php
// bench/consumers/php-gd/roundtrip.php IN OUT: what a PHP image endpoint
// does with an uploaded PNG: decode it with gd, keep its alpha, encode it
// again with gd's defaults. Prints the size and the SHA-256 of OUT.
$i = imagecreatefrompng($argv[1]);
if ($i === false) {
    exit(1);
}
imagesavealpha($i, true);
if (!imagepng($i, $argv[2])) {
    exit(2);
}
echo imagesx($i), "x", imagesy($i), " ", hash_file("sha256", $argv[2]), "\n";
