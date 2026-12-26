#!/bin/sh
# build.sh FUZIX OUT: the C side of the race, with the compiler and the options of
# FUZIX's own programs, but -O2. FUZIX: its source after fuzix6809/build.sh of
# rs6809-fpga (WORK/fuzix6809-source there). It runs in that script's docker image.
set -eu
[ $# = 2 ] || { echo "build.sh FUZIX OUT" >&2; exit 1; }
c=$(cd "$(dirname "$0")" && pwd) fuzix=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
docker run --rm -u "$(id -u):$(id -g)" -e HOME=/tmp -e FUZIX_ROOT=/f -v "$fuzix:/f:ro" -v "$c:/c:ro" -v "$out:/out" fuzix6809 bash -c '
set -e
L=/f/Library
for f in /c/*.c; do
	n=$(basename $f .c)
	m6809-unknown-gcc -O2 -I$L/include -I$L/include/6809 -c -o /tmp/$n.o $f
	(cd /tmp && $L/link/ld6809 $L/libs/crt0_6809_rel.o $n.o -o $n -L$L/libs -lc6809 -L$(dirname $(m6809-unknown-gcc -print-libgcc-file-name)) -lgcc)
	cp /tmp/$n /out/
done'
