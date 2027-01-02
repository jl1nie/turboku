#!/bin/sh
# build.sh NANO68K [OUT]: the probes with GCC 2.95.3 of NetBSD 1.6.2, out of the build tree of
# nano68k (NANO68K/build/netbsd/work/usr/tools) in its Docker image netbsd162-build. Only our
# code goes into them: no libc, no libgcc; of NetBSD only the macros of <machine/stdarg.h>.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
usr=$(cd "$1/build/netbsd/work/usr" && pwd)
out=$(cd "${2:-$here}" && pwd)
cc=/usr/nb/tools/bin/m68k--netbsdelf-gcc
docker run --rm --user "$(id -u):$(id -g)" -v "$usr:/usr/nb:ro" -v "$here:/src:ro" -v "$out:/out" netbsd162-build sh -c "
  set -e; cd /src; mkdir /tmp/inc; ln -s /usr/nb/src/sys/arch/m68k/include /tmp/inc/machine
  for p in start call sys; do
    extra=; [ \$p = call ] && extra=call.s; [ \$p = sys ] && extra=sys2.s
    $cc -O2 -static -s -nostdlib -nostdinc -ffreestanding -fno-builtin -I/tmp/inc -I/usr/nb/src/sys \
      -o /out/\$p.elf lib.s lib.c \$p.c \$extra
  done"
