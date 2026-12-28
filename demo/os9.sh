#!/bin/sh
# os9.sh RS6809 OUT.img [C]: NitrOS-9 Level 2 for the Multicomp, with ku and TurboKu.
#   RS6809  the folder of rs6809 after scripts/build-level2-disk.py --tools; it is not changed
#   C       what demo/race/c/build.sh made: then the race against C is there too
# /dd has the system and the compiler, /d1 (7 MB) the sources, the examples and the race.
# All of it is between 80 and 96 MiB: FUZIX begins behind that, so one card can have both.
# Run it in the folder of turboku after cargo build --release. OS9.md tells how it works.
set -eu
[ $# = 2 ] || [ $# = 3 ] || { echo "os9.sh RS6809 OUT.img [C]" >&2; exit 1; }
rs=$(cd "$1" && pwd) out=$2 race=${3:+$(cd "$3" && pwd)}
[ ! -e "$out" ] || { echo "$out is there already" >&2; exit 1; }
kit=$rs/reference/nitros9-basic09-starter-kit
os9=$kit/toolshed/build/unix/os9/os9
lv2=$rs/artifacts/level2-tools
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
dd=$w/dd.dsk d1=$w/d1.dsk
cp "$lv2/nitros9-level2.dsk" "$dd"
"$os9" format -q -e -l28000 "$d1" -nKU > /dev/null

# The compiler as it makes itself, tku as it makes that, and the modules that run them.
sh demo/self.sh "$w/kit"
target/release/ku os9 "$w/cmds"
# ku puts this one in front of the programs that it makes.
cp "$w/cmds/kur" "$w/kit/kur"
# The games are there ready to run, as the compiler in the kit makes them.
ku=$PWD/target/release/ku games="reversi chip8"
for g in $games; do
	cp examples/$g.ku "$w/"
	(cd "$w" && "$ku" run --max 20000000000 kit/ku -- -O2 -L kit -o $g $g.ku) > "$w/said" 2>&1 || { cat "$w/said" >&2; exit 1; }
done
for g in $games; do cp "$w/$g" "$w/cmds/"; done

# os9 ends with 0 whatever happens, so what it says counts.
do_() {
	"$os9" "$@" > "$w/said" 2>&1 || { cat "$w/said" >&2; exit 1; }
	! grep -i error "$w/said" >&2 || { echo "os9 $*" >&2; exit 1; }
}
# folder FROM TO: with everything below it but build. Texts get the lines of OS-9.
folder() {
	(cd "$1" && find . -type d ! -name build ! -path '*/build/*' | sort) > "$w/dirs"
	while read -r d; do do_ makdir "$2${d#.}"; done < "$w/dirs"
	(cd "$1" && find . -type f ! -path '*/build/*' | sort) > "$w/files"
	while read -r f; do
		case $f in
		*.ku | *.toml | *.s | *.c | *.md | *.b09) do_ copy -l "$1/$f" "$2${f#.}" ;;
		*) do_ copy "$1/$f" "$2${f#.}" ;;
		esac
	done < "$w/files"
}
# The C compiler of OS-9 makes place for ku.
for f in cc1 make c.prep c.pass1 c.pass2 c.opt c.asm c.link; do
	! "$os9" dir "$dd,CMDS" | tr -s ' \t' '\n\n' | grep -qx "$f" || do_ del "$dd,CMDS/$f"
done
for d in DEFS SOURCES; do
	"$os9" dir "$dd,$d" | tail -n +3 | tr -s ' \t' '\n\n' | grep . > "$w/old" || true
	while read -r f; do do_ del "$dd,$d/$f"; done < "$w/old"
done
for f in kur ku tku $games; do
	do_ copy "$w/cmds/$f" "$dd,CMDS/$f"
	do_ attr -q -pe -pr -e -r "$dd,CMDS/$f"
done
"$os9" makdir "$dd,LIB" > /dev/null 2>&1 || true
folder "$w/kit" "$dd,LIB/ku"

folder self "$d1,self"
folder tku "$d1,tku"
folder examples "$d1,examples"
folder tests/os9 "$d1,tests"
{
	echo "* The compiler compiles itself, and tku. Each must be what is in /dd/lib/ku."
	for p in lex parse borrow lower opt gen gen2 cache link ku tku; do
		case $p in
		ku) d=self/ku n=ku ;;
		tku) d=tku n=tku ;;
		*) d=self/$p n=ku-$p ;;
		esac
		echo "echo $n"
		echo "chd /d1/$d"
		echo "ku -O2 -k"
		echo "cmp build/$n /dd/lib/ku/$n"
		echo "del build/$n.j build/$n.r build/$n.o"
	done
	echo "chd /d1"
} > "$w/selfhost"
do_ copy -l "$w/selfhost" "$d1,selfhost"
if [ -n "$race" ]; then
	do_ makdir "$d1,race"
	do_ makdir "$d1,race/c"
	for f in demo/race/*.ku; do do_ copy -l "$f" "$d1,race/$(basename "$f")"; done
	for f in demo/race/c/*.c; do
		n=$(basename "$f" .c)
		do_ copy -l "$f" "$d1,race/c/$n.c"
		do_ copy "$race/$n" "$d1,race/c/$n"
	done
	{
		for n in sieve queens life sort crc mandel race; do echo "ku -O2 $n.ku"; done
		echo "kur race"
	} > "$w/race"
	do_ copy -l "$w/race" "$d1,race/race.sh"
fi

# On the card a sector of OS-9 is there twice in one of 512 bytes.
python3 - "$lv2/multicomp09-level2-tools.img" "$dd" "$d1" "$out" <<'P'
import sys
image, dd, d1 = (open(n, "rb").read() for n in sys.argv[1:4])
image = bytearray(image)
for at, disk in ((0x28000, dd), (0x29000, d1)):
    twice = b"".join(disk[k:k + 256] * 2 for k in range(0, len(disk), 256))
    at *= 512
    if len(image) < at + len(twice):
        image.extend(bytes(at + len(twice) - len(image)))
    image[at:at + len(twice)] = twice
open(sys.argv[4], "wb").write(image)
P
"$os9" free "$dd" | tail -1
ls -l "$out"
