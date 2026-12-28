#!/bin/sh
# disk.sh SYSTEM.img TOOLS OUT.img [C]: FUZIX with ku and TurboKu on its disk, and two games.
#   SYSTEM.img  fuzix6809-system.img of rs6809-fpga; it is not changed
#   TOOLS       the folder with ucp and fsck (Standalone of FUZIX's source)
#   C           what demo/race/c/build.sh made: then the race against C is there too
# Run it in the folder of turboku after cargo build --release.
set -eu
[ $# = 3 ] || [ $# = 4 ] || { echo "disk.sh SYSTEM.img TOOLS OUT.img [C]" >&2; exit 1; }
sys=$1 tools=$2 out=$3 race=${4:+$(cd "$4" && pwd)}
[ ! -e "$out" ] || { echo "$out is there already" >&2; exit 1; }
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
start=$((0x31000)) blocks=16384         # the root file system in the image

# The compiler as it makes itself, and tku as it makes that.
sh demo/self.sh "$w/kit"
mv "$w/kit/tku" "$w/tku"
# The games are there ready to run, as the compiler in the kit makes them.
ku=$PWD/target/release/ku games="reversi chip8"
for g in $games; do
	cp examples/$g.ku "$w/"
	(cd "$w" && "$ku" run --max 20000000000 kit/ku -- -O2 -L kit -o $g $g.ku) > "$w/said" 2>&1 || { cat "$w/said" >&2; exit 1; }
done

# folder FROM TO: with everything below it but build
folder() {
	(cd "$1" && find . -type d ! -name build ! -path '*/build/*' | sort) | while read -r d; do
		[ "$d" = . ] && echo "mkdir $2" || echo "mkdir $2/${d#./}"
	done
	(cd "$1" && find . -type f ! -path '*/build/*' | sort) | while read -r f; do
		d=$(dirname "$2/${f#./}")
		echo "cd $d"
		echo "bget $1/${f#./}"
	done
}
program() {
	echo "cd $2"
	echo "bget $1"
	echo "chmod 0755 $(basename "$1")"
}
{
	folder "$w/kit" /usr/lib/ku
	echo "cd /usr/lib/ku"
	for p in ku ku-lex ku-parse ku-borrow ku-lower ku-opt ku-gen ku-gen2 ku-cache ku-link ku-pack; do echo "chmod 0755 $p"; done
	program "$w/kit/ku" /usr/bin            # tku takes the one in /usr/lib/ku
	program "$w/tku" /usr/bin
	for g in $games; do program "$w/$g" /usr/bin; done
	echo "mkdir /usr/src/ku"
	folder self /usr/src/ku/self
	folder tku /usr/src/ku/tku
	folder examples /usr/src/ku/examples
	program demo/selfhost.sh /usr/src/ku
	if [ -n "$race" ]; then
		folder demo/race /usr/src/ku/race
		for f in demo/race/c/*.c; do program "$race/$(basename "$f" .c)" /usr/src/ku/race/c; done
	fi
	echo "exit"
} > "$w/list"

dd if="$sys" of="$w/fs" bs=512 skip=$start count=$blocks status=none
"$tools/ucp" "$w/fs" < "$w/list" > "$w/said" 2>&1
! grep -i -E 'error|cannot|can.t|no space|not found|unable' "$w/said" || exit 1
r=0; "$tools/fsck" -y "$w/fs" > "$w/said" 2>&1 || r=$?
[ $r -le 1 ] || { cat "$w/said"; exit 1; }
cp "$sys" "$out.new"
dd if="$w/fs" of="$out.new" bs=512 seek=$start conv=notrunc status=none
mv "$out.new" "$out"
ls -l "$out"
