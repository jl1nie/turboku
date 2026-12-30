#!/bin/sh
# make.sh KIT TOOLS OUT.img: a second disk for FUZIX that tries this ku on the board.
#   KIT    what demo/self.sh made: the compiler and tku
#   TOOLS  the folder with mkfs, ucp and fsck (Standalone of FUZIX's source; FUZIX.md, chapter 1)
# Take it as the second disk of nano6809, start FUZIX, and type: sh /usr/games/check
# Nothing on the first disk is changed: the new ku is only on this one.
# Run it in the folder of turboku.
set -eu
[ $# = 3 ] || { echo "make.sh KIT TOOLS OUT.img" >&2; exit 1; }
kit=$1 tools=$2 out=$3 here=demo/board
[ ! -e "$out" ] || { echo "$out is there already" >&2; exit 1; }
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
mkdir "$w/d"
cp -r "$kit" "$w/d/kit"
mv "$w/d/kit/tku" "$w/d/tku"
cp "$kit/ku" "$w/d/ku"
cp $here/check "$w/d/check"
mkdir "$w/d/check.d"
cp -r $here/new $here/gone $here/want examples/hello.ku "$w/d/check.d/"
rm -rf "$w/d/check.d/new/build" "$w/d/check.d/gone/build"
# More than 65,535 bytes of tokens in 36 KB.
{
	echo "fn main() { }"
	n=0
	while [ $n -lt 419 ]; do
		echo "let t$n: [32]u8 = [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]"
		n=$((n + 1))
	done
} > "$w/d/check.d/large.ku"
(
	cd "$w/d"
	find . -type d ! -name . | sort | sed 's|^\.|mkdir |'
	find . -type f | sort | while read -r f; do
		f=${f#./}
		case $f in */*) echo "cd /${f%/*}" ;; *) echo "cd /" ;; esac
		echo "bget $w/d/$f"
		case $f in ku | tku | kit/ku | kit/ku-*) echo "chmod 0755 ${f##*/}" ;; esac
	done
	echo exit
) > "$w/list"
"$tools/mkfs" -X "$w/fs" 32 8192 > /dev/null
"$tools/ucp" "$w/fs" < "$w/list" > "$w/said" 2>&1
! grep -i -E 'error|cannot|can.t|no space|not found|unable' "$w/said" || exit 1
r=0; "$tools/fsck" -y "$w/fs" > "$w/said" 2>&1 || r=$?
[ $r -le 1 ] || { cat "$w/said"; exit 1; }
cp "$w/fs" "$out"
ls -l "$out"
