#!/bin/sh
# pack.sh OUT: OUT/ku68k and OUT/ku68k.tar.gz: the compiler for NetBSD/m68k, made by itself, with its sources, some programs,
# a script that makes all of them again on the machine, and what has to come out (README.txt). Run it in the folder of
# turboku after `cargo build --release`. Needs qemu-m68k.
set -eu
[ $# = 1 ] || { echo "pack.sh OUT" >&2; exit 1; }
[ ! -e "$1/ku68k" ] || { echo "$1/ku68k is there already" >&2; exit 1; }
bin=${CARGO_TARGET_DIR:-$PWD/target}/release
here=demo/m68k
mkdir -p "$1"
out=$(cd "$1" && pwd)
w=$(mktemp -d)
echo "in $w"
"$bin/ku" --target netbsd kit "$w/first" 2> "$w/notes" || { cat "$w/notes" >&2; exit 1; }
# all KIT TO: the stages that the compiler in KIT makes of its own sources
all() {
	mkdir -p "$2"
	cp "$1/parts" "$2/"
	cp -r "$1/lib" "$2/"
	for p in ku lex decl parse tree borrow code elf list; do
		n=ku-$p
		[ $p != ku ] || n=ku
		r=$2.$p
		mkdir "$r"
		cp -r "$1/." "$r/"
		rm -rf "$r/self"
		cp -r "$w/first/self" "$r/self"
		"$bin/ku68k" -t 900 -r "$r" /ku -L . -o "$n.new" "self/$p" > "$r.said" 2>&1 && mv "$r/$n.new" "$2/$n" &
	done
	wait
	for p in ku ku-lex ku-decl ku-parse ku-tree ku-borrow ku-code ku-elf ku-list; do [ -f "$2/$p" ] || { echo "$p could not be made, see $w" >&2; exit 1; }; done
}
all "$w/first" "$w/second"
all "$w/second" "$w/third"
diff -r "$w/second" "$w/third"
k=$out/ku68k
mkdir "$k" "$k/out" "$k/ex"
cp -r "$w/third/." "$k/"
mkdir "$k/self"
for p in common front lower ku lex decl parse tree borrow code elf list; do cp -r "$w/first/self/$p" "$k/self/"; done
cp -r tku "$k/"
rm -rf "$k"/*/build "$k"/*/*/build
cp examples/hello.ku examples/reversi.ku $here/tm.ku demo/race/sieve.ku demo/race/queens.ku demo/race/life.ku demo/race/sort.ku demo/race/crc.ku demo/race/mandel.ku "$k/ex/"
cp $here/try.sh "$k/"
cp $here/README-ja.txt "$k/README.txt"
(cd "$k" && "$bin/ku68k" -r . /ku -L . -o tm ex/tm.ku)
# What has to come out is what comes out here.
: > "$k/sums"
(cd "$k" && ON="$bin/ku68k -r ." sh try.sh all) > "$w/try" || { cat "$w/try" >&2; exit 1; }
sed -n 's/^  new   //p' "$w/try" > "$k/sums"
# The stages are those that are there.
for p in ku ku-lex ku-decl ku-parse ku-tree ku-borrow ku-code ku-elf ku-list; do cmp "$k/$p" "$k/out/$p"; done
# What it says where all of them are right, and whether it says so.
sed -e 's/\[real.*\]/[real ... user ... sys ...]/' -e 's/^  new   \([^ ]*\) [0-9]* \([0-9]*\)$/  ok    \1 (\2 bytes)/' "$w/try" > "$k/expected.txt"
rm "$k"/out/* "$k/log"
(cd "$k" && ON="$bin/ku68k -r ." sh try.sh small) > "$w/try2" || { cat "$w/try2" >&2; exit 1; }
tail -1 "$w/try2"
rm "$k"/out/* "$k/log"
chmod 755 "$k"/ku "$k"/ku-* "$k/tm"
tar -C "$out" --owner=0 --group=0 --sort=name -czf "$out/ku68k.tar.gz" ku68k
tail -1 "$k/expected.txt"
