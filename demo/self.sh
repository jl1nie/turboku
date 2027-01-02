#!/bin/sh
# self.sh OUT: the compiler for the disk in OUT, and tku in OUT/tku, all made at -O2 by the
# compiler written in ku. What `ku kit` makes (new1) only makes it once; what comes out makes
# itself again (new2), and both must be the same.
# Run it in the folder of turboku after cargo build --release.
set -eu
[ $# = 1 ] || { echo "self.sh OUT" >&2; exit 1; }
[ ! -e "$1" ] || { echo "$1 is there already" >&2; exit 1; }
ku=$PWD/target/release/ku
mkdir -p "$1"
out=$(cd "$1" && pwd)
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
"$ku" kit "$w/kit" > /dev/null

# one KIT TO FOLDER NAME: in a folder of its own, as they all run at once
one() {
	d=$2.$4
	mkdir -p "$d"
	cp -r "$1" "$d/kit"
	cp -r self tku "$d/"
	rm -rf "$d/$3/build"
	(cd "$d" && "$ku" run --max 20000000000 kit/ku -- -O2 -L kit "$3") > "$d/log" 2>&1 || true
	[ -f "$d/$3/build/$4" ] || { echo "$4 could not be made" >&2; cat "$d/log" >&2; return 1; }
	cp "$d/$3/build/$4" "$2/$4"
}
# all KIT TO
all() {
	mkdir "$2"
	cp -r "$w/kit/lib" "$w/kit/parts" "$w/kit/ku-debug" "$2/"
	mkdir "$2/multicomp"
	cp -r "$w/kit/multicomp/lib" "$w/kit/multicomp/parts" "$2/multicomp/"
	pids=
	for p in ku lex asm decl parse tree borrow lower opt gen gen2 cache link list pack tku; do
		case $p in
		ku) one "$1" "$2" self/ku ku & ;;
		tku) one "$1" "$2" tku tku & ;;
		*) one "$1" "$2" self/$p ku-$p & ;;
		esac
		pids="$pids $!"
	done
	for p in $pids; do wait "$p"; done
	# the library made ahead, by these
	for t in fuzix multicomp; do
		(cd "$2" && "$ku" run --max 20000000000 ku -- -l -t $t -L .) > "$2.log" 2>&1 || { cat "$2.log" >&2; return 1; }
	done
}
all "$w/kit" "$w/new1"
all "$w/new1" "$w/new2"
diff -r "$w/new1" "$w/new2" || { echo "the compiler does not make itself again" >&2; exit 1; }
cp -r "$w/new2/." "$out/"
