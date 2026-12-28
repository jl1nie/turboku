#!/bin/sh
# games.sh KIT TO NAME...: examples/NAME.ku as a program in TO, made at -O2 by the compiler in
# KIT. With kur in KIT each is one file for NitrOS-9, otherwise it is for FUZIX.
# Run it in the folder of turboku after cargo build --release.
set -eu
[ $# -ge 3 ] || { echo "games.sh KIT TO NAME..." >&2; exit 1; }
ku=$PWD/target/release/ku kit=$1 to=$2
shift 2
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
cp -r "$kit" "$w/kit"
for g in "$@"; do
	cp "examples/$g.ku" "$w/"
	(cd "$w" && "$ku" run --max 20000000000 kit/ku -- -O2 -L kit -o "$g" "$g.ku") > "$w/said" 2>&1 || { cat "$w/said" >&2; exit 1; }
	cp "$w/$g" "$to/$g"
done
