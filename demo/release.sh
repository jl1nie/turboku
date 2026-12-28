#!/bin/sh
# release.sh OUT: what a release has beside the sources, in OUT:
#   turboku-VERSION-fuzix.tar.gz    the compiler, tku, examples and two games for FUZIX
#   turboku-VERSION-nitros9.zip     the same with kur, for NitrOS-9 Level 2
# There is nothing in them that is not made from this folder: no FUZIX and no NitrOS-9.
# Run it in the folder of turboku after cargo build --release.
set -eu
[ $# = 1 ] || { echo "release.sh OUT" >&2; exit 1; }
[ -z "$(git status --porcelain)" ] || { echo "commit first: a release is made from a commit" >&2; exit 1; }
v=$(sed -n 's/^version = "\(.*\)"/\1/p' Cargo.toml)
grep -q "TurboKu $v " tku/src/box.ku || { echo "tku says another version than $v" >&2; exit 1; }
mkdir -p "$1"
out=$(cd "$1" && pwd)
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
sh demo/self.sh "$w/kit"
f=$w/turboku-$v-fuzix n=$w/turboku-$v-nitros9

mkdir -p "$f/usr/bin" "$f/usr/lib" "$f/usr/src/ku" "$n/CMDS" "$n/LIB"
cp -r "$w/kit" "$f/usr/lib/ku"
mv "$f/usr/lib/ku/tku" "$f/usr/bin/tku"
cp "$w/kit/ku" "$f/usr/bin/ku"
sh demo/games.sh "$w/kit" "$f/usr/bin" reversi chip8

target/release/ku os9 "$n/CMDS"
cp -r "$w/kit" "$n/LIB/ku"
cp "$n/CMDS/kur" "$n/LIB/ku/kur"
sh demo/games.sh "$n/LIB/ku" "$n/CMDS" reversi chip8

# The sources as git has them.
git archive HEAD examples self tku | tar xf - -C "$f/usr/src/ku"
git archive HEAD examples | tar xf - -C "$n"
for d in "$f" "$n"; do cp LICENSE "$d/LICENSE.txt"; done
cp demo/release-fuzix.txt "$f/README.txt"
cp demo/release-nitros9.txt "$n/README.txt"

# No names, and the time of the commit: the same commit gives the same files.
python3 - "$w" "$out" "$(git log -1 --format=%ct)" "$v" <<'P'
import gzip, os, sys, tarfile, time, zipfile
w, out, when, v = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
def files(top):
    r = []
    for d, _, fs in os.walk(os.path.join(w, top)):
        r += [os.path.relpath(os.path.join(d, f), w) for f in fs]
    return sorted(r)
def runs(p):
    b = open(os.path.join(w, p), "rb").read(2)
    return b in (b"\x80\xa8", b"\x87\xcd")
top = f"turboku-{v}-fuzix"
with open(f"{out}/{top}.tar.gz", "wb") as o, gzip.GzipFile("", "wb", 9, o, when) as z, tarfile.open(fileobj=z, mode="w", format=tarfile.USTAR_FORMAT) as t:
    for p in files(top):
        i = tarfile.TarInfo(p)
        i.size, i.mtime, i.mode = os.path.getsize(os.path.join(w, p)), when, 0o755 if runs(p) else 0o644
        with open(os.path.join(w, p), "rb") as f:
            t.addfile(i, f)
top = f"turboku-{v}-nitros9"
with zipfile.ZipFile(f"{out}/{top}.zip", "w", zipfile.ZIP_DEFLATED) as z:
    for p in files(top):
        i = zipfile.ZipInfo(p, time.gmtime(when)[:6])
        i.compress_type, i.external_attr = zipfile.ZIP_DEFLATED, (0o755 if runs(p) else 0o644) << 16
        z.writestr(i, open(os.path.join(w, p), "rb").read())
P
ls -l "$out"
