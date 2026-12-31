cd ~/w/lean; export LEAN_PATH=$PWD/lean-4.37.1-small/lib/lean:$PWD/out
for f in "$@"; do lean-4.37.1-small/bin/lean -o out/Ku/$f.olean Ku/$f.lean 2>&1; done
