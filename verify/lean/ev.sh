# ev.sh DUMP N names: the events of Lean
cd ~/w/lean; export LEAN_PATH=$PWD/lean-4.37.1-small/lib/lean:$PWD/out; lean-4.37.1-small/bin/lean --run /tmp/ev2.lean "$@"
