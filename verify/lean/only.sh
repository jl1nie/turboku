# only.sh FILE...: as both.sh, for some of the files (dumped already)
cd ~/w/lean; export J=/tmp/judge.$$; cp bin/judge $J; for p in "$@"; do b=/tmp/bt/$(echo $p | md5sum | cut -c1-8); ls $b.dump.????; done > /tmp/only.l; cat /tmp/only.l | xargs -P4 -I{} sh -c "$J {} 1 0 ${SEEDS:-4} > {}.0 2>&1"; cat $(sed 's/$/.0/' /tmp/only.l) > /tmp/ju.out; python3 ~/w/one/count.py

rm $J
