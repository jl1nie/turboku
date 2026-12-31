# mean2.sh DIR: the same for dumps of whole programs, 3 at a time
cd ~/w/lean; export LEAN_PATH=$PWD/lean-4.37.1-small/lib/lean:$PWD/out; rm -rf /tmp/pc; mkdir /tmp/pc
ls $1/*.dump | xargs -n ${2:-200} sh -c 'cat "$@" > /tmp/pc/$$.d' _
ls /tmp/pc/*.d | xargs -P3 -n1 sh -c 'bin/mean $1 > $1.out 2>&1' _
cat /tmp/pc/*.out > /tmp/mean.all
echo programs $(grep -c '	same' /tmp/mean.all) same functions $(grep '	same' /tmp/mean.all | awk '{s+=$NF}END{print s}') others $(grep '	' /tmp/mean.all | grep -v '	no events' | grep -vc '	same')
