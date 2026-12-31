# js.sh DIR [mode] [atStore]: the judge on each dump of a directory; how many functions it refuses, by rule
cd ~/w/lean; export LEAN_PATH=$PWD/lean-4.37.1-small/lib/lean:$PWD/out; mkdir -p /tmp/js; rm -f /tmp/js/*
ls -S $1/*.dump | xargs -P4 -I{} sh -c 'timeout 280 bin/judge {} '${2:-1}' '${3:-0}' > /tmp/js/$(basename {}).out 2>&1 || echo "TIME {}" >> /tmp/js/$(basename {}).out'
cat /tmp/js/*.out | grep '^    ' | sort -u > /tmp/js.all
cat /tmp/js/*.out | grep -v '^    ' | cut -f3 | sort | uniq -c | sort -rn | head -5
wc -l < /tmp/js.all; cut -d: -f1 /tmp/js.all | sort -u | wc -l
sed 's/^ *[^:]*: //' /tmp/js.all | sed "s/'[^']*'[0-9]*/X/g; s/R8 .* changes/R8 F changes/;s/([0-9]*)/(X)/;s/ #[0-9]*//g" | sort | uniq -c | sort -rn | head -40
