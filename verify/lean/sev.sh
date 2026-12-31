# sev.sh FUNCTION from to: events of a function of the ku compiler that the judge refused
F=$(grep -l "^    $1:" /tmp/js/*.out | head -1); D=$(ls /tmp/kd/x/$(basename $F .out)); bash ~/w/one/ev.sh $D ${4:-0} $1 | sed -n "1p;$(($2+2)),$(($3+2))p" | cut -c1-210
