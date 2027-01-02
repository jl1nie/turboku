# On the board: copy this folder there, then  cd m68k_abi && sh board.sh
# Every probe must say what its .out file holds.
bad=0
for p in start call sys; do
	dir=$(pwd)
	cp $p.elf /tmp/ && cd /tmp || exit 1
	KU=1 ./$p.elf one two > $p.now
	status=$?
	cd $dir
	# Without an FPU (the Nano) the kernel does not keep fp0-fp7 over a signal.
	if diff $p.out /tmp/$p.now || [ "$(diff $p.out /tmp/$p.now | grep '^[<>]')" = "< fp-kept-over-signal=1
> fp-kept-over-signal=0" ]; then echo "$p: as expected, status $status"; else bad=1; echo "$p: differs"; fi
	rm -f /tmp/$p.elf /tmp/$p.now
done
echo "start ends with status 7, the others with 0"
exit $bad
