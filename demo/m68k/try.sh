# sh try.sh [small | race | big | self | all]: the compiler in this folder makes programs, and each has to be the
# one that it is on the PC. Needs only sh, cat and cksum. Run it in this folder; what it says is in `log` too.
#   small  a small program      race  the six of the race, and runs them      big  reversi and tku
#   self   the compiler makes itself                                          all  one after the other (as without a word)
# ON, if set, is what runs a program of NetBSD/m68k on another machine.
bad=0
n=0
say() {
	echo "$*"
	echo "$*" >> log
}
# is FILE NAME: whether what cksum says of the file is what `sums` has for the name
is() {
	n=$(($n + 1))
	now=$(cksum < $1)
	set -- $2 $now
	while read name sum size; do
		if [ "$name" = "$1" ]; then
			if [ "$sum $size" = "$2 $3" ]; then
				say "  ok    $1 ($size bytes)"
			else
				say "  OTHER $1: $2 $3, and on the PC $sum $size"
				bad=$(($bad + 1))
			fi
			set -- "" ""
		fi
	done < sums
	if [ "$1" != "" ]; then say "  new   $1 $2 $3"; fi
}
# make SOURCE PROGRAM: compiles it, and says how long that took
make() {
	say "ku $1"
	if $ON ./tm ./ku -L . -o out/$2 $1 > out/said 2> out/time; then
		say "  $(cat out/time)"
		is out/$2 $2
	else
		cat out/said out/time
		cat out/said out/time >> log
		say "  FAILED $2"
		bad=$(($bad + 1))
	fi
}
# runs NAME: the program, with its output compared
runs() {
	$ON ./tm out/$1 > out/$1.txt 2> out/time
	say "  runs: $(cat out/time)"
	is out/$1.txt $1.txt
}
small() {
	make ex/hello.ku hello
	runs hello
	cat out/hello.txt
	make ex/tm.ku tm
}
race() {
	for p in sieve queens life sort crc mandel; do
		make ex/$p.ku $p
		runs $p
	done
	cat out/mandel.txt
}
big() {
	make ex/reversi.ku reversi
	make tku tku
}
self() {
	for p in elf ku lex list borrow code decl tree parse; do
		name=ku-$p
		if [ $p = ku ]; then name=ku; fi
		make self/$p $name
	done
}
say "== try.sh $1"
case $1 in
small) small ;;
race) race ;;
big) big ;;
self) self ;;
all | "")
	small
	race
	big
	self
	;;
*)
	echo "sh try.sh [small | race | big | self | all]"
	exit 2
	;;
esac
say "== $n compared, $bad wrong"
[ $bad = 0 ]
