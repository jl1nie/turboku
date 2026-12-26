# sh selfhost.sh [-O0|-O1|-O2]: ku translates itself, twice.
# 1: the compiler on this disk makes all of its parts. 2: those make them again.
# What comes out both times must be the same.
# FUZIX has the first Bourne shell: without functions and ${a%b}.
how=${1--O0}
top=/usr/src/ku
if test -d $top/new1
then
	rm -rf $top/new1 $top/new2
fi
mkdir $top/new1 $top/new2 $top/new1/lib
# What is not a program is the same for both.
cp /usr/lib/ku/parts $top/new1
cp /usr/lib/ku/lib/* $top/new1/lib
ku=/usr/bin/ku
from=/usr/lib/ku
for n in 1 2
do
	echo "=== $n: made by $from"
	for p in scan front low middle back best keep link ku
	do
		case $p in
		scan) name=ku0;;
		front) name=ku1;;
		low) name=ku6;;
		middle) name=ku3;;
		back) name=ku2;;
		best) name=ku4;;
		keep) name=ku7;;
		link) name=ku5;;
		ku) name=ku;;
		esac
		echo "$name (self/$p)"
		cd $top/self/$p
		if test -f build/$name.o
		then
			rm build/$name.o
		fi
		$ku $how -L $from || exit 1
		cp build/$name $top/new$n/$name || exit 1
	done
	from=$top/new1
	ku=$from/ku
done
echo "=== are they the same?"
for p in ku ku0 ku1 ku2 ku3 ku4 ku5 ku6 ku7
do
	echo "$p"
	cmp $top/new1/$p $top/new2/$p || exit 1
done
