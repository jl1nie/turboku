# sh selfhost.sh [-O1|-O2]: ku translates itself, twice. Not with -O0: parts made that way are too
# large to make themselves.
# 1: the compiler on this disk makes all of its parts. 2: those make them again.
# What comes out both times must be the same.
# FUZIX has the first Bourne shell: without functions and ${a%b}.
how=${1--O2}
top=/usr/src/ku
if test -d $top/new1
then
	rm -rf $top/new1 $top/new2
fi
mkdir $top/new1 $top/new2 $top/new1/lib $top/new1/heads
# What is not a program is the same for both.
cp /usr/lib/ku/parts $top/new1
cp /usr/lib/ku/code /usr/lib/ku/facts $top/new1
cp /usr/lib/ku/lib/* $top/new1/lib
cp /usr/lib/ku/heads/* $top/new1/heads
ku=/usr/bin/ku
from=/usr/lib/ku
for n in 1 2
do
	echo "=== $n: made by $from"
	for p in lex asm decl parse tree borrow lower opt gen gen2 cache link list pack ku
	do
		case $p in
		ku) name=ku;;
		*) name=ku-$p;;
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
for p in ku ku-lex ku-asm ku-decl ku-parse ku-tree ku-borrow ku-lower ku-opt ku-gen ku-gen2 ku-cache ku-link ku-list ku-pack
do
	echo "$p"
	cmp $top/new1/$p $top/new2/$p || exit 1
done
