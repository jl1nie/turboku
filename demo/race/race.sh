# sh race.sh: ku against C. This machine compiles the programs in ku now; those in C
# come from GCC on a PC, as it does not fit here. Their sources are in c.
cd /usr/src/ku/race
for p in sieve queens life sort crc mandel race
do
	echo "ku -O2 $p.ku"
	ku -O2 $p.ku || exit 1
done
./race
