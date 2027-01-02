# sh, cat, ls and awk of NetBSD 1.6.2, for the board and for ku68k alike.
# On the board:  sh script.sh > now.txt; diff expected.txt now.txt
PATH=/bin:/usr/bin
export PATH
LC_ALL=C
export LC_ALL
umask 022
exec 2>&1
cd /tmp && rm -rf kutest && mkdir kutest && cd kutest || exit 1
echo "== sh"
i=0
while [ $i -lt 5 ]; do i=$(($i+1)); echo n$i; done
echo $((7*6)) $((100/7)) $((-7%3))
for w in one two three; do case $w in t*) echo t:$w;; *) echo other:$w;; esac; done
(exit 3); echo status=$?
v=$(echo substituted | cat); echo $v
f() { echo "in f with $#: $1 $2"; }
f a b
trap 'echo trapped' 30
kill -30 $$
echo after-the-signal
read a b <<E
here document
E
echo "$b $a"
sh -c 'echo child of $0; exit 5' name; echo status=$?
nosuchcommand 2>/dev/null; echo status=$?
echo "== cat"
echo beta > b
echo alpha > a
cat > c <<E
one two
three
E
cat a b c
cat a - b < c
cat -n c
cat nothing 2>&1; echo status=$?
echo more >> a; cat a
cat a b | cat | cat
echo "== ls"
mkdir d && echo 12345 > d/five && : > d/.hidden
ls
ls -a d
ls -l d | awk 'NR > 1 { print $1, $5, $NF }'
ls -F
chmod 755 d/five && ls -F d
ls d/five
ls nothing 2>&1; echo status=$?
ls -R d
echo "== awk"
awk 'BEGIN { printf "%.6f\n", exp(1)*sqrt(2) }'
awk '{ n += NF; l += length($0) } END { print NR, n, l }' c
awk 'BEGIN { for (i = 1; i <= 5; i++) s[i % 3] += i; for (k = 0; k < 3; k++) print k, s[k] }'
awk 'BEGIN { x = "hello world"; sub(/o/, "0", x); print toupper(x), index(x, "w"), substr(x, 1, 4) }'
awk 'BEGIN { printf "%d %.3f %s %5.1f|\n", 1000000 * 3, 1/3, 2^31, -2.25 }'
awk 'BEGIN { print sin(1), cos(1), log(10), atan2(1,1)*4 }'
awk '{ print $1 > "out" } END { close("out"); while ((getline x < "out") > 0) print "got " x }' c
cd /tmp && rm -rf kutest
echo done
