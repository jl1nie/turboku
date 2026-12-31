# nat.sh: the judge as a program of its own: bin/judge (as JudgeRun) and bin/mean (as MeanRun)
cd ~/w/lean; K=$PWD/lean-4.37.1-small; export LEAN_PATH=$K/lib/lean:$PWD/out; mkdir -p c bin
M="Syntax SyntaxRead Typed Types TypedRead Base BaseRead Library Num Mean Judge Load JudgeRun MeanRun"
for m in $M; do if [ ! -f c/$m.o ] || [ Ku/$m.lean -nt c/$m.o ]; then echo $m; fi; done > /tmp/nat.l
# whoever comes behind a changed one is made again too
F=$(head -1 /tmp/nat.l); go=0; L=""; for m in $M; do [ "$m" = "$F" ] && go=1; [ $go = 1 ] && L="$L $m"; done
for m in $L; do $K/bin/lean -o out/Ku/$m.olean -c c/$m.c Ku/$m.lean || exit 1; done
echo $L | tr ' ' '\n' | grep . | xargs -P4 -I{} gcc -O2 -w -c -I$HOME/w/lean-inc -o c/{}.o c/{}.c || exit 1
for b in judge:JudgeRun mean:MeanRun; do r=${b#*:}; o=""; for m in $M; do case $m in JudgeRun|MeanRun) [ $m = $r ] && o="$o c/$m.o";; *) o="$o c/$m.o";; esac; done
gcc -o bin/${b%:*} $o -L$K/lib/lean -lleanshared -lleanshared_1 -lleanshared_2 -lleanshared_3 -lInit_shared -Wl,-rpath,$K/lib/lean -lm -lpthread || exit 1; done; ls -la bin
