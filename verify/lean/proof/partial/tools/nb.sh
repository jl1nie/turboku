# nb.sh DIR [MODULES]: native judge DIR/bin/judge from DIR/Ku
cd $HOME/w/$1; shift; L=$HOME/w/lean/lean-4.37.1-small; export LD_LIBRARY_PATH=$L/lib/lean LEAN_PATH=$L/lib/lean:$PWD/out; mkdir -p c bin
for m in *Read.lean Load.lean; do [ -f Ku/$m ] || cp verify/lean/$m Ku/ 2>/dev/null; done; for m in SyntaxRead TypedRead BaseRead Load; do [ -f Ku/$m.lean ] || cp verify/lean/$m.lean Ku/; done
A="Num Syntax SyntaxRead Typed Types TypedRead Base BaseRead Library Mean Theorems Judge Load"
for m in ${@:-$A}; do $L/bin/lean -o out/Ku/$m.olean -c c/$m.c Ku/$m.lean 2>&1 | grep error; done
$L/bin/lean -c c/JudgeRun.c JudgeRun.lean | grep error
echo ${@:-$A} JudgeRun | tr ' ' '\n' | xargs -P4 -I{} gcc -O2 -w -c -I$HOME/w/lean-inc -I$HOME/w/lean-inc -o c/{}.o c/{}.c
o=""; for m in $A JudgeRun; do o="$o c/$m.o"; done
gcc -o bin/judge $o -L$L/lib/lean -lleanshared -lleanshared_1 -lleanshared_2 -lleanshared_3 -lInit_shared -Wl,-rpath,$L/lib/lean -lm -lpthread; ls -la bin
