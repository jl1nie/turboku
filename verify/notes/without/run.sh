# run.sh RULE.. : what notices that the rule is gone. A line for each: rule, then "+n" newly let through and "-n" newly refused for each set of data, F for a bundle of tests that fails
cd $HOME/w/wo; mkdir -p r; B=../cmp/t-wo/release/verd-wo
verd() { (cd d; KU_WITHOUT=$1 ../$B $2 2>/dev/null) | awk -F'\t' '{print $1"\t"substr($2,1,2)}' | sort; }
if [ "$1" = base ]; then for d in hand v o m e c ex rnd; do verd "" $d > $d.base; done; exit; fi
for r in "$@"; do o="$r"
  for t in rules marks borrow nodes ownership; do x=$(ls -t ../cmp/t-wo/release/build/ku/*/out/$t-* | grep -v '\.d$' | head -1); x=$(realpath $x); (cd $HOME/without; KU_WITHOUT=$r timeout 100 $x > $HOME/w/wo/r/$r.$t 2>&1) && o="$o	$t:." || o="$o	$t:F$(grep -aoE '^[0-9]+ of [0-9]+' r/$r.$t | head -1 | cut -d' ' -f1)"; done
  for d in hand v o m e c ex rnd; do verd $r $d > r/$r.$d; o="$o	$d:$(join -t'	' $d.base r/$r.$d | awk -F'\t' '$2!=$3{if($3=="ok")a++; else if($3=="PA")p++; else b++} END{printf "+%d-%d%s",a,b,(p?"!"p:"")}')"; done
  echo "$o"; done
