# all sources of the repository: old form from base -> new form into turboku
cd $HOME/w; bash mk.sh mig; cd $HOME/base; rm -rf ../w/mig; mkdir ../w/mig
KU_MIG_ALL=1 KU_MIG=$HOME/w/mig $HOME/w/cmp/t-mig/release/proj-mig $(find . -name ku.toml -not -path './target/*' | xargs -n1 dirname | sort) $(ls lib/*.ku targets/*/*.ku examples/*.ku bench/*/*.ku demo/*/*.ku tests/*.ku tests/*/*.ku) 2>/dev/null | awk -F'\t' '{print substr($2,1,2)}' | sort | uniq -c
for f in $(git ls-files '*.ku'); do cp $f $HOME/turboku/$f; done
python3 $HOME/w/mig.py $HOME/turboku
cd $HOME/turboku && python3 $HOME/w/post.py
python3 $HOME/w/fix1.py
