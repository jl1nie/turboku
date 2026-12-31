cd $HOME/w; for v in ${@:-new}; do (cd cmp/$v && CARGO_TARGET_DIR=$HOME/w/cmp/t-$v cargo build --release 2>&1 | grep -E "^(warning: unus|error)|Finished" -A5) & done; wait
