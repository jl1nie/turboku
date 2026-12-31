cd ~/w/lean; bash chk.sh Base BaseRead 2>&1 | grep -A5 error && exit 1; cd ~/w/one; python3 go.py "$@"
