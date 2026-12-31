exec(open('$HOME/w/p1.py').read().split('# ---- ast')[0])
sub('borrow.rs','&& (*deep || l.pick != 0)','&& (*deep || l.pick != 0 || true)')
sub('borrow.rs','''        let msg = match name {
            Some(n) =>''','''        if name.is_none() { eprintln!("STRICT {file}:{line} {} by {call}", cx.global_name(x)) }
        let msg = match name {
            Some(n) =>''')
for n,s in S.items(): open(R+n,'w').write(s)
