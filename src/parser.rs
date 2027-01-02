//! Recursive descent with one token of look-ahead, so the grammar suits a small machine.
use crate::ast::*;
use crate::lexer::{T, Tok};
use crate::{Res, err};

struct P {
    toks: Vec<Tok>,
    i: usize,
}
/// The files it uses, with the line, and its items.
type File = (Vec<(String, u32)>, Vec<Top>);
pub fn parse(toks: Vec<Tok>) -> Res<File> {
    let mut p = P { toks, i: 0 };
    let (mut uses, mut out, mut wrong) = (Vec::new(), Vec::new(), Vec::new());
    p.newlines();
    loop {
        p.newlines();
        if p.peek() == &T::Eof {
            return crate::Error::all(wrong).map(|_| (uses, out));
        }
        let line = p.line();
        if p.eat("use") {
            if !out.is_empty() {
                return err(line, "'use' comes before everything else in the file");
            }
            uses.push((p.id()?, line));
            p.end()?;
            continue;
        }
        let public = p.eat("pub");
        let start = p.i;
        let item = p.item().and_then(|i| if let Item::Func(f) = &i { crate::whole::block(&f.body).map(|_| i) } else { Ok(i) });
        match item {
            Ok(item) => out.push(Top { item, public, module: 0, file: "".into(), idle: false }),
            Err(e) => {
                // On with what comes behind this function, if there is an end of it.
                wrong.push(e);
                if !p.toks[start..].iter().find(|t| !matches!(&t.t, T::Id(s) if s == "unsafe" || s == "interrupt")).is_some_and(|t| t.t == T::P("fn")) || !p.skip(start) {
                    return crate::Error::all(wrong).map(|_| (uses, out));
                }
            }
        }
    }
}
impl P {
    /// To behind the body of the function that starts there.
    fn skip(&mut self, start: usize) -> bool {
        let mut deep = 0;
        for (i, t) in self.toks.iter().enumerate().skip(start) {
            match &t.t {
                T::P("{") => deep += 1,
                T::P("}") => {
                    deep -= 1;
                    if deep == 0 {
                        self.i = i + 1;
                        return true;
                    }
                }
                T::Nl if deep == 0 => return false,
                _ => {}
            }
        }
        false
    }
    fn peek(&self) -> &T {
        &self.toks[self.i].t
    }
    fn line(&self) -> u32 {
        self.toks[self.i].line
    }
    fn next(&mut self) -> T {
        let t = self.toks[self.i].t.clone();
        if self.i + 1 < self.toks.len() {
            self.i += 1
        }
        t
    }
    fn is(&self, s: &str) -> bool {
        matches!(self.peek(), T::P(p) if *p == s)
    }
    fn eat(&mut self, s: &str) -> bool {
        let y = self.is(s);
        if y {
            self.next();
        }
        y
    }
    fn want(&mut self, s: &str) -> Res<()> {
        if self.eat(s) { Ok(()) } else { err(self.line(), format!("expected '{s}', found {}", self.show())) }
    }
    fn show(&self) -> String {
        match self.peek() {
            T::Int(v) => v.to_string(),
            T::Str(_) => "a string".into(),
            T::Id(s) => format!("'{s}'"),
            T::P(s) => format!("'{s}'"),
            T::Nl => "end of line".into(),
            T::Eof => "end of file".into(),
        }
    }
    /// This name, where it is a word.
    fn word(&mut self, w: &str) -> bool {
        let y = matches!(self.peek(), T::Id(s) if s == w);
        if y {
            self.next();
        }
        y
    }
    fn id(&mut self) -> Res<String> {
        if let T::Id(s) = self.peek() {
            let s = s.clone();
            self.next();
            Ok(s)
        } else {
            err(self.line(), format!("expected a name, found {}", self.show()))
        }
    }
    fn newlines(&mut self) {
        while self.peek() == &T::Nl || self.is(";") {
            self.next();
        }
    }
    fn end(&mut self) -> Res<()> {
        // A comma ends a one-statement match arm; elsewhere it fails as the next statement.
        if self.is("}") || self.is(",") || self.peek() == &T::Eof {
            return Ok(());
        }
        if self.peek() == &T::Nl || self.is(";") {
            self.newlines();
            return Ok(());
        }
        err(self.line(), format!("expected end of statement, found {}", self.show()))
    }
    fn item(&mut self) -> Res<Item> {
        let line = self.line();
        let mut bare = self.word("unsafe");
        if bare && !self.is("fn") && !self.is("extern") && !matches!(self.peek(), T::Id(s) if s == "interrupt") {
            return err(line, "'unsafe' goes before fn, or before { } around what needs it");
        }
        let outside = self.eat("extern");
        if outside && !bare {
            return err(line, "nobody checks what is written in assembly: write unsafe extern fn, or unsafe extern safe fn if no call of it can go wrong");
        }
        if outside && self.word("safe") {
            bare = false
        }
        let interrupt = self.word("interrupt");
        if interrupt && !self.is("fn") {
            return err(line, "'interrupt' goes right before fn: a function that an interrupt may call");
        }
        if outside && !self.is("fn") {
            return err(line, "'extern' goes before fn: a function written in assembly");
        }
        if self.eat("fn") {
            let name = self.id()?;
            self.want("(")?;
            let mut params = Vec::new();
            while !self.is(")") {
                let change = self.eat("mut");
                let n = self.id()?;
                if !self.is(":") {
                    return err(self.line(), format!("parameter '{n}' needs a type (types are inferred inside functions only)"));
                }
                self.next();
                let lent = self.lend();
                params.push((n, self.ty()?, lent, change));
                if !self.eat(",") {
                    break;
                }
            }
            self.want(")")?;
            let (mut ret, mut never) = (None, false);
            if self.eat("->") {
                never = self.eat("!");
                if !never {
                    ret = Some(self.ty()?)
                }
            }
            let mut from = None;
            if ret.is_some() && matches!(self.peek(), T::Id(s) if s == "from") {
                self.next();
                let l = self.line();
                let all = self.eat("(");
                let mut v = vec![(self.id()?, l)];
                while all && self.eat(",") {
                    v.push((self.id()?, l))
                }
                if all {
                    self.want(")")?
                }
                if v[0].0 == "static" {
                    v.clear()
                }
                from = Some(v)
            }
            if outside {
                if self.is("{") {
                    return err(self.line(), format!("'{name}' is extern: its body is in the .s file of the same name"));
                }
                self.end()?;
                // As for anything seen from outside only: a body that says nothing.
                let body = vec![Stmt { k: SK::Loop(vec![]), line, on: None }];
                return Ok(Item::Func(Func { bare, interrupt, root: false, name, params, ret, from, never, body, text: Some("".into()), line, end_line: line }));
            }
            let body = self.block()?;
            let end_line = self.toks[self.i - 1].line;
            return Ok(Item::Func(Func { bare, interrupt, root: false, name, params, ret, from, never, body, text: None, line, end_line }));
        }
        let atomic = self.word("atomic");
        if atomic && !self.is("var") {
            return err(line, "'atomic' goes before var, for what is shared with interrupts, or before { } around what uses that");
        }
        if self.is("var") || self.is("let") {
            let mutable = self.binding();
            let name = self.id()?;
            let ty = if self.eat(":") { Some(self.ty()?) } else { None };
            let init = if self.eat("=") {
                Some(if self.is("[") { self.list()? } else { self.expr()? })
            } else {
                None
            };
            self.end()?;
            return Ok(Item::Global { name, mutable, atomic, ty, init, line });
        }
        if self.eat("const") {
            let name = self.id()?;
            let ty = if self.eat(":") { Some(self.ty()?) } else { None };
            self.want("=")?;
            let val = self.expr()?;
            self.end()?;
            return Ok(Item::Const { name, ty, val, line });
        }
        let own = self.eat("own");
        if own && !self.is("struct") {
            return err(line, "'own' goes before struct; an enum that holds an own struct is own by itself");
        }
        if self.eat("struct") {
            let name = self.id()?;
            let params = self.tparams()?;
            self.want("{")?;
            let mut fields = Vec::new();
            loop {
                self.newlines();
                if self.is("}") && fields.is_empty() {
                    return err(self.line(), "expected a name: a struct has a field at least");
                }
                if self.eat("}") {
                    break;
                }
                let n = self.id()?;
                self.want(":")?;
                fields.push((n, self.ty()?));
                if !self.eat(",") {
                    self.end()?
                }
            }
            // What the language calls without a call in the source; names everywhere else.
            let mut told = |word: &str| -> Res<Option<(String, u32)>> {
                if !matches!(self.peek(), T::Id(s) if s == word) {
                    return Ok(None);
                }
                self.id()?;
                let line = self.line();
                Ok(Some((self.id()?, line)))
            };
            let drop = if own { told("drop")? } else { None };
            let next = told("next")?;
            if own && matches!(self.peek(), T::Id(s) if s == "new") {
                return err(self.line(), "an own struct has no new; where the memory is from that goes with it stands behind from, like drop back from take");
            }
            let room = self.room(if own { "from" } else { "new" })?;
            return Ok(Item::Struct { name, own, params, fields, drop, next, room, line });
        }
        if self.eat("enum") {
            let name = self.id()?;
            let params = self.tparams()?;
            self.want("{")?;
            let (mut common, mut variants) = (Vec::new(), Vec::new());
            loop {
                self.newlines();
                if self.eat("}") {
                    break;
                }
                let l = self.line();
                let n = self.id()?;
                if variants.is_empty() && self.eat(":") {
                    common.push((n, self.ty()?));
                    if !self.eat(",") {
                        self.end()?
                    }
                    continue;
                }
                let mut v = Vec::new();
                if self.eat("(") {
                    while !self.is(")") {
                        v.push(self.ty()?);
                        if !self.eat(",") {
                            break;
                        }
                    }
                    self.want(")")?
                }
                variants.push((n, v, l));
                if !self.eat(",") {
                    self.end()?
                }
            }
            let room = self.room("new")?;
            return Ok(Item::Enum { name, params, common, variants, room, line });
        }
        err(line, format!("expected fn, var, let, const, struct or enum, found {}", self.show()))
    }
    /// `new trees`: values of this type are nodes, which lie in that arena. `new unsafe take`: that function gives
    /// the memory. With `from`, the memory that it gave goes back with the value.
    fn room(&mut self, word: &str) -> Res<Option<Room>> {
        if !matches!(self.peek(), T::Id(s) if s == word) {
            return Ok(None);
        }
        self.id()?;
        let line = self.line();
        let sure = self.word("unsafe");
        let mut n = self.id()?;
        if self.eat(".") {
            n = format!("{n}.{}", self.id()?)
        }
        if !sure && word == "from" {
            return err(line, format!("nobody checks that the memory from '{n}' is free: write {word} unsafe {n}"));
        }
        Ok(Some(Room { name: n, arena: !sure, line }))
    }
    fn tparams(&mut self) -> Res<Vec<String>> {
        let mut v = Vec::new();
        if self.eat("<") {
            loop {
                v.push(self.id()?);
                if !self.eat(",") {
                    break;
                }
            }
            self.want(">")?
        }
        Ok(v)
    }
    /// The '>' that ends type arguments may be the first half of '>>' or '>='.
    fn close(&mut self) -> Res<()> {
        let rest = match self.peek() {
            T::P(">>") => ">",
            T::P(">=") => "=",
            T::P(">>=") => ">=",
            _ => return self.want(">"),
        };
        self.toks[self.i].t = T::P(rest);
        Ok(())
    }
    fn list(&mut self) -> Res<Expr> {
        let line = self.line();
        self.want("[")?;
        let mut v = Vec::new();
        while !self.is("]") {
            v.push(self.expr()?);
            if !self.eat(",") {
                break;
            }
        }
        self.want("]")?;
        Ok(Expr { k: EK::List(v), line })
    }
    fn tuple(&self, n: usize) -> Res<()> {
        if (2..=4).contains(&n) { Ok(()) } else { err(self.line(), "a tuple has two to four values; use a struct for more") }
    }
    fn ty(&mut self) -> Res<TyE> {
        let line = self.line();
        let k = if self.eat("*") {
            TK::Ptr(Box::new(self.ty()?))
        } else if self.eat("&") {
            let m = self.eat("mut");
            if self.is("fn") {
                return err(line, "only a parameter can be a &fn; without & it is a function, and can be kept");
            }
            TK::Lent(Box::new(self.ty()?), m)
        } else if self.eat("[") {
            if self.eat("]") {
                {
                let m = self.eat("mut");
                TK::Slice(Box::new(self.ty()?), m)
            }
            } else {
                let up_to = self.eat("..");
                let n = Box::new(self.expr()?);
                self.want("]")?;
                let t = Box::new(self.ty()?);
                if up_to { TK::List(n, t) } else { TK::Arr(n, t) }
            }
        } else if self.eat("(") {
            let mut v = vec![self.ty()?];
            while self.eat(",") {
                v.push(self.ty()?)
            }
            self.want(")")?;
            self.tuple(v.len())?;
            TK::Gen(crate::tuple(v.len()), v)
        } else if self.eat("fn") {
            self.want("(")?;
            let mut v = Vec::new();
            while !self.is(")") {
                let lent = self.lend();
                v.push((self.ty()?, lent));
                if !self.eat(",") {
                    break;
                }
            }
            self.want(")")?;
            TK::Fn(v, if self.eat("->") { Some(Box::new(self.ty()?)) } else { None })
        } else {
            let mut n = self.id()?;
            if self.eat(".") {
                n = format!("{n}.{}", self.id()?)
            }
            if self.eat("<") {
                let mut a = Vec::new();
                loop {
                    a.push(self.ty()?);
                    if !self.eat(",") {
                        break;
                    }
                }
                self.close()?;
                TK::Gen(n, a)
            } else {
                TK::Name(n)
            }
        };
        Ok(TyE { k, line })
    }
    fn block(&mut self) -> Res<Block> {
        self.want("{")?;
        let mut v = Vec::new();
        loop {
            self.newlines();
            if self.eat("}") {
                return Ok(v);
            }
            if self.peek() == &T::Eof {
                return err(self.line(), "'}' is missing");
            }
            let mut s = self.stmt()?;
            s.on = self.goes_on();
            if let (SK::Return(Some(_)), Some(line)) = (&s.k, s.on) {
                return err(line, GOES_ON);
            }
            v.push(s);
        }
    }
    /// The line that starts here, if only its first token says that it does not go on with the one before.
    fn goes_on(&self) -> Option<u32> {
        let ended = self.toks[..self.i].iter().rev().take_while(|t| t.t == T::Nl || t.t == T::P(";"));
        let lines = ended.clone().count() > 0 && ended.clone().all(|t| t.t == T::Nl);
        (lines && ["-", "(", "[", "&"].iter().any(|t| self.is(t))).then(|| self.line())
    }
    /// `let mut`, or `var` for short: whether the variable may change.
    fn binding(&mut self) -> bool {
        let short = self.is("var");
        self.next();
        short || self.eat("mut")
    }
    fn stmt(&mut self) -> Res<Stmt> {
        let line = self.line();
        let k = match self.peek().clone() {
            T::P("var") | T::P("let") => {
                let mutable = self.binding();
                let bare = self.is("(");
                let mut name = if bare { String::new() } else { self.id()? };
                if self.eat(".") {
                    name = format!("{name}.{}", self.id()?);
                    if !self.is("(") {
                        return err(self.line(), "expected '(' and names for the fields");
                    }
                }
                if self.eat("(") {
                    let mut parts = Vec::new();
                    while !self.is(")") {
                        parts.push(self.expr()?);
                        if !self.eat(",") {
                            break;
                        }
                    }
                    self.want(")")?;
                    if bare {
                        self.tuple(parts.len())?;
                        name = crate::tuple(parts.len())
                    }
                    self.want("=")?;
                    let init = self.expr()?;
                    if self.eat("else") {
                        let k = match name.split_once('.') {
                            Some((a, x)) => EK::Variant(a.into(), x.into(), parts),
                            None => EK::Call(name, parts),
                        };
                        let other = self.block()?;
                        self.end()?;
                        return Ok(Stmt { k: SK::LetElse { mutable, pat: Expr { k, line }, init, other }, line, on: None });
                    }
                    self.end()?;
                    return Ok(Stmt { k: SK::Take { mutable, name, parts, init }, line, on: None });
                }
                let ty = if self.eat(":") { Some(self.ty()?) } else { None };
                let init = if self.eat("=") { Some(self.expr()?) } else { None };
                self.end()?;
                SK::Var { name, mutable, ty, init }
            }
            T::P("if") => self.if_()?,
            T::P("while") => {
                self.next();
                let c = self.expr()?;
                SK::While(c, self.block()?)
            }
            T::P("loop") => {
                self.next();
                SK::Loop(self.block()?)
            }
            T::P("for") => {
                self.next();
                let pat = self.pat()?;
                self.want("in")?;
                let Pat::Name(var) = pat.clone() else {
                    let over = self.expr()?;
                    return Ok(Stmt { k: SK::Chain { pat, over, body: self.block()? }, line, on: None });
                };
                let by_ref = self.lend();
                if by_ref != Lend::No {
                    let arr = self.unary()?;
                    SK::Each { var, by_ref, arr, body: self.block()? }
                } else {
                    let lo = self.expr()?;
                    if self.eat("..") {
                        let hi = self.expr()?;
                        SK::For { var, lo, hi, body: self.block()? }
                    } else {
                        SK::Each { var, by_ref: Lend::No, arr: lo, body: self.block()? }
                    }
                }
            }
            T::P("match") => {
                self.next();
                let e = self.expr()?;
                self.want("{")?;
                let (mut arms, mut other) = (Vec::new(), None);
                loop {
                    self.newlines();
                    if self.eat("}") {
                        break;
                    }
                    let l = self.line();
                    let mut keys = Vec::new();
                    let mut wild = false;
                    loop {
                        if matches!(self.peek(), T::Id(s) if s == "_") {
                            if wild {
                                return err(self.line(), "'_' must stand alone, once");
                            }
                            self.next();
                            wild = true
                        } else {
                            // '|' separates keys here, so parse above its precedence.
                            keys.push(self.bin(4)?)
                        }
                        if !self.eat("|") {
                            break;
                        }
                    }
                    self.want("=>")?;
                    let b = if self.is("{") { self.block()? } else { vec![self.stmt()?] };
                    if wild {
                        if other.is_some() || !keys.is_empty() {
                            return err(l, "'_' must stand alone, once");
                        }
                        other = Some(b)
                    } else {
                        arms.push((keys, b))
                    }
                    self.eat(",");
                }
                SK::Match(e, arms, other)
            }
            T::P("break") => {
                self.next();
                let e = if self.peek() == &T::Nl || self.is("}") || self.is(";") || self.is(",") { None } else { Some(self.expr()?) };
                self.end()?;
                SK::Break(e)
            }
            T::P("continue") => {
                self.next();
                self.end()?;
                SK::Continue
            }
            T::P("return") => {
                self.next();
                let e = if self.peek() == &T::Nl || self.is("}") || self.is(";") { None } else { Some(self.expr()?) };
                self.end()?;
                SK::Return(e)
            }
            T::P("{") => SK::Block(self.block()?),
            T::Id(s) if s == "unsafe" && self.toks[self.i + 1].t == T::P("{") => {
                self.next();
                SK::Unsafe(self.block()?)
            }
            T::Id(s) if s == "atomic" && self.toks[self.i + 1].t == T::P("{") => {
                self.next();
                SK::Atomic(self.block()?)
            }
            _ => {
                let e = self.expr()?;
                let op = match self.peek() {
                    T::P("=") => Some(None),
                    T::P("+=") => Some(Some(BinOp::Add)),
                    T::P("-=") => Some(Some(BinOp::Sub)),
                    T::P("*=") => Some(Some(BinOp::Mul)),
                    T::P("/=") => Some(Some(BinOp::Div)),
                    T::P("%=") => Some(Some(BinOp::Rem)),
                    T::P("&=") => Some(Some(BinOp::And)),
                    T::P("|=") => Some(Some(BinOp::Or)),
                    T::P("^=") => Some(Some(BinOp::Xor)),
                    T::P("<<=") => Some(Some(BinOp::Shl)),
                    T::P(">>=") => Some(Some(BinOp::Shr)),
                    _ => None,
                };
                let k = if let Some(op) = op {
                    self.next();
                    SK::Assign(e, op, self.expr()?)
                } else {
                    SK::Expr(e)
                };
                self.end()?;
                k
            }
        };
        Ok(Stmt { k, line, on: None })
    }
    fn if_(&mut self) -> Res<SK> {
        self.want("if")?;
        let c = self.expr()?;
        let t = self.block()?;
        let mut e = Vec::new();
        // Allow 'else' on the line after '}'.
        let save = self.i;
        while self.peek() == &T::Nl {
            self.next();
        }
        if self.eat("else") {
            if self.is("if") {
                let line = self.line();
                e.push(Stmt { k: self.if_()?, line, on: None })
            } else {
                e = self.block()?
            }
        } else {
            self.i = save
        }
        Ok(SK::If(c, t, e))
    }
    fn args(&mut self) -> Res<Vec<Expr>> {
        self.want("(")?;
        let mut args = Vec::new();
        while !self.is(")") {
            args.push(self.expr()?);
            if !self.eat(",") {
                break;
            }
        }
        self.want(")")?;
        Ok(args)
    }
    pub fn expr(&mut self) -> Res<Expr> {
        self.bin(0)
    }
    fn bin(&mut self, min: u8) -> Res<Expr> {
        let mut a = self.turned()?;
        loop {
            let (op, pr) = match self.peek() {
                T::P("||") => (BinOp::LOr, 1),
                T::P("&&") => (BinOp::LAnd, 2),
                T::P("==") => (BinOp::Eq, 3),
                T::P("!=") => (BinOp::Ne, 3),
                T::P("<") => (BinOp::Lt, 3),
                T::P("<=") => (BinOp::Le, 3),
                T::P(">") => (BinOp::Gt, 3),
                T::P(">=") => (BinOp::Ge, 3),
                T::P("|") => (BinOp::Or, 4),
                T::P("^") => (BinOp::Xor, 5),
                T::P("&") => (BinOp::And, 6),
                T::P("<<") => (BinOp::Shl, 7),
                T::P(">>") => (BinOp::Shr, 7),
                T::P("+") => (BinOp::Add, 8),
                T::P("-") => (BinOp::Sub, 8),
                T::P("*") => (BinOp::Mul, 9),
                T::P("/") => (BinOp::Div, 9),
                T::P("%") => (BinOp::Rem, 9),
                _ => return Ok(a),
            };
            if pr <= min {
                return Ok(a);
            }
            let line = self.line();
            self.next();
            let b = self.bin(pr)?;
            if pr == 3 && matches!(self.peek(), T::P("==" | "!=" | "<" | "<=" | ">" | ">=")) {
                return err(line, "comparisons do not chain; use &&");
            }
            a = Expr { k: EK::Bin(op, Box::new(a), Box::new(b)), line }
        }
    }
    /// The & or &mut before the type of a parameter.
    fn lend(&mut self) -> Lend {
        if !self.eat("&") { Lend::No } else if self.eat("mut") { Lend::Write } else { Lend::Read }
    }
    /// `as` holds less than - ~ ! & and what stands behind a value, and more than *.
    fn turned(&mut self) -> Res<Expr> {
        let mut e = self.unary()?;
        loop {
            let line = self.line();
            if !self.eat("as") {
                return Ok(e);
            }
            e = Expr { k: EK::As(Box::new(e), self.ty()?), line }
        }
    }
    fn unary(&mut self) -> Res<Expr> {
        let line = self.line();
        let k = if self.eat("-") {
            EK::Un(UnOp::Neg, Box::new(self.unary()?))
        } else if self.eat("~") {
            EK::Un(UnOp::Not, Box::new(self.unary()?))
        } else if self.eat("!") {
            EK::Un(UnOp::LNot, Box::new(self.unary()?))
        } else if self.eat("&") {
            if self.eat("mut") {
                return Ok(Expr { k: EK::AddrMut(Box::new(self.unary()?)), line });
            }
            EK::Addr(Box::new(self.unary()?))
        } else if matches!(self.peek(), T::Id(s) if s == "ref") && matches!(self.toks[self.i + 1].t, T::Id(_) | T::P("mut")) {
            // A word only in front of a name in a pattern. Those are read as expressions.
            self.next();
            let change = self.eat("mut");
            EK::Ref(Box::new(self.primary()?), change)
        } else if self.eat("mut") {
            EK::Mut(Box::new(self.primary()?))
        } else {
            // `new` is a word only in front of a name.
            let mut new = matches!(self.peek(), T::Id(s) if s == "new") && matches!(self.toks[self.i + 1].t, T::Id(_));
            if new {
                self.next();
            }
            let mut e = self.primary()?;
            loop {
                let line = self.line();
                // It goes with the values: what stands behind them is asked of the ref.
                if new && (matches!(e.k, EK::Call(..) | EK::CallP(..) | EK::Variant(..)) || !self.is(".") && !self.is("(")) {
                    e = Expr { k: EK::New(Box::new(e)), line };
                    new = false;
                }
                let k = if self.eat(".*") {
                    EK::Deref(Box::new(e))
                } else if self.eat("?") {
                    let text = if let T::Str(s) = self.peek().clone() {
                        self.next();
                        Some(s)
                    } else {
                        None
                    };
                    EK::Try(Box::new(e), text)
                } else if self.eat(".") {
                    if let T::Int(n) = *self.peek() {
                        self.next();
                        e = Expr { k: EK::Field(Box::new(e), n.to_string()), line };
                        continue;
                    }
                    let n = self.id()?;
                    // An enum value, a function of a file or in a field, or a list's own push and pop.
                    if self.is("(") {
                        let args = self.args()?;
                        match e.k {
                            EK::Name(en) => EK::Variant(en, n, args),
                            _ => EK::CallP(Box::new(Expr { k: EK::Field(Box::new(e), n), line }), args),
                        }
                    } else {
                        EK::Field(Box::new(e), n)
                    }
                } else if self.eat("[") {
                    let lo = if self.is("..") { None } else { Some(Box::new(self.expr()?)) };
                    let k = if self.eat("..") {
                        let hi = if self.is("]") { None } else { Some(Box::new(self.expr()?)) };
                        EK::Slice(Box::new(e), lo, hi)
                    } else {
                        EK::Index(Box::new(e), lo.unwrap())
                    };
                    self.want("]")?;
                    k
                } else if self.is("(") {
                    EK::CallP(Box::new(e), self.args()?)
                } else {
                    return Ok(e);
                };
                e = Expr { k, line }
            }
        };
        Ok(Expr { k, line })
    }
    /// A name, or names in brackets for the parts of a value.
    fn pat(&mut self) -> Res<Pat> {
        if self.eat("mut") {
            return Ok(Pat::Mut(self.id()?));
        }
        if !self.eat("(") {
            return Ok(Pat::Name(self.id()?));
        }
        let mut v = vec![self.pat()?];
        while self.eat(",") {
            v.push(self.pat()?)
        }
        self.want(")")?;
        Ok(Pat::Both(v))
    }
    fn primary(&mut self) -> Res<Expr> {
        let line = self.line();
        let k = match self.peek().clone() {
            T::Int(v) => {
                self.next();
                EK::Int(v)
            }
            T::Str(s) => {
                self.next();
                EK::Str(s)
            }
            T::P("true") => {
                self.next();
                EK::Bool(true)
            }
            T::P("false") => {
                self.next();
                EK::Bool(false)
            }
            T::P("null") => return err(self.line(), "there is no null: what may be missing is an Option<*T>, with None or Some(p)"),
            // In a condition: a test that names what it finds.
            T::P("let") => {
                self.next();
                let p = self.bin(4)?;
                self.want("=")?;
                let v = self.bin(3)?;
                EK::Let(Box::new(p), Box::new(v))
            }
            T::P("sizeof") => {
                self.next();
                self.want("(")?;
                let t = self.ty()?;
                self.want(")")?;
                EK::SizeOf(t)
            }
            T::P("(") => {
                self.next();
                let e = self.expr()?;
                if self.is(",") {
                    let mut v = vec![e];
                    while self.eat(",") {
                        v.push(self.expr()?)
                    }
                    self.want(")")?;
                    self.tuple(v.len())?;
                    return Ok(Expr { k: EK::Call(crate::tuple(v.len()), v), line });
                }
                if self.eat("..") {
                    let hi = self.expr()?;
                    self.want(")")?;
                    return Ok(Expr { k: EK::Range(Box::new(e), Box::new(hi)), line });
                }
                self.want(")")?;
                return Ok(e);
            }
            T::P("[") => return self.list(),
            T::P("if" | "match" | "{" | "loop") => EK::Stmt(Box::new(self.stmt()?)),
            T::P("|") | T::P("||") => {
                let mut v = Vec::new();
                if !self.eat("||") {
                    self.next();
                    while !self.is("|") {
                        v.push(self.pat()?);
                        if !self.eat(",") {
                            break;
                        }
                    }
                    self.want("|")?
                }
                if self.is("{") {
                    EK::Closure(v, self.block()?, false)
                } else {
                    let e = self.expr()?;
                    EK::Closure(v, vec![Stmt { line, on: None, k: SK::Expr(e) }], true)
                }
            }
            T::P(w @ ("print" | "format")) => {
                self.next();
                self.want("(")?;
                let buf = if w == "format" {
                    let b = self.expr()?;
                    self.want(",")?;
                    Some(Box::new(b))
                } else {
                    None
                };
                let mut v = Vec::new();
                while !self.eat(")") {
                    let line = self.line();
                    match self.next() {
                        T::Str(s) => {
                            if !s.is_empty() {
                                v.push((Expr { k: EK::Str(s), line }, None))
                            }
                        }
                        T::P("{") => {
                            let e = self.expr()?;
                            let how = if self.eat(":") {
                                let T::Int(n) = self.next() else { unreachable!() };
                                n
                            } else {
                                0
                            };
                            self.want("}")?;
                            v.push((e, Some(how)))
                        }
                        _ => return err(line, format!("{w} takes a text with the values in it, like {w}({}\"n = {{n}}\\n\")", if w == "print" { "" } else { "&buf, " })),
                    }
                }
                EK::Print(buf, v)
            }
            T::Id(n) if n == "unsafe" && self.toks[self.i + 1].t == T::P("{") => {
                self.next();
                let mut b = self.block()?;
                match &b[..] {
                    [Stmt { k: SK::Expr(_), .. }] => {
                        let Some(Stmt { k: SK::Expr(e), .. }) = b.pop() else { unreachable!() };
                        EK::Unsafe(Box::new(e))
                    }
                    _ => EK::Stmt(Box::new(Stmt { k: SK::Unsafe(b), line, on: None })),
                }
            }
            T::Id(n) if n == "atomic" && self.toks[self.i + 1].t == T::P("{") => {
                self.next();
                EK::Stmt(Box::new(Stmt { k: SK::Atomic(self.block()?), line, on: None }))
            }
            T::Id(n) => {
                self.next();
                if self.is("(") {
                    let mut args = self.args()?;
                    // u16(x) is the short form of 'x as u16'.
                    if matches!(n.as_str(), "u8" | "i8" | "u16" | "i16" | "u32" | "i32") && args.len() == 1 {
                        EK::As(Box::new(args.pop().unwrap()), TyE { k: TK::Name(n), line })
                    } else {
                        EK::Call(n, args)
                    }
                } else {
                    EK::Name(n)
                }
            }
            _ => return err(line, format!("expected an expression, found {}", self.show())),
        };
        Ok(Expr { k, line })
    }
}
