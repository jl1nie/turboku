use crate::{Res, err};

#[derive(Debug, Clone, PartialEq)]
pub enum T {
    Int(i64),
    Str(Vec<u8>),
    Id(String),
    /// Keywords and punctuation.
    P(&'static str),
    Nl,
    Eof,
}
#[derive(Debug, Clone)]
pub struct Tok {
    pub t: T,
    pub line: u32,
}
const KEYWORDS: &[&str] = &[
    "fn", "let", "var", "const", "struct", "if", "else", "while", "loop", "for", "in", "break",
    "continue", "return", "match", "true", "false", "null", "as", "sizeof", "enum", "own", "use", "pub", "mut", "extern",
];
/// Longest first.
const PUNCT: &[&str] = &[
    "<<=", ">>=", "..", ".*", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "+=",
    "-=", "*=", "/=", "%=", "&=", "|=", "^=", "+", "-", "*", "/", "%", "&", "|", "^", "~", "!",
    "<", ">", "=", "(", ")", "[", "]", "{", "}", ",", ":", ";", ".", "?",
];

/// The part of a text up to its end, or up to the { of a value when `values`.
fn text(s: &[u8], i: &mut usize, values: bool, line: u32) -> Res<(Vec<u8>, bool)> {
    let mut v = Vec::new();
    loop {
        let c = match s.get(*i) {
            None | Some(b'\n') => return err(line, "string not closed"),
            Some(b'"') => return Ok((v, false)),
            Some(b'\\') => {
                *i += 1;
                escape(s, i, line)?
            }
            Some(&c @ (b'{' | b'}')) if values => {
                *i += 1;
                if s.get(*i) != Some(&c) {
                    if c == b'{' {
                        return Ok((v, true));
                    }
                    return err(line, "a } on its own; write }} for the character");
                }
                c
            }
            Some(&c) => c,
        };
        v.push(c);
        *i += 1
    }
}
/// What is written behind the : of a value: a 0 to fill with, how wide, and x or c.
/// The low byte is the width; see lib/fmt.ku for the others.
fn shape(s: &[u8], i: &mut usize, line: u32) -> Res<i64> {
    let (mut wide, mut how) = (0, 0);
    if s.get(*i) == Some(&b'0') {
        how = 2;
        *i += 1
    }
    while let Some(c @ b'0'..=b'9') = s.get(*i) {
        wide = wide * 10 + (c - b'0') as i64;
        *i += 1;
        if wide > 40 {
            return err(line, "a value is at most 40 wide");
        }
    }
    match s.get(*i) {
        // A small letter is the large one with 32 more; the digits have that already.
        Some(b'x') => how |= 33,
        Some(b'X') => how |= 1,
        Some(b'c') => how |= 8,
        _ => *i -= 1,
    }
    *i += 1;
    if s.get(*i) != Some(&b'}') {
        return err(line, "behind the : of a value comes how wide it is, and x, X or c, like {n:5}, {n:04x} or {k:c}");
    }
    Ok(how << 8 | wide)
}
/// What is behind a \\, which `i` goes to the last character of.
fn escape(s: &[u8], i: &mut usize, line: u32) -> Res<u8> {
    let c = *s.get(*i).unwrap_or(&0);
    Ok(match c {
        b'x' => {
            let two = s.get(*i + 1..*i + 3).and_then(|t| std::str::from_utf8(t).ok()).filter(|t| t.bytes().all(|c| c.is_ascii_hexdigit()));
            let Some(t) = two else { return err(line, "\\x takes two hexadecimal digits") };
            *i += 2;
            u8::from_str_radix(t, 16).unwrap()
        }
        b'n' => 10,
        b'r' => 13,
        b't' => 9,
        b'0' => 0,
        b'\\' | b'\'' | b'"' => c,
        _ => return err(line, format!("unknown escape \\{}", c as char)),
    })
}

pub fn lex(src: &str) -> Res<Vec<Tok>> {
    let s = src.as_bytes();
    let (mut i, mut line) = (0, 1u32);
    let mut out: Vec<Tok> = Vec::new();
    // Newlines inside ( ) and [ ] do not end a statement.
    let mut nest: Vec<u8> = Vec::new();
    // How deep the ( of print and format is, whose text has values in it, and whether this is one.
    let mut open = 0;
    let mut inside = false;
    while i < s.len() {
        let c = s[i];
        if inside && nest.len() == open && matches!(c, b'}' | b':' | b'\n' | b'\\') {
            if c == b'\n' || c == b'\\' {
                return err(line, "a value in a text ends with a }");
            }
            i += 1;
            if c == b':' {
                out.push(Tok { t: T::P(":"), line });
                let v = shape(s, &mut i, line)?;
                out.push(Tok { t: T::Int(v), line });
                i += 1
            }
            out.push(Tok { t: T::P("}"), line });
            let (v, more) = text(s, &mut i, true, line)?;
            i += !more as usize;
            inside = more;
            out.push(Tok { t: T::Str(v), line });
            if more { out.push(Tok { t: T::P("{"), line }) } else { open = 0 }
            continue;
        }
        match c {
            b'\n' => {
                let ends = match out.last().map(|t| &t.t) {
                    Some(T::Int(_) | T::Str(_) | T::Id(_)) => true,
                    Some(T::P(p)) => matches!(
                        *p,
                        ")" | "]" | "}" | ".*" | "?" | ">" | ">>" | "break" | "continue" | "return" | "true" | "false" | "null"
                    ) || *p == "!" && out.len() > 1 && matches!(out[out.len() - 2].t, T::P("->")), // the type of what never returns
                    _ => false,
                };
                if ends && nest.last().is_none_or(|&b| b == b'{') {
                    out.push(Tok { t: T::Nl, line });
                }
                line += 1;
                i += 1;
            }
            b' ' | b'\t' | b'\r' => i += 1,
            b'/' if s.get(i + 1) == Some(&b'/') => {
                while i < s.len() && s[i] != b'\n' {
                    i += 1
                }
            }
            b'0'..=b'9' => {
                let (radix, st) = match s.get(i + 1) {
                    Some(b'x') if c == b'0' => (16, i + 2),
                    Some(b'b') if c == b'0' => (2, i + 2),
                    _ => (10, i),
                };
                let mut j = st;
                let mut v = 0i64;
                while j < s.len() && (s[j].is_ascii_alphanumeric() || s[j] == b'_') {
                    if s[j] != b'_' {
                        let Some(d) = (s[j] as char).to_digit(radix) else {
                            return err(line, "bad number");
                        };
                        v = v * radix as i64 + d as i64;
                        if v > 0xffff_ffff {
                            return err(line, "number does not fit in 32 bits");
                        }
                    }
                    j += 1
                }
                if j == st {
                    return err(line, "bad number");
                }
                out.push(Tok { t: T::Int(v), line });
                i = j
            }
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                let st = i;
                while i < s.len() && (s[i].is_ascii_alphanumeric() || s[i] == b'_') {
                    i += 1
                }
                let w = &src[st..i];
                let t = match KEYWORDS.iter().find(|k| **k == w) {
                    Some(k) => T::P(k),
                    None if s.get(i) == Some(&b'(') && open == 0 && !matches!(out.last(), Some(Tok { t: T::P("." | "fn"), .. })) && (w == "print" || w == "format") => {
                        open = nest.len() + 1;
                        T::P(if w == "print" { "print" } else { "format" })
                    }
                    None => T::Id(w.into()),
                };
                out.push(Tok { t, line })
            }
            b'\'' => {
                let (v, n) = match (s.get(i + 1), s.get(i + 2)) {
                    (Some(b'\\'), Some(_)) => {
                        let mut k = i + 2;
                        let v = escape(s, &mut k, line)?;
                        (v, k + 1 - i)
                    }
                    (Some(&v), _) if v != b'\n' && v < 128 => (v, 2),
                    _ => return err(line, "bad character"),
                };
                if s.get(i + n) != Some(&b'\'') {
                    return err(line, "bad character");
                }
                out.push(Tok { t: T::Int(v as i64), line });
                i += n + 1
            }
            b'"' => {
                if inside {
                    return err(line, "a text ends inside a value");
                }
                i += 1;
                let (v, more) = text(s, &mut i, open != 0 && nest.len() == open, line)?;
                i += !more as usize;
                out.push(Tok { t: T::Str(v), line });
                if more {
                    out.push(Tok { t: T::P("{"), line });
                    inside = true
                } else if open == nest.len() {
                    open = 0
                }
            }
            _ => {
                let Some(p) = PUNCT.iter().find(|p| s[i..].starts_with(p.as_bytes())) else {
                    return err(line, format!("unexpected character {:?}", src[i..].chars().next().unwrap()));
                };
                match *p {
                    "(" | "[" | "{" => nest.push(c),
                    ")" | "]" | "}" => {
                        nest.pop();
                    }
                    _ => (),
                }
                out.push(Tok { t: T::P(p), line });
                i += p.len()
            }
        }
    }
    out.push(Tok { t: T::Nl, line });
    out.push(Tok { t: T::Eof, line });
    Ok(out)
}
