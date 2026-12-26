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
    "<", ">", "=", "(", ")", "[", "]", "{", "}", ",", ":", ";", ".",
];

fn escape(c: u8, line: u32) -> Res<u8> {
    Ok(match c {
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
    while i < s.len() {
        let c = s[i];
        match c {
            b'\n' => {
                let ends = match out.last().map(|t| &t.t) {
                    Some(T::Int(_) | T::Str(_) | T::Id(_)) => true,
                    Some(T::P(p)) => matches!(
                        *p,
                        ")" | "]" | "}" | ".*" | ">" | ">>" | "break" | "continue" | "return" | "true" | "false" | "null"
                    ),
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
                    None => T::Id(w.into()),
                };
                out.push(Tok { t, line })
            }
            b'\'' => {
                let (v, n) = match (s.get(i + 1), s.get(i + 2)) {
                    (Some(b'\\'), Some(&e)) => (escape(e, line)?, 3),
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
                let mut v = Vec::new();
                i += 1;
                loop {
                    match s.get(i) {
                        None | Some(b'\n') => return err(line, "string not closed"),
                        Some(b'"') => break,
                        Some(b'\\') => {
                            v.push(escape(*s.get(i + 1).unwrap_or(&0), line)?);
                            i += 2
                        }
                        Some(&b) => {
                            v.push(b);
                            i += 1
                        }
                    }
                }
                i += 1;
                out.push(Tok { t: T::Str(v), line })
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
