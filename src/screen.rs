//! A VT100 of 24 lines and 80 columns with the characters of code page 437: what a program
//! would show. Sequences that a VT100 does not have are mistakes, except ESC [ n X (erase) of the VT220.
pub const ROWS: usize = 24;
pub const COLS: usize = 80;

#[derive(Clone)]
pub struct Screen {
    pub cells: [[(u8, bool); COLS]; ROWS],
    pub row: usize,
    pub col: usize,
    pub cursor: bool,
    /// Something was written in the last column: the next character goes to the next line.
    full: bool,
    wrap: bool,
    reverse: bool,
    top: usize,
    bottom: usize,
    saved: (usize, usize, bool),
    esc: Vec<u8>,
    pub wrong: Vec<String>,
    /// How many bytes have come.
    pub bytes: usize,
    pub bells: usize,
}
impl Default for Screen {
    fn default() -> Screen {
        Screen { cells: [[(b' ', false); COLS]; ROWS], row: 0, col: 0, cursor: true, full: false, wrap: true, reverse: false, top: 0, bottom: ROWS - 1, saved: (0, 0, false), esc: vec![], wrong: vec![], bytes: 0, bells: 0 }
    }
}
impl Screen {
    pub fn put(&mut self, text: &[u8]) {
        text.iter().for_each(|c| self.one(*c))
    }
    fn one(&mut self, c: u8) {
        self.bytes += 1;
        if !self.esc.is_empty() {
            self.esc.push(c);
            let done = match self.esc[1] {
                b'[' => self.esc.len() > 2 && (0x40..0x7f).contains(&c),
                b'(' | b')' | b'#' => self.esc.len() == 3,
                _ => true,
            };
            if done {
                let e = std::mem::take(&mut self.esc);
                self.sequence(&e)
            }
            return;
        }
        match c {
            0x1b => self.esc.push(c),
            7 => self.bells += 1,
            8 => {
                self.col = self.col.saturating_sub(1);
                self.full = false
            }
            9 => self.col = (self.col / 8 * 8 + 8).min(COLS - 1),
            10..=12 => self.down(),
            13 => {
                self.col = 0;
                self.full = false
            }
            0 | 0x7f => (),
            c if c < 32 => self.wrong.push(format!("the byte {c}")),
            c => {
                if self.full && self.wrap {
                    self.col = 0;
                    self.down()
                }
                self.cells[self.row][self.col] = (c, self.reverse);
                self.full = self.col == COLS - 1;
                self.col = (self.col + 1).min(COLS - 1)
            }
        }
    }
    fn down(&mut self) {
        self.full = false;
        if self.row == self.bottom {
            self.cells.copy_within(self.top + 1..self.bottom + 1, self.top);
            self.cells[self.bottom] = [(b' ', false); COLS]
        } else if self.row + 1 < ROWS {
            self.row += 1
        }
    }
    fn up(&mut self) {
        self.full = false;
        if self.row == self.top {
            self.cells.copy_within(self.top..self.bottom, self.top + 1);
            self.cells[self.top] = [(b' ', false); COLS]
        } else {
            self.row = self.row.saturating_sub(1)
        }
    }
    fn sequence(&mut self, e: &[u8]) {
        let say = |s: &mut Screen| s.wrong.push(format!("ESC {}", String::from_utf8_lossy(&e[1..])));
        match e[1] {
            b'[' => {
                let last = e[e.len() - 1];
                let body = &e[2..e.len() - 1];
                let (own, body) = if body.first() == Some(&b'?') { (true, &body[1..]) } else { (false, body) };
                let v: Vec<usize> = String::from_utf8_lossy(body).split(';').map(|t| t.parse().unwrap_or(0)).collect();
                let n = |i: usize| v.get(i).copied().filter(|n| *n > 0);
                match (own, last) {
                    (false, b'H' | b'f') => {
                        self.row = (n(0).unwrap_or(1) - 1).min(ROWS - 1);
                        self.col = (n(1).unwrap_or(1) - 1).min(COLS - 1);
                        self.full = false
                    }
                    (false, b'A') => self.row = self.row.saturating_sub(n(0).unwrap_or(1)),
                    (false, b'B') => self.row = (self.row + n(0).unwrap_or(1)).min(ROWS - 1),
                    (false, b'C') => self.col = (self.col + n(0).unwrap_or(1)).min(COLS - 1),
                    (false, b'D') => self.col = self.col.saturating_sub(n(0).unwrap_or(1)),
                    (false, b'J' | b'K') => {
                        let at = self.row * COLS + self.col;
                        let (a, b) = if last == b'J' { (0, ROWS * COLS) } else { (self.row * COLS, (self.row + 1) * COLS) };
                        let r = match v[0] { 0 => at..b, 1 => a..at + 1, _ => a..b };
                        r.for_each(|i| self.cells[i / COLS][i % COLS] = (b' ', false))
                    }
                    (false, b'X') => {
                        let end = (self.col + n(0).unwrap_or(1)).min(COLS);
                        self.cells[self.row][self.col..end].fill((b' ', false))
                    }
                    (false, b'm') => for k in v {
                        match k { 0 => self.reverse = false, 7 => self.reverse = true, 1 | 4 | 5 => (), _ => say(self) }
                    },
                    (false, b'r') => {
                        self.top = n(0).unwrap_or(1) - 1;
                        self.bottom = n(1).unwrap_or(ROWS).min(ROWS) - 1;
                        (self.row, self.col, self.full) = (0, 0, false)
                    }
                    (true, b'h' | b'l') => match v[0] {
                        7 => self.wrap = last == b'h',
                        25 => self.cursor = last == b'h',
                        1 | 3 | 4 | 5 | 6 | 8 => (),
                        _ => say(self),
                    },
                    _ => say(self),
                }
            }
            b'D' => self.down(),
            b'M' => self.up(),
            b'E' => {
                self.col = 0;
                self.down()
            }
            b'7' => self.saved = (self.row, self.col, self.reverse),
            b'8' => (self.row, self.col, self.reverse) = self.saved,
            b'(' | b')' | b'=' | b'>' => (),
            b'c' => *self = Screen { wrong: std::mem::take(&mut self.wrong), ..Screen::default() },
            _ => say(self),
        }
    }
    /// The lines as text; what is in reverse stands between « and » when `marks`.
    pub fn text(&self, marks: bool) -> String {
        let mut s = String::new();
        for r in &self.cells {
            let mut on = false;
            let mut l = String::new();
            for (c, v) in r {
                if marks && *v != on {
                    l.push(if *v { '«' } else { '»' });
                    on = *v
                }
                l.push(letter(*c))
            }
            if on {
                l.push('»')
            }
            s += l.trim_end();
            s.push('\n')
        }
        s
    }
}
const HIGH: &str = "ÇüéâäàåçêëèïîìÄÅÉæÆôöòûùÿÖÜ¢£¥₧ƒáíóúñÑªº¿⌐¬½¼¡«»░▒▓│┤╡╢╖╕╣║╗╝╜╛┐└┴┬├─┼╞╟╚╔╩╦╠═╬╧╨╤╥╙╘╒╓╫╪┘┌█▄▌▐▀αßΓπΣσµτΦΘΩδ∞φε∩≡±≥≤⌠⌡÷≈°∙·√ⁿ²■ ";
/// A byte of code page 437.
pub fn letter(c: u8) -> char {
    if c < 128 { c as char } else { HIGH.chars().nth(c as usize - 128).unwrap() }
}
