# c2_near 検出候補 03

- 版: `d6b21bea1a9dd37cc6c49be33bdb1182f9b9f536`（固定された run/judge）
- 組: `c2_near`、乙 しまう所=ループの前の変数 出る道=fnの値 間の事=クロージャを作る 見方=鎖 rev 歩み=リストの要素
- 判定: `taken`
- 機械: `ok 2 stop 3 changed 0 lost 0 bad [shape] 1`
- コンパイラ 2757de0: `=`（通す）
- 観察: 関数値経由で得た参照をループ外で読み、読み終えた後にリストを書き換える。
- 分類: 生のLEAK。既知の `machine-gaps.txt` イ（鎖が渡す参照）に近いが、同一原因かは未確定。
- 総当たりの担当範囲として、元の例と結果をそのまま引き渡す。最小化と類似の拒否例の確認は未実施。

## 元の生成例

```ku
use arena
struct ND { v: u16, s: []u8 } new unsafe tree
struct ST { n: u8, s: []u8 }
own struct OW { n: u8 } drop fo
enum EV { N(u16, u16), S([]u8) }
enum E1 { A(u16), B(u8, u8) }
enum E0 { Q, R }
let a1: [3]u8 = [1, 2, 3]
let a2: [3]u8 = [85, 86, 87]
let one: u8 = 1
let two: u8 = 85
var room: [600]u8
var trees: arena.Arena
var ma: [3]u8
var mb: [3]u8
var cc: u8
fn tree(n: usize) -> *u8 { return arena.take(&mut trees, n) }
fn mark() -> arena.Mark { return unsafe { arena.mark(&mut trees) } }
fn fo(o: OW) { let OW(n) = o
 print("o{n} ") }
fn f1(n: u8) -> u8 { return n }
fn f2(n: u8) -> u8 { return n + 80 }
fn c() -> bool { cc += 1
 return cc < 9 && cc & 1 == 1 }
fn dirt() { var d: [80]u8
 for i in 0..80 { d[i] = 0x55 }
 if d[3] == 1 { print("?") } }
fn run(f: &fn()) { f() }
fn s8(s: []u8) { print("{s} ") }
fn n8(s: []u8) { for q in s { print("{q} ") } }
fn ss(s: [][]u8) { for q in s { print("{q} ") } }
fn sh(p: &ST) { print("{p.n}{p.s} ") }
fn mkc() -> [..2]ST { var c: [..2]ST = []
 c.push(ST(1, "ab"))
 return c }
fn mkd() -> [..2]ST { var c: [..2]ST = []
 c.push(ST(85, "UVW"))
 return c }
fn idf(p: &ST) -> &ST { return p }
fn body() { var dd: ST = ST(1, "ab")
 var x = mkc()
 let fv: fn(&ST) -> &ST = idf
 var w = &dd
 for v in (&x).rev() {
 w = fv(v)
 }
 sh(w)
 run(|| { x[0] = ST(85, "UVW") })
 dirt() }
fn main() { trees = unsafe { arena.new(&mut room) }
 body() }
```
