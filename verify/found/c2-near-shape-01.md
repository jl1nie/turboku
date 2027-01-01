# c2_near 検出候補 01

- 版: `d6b21bea1a9dd37cc6c49be33bdb1182f9b9f536`（固定された run/judge）
- 組: `c2_near`、甲 中身=Shared 見方=鎖 rev 間の事=&で貸す しまう所=ループの前の変数 歩み=リストの要素 いつ=条件の中
- 判定: `taken`
- 機械: `ok 1 stop 4 changed 0 lost 0 bad [shape] 1`
- コンパイラ 2757de0: `=`（通す）
- 観察: ループの外の変数に Shared の参照を入れて、条件式で読み取り。リストやノードを変更しない。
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
fn sh(p: &Shared<ND>) { print("{p.v} ") }
fn mkc() -> [..2]Shared<ND> { var c: [..2]Shared<ND> = []
 c.push(new ND(1, "ab"))
 return c }
fn mkd() -> [..2]Shared<ND> { var c: [..2]Shared<ND> = []
 c.push(new ND(85, "UVW"))
 return c }
fn m(p: &Shared<ND>) -> usize { sh(&p.*)
 dirt()
 return 0 }
fn see2(v: &Shared<ND>, n: usize) -> usize { sh(v)
 return n }
fn see1(v: &Shared<ND>) -> usize { sh(v)
 return 0 }
fn body() { var dd: Shared<ND> = new ND(1, "ab")
 var x = mkc()
 var w = &dd
 for v in (&x).rev() {
 w = v
 if see1(w) == m(&x[0]) && see1(w) == 0 { print("c ") }
 } }
fn main() { trees = unsafe { arena.new(&mut room) }
 body() }
```
