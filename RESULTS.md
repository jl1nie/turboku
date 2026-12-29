# Comparison with C compilers (2026-12-26)

[日本語](docs/ja/RESULTS.md)

23 programs that do the same calculations were written in `ku` (a working name) and measured in rs6809. For C, published measurements and published generated assembly were used; no C compiler was run for these 23. The six pairs that were run against GCC on FUZIX are under "The race on the board".

## Summary

Cycles are the geometric mean of the C compiler's value ÷ ku's value. The further above 1, the faster, or smaller, ku is.

| Against | Cycles (11 game kernels) | Instructions (12 programs) | Size (12 programs, with routines) |
|---|---|---|---|
| CMOC | 2.39 (0.1.67) | 2.52 (0.1.101 -O2) | 1.65 |
| vbcc | 1.83 (0.9g) | 2.11 (0.9i -O2) | 1.35 |
| gcc6809 | 1.13 (4.3.6, 10 programs without fixmul) | 1.87 (16.2 -O2) | 2.89 |
| LLVM-MC6809 1.1.0 | no figures | 1.16 (-O2) | 1.82 |
| C3 | no figures | 3.05 | 2.28 |

- In speed it is slightly ahead of gcc6809 and about 2.4 times CMOC. In size it is smaller than any of them.
- However, gcc is faster in 5 of the game kernels (objmove, collide, memops, checksum, bcdscore).
- Without inlining (`--no-inline`), the cycles are CMOC 2.29, vbcc 1.75, gcc 1.07. Only `clamp`, `calls16` and `memops` differ. `calls16` is meant to show what calls cost, and ku inlines one of the functions called, so for comparing calls with calls it is better to look at the `--no-inline` figures of 77 bytes and 82,576 cycles.
- The difference from LLVM is about 16% in instructions, small enough to be reversed by the choice of programs.

- `list16` went from 36,168 to 46,852 cycles when `null` was removed from pointers. This is the cost of first filling 32 `Option<*T>` with `None` and of testing at every step along the list; the C version does neither. The other 22 did not change or became slightly faster.
- `div16` went from 265,866 to 177,866 instructions on 2026-12-29: `a / b` and then `a % b` are one division now.

## The race on the board (2026-12-27)

Apart from the table above, six pairs doing the same calculation were run on FUZIX and timed. The C was compiled on a PC with **GCC 4.6.4 `-O2`**, the ku with `-O2` by the ku compiler running on the 6809. Times are in seconds.

| | Board: GCC `-O2` | Board: ku `-O2` | Times as fast | 1MHz: GCC `-O2` | 1MHz: ku `-O2` | Times as fast |
|---|---|---|---|---|---|---|
| `sieve` of primes, 10 times (the BYTE benchmark) | 2.3 | **1.4** | 1.7 | 16.2 | **8.9** | 1.8 |
| `queens`, all solutions for 8 queens, 5 times | 1.0 | **0.8** | 1.2 | 6.3 | **4.7** | 1.3 |
| `life`, 32×32, 40 generations | 2.9 | **2.3** | 1.3 | 18.5 | **15.2** | 1.2 |
| `sort`, Shell sort of 2,000, 5 times | 5.7 | **3.6** | 1.6 | 35.2 | **22.3** | 1.6 |
| `crc`, CRC-32 of 16KB (32-bit arithmetic) | 3.0 | **2.0** | 1.5 | 19.1 | **13.8** | 1.4 |
| `mandel`, the Mandelbrot set (fixed point) | 19.1 | **6.0** | 3.2 | 131.2 | **39.8** | 3.3 |
| Total | 34.0 | **16.2** | 2.1 | 226.5 | **104.8** | 2.2 |

- The board is a Tang Nano 20K started from a microSD card with the v0.1.3 image, but with the compiler of `df55bca`, which is newer. The 1MHz columns are the same image run in the emulator.
- Over all six, ku takes about half the time of GCC. The ratio is nearly the same on the board and in the emulator.
- With the compiler of v0.1.3, `queens` takes 1.0 seconds, the same as C, and all six 16.4. It leaves six range checks in `queens`; the newer one shows that none of them is needed (chapter 27 of `IMPLEMENTATION.md`). The C version does not check ranges.
- With GCC at `-O3`, `queens` is the one program where GCC is faster.
- How to run it is in [DEMO.md](DEMO.md).

## Without the search (closer to running on the board)

By default many placements of the variables are tried and the fastest is chosen. With only one, it is as follows (measured before `null` was removed).

| Against | Cycles (11 programs) | Instructions (12 programs) | Size (12 programs) |
|---|---|---|---|
| CMOC | 1.88 | 1.96 | 1.35 |
| vbcc | 1.44 | 1.64 | 1.10 |
| gcc6809 | 0.87 (10 programs) | 1.45 | 2.35 |
| LLVM -O2 | no figures | 0.90 | 1.49 |

It becomes slower than gcc and LLVM, but is faster than CMOC and vbcc.

## The raw figures

In cycles, instructions and bytes. The `ku` columns can be produced again with `cargo run --release --bin bench`.

```
== game kernels: cycles, bytes (kernel only)
                ku    cmoc    vbcc     gcc      ku  cmoc  vbcc   gcc
objmove       1675    3648    4300    1509      77   148   119    80
collide      10190   20873   12110    7644     166   206   203   131
fixmul        4903   15096   44611       0      36   112   116    89
rng           2478    7360    6068    3583      52   118    93    64
memops        1962    4152    2434    1726      50    58    56    41
strupr         732    1810    1197    1444      30    54    49    46
checksum      4891    9316    9090    3657      54    90   101    59
isort         5605   17329    8703    6553      58   117   111    59
statem          76     178      88     115     109   149   132   132
bcdscore       395     650     354     342     114   159   105   108
clamp          879    2695    1665    1473     125   122   103   139
total        33786   83107   90620   28046     871  1333  1188   948
times as many cycles as ku (geometric mean): cmoc 2.39, vbcc 1.83, gcc 1.13

== kr16, four seeds: cycles, instructions, bytes with routines
crc16              284307    83767    50  [7e55, 8305, 80c5, 3fbd]
insertion_sort     217715    41373   135  [1924, c0cf, 5084, 79dc]
mix16              262240    69644    38  [bcf6, b7fc, a39e, 055a]
mul16              177356    28704    75  [e200, e380, 3000, e080]
div16              660115   177866   200  [01af, 9fd0, 5a84, f575]
copy16              52512     9004   131  [b359, 1085, afc9, 4a2d]
search16           256317    56922   171  [0200, 9050, 8bc0, 4930]
switch16            63685    15408   141  [1100, 4cc0, 0bc8, b178]
calls16             61588    13848    99  [7440, 7441, 39f4, 783f]
gcd16              605308   147792   173  [0040, 018e, 00aa, 0182]
signed16           254540    60820   253  [ed62, ede2, fe7a, 1b24]
list16              46852     9288   156  [9380, c380, 2b80, 0000]

== kr16, instructions (published)
                       ku          C3      CMOC -O2  GCC6809 -O2  GCC6809 -Os     LLVM -O2     LLVM -Os     LLVM -Oz     VBCC -O2
crc16               83767       197479       156511        42024       134837       134821       143467       163959       127898
insertion_sort      41373       155631       133975        76121        80600        92653        92678        79925       109118
mix16               69644       426056       143424       118820       118820       135196       135196       135204       147484
mul16               28704        52426        47180        34856        34856          136          136          136        36912
div16              177866       429372       497028       757448       757448       371595       371603       386235       485496
copy16               9004        34856        24240        16808        16808        15180        15192        20092        15712
search16            56922       629399       545271        95844       104991       119017       119453       121212       522571
switch16            15408        21045        28862        32846        33869        29884        29891        27863        19685
calls16             13848        57416        40000        44064        45080        32308        32312        32848        33316
gcd16              147792       372556       350733       533968       535879       302986       302990       305318       336403
signed16            60820       111856       126904       180252       179972       123316       123320       178695       114580
list16               9288        22624        15492         8948         8300        12260        12260        13064        11480
geo. mean / ku       1.00         3.05         2.52         1.87         2.08         1.16         1.17         1.24         2.11

== kr16, bytes with routines (published)
                       ku          C3      CMOC -O2  GCC6809 -O2  GCC6809 -Os     LLVM -O2     LLVM -Os     LLVM -Oz     VBCC -O2
crc16                  50          146          102          617           99          286           72           81           92
insertion_sort        135          362          269          224          204          302          297          278          277
mix16                  38          121           80           64           64           62           62           62           73
mul16                  75          156          127          242          242           59           59           59           99
div16                 200          398          210          935          933          461          459          575          186
copy16                131          296          293          263          262          205          202          213          198
search16              171          460          395          450          455          336          318          326          358
switch16              141          328          273          260          232          283          278          271          231
calls16                99          243          168          335          333          136          135          139          132
gcd16                 173          402          208          931          909          341          340          359          134
signed16              253          379          229          924          911          509          506          536          189
list16                156          247          226          155          144          166          165          177          159
geo. mean / ku       1.00         2.28         1.65         2.89         2.41         1.82         1.61         1.68         1.35

== kr16, cycles in rs6809 of the published assembly (- : needs the compiler's own library)
                       ku          C3      CMOC -O2  GCC6809 -O2  GCC6809 -Os     LLVM -O2     LLVM -Os     LLVM -Oz     VBCC -O2
crc16              284307            -       632603       203976       622989       601345       610755       699887       496829
insertion_sort     217715            -            -       385401       416525            -            -            -            -
mix16              262240            -       569640       422068       422068       462948       462948       462968       602272
mul16              177356            -            -            -            -            -            -            -            -
div16              660115            -            -            -            -            -            -            -            -
copy16              52512            -            -            -            -            -            -            -            -
search16           256317            -            -            -            -            -            -            -            -
switch16            63685            -            -       171296       172331            -            -            -            -
calls16             61588            -            -            -            -       146660       146664       149344            -
gcd16              605308            -            -            -            -            -            -            -            -
signed16           254540            -            -            -            -            -            -            -            -
list16              46852            -            -        45084        40044            -            -            -            -
geo. mean / ku       1.00            -     2.20 (2)     1.40 (5)     1.73 (5)     2.07 (3)     2.08 (3)     2.19 (3)     2.00 (2)
```

## Passing and returning values

The measurements of passing structs by value and by reference, and of returning `Option`, are in chapter 9 of `IMPLEMENTATION.md`.

## What to keep in mind when reading this

- **The author of the compiler ported the programs.** The steps of the calculation are the same, but the languages differ, so they do not match word for word. Optimizations were added while looking at these programs. For unknown programs it is safer to expect a smaller difference.
- CMOC carries out calculations that do nothing, such as `& 0xffff`. The original C source has these, which puts CMOC at a slight disadvantage.
- The instruction counts of kr16 are the published ones. The published assembly was assembled with our own assembler and run in rs6809, and it was checked that the answers are the same and the counts differ by 16 at most. Those that need the compiler's own library were not run (`-` in the table).
- gcc's crc16 has been turned into a lookup in a 512-byte table; it is faster than ku but takes 617 bytes (ku takes 50).
- LLVM's mul16 has had its loop replaced by a formula for the answer.
- All cycles other than "The race on the board" are those of rs6809. The board's cpu09p is not the same cycle for cycle, so the ratios may differ there.

## What could not be compared

- **fixmul with gcc**: the published measurement does not include the library's multiplication, so there is no value (only the size, 89 bytes, is published). ku takes 4,903 cycles, CMOC 15,096, vbcc 44,611.
- **Cycles of C3 and LLVM**: all of C3 and 9 programs of LLVM need their own libraries and cannot be run here.
- **Microware C, the latest CMOC**: there are no published measurements of the same programs. Newer versions of CMOC are slightly faster than 0.1.67.
- **Time and memory needed to compile**: the figures of the Rust version say nothing about the board.

## Checking that it is right

- The 12 programs were compared with the results of reference calculations written separately (3 settings of optimization).
- 1,300 random programs were compared with the results of a simple interpreter, and all agreed (3 settings, 3 inputs each). After inlining was added, about 2,000, including the other random tests, were compared again with 5 settings, with and without inlining.
- **That interpreter starts from the intermediate representation, so it could not find mistakes made before it.** In fact, when structs passed by value were used in the condition of an `if` or `while` or in nested calls, the place or the order of the copies was wrong. This was fixed, and a random test that compares with results calculated directly in Rust (`tests/order.rs`) was added; 900 programs agreed. The comparison programs do not pass structs by value, so the figures above do not change.
- Random tests of the same kind were done for closures (1,350 programs) and 32-bit integers (2,000), and all agreed. The checks on owned values were tested with about 90 programs, right and wrong.

## Sources

- The 11 game kernels: bench of rogerboesch/vectreC
- The 12 programs and their assembly: llvm-1.1.0 of DrPitre/6809-c-benchmarks (measured 2026-12-03)
- rs6809: 74b1c25
