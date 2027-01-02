NetBSD/m68k で動く ku コンパイラを実機で試す一式
================================================

できること
  1. 小さいプログラムから順に、このコンパイラで訳して、PC(QEMU)で作った物と1バイトも違わないかを見ます。
  2. 訳す時間と、できたプログラムが動く時間を測ります。
  3. 最後に、コンパイラが自分自身を訳します。同じ物ができれば合格です。

  PCでは QEMU の 68020、68030、68040 で確かめました。
  実機(Tang Nano 20K、20.25MHz)では、2027年1月2日に self が通りました。9つの段が全部PCの物と同じで、
  全体で602秒です。small、race、big を実機で動かした記録は、まだありません。
  浮動小数点の命令は使っていません。

要る物
  - NetBSD 1.6.2 の m68k。コマンドは sh、cat、cksum だけを使います。
  - ディスクの空き 6MB と、ファイルを300個ほど作れる空き(inode)。足りないと cannot open a file で止まります。
  - メモリーは、1つの段が使うのは 0.5MB より少ないので、8MB の Nano で足りました。

入れ方
  A. デスクトップ付きのカードを作る (nano68k のリポジトリー。実機で動いた方法)
     docs/os/desktop.md の Build のとおりに、os/netbsd/xnano/card-ku.sh にこのフォルダーの
     ku68k.tar.gz を渡します。/usr/ku68k に入ります。
  B. 自分のカードに足す
     カードの中身を作るスクリプトの  spec > /tmp/spec  の前に、次の1行を足します。
         tar xzpf ku68k.tar.gz の場所 -C usr
  C. tar のある NetBSD が動いていて、ファイルを送る手段がある時
         cd /usr; tar xzpf ku68k.tar.gz の場所

試し方
     cd /usr/ku68k
     sh try.sh small        まずこれだけ。hello を訳して動かします
     sh try.sh race         6本のプログラムを訳して動かします
     sh try.sh big          reversi と tku を訳します
     sh try.sh self         コンパイラの9つの段を、自分で訳します
  1人用(single user)で起動した時は、先に  mount -u /  が要ります。スワップを足すなら  swapctl -A  です。
  全体の時間も測るなら、こうします。
     ./tm /bin/sh try.sh self
  A のカードなら、端末で  kubench small  のように打つだけで、全体の時間も出ます。race、big、self も同じです。
  (デスクトップのメニューから始められるのは small と self です)

見る所
  - 「ok」なら、PCで作った物と同じです。「OTHER」は違う物、「FAILED」は訳せなかった物です。
  - 最後の行が「0 wrong」なら合格です。全部を通して動かした時の正しい出力は expected.txt にあります
    (時間の所は ... にしてあります)。
  - [real 秒 user 秒 sys 秒]: real は待った時間、user はプログラムの計算、sys は NetBSD の仕事の時間です。
  - 出た物は全部 log にも残ります。うまく行かない時は、log の中身を下さい。

  訳すのに動く命令の数 (QEMU で数えた物。NetBSD の中の仕事は入っていません)
     hello          600万        ku-list      1億0,400万
     reversi      2,400万        ku-borrow    1億5,800万
     tku        1億5,000万       ku-tree      1億9,100万
     ku-elf       3,100万        ku-code      2億0,000万
     ku           4,200万        ku-decl      2億2,300万
     ku-lex       7,100万        ku-parse     2億3,200万
     コンパイラの9つの段を全部で 約12億5,000万
  Nano では、計算の時間1秒に約260万の命令が動き、全体の時間はその約1.2倍でした(self で測った物)。
  ここから見積もると、訳すのに hello は約3秒、reversi は約11秒、tku は約1分10秒です。
  比べる物: 同じ Tang Nano 20K の6809(FUZIX)では、tku を -O0 で訳すのに 1分12秒でした(2026年12月。
  コンパイラは今より前の版で、今の物より仕事が少ない時の数字です)。

自分で書いた物を訳す
     ./ku -L . -o out/name name.ku        訳す
     ./out/name                           動かす
  遊べる物: ex/reversi.ku (./out/reversi)

中身
  ku ku-*    コンパイラ (ku が残りの段を順に動かします。自分で自分を訳した物です)
  lib parts  ライブラリと、アセンブリ言語の部品
  self       コンパイラのソース
  tku ex     試しに訳すプログラム
  tm         時間を測る道具 (ex/tm.ku。これも ku で書いてあります)
  sums       正しい物の cksum
