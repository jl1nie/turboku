NetBSD/m68k で動く ku コンパイラを実機で試す一式
================================================

できること
  1. 小さいプログラムから順に、このコンパイラで訳して、PC(QEMU)で作った物と1バイトも違わないかを見ます。
  2. 訳す時間と、できたプログラムが動く時間を測ります。
  3. 最後に、コンパイラが自分自身を訳します。同じ物ができれば合格です。

  PCでは QEMU の 68020、68030、68040 で確かめました。実機(Nano)ではまだ動かしていません。
  浮動小数点の命令は使っていません。

要る物
  - NetBSD 1.6.2 の m68k。コマンドは sh、cat、cksum だけを使います。
  - ディスクの空き 6MB。メモリーは、1つの段が使うのは 0.5MB より少ないので、8MB の Nano で足りるはずです。

入れ方
  A. カードの中身を作り直す (nano68k のリポジトリーで、確かな方法)
     base.tgz と同じフォルダーに ku68k.tar.gz を置き、os/netbsd/nano68k/full-root.sh の
         spec > /tmp/spec
     の前に、次の1行を足してから build.sh を動かします。
         tar xzpf /sets/ku68k.tar.gz -C usr
     X の小さいカード(os/netbsd/xnano/root.sh)でも、同じ1行で入ります。そちらは makefs の大きさを
     -s 12m から -s 24m に変えます。
  B. tar のある NetBSD が動いていて、ファイルを送る手段がある時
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
  1秒に動く命令の数は、まだ測っていません。hello の user の秒で上の数を割ると出るので、残りにかかる
  時間はそこから見積もれます。自己翻訳は、reversi の約50倍です。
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
