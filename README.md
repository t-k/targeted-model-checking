# Targeted Model Checking

Cの検査を繰り返すための実験的なCLIです。CBMCで記号実行し、CaDiCaLでSATを解きます。結果を再利用できる範囲は、前処理済み入力、SATの節集合、PALで証明した関数の3種類です。

## 試す

macOS arm64、CBMC 6.11.0、CaDiCaL 3.1.0、OpenSSLのlibcrypto、C11、C++17で確認しました。MakefileのPREFIXは既定で/opt/homebrewです。macOS用の起動スクリプトは標準Clangを優先します。

```sh
PATH="/usr/bin:/opt/homebrew/bin:$PATH" make -j3
./tmc examples/demo.c low_bit average
./tmc examples/demo.c low_bit average
./tmc examples/demo.c overflow
```

最初の2回は成功します。3回目は符号なし整数の最大値に1を足すと0になる反例を表示し、終了値10を返します。

```text
./tmc [--full] [--pal MODULE.c] [--unwind N] FILE.c [FUNCTION ...]
```

- 入口は省略時にmain、展開上限は既定で8です。入口ごとに独立して検査します。対象の.cファイルは1つで、ヘッダは前処理で取り込みます。CBMCの任意オプションの転送には対応していません。
- PASSは今回の成功、HITは以前の成功、FAILは反例または展開上限不足です。終了値は全件成功で0、1件以上の違反で10、入力やツールのエラーで2です。展開不足はトレースのunwinding assertionで識別できます。入力の仮定が矛盾する場合や検査対象の性質がない場合もCBMCの成功判定に従います。
- --fullは結果と証明のキャッシュを使わず、元の関数本体とCBMC内蔵ソルバーで検査します。検証の前提と展開上限はそのままです。

## 省略の条件

1. CBMCで前処理した内容を一時ファイルに固定し、同じ内容をハッシュと検査に使います。入力、リンクする関数、入口、上限、実行ファイル群のSHA-256からキーを作ります。終了値0と成功表示を確認した結果だけを記録します。
2. 入力が変わるとCBMCで再び記号実行し、--slice-formulaで不要な制約を削ります。外部SATソルバーの窓口で、直近の充足不能なCNFを同じファイル・入口から検索します。完全一致ならそのまま、違う場合は旧式の全節が新式にもある場合にだけUNSATを返します。節の追加と並べ替えは許します。変数番号やリテラル順の違いは原則として再計算になります。SATのときはCaDiCaLのモデルをCBMCに返し、トレースを生成します。
3. 旧式の充足不能性が節の追加で保存されることをproof/Reuse.fstで示し、バイト比較を行うsrc/reuse.cの契約をPALからPulseへ翻訳してF*で検証します。C++側の集合構築、プロセス制御、ファイル操作やソルバー自体の正しさは仮定します。

## PALの関数を共有する

追加でpal、F*、Pulse、Z3を用意してください。PAL_ROOTの既定値は$HOME/.local/share/toolchains/palで、test/include/pal.hとpulse/を参照します。

```sh
./tmc --pal examples/scale.c examples/caller.c correct
./tmc --pal examples/scale.c examples/caller.c incorrect
./tmc --full --pal examples/scale.c examples/caller.c correct
```

初回はPALの生成した事後条件をF*で検証し、CBMCにも32ビットの全入力で本体と要約の等価性を確認させます。成功後にだけ、呼び出し側には事後条件の式を返す関数をリンクします。PROVEDは新規証明、PAL HITは証明の再利用です。要約が同じまま実装が変わった場合は関数の証明を取り直し、呼び出し側の結果は再利用できます。

受け付けるモジュールはexamples/scale.cと同じ書式に限定しています。改行はLFで末尾にも必要です。関数名はtmc_に続けて英小文字から始まる英小文字・数字・下線を使います。引数はuint32_t xだけです。式はx、10進の符号なし定数、括弧、+、*、&、|、^だけを許します。ローカルのpal.h、事前条件、ポインタ、ループ、外部呼び出しは拒否します。生成物の形式が異なるPALも拒否することがあります。

## 信頼境界と運用

.tmc/はローカルの信頼できる作業ディレクトリでのみ使ってください。チェックサムは偶発的な破損を検出します。第三者による書き換えには耐えません。CNFにはソース由来の情報が含まれます。書き込みは一時ファイルからのrenameで公開します。自動削除はありません。使用中のジョブがないときに.tmc/を退避または削除すれば再計算できます。

ツールや依存ライブラリは実行中に変更しないでください。PALのキーにはモジュール、証明スクリプト、PALヘッダ、Pulseディレクトリ、F*の起動ファイルと版、CBMCなどを含めます。動的ライブラリ、Z3、ラッパーの背後の実体を含む実行環境全体は固定していません。環境を入れ替えた際はキャッシュを作り直してください。

## 検証

```sh
make test
make proof
make sanitize
make mutation
make bench
```

testとbenchにはPython 3、testにはpictとpict-check、proofにはJavaとtla2tools、PAL関連のツールが必要です。mutationはtmtcとtmfstarを使います。TMFSTARで実行ファイルを指定できます。macOSでSwiftのラッパーがClangを遮る場合は、Javaのディレクトリを残してPATHを設定します。

```sh
PATH="$(dirname "$(command -v java)"):/usr/bin:/opt/homebrew/bin:$PATH" make test proof bench
```

tests/bench.pyは符号なし乗算の分配則と下位ビットの2入口を検査します。部分変更では下位ビットのマスクを1から3へ変え、両方式でその入口だけが失敗することを確認します。直接実行も差分実行も入口は逐次処理し、時間にはプロセス起動と前処理を含めます。

| 5回の実時間の中央値 | CBMC直接実行 | tmc |
|---|---:|---:|
| 初回 | 264.5ms | 266.4ms |
| 無変更 | 264.5ms | 29.8ms |
| 片方を変更 | 265.1ms | 54.5ms |

macOS arm64での小規模な合成例です。PAL初回証明はこの表に含みません。軽い検査、記号実行の比率が高い検査、節の並びや番号が大きく変わる編集では追加費用が上回り得ます。一般のCに対する関数単位の変更影響解析、ループ不変条件の推論、区間解析、増分SMTは未実装です。
