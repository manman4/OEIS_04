# A403114：検証・証明・短縮のマップ

[English（主文書）](403114_verification.md)

[計算方法（English）](403114_method.md)・[日本語](403114_method_ja.md)・[Leanの詳細](A403114Lean/README.md)をつなぐ索引である。将来コードや証明を整理しても、元の経路と、省略できた処理、その根拠を追えるようにする。この文書自体は証明や証明書の代わりではない。

## 読み方と基準版

- **L：Lean**。定義からの数学的な接続・同値・不等式をカーネルで検証したもの。
- **P：通常プログラム**。具体的な有限入力の計数・照合・証明書検査を決定的に実行したもの。C/C++やPython実装全体を形式検証したという意味ではない。
- **E：外部の前提**。完全なカタログの網羅性など、出典に依存するもの。件数・ハッシュ・個別グラフの妥当性検査だけでは網羅性の証明にならない。

完了基準は「数値計算は通常のプログラムで検証し、数学的な計算根拠をLeanで証明する」。この基準での計算方法の証明は完了している。全数値のLean内での再計算や、実装全体の形式検証は必須にしない。以下のPの結果がLの定理の引数として残ることと、Pの検査が未実施であることを混同しない。

基準となるコード・証明は公開リポジトリのコミット `46b25de0d9f3d165cbc84015b46de40ed21e1c93`、本マップ作成直前の文書を含む版は `3c2d307f1f67454611147e2ba0e65baad6a64a17` で特定する。[基準版のフォルダー](https://github.com/manman4/OEIS_04/tree/3c2d307f1f67454611147e2ba0e65baad6a64a17/403/403114)から旧ファイルを参照できる。将来の整理ではこの識別子を消さず、新しい版と変更点を追記する。

[20頂点の証拠一式](A403114Lean/data/twenty/README.md)に、記録済みハッシュと一致するCNF2本と、新しく生成・検査したLRAT2本を保存した。証明書は過去の原本を発見したものとはせず、新しい検証実行として由来とハッシュを記録する。

## 1. 定義から28項への証明マップ

下図の合流点は、入ってくる根拠を組み合わせて使う。具体的な外部前提は次の表と最終定理の引数に明示する。

```mermaid
flowchart TD
  D["L: 余彩色数と a(n) の定義"] --> R["L: クラスの追加・除去、単調性、Ramsey上界"]
  D --> B["L: 下界の実例と二重計数"]
  D --> L8["L: 8頂点の有限CNF証明をカーネル検査"]
  L8 --> U12["12頂点の上界4"]
  R --> U12
  E12["E: 12頂点カタログの網羅性"] --> U12
  P12["P: 全1449166グラフの分割検査"] --> U12
  U12 --> U20["20頂点の上界6"]
  R --> M20["L: 20頂点から2ケースの交差辺モデル・CNFへ帰着"]
  U12 --> M20
  E16["E: 16頂点カタログの網羅性"] --> M20
  M20 --> U20
  P20["P: 実CNFの照合とLRAT証明書検査"] --> U20
  B --> F["a(1) から a(28) の確定値"]
  R --> F
  U12 --> F
  U20 --> F
```

| 接続 | 元になる定義・証明 | 使う根拠と結論 |
| --- | --- | --- |
| D：定義 | [Definitions.lean](A403114Lean/A403114Lean/Definitions.lean) | 同質な部分への分割の最少数と、全グラフでの最大値を定義する。 |
| R：伝播 | [ColorClasses.lean](A403114Lean/A403114Lean/ColorClasses.lean)、[Monotonicity.lean](A403114Lean/A403114Lean/Monotonicity.lean)、[Ramsey.lean](A403114Lean/A403114Lean/Ramsey.lean)、[Propagation.lean](A403114Lean/A403114Lean/Propagation.lean) | 同質集合を1組として取り除く上界、誘導部分グラフによる下界、Ramsey上界6・20を使う。 |
| B：下界 | [PaleyWitnesses.lean](A403114Lean/A403114Lean/PaleyWitnesses.lean)、[PartialProduct.lean](A403114Lean/A403114Lean/PartialProduct.lean)、[CycleProduct.lean](A403114Lean/A403114Lean/CycleProduct.lean) | 記載した28項に必要な下界を、具体的なグラフ・被覆・二重計数から得る。 |
| L8：8頂点 | [EightUpperBound.lean](A403114Lean/A403114Lean/EightUpperBound.lean)、[再生成手順](A403114Lean/README.md#8頂点の有限証明の再生成) | 28辺ビットの全グラフを有限被覆条件へ帰着する。140変数・1372節のCNFの必要な10,311段階を通常のLean論理へ変換し、カーネルで検証した。 |
| U12：12頂点 | [TwelveReduction.lean](A403114Lean/A403114Lean/TwelveReduction.lean)、[CatalogueBridge.lean](A403114Lean/A403114Lean/CatalogueBridge.lean) | 同質4点がある場合は8頂点へ帰着。ない場合は完全カタログとPの全件分割検査を使う。 |
| M20・U20：20頂点 | [TwentyReduction.lean](A403114Lean/A403114Lean/TwentyReduction.lean)、[CrossEdgeModel.lean](A403114Lean/A403114Lean/CrossEdgeModel.lean)、[CachedTwentyInput.lean](A403114Lean/A403114Lean/CachedTwentyInput.lean) | 反例を先頭の4点クリークと後ろの16点へ正規化する。後ろのカタログは2グラフで、64本の交差辺だけを未知にする。条件をCNFへ移し、Pの照合・充足不能検査と接続する。 |
| F：28項 | [EightUpperBound.lean](A403114Lean/A403114Lean/EightUpperBound.lean)、[ReportedValues.lean](A403114Lean/A403114Lean/ReportedValues.lean) | `first_twenty_eight_of_upper_twelve_and_twenty` が12・20頂点の上界を受け、証明済みの下界と伝播から全28項を導く。 |

現行の外部入力の入口は `first_twenty_eight_of_lexicographic_cached_input` であり、次を受け取る。

1. 12頂点の上界4。
2. 明示した後ろ16頂点の2グラフについてのカタログの網羅性。
3. 内部生成したCNFと実入力が一致するという検査結果。
4. 実入力CNFの充足不能。

フラグ列の網羅性・重複なし・番号付けは内部で証明済みなので、外部のフラグ列や「個数873」を追加の仮定として渡す必要はない。ただし具体的な937変数・108965節の入力との接続は、Pの検査で確認したものとして記録する。1〜11は外部の数値的前提なしのLean証明があり、全28項をLeanだけで確定したという主張とは分ける。

## 2. アルゴリズムの短縮マップ

この図は値や意味を保存する変更を表す。図のすべてを直列に通る実装ではない。

```mermaid
flowchart LR
  G["参照: 全ラベル付きグラフ"] --> S1["S1: 次数順のグラフだけ"]
  DP["参照: 全ての同質な組を試すDP"] --> S2["S2: 下界到達で途中停止"]
  C["参照: 全変数・全条件のCNF仕様"] --> S4["S4: 不可能なフラグを省略"]
  S4 --> O["順序付き対を含む節生成"]
  O --> S6["S6・S7: 対の逆順・空ブロックを省く旧経路"]
  O --> S8["S5・S8: 内部番号付け・キャッシュ版の現行経路"]
  Q["参照: 節を両方向に照合"] --> S9["S9: 整列・重複除去で照合"]
```

| ID | 省略・置換した処理 | 保存するものと根拠 | 残す元の参照版・証拠 |
| --- | --- | --- | --- |
| S1 | 全グラフへDPを適用する代わりに、次数順のグラフに限定する。 | **最大値**。`exists_degree_ordered_copy` と `a_eq_sup_degree_ordered_partitionDP`。各 `k ≤ n` で、k頂点の誘導部分グラフにわたる最大値が `a k` に等しいことは `a_le_iff_degree_ordered_induced_partitionDP` で示す。同次数の順序は自由で、同型類ごとに一意の代表を選ぶとは主張しない。 | [Enumeration.lean](A403114Lean/A403114Lean/Enumeration.lean) と [DegreeOrder.lean](A403114Lean/A403114Lean/DegreeOrder.lean)。 |
| S2 | DPの全候補を最後まで走査せず、証明済み下界に達したら停止する。 | **各状態の値**。`partitionDPEarlyStop_eq_partitionDP`。正の同質集合サイズ上界は誘導部分グラフにも有効である。 | [SubsetDP.lean](A403114Lean/A403114Lean/SubsetDP.lean) と [EarlyStopDP.lean](A403114Lean/A403114Lean/EarlyStopDP.lean)。 |
| S3 | 全28頂点グラフを直接列挙せず、小さい上界・実例と伝播を使う。C版の実行時には12・20頂点の証明を再実行しない。 | **上下界の一致による確定値**。上のU12・U20・F。実行が速くなっても、再利用した補題とE/Pへの依存は消えない。 | C/C++両実装、U12・U20の帰着、カタログと元のCNF・証明書・検査記録。 |
| S4 | 固定辺から同質になれない4点集合のフラグを省く。 | **充足可能性**。`reducedTwentyCNF_equisatisfiable`。元のCNFと変数数・節リストが同一という主張ではない。 | [TwentyCNF.lean](A403114Lean/A403114Lean/TwentyCNF.lean) と [ReducedTwentyCNF.lean](A403114Lean/A403114Lean/ReducedTwentyCNF.lean)。 |
| S5 | 外部から完全なフラグ列と任意の番号付けを渡す代わりに、内部で完全な列と番号付けを構成する。 | **網羅性・重複なし・番号付けの全単射**。`mem_executableFlagList`、`nodup_executableFlagList`、`mem_lexicographicFlagList`。外部リスト検査は現行入口では不要。 | [SequentialNumbering.lean](A403114Lean/A403114Lean/SequentialNumbering.lean)、[SuppliedFlags.lean](A403114Lean/A403114Lean/SuppliedFlags.lean)、[ExecutableFlags.lean](A403114Lean/A403114Lean/ExecutableFlags.lean)。 |
| S6 | 互いに素な対の両向きを生成する代わりに一方だけ残す。 | **CNFの意味・充足可能性**。`forwardReducedClauses_iff`。節の順序・個数・ファイルのバイト列は一致しなくてよい。 | [ExecutableBlocks.lean](A403114Lean/A403114Lean/ExecutableBlocks.lean) と [PairOrientation.lean](A403114Lean/A403114Lean/PairOrientation.lean)。 |
| S7 | 固定辺のため同質になれない5点集合の空ブロックを省く。 | **平坦化後の節リストの完全一致**。`prunedNumberedClauses_eq`。空のブロックを省くのであって、充足不能を表す空の節を消すのではない。 | [PairOrientation.lean](A403114Lean/A403114Lean/PairOrientation.lean) と [ActiveFiveBlocks.lean](A403114Lean/A403114Lean/ActiveFiveBlocks.lean)。 |
| S8 | フラグの変数番号を繰り返し求めず、保持して再利用する。 | **同じ参照ブロック列に対する節リストの完全一致**。`cachedNumberedClauses_eq`。現行のキャッシュ版は順序付き対の両向きを含み、S6・S7を必ず通る実装ではない。 | [CachedTwentyInput.lean](A403114Lean/A403114Lean/CachedTwentyInput.lean) の `suppliedAllBlocks` と通常の `numberedClauseList`。 |
| S9 | 節のリテラル集合を両方向に探索する代わりに、符号付きの単射キーで整列・重複除去して比較する。 | **Boolean検査結果**。`sortedCnfMatchesB_eq`。`eraseReps_eq_destutter` で末尾再帰の重複除去も参照版へ接続する。空の節は保存する。 | [InputCheck.lean](A403114Lean/A403114Lean/InputCheck.lean) と [SortedInputCheck.lean](A403114Lean/A403114Lean/SortedInputCheck.lean)。 |
| S10 | 具体的な873件・937変数・実CNF一致をLean内で高価に再計算する代わりに、通常プログラムで厳密に検証する。 | **確認済みの有限入力と数学的な接続**。指定した完了基準による役割分担であり、Python実装全体の形式検証やLean証明項との同一性ではない。 | 二通りの計数器、Leanの節生成器、厳密比較器、実入力、Pの実行結果とLの接続定理。 |
| S11 | 25頂点の積グラフの全頂点部分集合DPを省き、二重計数と具体的な8組分割を使う。 | **その実例の余彩色数8**。`cycleProduct_cochromaticNumber`。下界の計数と上界の分割を別に確認する。 | [CycleProduct.lean](A403114Lean/A403114Lean/CycleProduct.lean)、[Counting.lean](A403114Lean/A403114Lean/Counting.lean)、C版の `product_lower` と分割データ。 |

### 同じ結論に至る別経路と実例

- **C版**：[403114_01.c](403114_01.c)。全ラベル付きグラフの小範囲列挙、Paleyグラフの全誘導部分グラフDP、21頂点の固定実例、積グラフの二重計数を使う。12・20頂点の上界は検証済みの補題として再利用する。
- **C++版**：[403114_01.cpp](403114_01.cpp)。nautyでRamseyグラフを生成・同型整理し、拡張探索で上界を調べる。固定実例は二つの分割探索法で確認する。これは別の実装経路で、C++実装やnautyをLeanで形式検証したことにはならない。
- **21頂点の実例**：C版の隣接マスク、C++版のPaleyグラフ拡張、Leanの `partialProduct` を混同しない。C版とC++版のラベル付き隣接表は一致せず、Leanの積グラフの部分グラフとも同じデータではない。今回、C版は108辺、Leanの部分積グラフは105辺と照合した。同じ下界7を示すため、同じグラフである必要はない。
- **25頂点の実例**：C版とLeanは積グラフを使い、C++版は巡回表現を使う。C版の番号を `u=5b+x` とすると、C++版への対応は `5x+b` である。この対応について今回25×25組の隣接関係を通常プログラムで比較し、一致した。これはC/C++ソースの対応全体をLeanで証明したという意味ではない。

旧入口を現在の呼出しで使わないことと、旧モジュールが証明の基礎として不要になったことは別である。キャッシュ・整列版は、元の単純な参照版との等式や同値を使って証明している。見かけの入口が短くなったという理由だけで、参照版やその依存先を捨てない。

## 3. 実施した検証と、保証する範囲

以下は過去の確認結果を引き継ぐ記録である。本文整理のたびに重い探索を再実行する手順ではない。

| 検査ID | 実施した確認 | 確認結果・限界 | 原資料・再現先 |
| --- | --- | --- | --- |
| V1 | C版の厳格ビルド、Clang静的解析、UBSan、integer sanitizer。 | 通過した記録がある。ASanはランタイム初期化で失敗し、通過には数えない。実装全体の形式保証ではない。 | [計算方法の検査範囲](403114_method_ja.md#安全性と検査範囲)。 |
| V2 | 1〜5頂点の全1099ラベル付きグラフについて、CのDPと独立な集合分割探索を比較した。 | 各グラフの値が一致。極値の数列だけの照合ではない。有限範囲の検査を一般の数学的証明の代わりにはしない。 | [計算方法](403114_method_ja.md#安全性と検査範囲)。独立オラクルの実行記録は同節の記録を参照し、現行公開フォルダーに専用オラクルは同梱していない。 |
| V3 | C版の1〜28の上下界一致、通常／直接モード、範囲外・不正引数、出力先を確認した。 | 確定値だけを出力する。二つの上界補題はこの実行で再検証していない。 | [C版の説明](403114_method_ja.md#c版)。 |
| V4 | 12頂点の全1,449,166カタロググラフを、同質3点集合4組へ分割できるか検査した。 | 全件成功。カタログそのものの網羅性はEとして残る。 | [12頂点の上界](403114_method_ja.md#12頂点の上界4)。元カタログと全件検査器はこの公開フォルダーには同梱していない。 |
| V5 | 20頂点の2ケースのCNFを独立に再構成して照合し、LRATを `cake_lpr` で検査した。 | 両ケース充足不能。`UNKNOWN`・時間切れを成功としない。 | [20頂点の上界](403114_method_ja.md#20頂点の上界6)。原CNFと新しく検査したLRATは[証拠一式](A403114Lean/data/twenty/README.md)に保存した。 |
| V6 | graph6の2行の隣接関係を二通りのビット位置計算で照合し、Leanでも復号と既存グラフの一致を証明した。 | 16頂点、ヘッダーなし・改行を除いた1行の範囲。ファイルI/O・SHA-256・カタログの網羅性の形式化ではない。 | [RearGraph6.lean](A403114Lean/A403114Lean/RearGraph6.lean)、[README](A403114Lean/README.md#16頂点の具体的な隣接データ)。 |
| V7 | フラグ数を全4点集合列挙と先頭頂点数による場合分けで計数した。 | 両ケースとも873、合計937変数。既知の873は計数後の照合にだけ使う。 | [check_rear_flag_counts.py](A403114Lean/check_rear_flag_counts.py)。 |
| V8 | 通常実行のLean生成器の213489節を実CNFの108965節と整数の節集合で比較した。 | 両ケースで108965種類の節が完全一致。具体的な成功のLean証明項ではない。 | [export_twenty_cnf.lean](A403114Lean/export_twenty_cnf.lean)、[check_twenty_cnf.py](A403114Lean/check_twenty_cnf.py)、[出力記録](A403114Lean/README.md)。 |
| V9 | Lean全体ビルドと353定理の公理依存を検査した。 | 最後の証明追加後に3179ジョブ成功、警告0。公理依存は `propext`・`Classical.choice`・`Quot.sound` の範囲で、独自公理・未証明穴を含まない。将来の変更後にはその版で再確認する。 | [AxiomAudit.lean](A403114Lean/A403114Lean/AxiomAudit.lean)、固定した依存と基準版。 |
| V10 | 文書精査時に4生成スクリプトを隔離コピーで実行し、50個のLean生成ファイルを比較した。 | 現行ファイルとバイト単位で一致。元ファイルは変更していない。 | [再生成手順](A403114Lean/README.md#8頂点の有限証明の再生成)。 |

大半は過去の確認結果を引き継いだ記録である。証拠一式の準備では、LRAT2本を新しく生成・検査し、付属のCNF生成器が過去の入力とバイト単位で一致すること、6頂点の類似問題の全16384割り当てとCLIのファイル保護を確認した。V8の高価なLean出力比較は、入力ハッシュとLeanソースが同じなので既存結果を再利用した。上記21・25頂点のデータ照合は余彩色数の再計算ではない。

## 4. 残す原本・派生物と識別子

**「検査済み」と「検査に使った原本が同梱されている」は別である。** ハッシュや成功記録だけから、元の証明書の内容は復元できない。

| 保存対象 | 識別子・状態 | 整理するときの扱い |
| --- | --- | --- |
| 参照仕様・短縮版・生成器・C/C++コード | 上記の基準コミット、各ファイルへのリンク。 | 原版と短縮版を両方保持する。移動時は旧版のGit参照と対応表を残す。 |
| 8頂点CNF | [eight.cnf](A403114Lean/data/eight.cnf)、16,654バイト、140変数・1372節。SHA-256 `de348272ae79d7cb3bda2f64716f0ffdc8c105e7f84f244e7a4c739ce809430f`。 | 原CNFと、それから生成したLean証明を保持する。 |
| 8頂点の必要段階に限定したLRAT | [eight.lrat](A403114Lean/data/eight.lrat)、981,818バイト。SHA-256 `9e7ccfd39f0af373cbb488da9fa35fe44f6e8ee46a12110ea662c6a3b6bfbd85`。 | 同梱されているのは必要段階に限定した版。ソルバーの未削減LRATとは区別し、未削減の原版は非同梱で、この公開フォルダーだけでは所在を確認できない。別保管先で確認できた原版も整理の際に削除しない。 |
| 12頂点のカタログgzip | SHA-256 `4cc7e477d544808d260c61422fe7017dd57d683ac7cc56262dbe991f8463e18f`。この公開フォルダーには非同梱。 | 原版のカタログ、全件検査器、検査結果を一組で保持する。件数だけでは不足する。 |
| 16頂点のカタログ原ファイル | 44バイト、SHA-256 `b9a7c89cf999d64c976c877891d06f828ce2e846f5ddfa72bb402f2ddd57b927`。[r44_16.g6](A403114Lean/data/twenty/r44_16.g6)を同梱した。2行の文字列と隣接表もLeanソース中に残す。 | 原バイト列、由来、復号後のデータを区別して保持する。再構成したファイルはハッシュと元の取得記録を照合する。 |
| 20頂点ケース0の実CNF | 937変数・108965節。SHA-256 `5b8c5aec81f66a69dfef658de950242d47d7d3a57ec688af6f4cf0fbed1f84f7`。[case0.cnf](A403114Lean/data/twenty/case0.cnf)を同梱。 | 証明書が参照する元の番号付け・節列を保持する。集合比較用の正規化データで置き換えない。 |
| 20頂点ケース1の実CNF | 937変数・108965節。SHA-256 `7e7b6033807ab0d1535d8cbd50c0fe7c05f25a05cb021238a3660e52622c8e6b`。[case1.cnf](A403114Lean/data/twenty/case1.cnf)を同梱。 | ケース0と混同せず、同じ保存規則を適用する。 |
| 新しく生成した20頂点のLRATと検査記録 | [case0.lrat](A403114Lean/data/twenty/case0.lrat)、[case1.lrat](A403114Lean/data/twenty/case1.lrat)、[メタデータ](A403114Lean/data/twenty/verification.json)、[ハッシュ一覧](A403114Lean/data/twenty/SHA256SUMS)を同梱。 | 両方とも検査成功。調べた作業領域では過去のLRAT原本を発見できなかったため、新しい実行を過去の原本とは記載しない。今回の証明書を対応する入力と組にして保持する。 |
| 213489節のLean生成結果 | Pで実CNFと節集合が一致した派生物。 | 重複のある派生物であり、108965節の原CNFや元のLRATを置き換えるものではない。 |

20頂点の証拠は同梱したため、インストール済みのcake_lprを使えば新たなSAT探索なしに再検査できる。12頂点の完全カタログ・全件検査器と、過去の未削減8頂点LRATは引き続き非同梱である。検証済みという記録と配布状況を区別し、今回の準備でも既存の原本は削除していない。

## 5. 再検証するときの入口

軽い検査と重い再計算を分け、変更した層に必要なものを選ぶ。文書だけを変更したときに、全探索やSATを再実行する必要はない。

| 変更・確認したい層 | 検査の入口 | 必要な追加物 |
| --- | --- | --- |
| Leanの定義・証明・接続 | `A403114Lean` で `lake build`、`lake env lean A403114Lean/AxiomAudit.lean`。 | 固定版のLean・Mathlib。初回の取得条件はREADME参照。 |
| 具体的な873件の計数 | `A403114Lean` で `python3 -B check_rear_flag_counts.py`。 | 同梱の隣接表。外部カタログのダウンロードは不要。 |
| 実CNFとLean生成器の一致 | `A403114Lean` で `python3 -B check_twenty_cnf.py data/twenty/case0.cnf data/twenty/case1.cnf --timeout 180`。 | 上記ハッシュに対応する二つのCNF。先に必要なLeanモジュールをビルドする。 |
| 元のCNFバイト列の再現 | `python3 -B generate_twenty_cnf.py --check data/twenty`。 | 同梱のgraph6原データ。 |
| 独立な符号化・CLI検査 | `python3 -B test_generate_twenty_cnf.py`。 | Python標準ライブラリ。ソルバー不要。 |
| 証明書自体の再確認 | [証拠一式の手順](A403114Lean/data/twenty/README.md)で、同梱のCNFとLRATを組にして検査する。 | インストール済みのcake_lpr。新たなSAT探索は不要。 |
| 8頂点の生成スクリプトとの一致 | 隔離コピーでREADMEの4生成スクリプトを実行し、差分を比較する。 | 同梱のCNF・LRAT。生成器はファイルを書き換えるので原本直下では実行しない。 |
| C版・C++版の出力 | [それぞれの実行方法](403114_method_ja.md)を使う。 | C++版だけnautyが必要。既知値の入力を計算根拠にしない。 |

## 6. 将来の整理で更新すること

整理はファイル削除を前提としない。少なくとも次を満たして、元の経路と短縮した経路を両方たどれる状態にする。

- 各S番号について、短縮前・短縮後のファイル／定理名、変更前後の版、保存する性質を残す。節リストの等式、充足可能性、Boolean値、最終的な極値は別の保証である。
- 新しい短縮では、使わなくなった前提と、引き続き必要な前提を明示する。入口の引数から消えたことだけで、元の補題やimportが不要と判断しない。
- 入力の番号付け・節の順序や個数を変えたら、元のLRATを無条件で流用しない。元CNFを残し、新生成物との対応と必要な証明書検査を確認する。
- 性能を比較するときは同じ入力・対象範囲・環境条件を記録する。旧版の未完了な実験は、完了済みの比較結果に混ぜない。
- 基準版を実際に取り出せるGit履歴または別の原版保存物を保持する。コミットIDやハッシュだけを控えて元ファイルを失うことは、原本保存の代わりにはならない。
- 再検証が一時領域を使う場合も、採用した原入力・原証明書・検査結果は片付ける前に保存する。再生成可能な比較用JSON等の派生物とは区別する。
- 原データの欠落が分かった場合はその事実を明記する。再生成や新たなSAT実行は新しい記録として保存し、元の実行物が残っていたかのように記載しない。

この表のS番号を変更記録から参照すれば、「元の何を残したまま、どの処理をどの保証で省けたか」を追跡できる。
