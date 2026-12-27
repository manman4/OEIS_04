# A404152Lean

[404152_01.cpp](../404152_01.cpp) の数学的な帰着を Lean 4 で検証する。整数の有限集合から選ぶ。等和を比較する部分集合はどちらも非空で、互いに重なってもよい。

## 検証方法

このディレクトリで実行する。Lean と Mathlib は v4.27.0。

```sh
lake exe cache get \
  Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Algebra.Order.Field.Rat \
  Mathlib.Algebra.Order.Group.Abs \
  Mathlib.Algebra.Order.Ring.Int \
  Mathlib.Data.Finset.Max \
  Mathlib.Data.Finset.Sort \
  Mathlib.Data.Finset.Powerset \
  Mathlib.Data.Fintype.Basic \
  Mathlib.Data.Fintype.EquivFin \
  Mathlib.Data.Int.Interval \
  Mathlib.Data.Nat.Find \
  Mathlib.Data.Rat.Lemmas \
  Mathlib.Data.Set.Finite.Lattice \
  Mathlib.LinearAlgebra.Dimension.Constructions \
  Mathlib.LinearAlgebra.FiniteDimensional.Lemmas \
  Mathlib.LinearAlgebra.Pi \
  Mathlib.Tactic.Linarith \
  Mathlib.Tactic.Ring &&
lake build +A404152Lean.AxiomAudit
```

依存関係の準備後は `lake build` で証明をビルドできる。公理も確認する場合は `lake build +A404152Lean.AxiomAudit` を使う。

## 証明の範囲

- `Definitions` と `Scaling` で最大保証値、単調性、増分の上界、非零整数倍と符号反転、正の整数への帰着を扱う。
- `Small` で非零の3元集合における違反を分類し、6元集合から許容な3個を選べることを示す。
- `Upper` で対称な上界例への帰着、符号の正規化、奇数個の真部分集合での零和による枝刈りを示す。台の外の元を両辺に加えられる点が重要である。
- `Endpoints` の定理 `A404152Lean.eleven_terms` は外部計算の仮定なしに最初の11項を証明する。11元の上界例で絶対値を4個選ぶ5通りも Lean 内で検査する。
- `remaining_upper` は19、29、43元の3例に対する有限検査 `UpperChecks` を引数とする。各例の正の元は `p19`、`p29`、`p43` に明記した。
- `Direct` と `Combinations` は部分和ごとの濃度の照合と、添字順の組合せ列挙を扱う。`direct_has` はこの判定と許容な部分集合の存在との同値を示す。
- `Normalize`、`Insertion`、`Parity` で30元の反例を非零かつ共通因子のない29元に正規化する。正の10個と正の奇数9個に関する中間結果を仮定すると、選んだ正の15個の偶奇分布は (8,7)、(7,8)、(9,6) に限られる。
- `Clauses` で正の集合における違反を互いに素な両辺に帰着し、新しい元を含む条件だけを追加できることを示す。
- `Extension` と `Reach` は正の15個が代表の正整数倍だと分かった後の議論を扱う。許容な5個の和から追加範囲を導き、添字順の追加探索で29個まで拡張できることと、そのような集合の存在が同値であることを示す。
- `ExtensionScan` の `visit_limit` は、毎回偽を返す更新処理が全ての5元組を走査し、129を初期値とした最小値が `limit` に等しいことを示す。`Prefix.take` と `Prefix.skip` は、現在の集合と残り候補が交わらず、現在の集合に許容な6個がないことを保つ。`search29_iff` により、新点かどうかを毎回検査しない再帰にも `reaches_iff` が適用できる。

## 部分集合とビットマスク

- `Masks` はビット位置の集合と自然数の対応を扱う。ビット位置は0始まりで、錐の配列の添字だけは1を足す。`prev_max` は現在の部分マスクから1を引き、元のマスクとのビット積を取ると、次に小さい部分マスクになることを示す。`all_submasks` と `proper_submasks` は全体から始める場合と全体を飛ばす場合の列挙範囲を区別する。
- `MaskSums` と `MaskChecks` で、最大添字とそれ未満の部分マスクへの一意な分解、和と項数の更新、非空な部分集合だけを対象にする表の判定を示す。上界例の和の計算では最下位の1ビットを取り除く。
- `MaskUpper` の `cut_iff` は、正の相異なる値に対する奇数個の真部分集合の二分割検査を `OddCut` に結び付ける。`witness_iff` は先頭の符号を正に固定した偶数マスクでの検査と `UpperTest` の同値を示す。
- `StageMasks` は各段階の添字をビット位置に対応させる。`series_numbered` と `Numbered.added_iff` で、奇数の位置、追加した元の有無、奇数が1個だけの節を省く条件を確認する。

## 有理数の錐による探索

`A404152Lean.Cone` では、正の値を群ごとの隣接差で表す。錐は生成元の非負有理結合全体で、生成元の順序と重複は捨てている。

- `Cone`、`Cut`、`Support` の `cut_exact` と `minimal_exact` で、等式による切断と極小の台への制限が生成する集合を証明する。真に小さい台があるときだけ除く。
- `Signs`、`Selection` で片符号の等式の除外、節選択の途中終了、両符号の行に分岐する十分性を示す。
- `Children` と `Visit` で線形包の次元の減少、`visit_sound` と `visit_complete`、層の合併を扱う。正規化は各生成元の正の倍数への置換を許す。追加フィルターには安全性の証明が必要である。
- `Initial`、`Lift`、`Layers` の `initial_run` と `next_layer` で、初期の単位差と第2群への追加を扱う。第2群の最初は自由な非負座標を追加し、以後は既存の差を2つに分ける。
- `Primitive` の `terminal_factor` と `parityRule` で、原始生成元の整数倍への帰着と偶奇による除外を示す。
- `Terminal` で出力が有限であることを示す。`coverage_of_splits` は3分布の候補の出力への所属（`SplitCoverage`）と各出力の検査（`TerminalTest`）を仮定して `RayCoverage` を導く。
- `Ordered` と `Coordinates` で、正の整数を狭義昇順に並べ、最小値と隣り合う差に変換する。累積和で元の値に戻り、各差が正であることが正値性と狭義昇順に対応する。
- `RowEncoding` の `rows_iff` で、各節に残る等式の少なくとも一つが成立することと、その添字集合が表す値に違反があることの同値を示す。全ての値が1になる非負の差ベクトルでは左辺の項数の方が多いため、係数が全て非負の行は正の差で零にならない。
- `Stages` の `disjoint_equation` と `positive_equation` では、左右の添字集合が互いに素で左が非空なら、項数が等しくても行が非零であることを示す。左の1点だけが1となる元座標を使う。差の係数が全て非負なら少なくとも一つが正なので、全差正の点で行の値は正になる。
- `SearchOrder` では初期の節をマスク降順、追加の節を昇順に並べる。節内は項数の昇順で、同数なら左マスク、右マスクの順に降順とする。これは両マスクを降順に列挙して項数で安定ソートする順序である。`ordered_models` はこの並べ方でも節の意味が変わらないことを示す。
- `Single` の `SingleChecks.bounds` は、3つの初期探索で出力が空なら、正の6個、正の10個、正の奇数9個に関する各下界が従うことを示す。
- `Append` と `Stages` で第2群に新しい最小値を追加する。最初の1個は独立に選び、以後は第2群の旧最小値を新しい最小値とその差に分ける。2群の間に大小関係は課さない。
- `Placement` の `series_placed` は第2群の最小値を取り除いた集合に帰納法を適用し、各追加後にも候補が探索層に含まれることを示す。`SplitRuns` の `split_runs` で3分布の `SplitCoverage` を証明する。
- `RayGcd` と `Generators` で、初期生成元の原始性、0の追加と末尾の複写、交差後の座標の最大公約数による正規化を扱う。`normalize_cross` は符号が逆の2本から作る生成元を正の整数で割ると原始整数生成元になり、同じ半直線を生成することを示す。並べ替えと完全一致の重複除去も生成錐と解の合併を保つ。
- `PrimitiveRuns` の `gcdPolicy` は、差から読み戻した元の整数座標の最大公約数で割る。既に原始的な生成元は変わらない。`visit_generators` と `series_generators` で切断と群の拡張を通じて原始性を証明する。
- `SignScan` で正と負の両方が現れた時点で走査を止めてよいことを示す。`scan_options` は両符号の行の選択、`scan_one_sign` は片符号の行の除外を扱う。

## 配列の長さと整数の上限

`Bounds` では等式の両辺を5枠ずつに収め、未使用の枠を0として評価しても和の差と項数が変わらないことを示す。`row_count` は左右とも空の場合が除かれるため、各節の行数が `3^k`（`k` はその節の添字数）より真に小さいことを示す。6元以下なら729未満となる。

各座標の絶対値が `10^8` 以下なら、6項以下の行の評価値の絶対値は6億以下、交差座標の分子の絶対値は `12 * 10^16` 以下である。直接判定では、各値の絶対値が128以下で7項以下なら、部分和に896を加えた添字は0から1792までに収まる。これらの定理は入力範囲を仮定する。

## 43項の条件付き定理

C++ の探索に対応する定理は `A404152Lean.Cone.checked_terms` である。`checked_output` は個々の添字についての定理である。外部計算に対応する仮定は次の2つ。

- `RunChecks` は初期探索3件の出力が空であることと、偶数8個、奇数8個、偶数9個から始めた各探索の最終層で `CheckLayer` が成り立つことを要求する。各錐の生成元は1本で、その座標を整列したリストが `ScanReject` の検査を通る。`terminal_of_check` で原始性を証明側から補い、`RunChecks.lower` で12、20、30元の下界を導く。
- `Mask.Checks` は19、29、43元の上界例に対するマスク検査である。

初期・追加の各段階で `SearchOrder` の順序と `gcdPolicy` を使う。同じ解を表す別の探索の最終層に検査結果を移す必要はない。

一般の定理 `A404152Lean.Cone.terms_of_runs` は、次の3種類の検査結果を仮定し、1番目から43番目までの値を導く。`interval_of_runs` は同じ結果を個々の添字について述べる。

| 前提 | 検査内容 |
|---|---|
| `SingleChecks` | 正の6個から4個、正の10個から5個、正の奇数9個から6個を選べない場合の探索で、それぞれ出力が空になる |
| `SplitChecks N` | 偶数8個に奇数7個、奇数8個に偶数7個、偶数9個に奇数6個を追加した各最終層で、全ての錐が1本の原始整数生成元を持つ。その15個の値が相異なる正整数で128以下、許容な6個が存在せず、5個の和から得る上限が128以下で、29個への拡張が失敗する |
| `UpperChecks` | 19、29、43元の上界例について、それぞれ許容な5、6、7個が存在しないことを符号の正規化と枝刈りを用いて検査する |

`N` は各生成元を正の倍数に置き換える正規化の指定である。上の前提は Lean 内の探索に対する条件で、C++ の実行ログから自動的に得られるものではない。`permuted_run` は対象となる点について、行と節を並べ替えても解の有無が変わらないことを示す。生成される錐のリストの一致までは主張しない。

`Envelope` では下界を0、上界を44で初期化し、端点からの更新が正しい上下界を保つことを示す。`finish_equal` はこの更新によって両者が1から43までの各添字で一致することだけを確認する。端点の根拠は別に必要であり、`A404152Lean.Mask.output_of_masks` は上の3種類の検査のうち `UpperChecks` を同値なマスク検査 `Mask.Checks` に置き換えて結論を導く。

Lean は C++ の実装そのものを形式検証していない。公理の表示に定理の引数は現れないので、条件付きの結論は定理の型とともに確認する。
