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

## 有理数の錐による探索

`A404152Lean.Cone` では、正の値を群ごとの隣接差で表す。錐は生成元の非負有理結合全体で、生成元の順序と重複は捨てている。

- `Cone`、`Cut`、`Support` の `cut_exact` と `minimal_exact` で、等式による切断と極小の台への制限が生成する集合を証明する。真に小さい台があるときだけ除く。
- `Signs`、`Selection` で片符号の等式の除外、節選択の途中終了、両符号の行に分岐する十分性を示す。
- `Children` と `Visit` で線形包の次元の減少、`visit_sound` と `visit_complete`、層の合併を扱う。正規化は各生成元の正の倍数への置換を許す。追加フィルターには安全性の証明が必要である。
- `Initial`、`Lift`、`Layers` の `initial_run` と `next_layer` で、初期の単位差と第2群への追加を扱う。第2群の最初は自由な非負座標を追加し、以後は既存の差を2つに分ける。
- `Primitive` の `terminal_factor` と `parityRule` で、原始生成元の整数倍への帰着と偶奇による除外を示す。
- `Terminal` で出力が有限であることを示す。`coverage_of_splits` は3分布の候補の出力への所属（`SplitCoverage`）と各出力の検査（`TerminalTest`）を仮定して `RayCoverage` を導く。

## 43項の条件付き定理

`Intervals` の `terms_of_reductions` は次の前提から43項を導く。最初の4行には未証明の数学的な帰着が残る。これらをプログラムの実行結果だけで置き換えることはできない。

| 前提 | 内容 |
|---|---|
| `PositiveBound 6 4` | 正の6個から許容な4個を選べる |
| `PositiveBound 10 5` | 正の10個から許容な5個を選べる |
| `OddBound` | 正の奇数9個から許容な6個を選べる |
| `RayCoverage` | 各候補が検査に合格した代表の正整数倍である。3分布ごとに具体的な座標・節・探索層を指定し、候補が出力に残ることと最終層の検査を結び付ける必要がある |
| `UpperChecks` | 19、29、43元の上界例に関する有限検査 |

一般の探索定理から上の最初の3行を導くには、整列と差の変換、等式の列挙と枝刈り、具体的な入力での空の出力の検査をつなぐ必要がある。

Lean は C++ の実装そのものを形式検証していない。公理の表示に定理の引数は現れないので、条件付きの結論は定理の型とともに確認する。
