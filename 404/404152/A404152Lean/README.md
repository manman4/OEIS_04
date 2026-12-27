# A404152Lean

[404152_01.cpp](../404152_01.cpp) の数学的な帰着を Lean 4 で検証する。整数の有限集合から選ぶ。等和を比較する部分集合はどちらも非空で、互いに重なってもよい。

## 検証方法

このディレクトリで実行する。Lean と Mathlib は v4.27.0。

```sh
lake exe cache get \
  Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Algebra.Order.Group.Abs \
  Mathlib.Algebra.Order.Ring.Int \
  Mathlib.Data.Finset.Powerset \
  Mathlib.Data.Finset.Max \
  Mathlib.Data.Fintype.EquivFin \
  Mathlib.Data.Int.Interval \
  Mathlib.Data.Nat.Find &&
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

## 43項の条件付き定理

`Intervals` の `terms_of_reductions` は次の前提から43項を導く。最初の4行には未証明の数学的な帰着が残る。これらをプログラムの実行結果だけで置き換えることはできない。

| 前提 | 内容 |
|---|---|
| `PositiveBound 6 4` | 正の6個から許容な4個を選べる |
| `PositiveBound 10 5` | 正の10個から許容な5個を選べる |
| `OddBound` | 正の奇数9個から許容な6個を選べる |
| `RayCoverage` | 各候補が検査に合格した代表の正整数倍である。錐の生成・切断・枝刈り・網羅性と有限検査の接続が必要 |
| `UpperChecks` | 19、29、43元の上界例に関する有限検査 |

Lean は C++ の実装そのものを形式検証していない。公理の表示に定理の引数は現れないので、条件付きの結論は定理の型とともに確認する。
