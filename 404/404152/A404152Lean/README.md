# A404152Lean

[404152_01.cpp](../404152_01.cpp) の数学的な帰着を Lean 4 で検証する。整数の有限集合から選ぶ。等和を比較する部分集合はどちらも非空で、互いに重なってもよい。

## 検証方法

このディレクトリで実行する。Lean と Mathlib は v4.27.0。

```sh
lake exe cache get \
  Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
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

C++ の実装そのものの形式検証や全43項の無条件の証明は含まない。
