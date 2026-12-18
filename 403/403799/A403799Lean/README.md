# A403799Lean

[計算方法](../403799_method_ja.md)（[English](../403799_method.md)）・[検証マップ](../403799_verification_ja.md)（[English](../403799_verification.md)）

[403799_01.cpp](../403799_01.cpp) で使う数学的な帰着と枝刈りを Lean 4 で扱う。頂点は $`\{0,\ldots,n-1\}`$、辺はその2要素部分集合。各4点の辺に5色以上が現れる彩色が存在する最小の色数を $`a(n)`$ と定める。対象は $`4\le n\le15`$。

## 検証

このディレクトリで実行する。Lean と Mathlib は 4.27.0 に固定している。

```sh
lake build &&
lake env lean A403799Lean/AxiomAudit.lean
```

`A403799Lean.lean` が `Main.lean` を読み込む。`AxiomAudit.lean` は別に実行する。公理監査では `propext`、`Classical.choice`、`Quot.sound` と、定理の引数で受け取る有限検査結果を区別する。

## 何が証明されるか

- `Definitions` から `UpperBounds` までで定義、各色の構造、二重計数、頂点・色ごとの恒等式、4〜13頂点の下界を証明する。`small_lower` は外部の検査を仮定しない。
- `Steiner`、`Fourteen`、`FivePoints`、`RootedSearch` で、14頂点の12色彩色から根付き三つ組系の探索候補を構成する。`rooted_projection` は最後の4三角形と残り2点の条件、途中の未割当検査も含む。
- `Fifteen`、`ParallelClasses`、`TrianglePacking`、`Components`、`ExactCover` で、15頂点の13色彩色を三角形配置と完全被覆に帰着する。`Filter30`、`Filter31`、`OrdinaryBlocks` で高速フィルターの型と必要分割数を扱う。`Symmetry` は同型代表の利用条件を扱う。
- `Verification` の `projection15` は正しい彩色から `Candidate15` を導く。`Main` の `on_interval` と `twelve_terms` は `FiniteChecks` を引数に取る。

```lean
theorem twelve_terms (h : FiniteChecks) :
    [a 4,a 5,a 6,a 7,a 8,a 9,a 10,a 11,a 12,a 13,a 14,a 15] =
      [5,5,5,7,7,8,9,10,11,12,13,14]
```

## 完了基準と仮定

数値計算は通常のプログラムで検証し、数学的な計算根拠を Lean で証明する。上界の彩色表の検査、14頂点の全根での候補排除、15頂点の全配置での復元・検査は C++ 側に置く。`FiniteChecks` の各フィールドと実行範囲は検証マップに記載した。

具体的な代表系の網羅性、各列挙器の出力が定義した候補全体を含むこと、ビット演算や並列実装の動作についてはプログラムの検証に依存する。Lean はログの数字から網羅性を推論しない。最終定理はこの境界を明示した条件付きの定理である。
