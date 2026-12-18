# A403799Lean

[計算方法](../403799_method_ja.md)（[English](../403799_method.md)）・[検証マップ](../403799_verification_ja.md)（[English](../403799_verification.md)）

[403799_01.cpp](../403799_01.cpp) で使う数学的な帰着と枝刈りを Lean 4 で扱う。頂点は $`\{0,\ldots,n-1\}`$、辺はその2要素部分集合。各4点の辺に5色以上が現れる彩色が存在する最小の色数を $`a(n)`$ と定める。対象は $`4\le n\le15`$。

## 検証

このディレクトリで実行する。Lean と Mathlib は 4.27.0 に固定している。

```sh
lake build &&
lake env lean A403799Lean/AxiomAudit.lean
```

`A403799Lean.lean` が `Main.lean` とその依存先、配置数の別検算を扱う `GraphRun.lean`、平行類の正規化を扱う `AxisKeys.lean`、配置の制約を扱う `PackingGuards.lean`、上界探索の評価値を扱う `Tabu.lean` を読み込む。`AxiomAudit.lean` は別に実行する。公理監査では `propext`、`Classical.choice`、`Quot.sound` と、定理の引数で受け取る有限検査結果を区別する。

## 何が証明されるか

- `Definitions` から `UpperBounds` までで定義、各色の構造、二重計数、頂点・色ごとの恒等式、4〜13頂点の下界を証明する。`small_lower` は外部の検査を仮定しない。
- `Steiner`、`Fourteen`、`FivePoints`、`RootedSearch` で、14頂点の12色彩色から根付き三つ組系の探索候補を構成する。`rooted_projection` は最後の4三角形と残り2点の条件、途中の未割当検査も含む。
- `Fifteen`、`ParallelClasses`、`TrianglePacking`、`Components`、`ExactCover` で、15頂点の13色彩色を三角形配置と完全被覆に帰着する。`Filter30`、`Filter31`、`OrdinaryBlocks` で高速フィルターの型と必要分割数を扱う。`Symmetry` は同型代表の利用条件を扱う。
- `Verification` の `Candidate15` は彩色から得る中間結果。`SearchEnd` の `Negative15` は彩色を入力に取らず、代表の生成と、配置・被覆・復元結果の検査を求める。`Main` の `on_interval` と `twelve_terms` は `FiniteChecks` を引数に取る。

```lean
theorem twelve_terms (h : FiniteChecks) :
    [a 4,a 5,a 6,a 7,a 8,a 9,a 10,a 11,a 12,a 13,a 14,a 15] =
      [5,5,5,7,7,8,9,10,11,12,13,14]
```

## 探索の省略を正当化する定理

| 対象 | 証明と利用箇所 |
|---|---|
| 小さい頂点数 | `SmallValues` の `dp_profile` と `dp_exclusion` は実際の色が動的計画法の遷移条件を満たすことと、表から下界が従うことを示す。`small_lower` は表を使わずに同じ下界を得る。 |
| 14 頂点 | `completion` が根を加えた三つ組系の各点対の一意性を示す。`Alternating` と `Links` が交互閉路の4型を導く。`sts_branch` が固定済みの三つ組を除いた後の任意の点対から探索を継続できることを示す。`LinkSeed` が2つのマッチングの検査結果から初期の三つ組を固定する。`RootTransfer` は同型写像による根の移動と削除を扱う。`lower14` は `key_iff_iso` で同型写像を取り出す。`Ordered` の `order_candidates` が欠けた点の昇順で探索できることと、深さ8または9での停止条件を証明する。 |
| 軌道の検算 | `Orbits` の `orbit_formula` と `labelled_mass` が代表ごとのラベル付けの個数と和を与える。`accepted_count` はラベル付け後のブロックだけで採否が決まる場合を扱う。`ThirdTable`、`Fork`、`Crossings`、`PaschCount` は完成形の第3点表から2通りの交差を数え、`scored_iff` で `RootRecords.keys` の得点に基づく最小化と `BestOrder` を結ぶ。`Pasch` と `OrderExists` で得点の不変性と許容順序の存在を示す。`Canonical` で最小キーの一致と同型の同値性、最小キーの出現数と安定化群の位数の一致を示す。`STSCheck` の `stored_mass` は完成形から得た代表の最小キーが相異なるときに軌道の和を与える。 |
| 15 頂点の平行類 | `ClassPairs` と `Seventh` で空きマスの2型と第7平行類の強制を示す。`MatrixSeeds` が行・列の置換を頂点置換に移す。`Records` が省略した2組をキーから復元し、同一キーの統合を正当化する。`AxisKeys` の `grid_key_iff` は行・列の置換による候補と `Emitted` の一致を示す。`ClassKeys` の `class_key_iff_iso` は最小キーが同型を完全に判別することを示す。`Catalogue` の `catalogue_complete` は2組の代表と拡張の検査から必要な代表の網羅性を導く。`seed_projection` と `forced_projection` が初期の2型と最後の5個の条件を与える。 |
| 15 頂点の上界探索 | `Tabu` の `update_occurrences`、`update_distinct`、`update_energy` が1辺の色の変更による差分更新を正当化する。`zero_after_move` は更新後の評価値が0であることと全4点検査の合格が同値であることを示す。探索の成功は仮定しない。 |
| 15 頂点の配置 | `Tomita` の `packing_visited` で、貪欲彩色の途中のラウンドを含む上界と、候補を採用する枝・しない枝を扱う。 |
| 第7平行類の生成 | `ClassKeys` の `extraPool_seventh` は、彩色を仮定せず、6平行類の残余三角形が5個なら第7平行類になることを示す。`seventh_key_exists` はその7平行類に最小キーが存在することを示す。 |
| 彩色前の制約 | `PackingGuards` の `mask_tests`、`extraPool_by_edges` は共有辺と共有点の判定を結ぶ。`packing_capacity` は各点で全体7組以下、固定3平行類のとき追加4組以下を示す。`batch_capacity` は各5点集合の異なる候補が高々1個と示す。 |
| 15 頂点の高速化 | `FastRows` と `BatchGate` で5点分割、例外行、列マスクだけでの重複除去、列の和集合と行数の検査を扱う。`paid_projection` で各選択後の予算を示す。`paid_column_break` が欠損の昇順で列を走査するときの打ち切りを正当化する。 |
| 15 頂点の行 | `RowParts` と `Exceptional` で頂点分割と例外行を扱う。`GeneratedRows` の `generated_rows` が各行の生成条件を示す。`RowPrefix` は生成途中の費用が上限以内であることを示す。`Peeling`、`Compact` で圧縮後も完全被覆を選べることを示す。 |
| 15 頂点の復元 | `SearchPacking`、`SearchEnd` が彩色から配置・被覆・復元用の行を構成する。`Reorder` の `permuted_passes` でどの色順でも復元結果が検査に通ることを示し、`lower15` で有限検査の結果と矛盾させる。 |
| 配置数の別検算 | `Independence`、`LowDegree`、`Paths`、`PackingCounts` で削除再帰、成分ごとの積、道・閉路、配置数と各係数の対応を示す。`Truncation` は各演算後に高次項を捨てても必要な係数が変わらないことを示す。`Callback` の `Count.trace_exact` と `Count.callback_count` は、各配置を範囲内で1回ずつ出力し、件数が各係数に一致することを示す。`GraphRun` の `Count.run_exists` は連結2頂点の場合と、最大次数が2以下の場合の最小次数による分岐を含む。`Count.eval_run` が各再帰分岐を正当化し、`Count.verify_counts` が再帰の出力と列挙件数を結ぶ。`--verify-counts` は最終定理の仮定に含めない。 |

[正規形の別検算](../403799_normalization.py) はこのディレクトリで `python3 -B ../403799_normalization.py` として実行できる。第1マッチング135,135通り、第2マッチング6,040通り、行列2,040通りを検査する。C++ の実行や公理監査とは独立している。

## 完了基準と仮定

数値計算は通常のプログラムで検証し、数学的な計算根拠を Lean で証明する。上界の彩色表の検査、14頂点の全根での候補排除、15頂点の全配置での復元・検査は C++ 側に置く。`FiniteChecks` の各フィールドと実行範囲は検証マップに記載した。

具体的な代表系の網羅性、各列挙器の出力が定義した候補全体を含むこと、ビット演算や並列実装の動作についてはプログラムの検証に依存する。Lean はログの数字から網羅性を推論しない。最終定理はこの境界を明示した条件付きの定理である。
