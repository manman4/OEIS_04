# A403799 の証明と検証の対応表

[数学的な手法](403799_method_ja.md) · [English](403799_verification.md) · [Lean プロジェクト](A403799Lean/README.md) · [C++ ソース](403799_01.cpp)

## 証明の依存関係

[Definitions](A403799Lean/A403799Lean/Definitions.lean) では使わない色を許す。したがって目標より 1 色少ない彩色を排除すれば、それより少ない色数もすべて排除できる。[Main](A403799Lean/A403799Lean/Main.lean) の `twelve_terms` が各場合の結論をまとめる。

| 対象 | Lean で証明することを表す主な定理 | プログラム側の有限計算 |
|---|---|---|
| 上界 | `passes_iff`、`upper` | 各頂点数の彩色表について、すべての 4 頂点集合を検査する。 |
| 4～8 頂点 | `repeat_unique`、`double_count`、`endpoint_bound`、`small_exclusions` | C++ では動的計画法による最小値 33、36、84 も確認する。Lean ではこの数値を使わずに下界を示す。 |
| 9～13 頂点 | `two_centers`、`linear_lower`、`decomposition`、`thirteen` | 下界に外部の計算結果は必要ない。 |
| 14 頂点 | `rooted_of_twelve`、`count310`、`five_points`、`tail_reduction`、`rooted_projection` | `check_rooted_n14_k12` で根を指定した各代表を調べる。 |
| 15 頂点の全場合 | `mark_exists`、`row_budget`、`totals`、`case_bounds`、`parallel_cover`、`extra_packing`、`exact_columns` | 完全平行類、残りの三角形の配置、完全被覆を列挙する。 |
| 15 頂点の高速化 | `seven_bound`、`filter30`、`filter31`、`three_blocks`、`fast_threshold` | 完全平行類が 3 個で三角形が 30 個または 31 個の場合に候補をまとめて絞り、残った候補を通常の探索に渡す。 |
| 彩色の復元 | `compact_injective`、`pivot`、`reconstruction`、`projection15` | 圧縮したキーを展開して各辺の役割を復元し、候補の彩色を検査する。 |

### 代表の照合と復元

14 頂点では `completion` と `link_types` が根付き三つ組系と4種類の閉路型を与える。`lower14` では代表への置換を彩色にも適用し、`push_triangles` を使って代表上の必要条件を導く。

15 頂点では `class_count`、`anchors`、`pair_types`、`seventh` が平行類の探索範囲を与える。`SameKey` は固定した2組と残りの全組を復号した後の一致を要求する。`family_collision` と `push_classes` により代表上で `projection15` を再適用できる。`Candidate15` は追加三角形の適合性、`row_partition`、`star_limits`、`geometry31`、`project_masks` の結論を含む。`lower15` は `Restores` で指定する外側の辺、底辺、腕の色が復元されれば、`reconstruction` により有効な彩色は検査を通ることを使う。枝刈りで除外した候補は、元の辺の表自体を復元例にできる（`restores_self`）。この場合も棄却の正当性が必要である。

`dp_profile` と `dp_exclusion` は動的計画法の下界を扱う。`Count.packing_iff` と `Count.by_size` は別検算用の独立多項式と配置数の対応を示す。どちらも12項の定理には不要である。

## 有限計算に委ねる範囲

[FiniteChecks](A403799Lean/A403799Lean/Main.lean) の三つの仮定は、プログラムで確認すべき事実を数学的に表す。Lean の実行時にログを読み込んだり、C++ を起動したりする処理はない。

1. **tables** は各頂点数で目標色数の彩色が検査を通ること。15 頂点の 14 色彩色では 1,365 個の 4 頂点集合をすべて検査した。
2. **fourteen** は根を除いた三角形集合が頂点の付け替えで代表のいずれかに一致し、各代表で `Survives14` が成立しないこと。完走時の STS(15) の代表は 80 個、軌道の大きさの和は 60,281,712,691,200。根の選び方を含む 1,200 件から個々の候補を 20,115 件生成し、条件を満たす族は 0 件だった。Lean では彩色から得られる必要条件を使う。
3. **fifteen** は完全平行類の族を `SameKey` で代表と照合でき、$`3\le t\le7`$、$`30\le B\le35`$ の各場合に、[Candidate15](A403799Lean/A403799Lean/Verification.lean) を満たす候補から有効な彩色を復元できないこと。Lean では復元した行の割り当てを辺の彩色表と印で表す。プログラムでは代表、三角形の配置、成分のビットマスクを列挙して復元する。同型判定やマスク操作を含め、実装が候補を漏れなく列挙することの確認は Lean の外にある。

| $`t`$ | 代表数 | 配置数 | 事前排除 | 完全被覆 | 有効彩色 |
|---:|---:|---:|---:|---:|---:|
| 7 | 7 | 7 | 0 | 720 | 0 |
| 6 | 49 | 433 | 0 | 1,992 | 0 |
| 5 | 9,719 | 39,668 | 0 | 1,982 | 0 |
| 4 | 13,933 | 3,697,680 | 0 | 2,133 | 0 |
| 3 | 251 | 254,915,108 | 5,003,609 | 14,149 | 0 |

表は 8 スレッドで完走した際の記録。配置数は探索の各場合・代表ごとに数え、完全被覆数は展開前の圧縮した被覆を数える。これらの件数は再実行時の照合用であり、件数の一致だけから探索の完全性は導けない。件数のみの集計、中断した実行、一部の場合の探索、上界だけの探索では三つの仮定はそろわない。

## 再現方法

リポジトリのルートから順に実行する。符号なし 128 ビット整数を扱える C++17 コンパイラを使う。C++ の実行にはタイムアウトを設けていない。Lean と Mathlib のバージョンは C++ のビルドとは独立に固定している。

```sh
cd 403/403799 &&
clang++ -O3 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
  -pthread 403799_01.cpp -o 403799_01 &&
./403799_01 --threads 8
```

```text
PROVED: OEIS A403799 a(4..15) = 5, 5, 5, 7, 7, 8, 9, 10, 11, 12, 13, 14
```

```sh
cd A403799Lean &&
lake build &&
lake env lean A403799Lean/AxiomAudit.lean
```

公理監査では各定理が依存する公理を表示する。`FiniteChecks` の仮定の検証は別途必要になる。従来の C と Python による手順も残してある。C++ 版には小さい頂点数の彩色例が含まれ、外部のカタログや別に保存した彩色ファイルを用意せずに実行できる。
