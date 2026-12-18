# A403799 の証明と検証の対応表

[数学的な手法](403799_method_ja.md) · [English](403799_verification.md) · [Lean プロジェクト](A403799Lean/README.md) · [C++ ソース](403799_01.cpp)

## 証明の依存関係

[Definitions](A403799Lean/A403799Lean/Definitions.lean) では使わない色を許す。したがって目標より 1 色少ない彩色を排除すれば、それより少ない色数もすべて排除できる。[Main](A403799Lean/A403799Lean/Main.lean) の `twelve_terms` が各場合の結論をまとめる。

| 対象 | Lean で証明することを表す主な定理 | プログラム側の有限計算 |
|---|---|---|
| 上界 | `passes_iff`、`upper` | 各頂点数の彩色表について、すべての 4 頂点集合を検査する。 |
| 4～8 頂点 | `repeat_unique`、`double_count`、`endpoint_bound`、`small_exclusions` | C++ では動的計画法による最小値 33、36、84 も確認する。Lean ではこの数値を使わずに下界を示す。 |
| 9～13 頂点 | `two_centers`、`linear_lower`、`decomposition`、`thirteen` | 下界に外部の計算結果は必要ない。 |
| 14 頂点 | `rooted_of_twelve`、`count310`、`five_points`、`tail_reduction`、`rooted_projection`、`best_exists`、`key_iff_iso`、`order_candidates` | `check_rooted_n14_k12` で根を指定した各代表を調べる。 |
| 15 頂点の全場合 | `mark_exists`、`row_budget`、`totals`、`case_bounds`、`parallel_cover`、`extra_packing`、`exact_columns` | 完全平行類、残りの三角形の配置、完全被覆を列挙する。 |
| 15 頂点の高速化 | `seven_bound`、`filter30`、`filter31`、`three_blocks`、`fast_threshold` | 完全平行類が 3 個で三角形が 30 個または 31 個の場合に候補をまとめて絞り、残った候補を通常の探索に渡す。 |
| 彩色の復元 | `generated_rows`、`compressed_branch`、`lifted_projection`、`permuted_passes` | 選んだキーを展開し、得られた辺彩色を検査する。 |

### 代表の照合と復元

14 頂点では `completion` と `link_types` が根付き三つ組系と4種類の閉路型を与える。[LinkSeed](A403799Lean/A403799Lean/LinkSeed.lean) の `push_outside` は未被覆辺を移し、`second_seed` は第1マッチングを保って第2マッチングを固定する。`lower14` では `third_completion` が根を含む点対と元の点対の両方で第3点の一意性を与える。`best_exists` と `key_iff_iso` を使い、最小キーの一致から同型写像を得る。元の根の像が15通りのどの検査を使うかを決める。[RootTransfer](A403799Lean/A403799Lean/RootTransfer.lean) で根を除いた後の14点の置換を得る。その置換を彩色にも適用し、`push_triangles` を使って代表上の必要条件を導く。

[Ordered](A403799Lean/A403799Lean/Ordered.lean) は `rooted_projection` と `check_rooted_n14_k12` をつなぐ。`order_candidates` は残る候補のうち欠けた点が最小のものを選び、必要な点がすべて異なることから上限 `v <= 14 - need` を導く。各段階でチェリーと底辺の重複検査、未割当の三つ組の検査に通る。深さ8で残りの検査に通れば停止し、通らなければ9個目の候補が必要になる。

`enumerate_all_sts15` の点対選択は `sts_branch` で扱う。固定済みの三つ組を取り除いた後も、どの未被覆の点対を選んでも、完成形に含まれる対応する三つ組の3辺はすべて未使用である。

14 頂点の検算に使う [Orbits](A403799Lean/A403799Lean/Orbits.lean) では軌道の大きさと、互いに交わらない軌道の和を証明した。`accepted_count` はラベル付け後のブロックだけで採否が決まる場合に適用できる。[Pasch](A403799Lean/A403799Lean/Pasch.lean) の `pasch_invariant` は頂点の付け替えで各点の得点が保たれることを示す。加算1回を、最初の2ブロックの無順序対と交差する組の第3点で表す。両方の組み合わせが成功するとき第3点が異なることは `distinct_crossings` による。最初の2点の得点と第3点の強制条件を満たす到達済みのキーについて、`sts_order_count` は安定化群の位数が得られることを示す。

[OrderExists](A403799Lean/A403799Lean/OrderExists.lean) は `canonicalize_sts15` の許容順序の存在を証明する。[Canonical](A403799Lean/A403799Lean/Canonical.lean) は整列済みの三つ組のキーがラベル付きの系を区別することと、最小キーの一致が同型と同値であることを示す。`triple_order` は `encode_sts` の16進表現の大小を扱う。[STSCheck](A403799Lean/A403799Lean/STSCheck.lean) の `stored_mass` は完成形から得た代表の最小キーが相異なるときに安定化群の計数を適用する。和が数えるのは代表がある軌道に限られる。完成形の列挙とキーの照合はプログラムで行う。

[ThirdTable](A403799Lean/A403799Lean/ThirdTable.lean) は完成形から第3点の表を構成し、異なる2点に対する逆引きの恒等式を証明する。[Fork](A403799Lean/A403799Lean/Fork.lean) と [Crossings](A403799Lean/A403799Lean/Crossings.lean) は端点の順序を問わず、2通りの交差を扱う。交わらないブロック対の寄与は0で、両方の交差が成功すれば別々に数える。[PaschCount](A403799Lean/A403799Lean/PaschCount.lean) の `scores_iff` で加算結果を得点に結び、`scored_iff` でその得点による最小化が `BestOrder` と同値であることを示す。`lower14` が `RootRecords.keys` を適用するときにこの同値性を使う。

15 頂点の [Catalogue](A403799Lean/A403799Lean/Catalogue.lean) では平行類の対から始める。3組の親は2組、4〜6組の親は3組、7組の親は6組とする。`seed_projection` と `forced_projection` が初期の2型と第7平行類の強制条件を与える。彩色前の生成規則は [ClassKeys](A403799Lean/A403799Lean/ClassKeys.lean) の `extraPool_seventh` で示す。6平行類は各点に接する14辺のうち12辺を使うので、異なる残余三角形は点を共有できない。5個残れば15点すべてを覆う。`seventh_key_exists` は行列の検査結果を前提に、この7平行類に最小キーが存在することを示す。`catalogue_complete` は帰納法により、保存した親の拡張を調べれば足りることを示す。`KeyMatch` の固定した2組は互いに異なり、残りの組に含まれない。[MatrixSeeds](A403799Lean/A403799Lean/MatrixSeeds.lean) が行と列の置換から15点の置換を構成する。[Records](A403799Lean/A403799Lean/Records.lean) の `added_projection` は各平行類を未使用の最小の点から生成できることを示す。`emitted_collision` が型から省略した2組を復元し、同一キーの統合を正当化する。`records_catalogue` はこれらの検査をまとめる。

`canonicalize_t` について、[AxisKeys](A403799Lean/A403799Lean/AxisKeys.lean) は順序付きの平行類対と行・列の置換から得る候補が `Emitted` と一致することを示す。[ClassKeys](A403799Lean/A403799Lean/ClassKeys.lean) では、整列したマスクによる符号化の単射性、`MatrixCheck` の下での最小キーの存在、最小符号の一致と同型の同値性を証明する。型が小さい方を常に優先できる。下界証明には同一キーの統合が安全であれば足りる。代表の一意性には最小符号が相異なることも必要になる。

仮に有効な彩色があれば、`projection15` により証明の途中で `Candidate15` が得られる。そこから配置を構成し、必要な行が生成条件を満たすことと、どの許された列を選んでも圧縮後の完全被覆をたどれることを示す。元の行はキーの展開候補になる。`raw_write` はこの行から書き込む色が元の彩色と一致すること、`decode_restores` は3種類の辺すべてを復元できることを示す。`reconstruct_and_verify` が復元時に色番号を付け替えても、元の行からはどの順でも検査に通ることを `permuted_passes` が示す。これが有限検査の結果と矛盾する。元の行の存在や復元の成功を外部に仮定する必要はない。

`dp_profile` と `dp_exclusion` は動的計画法の下界を扱う。`Count.packing_iff` と `Count.by_size` は別検算用の独立多項式と配置数の対応を示す。[Truncation](A403799Lean/A403799Lean/Truncation.lean) は加算・乗算のたびに上限より高次の項を捨てても必要な係数が変わらないことを示す。[Callback](A403799Lean/A403799Lean/Callback.lean) は候補集合を固定して `enumerate_packings_tomita` を完走した場合を扱う。各呼び出しの入口でだけ現在の配置を報告し、同じループの続きでは再度報告しない。`Count.trace_exact` は範囲内の配置を各1回だけ報告することを示す。`Count.callback_count` は `B = 5*t + k` の報告件数が第 `k` 係数と一致することを、追加三角形が0個の場合も含めて示す。動的計画法と配置数の別検算は12項の定理には不要である。

[GraphRun](A403799Lean/A403799Lean/GraphRun.lean) は空グラフ、成分分解、完全グラフ、道、閉路、頂点削除の再帰を扱う。`Count.shift_entries` が係数のシフトを、`Count.runs_agree` が同じグラフと打ち切り次数での結果の再利用を正当化する。`Count.verify_counts` は列挙が完走したとき、指定範囲の各サイズで再帰計算の結果と列挙件数が一致することを示す。記憶領域、整数の表現範囲、中断処理は C++ 側で扱う。

`lower15` は `Negative15` を通じて次の枝刈りを扱う。

| C++ の判定 | Lean の根拠 |
| --- | --- |
| `enumerate_packings_tomita` | `Tomita.round_sound` と `Tomita.prefix_bound` は最後のラウンドの途中でも上界を与える。`packing_visited` が各候補の採用・不採用のいずれかで目的の配置に到達できることを示す。 |
| 平行類が3組、三角形が30個または31個 | `active_subset` により色を取り除いた配置でも必要な分割がそれぞれ10個以上、8個以上ある。`fast_projection` が通常行と例外行による被覆を与える。 |
| 行数が10未満、または列の不足 | `mask_projection` により費用をすべて除いても異なるマスクが10個残る。それらを含み盤面内の列だけを使う候補群は全列を覆う。 |
| 1行の生成中に費用を検査する | [RowPrefix](A403799Lean/A403799Lean/RowPrefix.lean) は完成行の星と単独辺のどの部分集合でも3種類の費用が上限を超えないことを示す。 |
| 行ごとに3種類の費用を引く | `paid_projection` と `paid_sums` により、どの順番で選んでも残額が残りの行の合計と一致し、各行の欠損分を少なくとも1ずつ確保できる。 |

### 実装で使う判定の根拠

[PackingGuards](A403799Lean/A403799Lean/PackingGuards.lean) は彩色前の配置にも適用できる。2つの三角形が辺を共有することと、2点以上を共有することは同値である。各点に接する三角形は高々7個で、3平行類を固定すると追加分は高々4個となる。各5点集合では三角形の順序なし対と、三角形と残りの未使用辺の組を合わせて、異なる候補は高々1個である。同じ候補を重複して挿入しないことは実装側で担う。`paid_column_break` は欠損の昇順に列を走査するとき、最初の上限超過で打ち切れることを示す。

[Tabu](A403799Lean/A403799Lean/Tabu.lean) は1辺の色を変えたときの色ごとの本数、異なる色数、評価値の更新を証明する。評価値が0であることと全4点検査の合格は同値である。所定の再試行回数で彩色が見つかる保証はなく、得られた彩色表を直接検査する。

配置数の別検算では `Count.run_exists` が `connected_pair_complete` と `regular_of_min_ne_one` を使い、2頂点の場合と閉路の場合の処理を正当化する。どちらも2頂点以上の連結成分で各頂点の次数が正であることを使う。

## 有限計算に委ねる範囲

[FiniteChecks](A403799Lean/A403799Lean/Main.lean) の三つの仮定は、プログラムで確認すべき事実を数学的に表す。Lean の実行時にログを読み込んだり、C++ を起動したりする処理はない。

1. **tables** は各頂点数で目標色数の彩色が検査を通ること。15 頂点の 14 色彩色では 1,365 個の 4 頂点集合をすべて検査した。
2. **fourteen** では `RootRecords` を使う。両マッチングの表を確認し、初期配置から完成する各三つ組系の最小キーを保存した代表の最小キーと照合する。各代表の各点を根として0に移し、除去後に `Ordered14` が成立しないことを確認する。完走時の STS(15) の代表は 80 個、軌道の大きさの和は 60,281,712,691,200。根の選び方を含む 1,200 件から個々の候補を 20,115 件生成し、条件を満たす族は 0 件だった。Lean では彩色から得られる必要条件を使う。
3. **fifteen** で必要な [Negative15](A403799Lean/A403799Lean/SearchEnd.lean) では、`SearchRecords` が行列の2型、初期の対の登録と、保存した親からの各拡張のキーの一致を求める。`Reached` を満たす配置 `Packing` について、`FastGate` と `Paid` を満たす被覆 `Ready` を調べる。どの行の割り当て `Lifted` でも少なくとも一つの順序で最終の彩色検査に失敗することを求める。圧縮で区別できなくなった選択肢も含む。C++ のループ、ビット操作、途中の枝刈りが必要な候補を落とさないことは別途確認する。

| $`t`$ | 代表数 | 配置数 | 事前排除 | 完全被覆 | 有効彩色 |
|---:|---:|---:|---:|---:|---:|
| 7 | 7 | 7 | 0 | 720 | 0 |
| 6 | 49 | 433 | 0 | 1,992 | 0 |
| 5 | 9,719 | 39,668 | 0 | 1,982 | 0 |
| 4 | 13,933 | 3,697,680 | 0 | 2,133 | 0 |
| 3 | 251 | 254,915,108 | 5,003,609 | 14,149 | 0 |

表は 8 スレッドで完走した際の記録。配置数は探索の各場合・代表ごとに数え、完全被覆数は展開前の圧縮した被覆を数える。これらの件数は再実行時の照合用であり、件数の一致だけから探索の完全性は導けない。件数のみの集計、中断した実行、一部の場合の探索、上界だけの探索では三つの仮定はそろわない。

### 正規形の独立検算

`403/403799` で `python3 -B 403799_normalization.py` を実行する。[スクリプト](403799_normalization.py) は第1マッチング全135,135通りを連続する2点ずつの組に移せることを検査する。第2マッチング全6,040通りの集合と、固定した6対の並べ替え・反転で4型から得る集合を照合する。空きマスの行列全2,040通りは行・列の置換で2型に分類でき、内訳は1,440通りと600通り。空きでない各マスが1頂点を特定する。検算の対象は数学的な正規形であり、C++ の実装とその後の探索は検査しない。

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
