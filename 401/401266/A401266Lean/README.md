# A401266Lean

[401266_01.py](../401266_01.py) と [401266_01.cpp](../401266_01.cpp) で扱う部分Steiner三重系の独立数についての Lean 4 による証明。有限な点集合に相異なる3点からなるブロックを置き、どの対も高々1ブロックに属するとする。ブロックを丸ごと含まない点集合を独立と呼ぶ。点数が n のときの独立数の最小値が `A401266Lean.f n` である。孤立点も点数に含める。

## 検証

Lean と Mathlib のバージョンは 4.27.0。初回はこのディレクトリで次を実行する。

```sh
lake exe cache get \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Data.Finset.Max \
  Mathlib.Data.Finset.Powerset \
  Mathlib.Data.Nat.Find &&
lake build +A401266Lean.AxiomAudit
```

キャッシュ取得済みなら最後の `lake build +A401266Lean.AxiomAudit` だけでよい。
`AxiomAudit.lean` はルートモジュールを読み込み、公開定理の依存する公理を表示する。数列の計算には親ディレクトリの Python スクリプトを使用する。

## 証明の範囲

- `Definitions`、`Relabel`、`Small` で最小値の実現、点の改名、誘導制限、孤立点の追加と5点までの値を扱う。`f_mono` と `f_step` から各段の増分は0か1になる。
- `Affine` と `Directions` では3進の座標を使う。独立な10点があれば同じ平面に入る対を13方向で数えた総数が180になり、上限169を超える。`Bounds` の定理 `A401266Lean.through_nine` は最初の9項が `1, 2, 2, 3, 4, 4, 4, 4, 4` であることを示す。
- `RowData` と `Rows` は15点構成の各段の人数を絞り、残る (3, 2, 2) の配置をカーネルの計算で排除する。`Consequences` は座標と中点の補題を含む。`Normalize` では3点の段を標準化し、他の2段の列が強制されて矛盾することも示す。10点で5以下、15点で6以下、27点で9以下が従う。
- `CyclicData` と `CyclicMaps` は19点の巡回構成と、平行移動・7倍写像でブロックが保たれることを示す。独立な8点があれば、共通の第3点を持つ3対を選べる。第3点を0に移し、`CyclicOrbits` で9対からの選択を30代表に絞る。`CyclicExtension` で各代表の6点にさらに2点を加えられないことを示し、`Cyclic.nineteen_upper` で `f 19 ≤ 7` を得る。
- `FourLetters` では4頂点、6辺、12本の矢印を別々の点とみなし、8規則から72ブロックの系を作る。
- `LetterTable` は22点の全231対を17種類に分類する。各対について表を引くための置換の候補を与え、置換と該当行をLeanで検査する。`LetterPairs` は完成点の有無と一意性を扱う。
- `LetterMaps` は文字の同時置換が系と独立性を保つことを示す。`LetterIncidence` は選択された矢印と頂点の制約、入次数の上限、有向三角形の禁止を扱う。`LetterCounts` と `LetterEdges` は、独立集合が辺を選ぶと両端の出次数の和が3以下になることを示し、等号となる辺の有無と選択辺の有無で場合を分ける。
- `LetterWeights` と `LetterRules` は各点を選んだかどうかを0と1で表し、72個のブロックごとに選べる点は高々2個という不等式を導く。`LetterTight` と `LetterGroups` では出次数の和が3の辺を固定し、矢印の3通りの配置ごとに独立集合の大きさを8以下に抑える。
- 等号となる辺がないとき、`LetterShapes` で空でない辺集合を置換により10通りに分類する。`LetterFewEdges`、`LetterOpposite`、`LetterForests`、`LetterTriangles` は各形の制約を扱い、辺がない場合は `LetterArrows` と `LetterEmpty` で選んだ頂点数ごとに矢印を数える。`LetterConsequences` では、5組のうち先の4組から各1点選ぶと最後の組が空く場合と、頂点を一つ選んで矢印を8本取ると有向三角形が生じる場合を個別に示す。`TwentyTwo` の `FourLetters.independence` は全場合の上限と独立な8点の例から、この構成の独立数が8であることを示す。従って `f 22 ≤ 8` となる。
- `Links`、`Cover`、`Pairs` は外点が作るマッチングと被覆、最大次数点の復元条件を扱う。`Deletion` と `Restriction` は削除平均と、元の系の未使用対を使う包除式を示す。
- `Saturation` は独立数を増やさずにブロックを追加し、未使用の対からなるグラフを三角形のない状態にする。`GraphArithmetic`、`GraphBound`、`GraphCut`、`GraphPeel`、`OddGraph` は各辺が高々一つの三角形に属するグラフの辺数と奇数点での等号条件を扱う。`Residual` で独立集合の各点が作るマッチングを除いたグラフにこの結果を適用する。
- 11点で独立数が5以下と仮定する。`LeavePath`、`Eleven`、`CutRows`、`Forced` は未使用の対をたどる道からブロックを強制する。`LeaveCycle` と `ElevenBound` で未使用辺は互いに頂点を共有しない6閉路に分かれ、辺数が3で割って1余ることに矛盾する。`through_fifteen` は最初の15項が `1, 2, 2, 3, 4, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6` であることを示す。
- 16点で独立数が6以下と仮定する。`Extensions` は独立な4点に含まれる未使用の対が高々2個であることを示す。`LeaveStar` と `Sixteen` は未使用の対が作るグラフに3枚の葉を持つ星が連結成分として現れ、葉の3点がブロックになることを示す。
- `StarCut`、`StarDegrees`、`StarFree` では、星の4点が残りの12点上に互いに辺を共有しない完全マッチングを一つずつ定める。中心と葉2点に対応する3本の和を D とすると、D で独立な4点は元のブロックをちょうど1個含む。
- `Cubic` は12点の3正則グラフで、共通の隣を持つ非隣接な2点を独立な4点に延ばせることを示す。`CubicParts` は独立な4点がない場合を3個の完全グラフに分類する。`StarChoice` は先の2本のマッチングで同じ点と組む相手同士が隣接しないように3本目を選び、独立な4点を得る。
- `CubicModel` では4点集合を使った二重計数で D に独立な5点がないことを示す。`CubicExtensions` は、ブロックに1点加えて D で独立な4点を作れるとき、追加できる点全体が大きさ1以上4以下のクリークになることを示す。
- `CubicCounts` と `SwapPoints` は独立な4点に隣を1点だけ持つ外点を数える。`SwapBlock`、`SwapRecovery` ではその隣を外点と交換し、新しいブロックから交換に使った2点を一意に復元する。
- `SwapBounds`、`SwapTotals`、`SwapEquality` は追加できる点の数を2か3に絞り、交換で得る6個のブロックが元のブロックに交わる他のブロックを尽くすことを示す。`CubicSupport` は、12点の各点が内部ブロックにちょうど3回現れることを示す。
- `CubicTriangle` と `CommonPartners` は D に三角形が存在することを示し、各辺とその両端に共通のブロック相手の組を少なくとも39組と数える。`MeetingPairs` と `SixteenBound` では、交わる2ブロックの和集合が D の辺をちょうど1本含むことから、同じ組が高々36組となり矛盾する。
- `Nineteen` の `seven_le_f_sixteen` は `7 ≤ f 16` を示す。19点構成の上界と単調性を合わせた `through_nineteen` で最初の19項が `1, 2, 2, 3, 4, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7` と確定する。
- `TwentyThree` の `System.upper23` は23点の三つ組数が83以下であることを示す。`System.range23` の下限79には、どの17点にも三つ組が28個以上あるという仮定がある。

27項全体の証明は進行中。20・26点の独立数の下界、23点での有限検査への帰着には未証明の部分がある。公理検査は定理の仮定を取り除かず、外部プログラムの実行や検証も行わない。
