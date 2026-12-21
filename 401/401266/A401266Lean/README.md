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
- `Links`、`Cover`、`Pairs` は外点が作るマッチングと被覆、最大次数点の復元条件を扱う。`Deletion` と `Restriction` は削除平均と、元の系の未使用対を使う包除式を示す。
- `TwentyThree` の `System.upper23` は23点の三つ組数が83以下であることを示す。`System.range23` の下限79には、どの17点にも三つ組が28個以上あるという仮定がある。

27項全体の証明は進行中。22点の構成上界、11・16・20・26点の独立数の下界、23点での有限検査への帰着には未証明の部分がある。公理検査は定理の仮定を取り除かず、外部プログラムの実行や検証も行わない。
