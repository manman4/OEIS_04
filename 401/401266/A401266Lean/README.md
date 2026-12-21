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
- `Matching`、`MatchingSmall`、`MatchingCubic` では、4頂点で4辺以上のグラフ、6頂点で7辺以上かつ孤立点がなく最大次数3以下のグラフ、8頂点の3正則グラフに完全マッチングがあることを示す。8頂点から6頂点、6頂点から4頂点へ、選んだ辺の両端を除いて帰着する。`MatchingTwo` では最大次数3以下で4辺以上なら互いに交わらない2辺があることを示す。
- `IntersectionGraph` と `BlockCover` では点の次数が高々2のとき、次数2の点を交差グラフの辺に対応させ、マッチングからブロックの被覆を作る。`SmallCounts` と `DeletionCounts` は独立数が7以下なら11点で6個以上、12点で9個以上、独立数が5以下なら8点で5個以上、9点で8個以上のブロックが必要なことを示す。
- `Isolated` と `IsolationCount` は孤立ブロックが現れる条件と、指定したブロックを孤立させる削除点の個数を扱う。`Padding` は孤立点を1点加え、独立数が6以下なら10点で6個以上、11点で9個以上のブロックが必要なことを示す。
- `Representative`、`Touch`、`ThreeGroups`、`TwoGroups` は、次数3の点を除いた後の3群とリンクの3対に対し、異なる代表を選べると3点被覆ができることから、リンクがちょうど2群に触れる条件を示す。`TenGroups` は10点6ブロックで独立数が6以下のとき、2群間に完全マッチングができ、残る1群が孤立することを示す。
- `SeparateLinks` は12点9ブロックで独立数が7以下のとき、非隣接な次数3の2点が同じ2群を使えば孤立ブロックがあることを示す。
- `LinkShape`、`LinkCover`、`JointCover` は2本のリンクが異なる2群を使うとき、両方の被覆に使える共通の2点を選ぶ。`FourCover` と `Nonadjacent` はさらに2点を加えた4点被覆が独立数7以下に矛盾することを示す。従って、12点9ブロックで独立数が7以下なら、次数3の非隣接な2点がある場合には孤立ブロックが存在する。
- `FiveDegrees` と `FiveLabels` は8点5ブロックで各点の次数が高々2なら、各点を所属ブロックの集合で区別できることを示す。`FivePattern` と `FiveTransfer` は、その8種類のうち、あと1点を加えても被覆にならない対が5本であり、三角形も4閉路も作らないことを示す。
- `ThreeLinks` と `LiftIsolation` は次数3の点を除いた後の孤立ブロックが元の系でも孤立していることを、12点9ブロックで独立数が7以下、削除後の最大次数が2以下の場合に示す。`TwelveIsolation` の `twelve_isolation` が両分岐を合わせる。これを `ThirteenCounts` と `Padding` に適用して、13点の下限と等号条件、11点の等号条件を得る。
- `PairCompletion`、`PairRules`、`BalancedPairs` では偶数個の点上の2本のマッチングに共通の二等分を作る。片方を完全マッチングに補い、1対を取り除く際に他方での相手同士を結んで帰納する。`LinkHalves` と `TwentyCap` は20点で独立数が7以下なら未使用の対を除いた18点を独立数が各5以下の9点ずつに分けられ、ブロック総数が58以下になることを示す。
- `Transversals`、`PickExchange`、`SevenAfterSwap`、`TenInEleven` も20点で独立数が7以下と仮定する。ある点と未使用対を作る3点を固定し、その点のリンクを残り16点上の完全マッチングに補う。各対から1点を選び固定3点を加えた11点には、少なくとも10ブロックが含まれる。9ブロックなら1点交換後に独立な7点ができる。
- `SelectionCount`、`SelectionWeight`、`SelectionAverage` は1対の向きを変更する全単射と二重計数から、選択に含まれるブロック数の平均と等号条件を扱う。`SelectionCases` は選択される回数が0の場合も含めた式を示す。
- `TwentyEquality` と `TwentyDegrees` では、20点で独立数が7以下なら、次数8の9点の未使用の相手が異なる27点必要となり、次数9の11点しかないことと矛盾する。`ThroughTwentyTwo` はこの下界と22点の構成を合わせ、`through_twenty_two` で最初の22項が `1, 2, 2, 3, 4, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8` であることを示す。
- `ThirteenPicks` は26点で独立数が8以下なら各点の次数は12であり、最大次数点のリンクから各対の一方を選び未使用の相手を加えた13点には常に13ブロックあることを示す。`ZeroInThirteen` と `NineCore` では2本のリンクに共通の横断集合を選び、内部次数0の点と孤立ブロックを除いた9点で全ての対が使われることを示す。
- `FourPartners` と `SwapDegrees` では1点交換後に次数4の点があり、次数1の点は高々1点しかない。13点の等号条件に矛盾するため、`TwentySix` の `twenty_six_and_twenty_seven` は23点の列挙に依存せずに `f 26 = 9` と `f 27 = 9` を示す。
- `RowCount` は点を含むブロックを残り2点の位置で数え、指定集合の外にある行の辺数を示す。`CrossLabels` は対を三つ組にする点をラベルとし、端点の行でそのラベルを使えないこと、端点を共有する別の対には同じラベルを付けられないことを示す。
- `MixedTest` では、独立な2集合の合併が独立でないことと、一方の点と他方の対が三つ組を作ることの同値を示す。両者が交わらず合計点数が独立数を超えれば、必ずこの条件を満たす。
- `RowSearch`、`FirstHit`、`RowOptions` は被覆マッチングの探索を扱う。未被覆の集合で最初に試す解の辺を選び、それより先の候補を除いても残りの解をたどれる。被覆判定では部分マッチングで止められるが、指定本数での復元では被覆後も辺を追加する。被覆対象が空なら各行に空マッチングを使える。
- `RestorePoint` と `RestoreBounds` は、未使用の対からなるマッチングで新しい点を加え、次数と独立数の条件を確かめる。`CoverPacking`、`PackStep` は、互いに辺を共有しない被覆が17点に6本あれば、独立数8以下のもとで1点削除後の16点には7本あることを示す。
- `LayerSearch` と `LayerCompleteness` は8点から17点への生成と16点の層の再利用を扱う。`IncidenceIso`、`SeedTypes`、`Replay`、`RenamePacking` は接続グラフの色を保つ同型と三重系の同型の同値、8点の初期配置2種、代表上での点の復元と被覆判定の不変性を示す。同型判定ライブラリ自体の検証は含まない。
- `SeventeenInput`、`PairPartition`、`SixteenFloor` は17点の二つの有限検査を仮定し、任意の17点に28個以上、16点に22個以上のブロックが必要なことを示す。`SeventeenReduction` の `Layers.reduction` は生成と事前条件を含む `SmallTest` と `LargeTest` を仮定し、独立数8以下の23点系のブロック数を79個から83個に絞る。
- `FullSubsets` と `FullSeven` は次数11の点から選んだ6点または7点の内部のブロック数を制限する。`OutsideCapacity` と `SmallTotals` では外点の次数不足と完成できる対の数、内部の被覆数を使って79個と80個を排除する。
- `SparseCover` は交わるブロックをまとめて1点で覆い、81個の場合に独立な9点を得る。`FullLink` は82個の場合に、ある点の周りの対の端点から独立な10点以上を得る。
- `EightyThree` と `FourCycleLeave` では、`System.reduce_to_square` が17点の検査結果 `TestOne` と `TestTwo` を仮定する。独立数8以下の23点系なら、ブロック数が83個で未使用対が4閉路を作り、閉路上で次数10、その他で次数11となる。
- `FifteenBalance` は83個の場合に任意の15点が15ブロック以上を含むことを示す。`EightMatching` と `SharedLabel` では、4閉路を含む15点にちょうど15ブロックあれば、残り8点の制限で未使用の対は完全マッチングになり、各対の両端に対応する2行が同じ1点を覆い残すことを示す。
- `TwoLowPoints`、`OutsideDegrees`、`TriangleArms`、`TriangleLeave` は、4閉路を含む15点に16ブロックある場合を扱う。17点の下限と等号条件から、残り8点の内部次数が2の3点は互いに対を使わず、他の5点の内部次数は3となる。`System.sixteen_rows` はこの8点の制限で未使用の対が三角形、各頂点に付く1辺ずつ、残り2点を結ぶ1辺からなることを示す。
- `IncidentLabels`、`RowConditions`、`CycleTests`、`LeaveEdges` は、未使用対のラベルと各行の覆い残しの対応、単点・2点の必要条件と対称性を示す。
- `SquareCount`、`SquareSplit`、`SplitRows` は、4閉路の全体を含まない15点で三つ組が16個以下なら内側16個、外側8個に限られることと、各行の不足の合計を示す。
- `DropPoint`、`SevenOutside` は、7辺の行を持つ外点7点と、その中の指定対3組の選び方を示す。
- `CompletionDegree`、`DegreeFilter`、`SeedPair` は、内側の次数と外側の対の完成数の関係、次数2の点の制約、最初の指定対を選べる根拠を示す。
- `SelectedCover`、`SelectedTests` は、7点のうち1〜4点を使う被覆条件と、外側の三つ組が強制される条件を扱う。
- `PairOrder`、`PairPool`、`PairSteps` は、行番号による対の順序、最後の単独点を含む残数、指定対を追加するときの双方向の被覆条件を扱う。
- `CycleInput` と `SplitInput` は、15点の検査3・4の排除結果をそれぞれ `TestThree`、`TestFour` として定式化する。これらは外部の有限検査に委ねる仮定である。
- `FifteenFloor` の `System.min15` は検査1〜4の結果を仮定し、独立数8以下の23点系の任意の15点に三つ組が17個以上あることを示す。`System.min14` はこの下限から、任意の14点に三つ組が11個以上あることを導く。
- `SideCaps`、`SixCapacity`、`SideCounts` は、7点・8点での局所上限、10点側の6点での上限3、両側の独立数と三つ組の個数の制約を示す。
- `OddBisection`、`CutSquare`、`SideFrame` は、4閉路の1辺の両端から得る2つのマッチングに共通の補助点を加えて二等分する。補助点を除くと、向かいの辺の両端を含む11点と、残りの10点に分かれる。この証明には道や偶閉路への成分分解を使わない。
- `SideComplements`、`SideSum` は、同じ側で未使用の対が1個だけであることと、両側の内部の三つ組が合計18個になることを示す。
- `ThreeSplits` の `System.reduce_to_splits` は検査1〜4の結果を仮定し、独立数8以下の23点系から、両側の独立数がともに6で内部の三つ組数が順に `(12,6)`、`(10,8)`、`(11,7)` のいずれかとなる分割を導く。各分割の排除はこの定理の範囲外である。
- `SideLayers`、`SideVisit`、`SideRepresentatives`、`BothSides` は、最大次数の点を削除したときの上限列と、6点の空の系からの復元を扱う。両側の点名は独立に変更できる。10点側の局所上限は11点側を生成する途中には課さない。
- `OrientedSides`、`SideHoles` は、選んだ三つ組を含む側の反対側に2点を加えた基底を定義し、基底の独立数と各行の辺数を求める。
- `BlockAddition`、`CoreSizes`、`CoreLabels` は、基底に三つ組を追加したときの点数と三つ組数、外側の対のラベル回数を扱う。`Oriented.core_table` は選んだ三つ組の次数和を仮定して5通りの値を示す。
- `CoreCover` は三つ組を加えたときの独立数上限と、1行・2行の被覆条件との同値を示す。`MatchingReplay` は先頭点を選ぶ手順でマッチングを復元する。完全マッチングでは点を飛ばさない。
- `RootIncidence`、`RootCounts`、`RootRows`、`OuterRows` は両根に接する辺数、外側の行の候補条件、外側の三つ組に属する2点の行の両立条件を示す。
- `TwinGroups`、`TwinCore`、`TwinLeaves`、`TwinCompatibility` は内部の三つ組数が (12,6) のとき、10点側から孤立した三つ組を除いた7点を中心と2群に分け、16点の核に対する中心行と周辺行の必要条件を示す。
- `TwinRow`、`TwinOrder`、`AnchorTargets` は孤立した三つ組の3行の形、順序と両根の同時交換、独立7点・8点の検査の簡約を扱う。`TwinMasks` と `TwinEnumeration` は使用可能な53対、最小点による独立性判定、両立する3行ずつの列挙と群間の辺の重複判定を扱う。これらは有限検査の数学的根拠であり、候補の列挙結果自体は含まない。
- `TenModel`、`TenNames`、`SideExchange`、`TenAnchors`、`TenModes` は内部の三つ組数が (10,8) の場合を扱う。11点側の代表のマスクと置換を検証し、その代表と同型なら3通りの点名で足りることを示す。代表がこの1種類に限られることは有限列挙に依存する。
- `SideLabels`、`TenPairs`、`TenMissing`、`TenDemand` は8点側の固定ラベルと空き対、未使用の相手、残りのラベル数の合計が4または5になることを扱う。`TenChoices`、`TenRebuild` は追加する3点の行の候補条件と15点の核の復元を示す。
- `SideMatching`、`TenRows`、`TenExcluded`、`TenOptions` は核の次数制限、外点の行が覆う点集合、使用可能な53本または52本の辺、完全マッチングの生成を扱う。`LabelStep`、`LabelReplay`、`PrefixChecks` はラベル割り当ての各更新、同じ核と残点集合に対する行候補の共有、行の選択順によらず途中で必要になる被覆条件を示す。
- `SevenRoutes`、`RouteTransport`、`RouteBounds` は (11,7) のうち10点側に次数1の点を持つ4代表について、指定した道・閉路の各点と隣接対を調べる。点名を変えても条件は保たれ、16点の核には22個または23個の三つ組がある。4代表の網羅は有限列挙に依存する。
- `RouteRows`、`RoutePairs` は指定点の行が11点側の2点を除いて覆い、両側を結ぶ5辺と11点側の内部2辺からなることを示す。`RouteGraph`、`RouteDetection` は行同士の両立と道・閉路の検出を扱う。4閉路では向かい合う行も辺を共有できない。
- `RouteOrder`、`RouteCandidate`、`RouteSwaps` は左右の一斉交換や同次数の行の交換が核の検査条件を保つことを示す。`RouteBase`、`RouteEncoding`、`RouteOrbit`、`RouteNormalize` は実際の配置から整列した表を得る。型Iでは対角の値が等しいときにも表全体を比較する。交換は核の点名の変更であり、10点側全体の自己同型を仮定しない。
- `RouteFinalPairs`、`RouteReplay` は11点側を先に番号付けしたとき、外側の5点を降順に処理し、内部2辺を大きい端点の降順で選べば必要な行を尽くすことを示す。`RouteEdgeCount` は核の外側5点の中に未使用の対が1組だけあることから、行に使える辺数を求める。実際の列挙結果は外部検査に依存する。
- `IncreasingSearch`、`IncreasingTrace` は三つ組を完成させる点を除きながら点を昇順で追加する探索を扱う。指定した大きさの独立集合ごとに選択経路がちょうど1つある。`SearchMaximum`、`SearchRank` は残点数による枝刈り、順序付きの対での線形性検査、点の連番への付け替えと最大値の対応を示す。
- `NineColumns` は各点を含む9点集合を列として、三つ組の3列の共通部分を全ブロックについて合併し、その補集合を数える方法を証明する。誘導制限に独立な9点が1組でもあれば、全体の独立数も9以上になる。
- `ConditionalTerms` の `terms_of_no_counterexample` は23点の反例がないという仮定 `NoCounterexample23` を使って27項を結合する。この仮定が必要なのは23～25点の3項だけである。
- `LeastMatching` は未処理の最小点を使わない場合と各相手に結ぶ場合に分ける別の列挙法を扱う。残る全対でも被覆できない枝は棄却できる。`RowClique` と `CliquePacking` は、被覆対象が空でなければ、行を頂点とし辺を共有しない行同士を結んだグラフのクリーク数（最大クリークの頂点数）が、同時に選べる行数の最大値に等しいことを示す。行同士が端点を共有することは許す。
- `EverySize`、`RowIndexSearch`、`ShortRows` は被覆後も行を伸ばす列挙と、最初の被覆で止める列挙を扱う。17点に独立な8点が存在するとき、行番号の昇順と残数による枝刈りで同時選択が可能かどうかを判定できる。
- `PairAll`、`SevenEdgeRows` は15点上の7辺の行と、覆われない1点を先に固定する完全マッチングの対応を示す。`RowControls` は15点では必要な行集合を、17点では指定した本数を同時に選べるかどうかを照合する根拠を与える。
- `SharedTests` は検査1～4で同じ生成過程を使える理由を示す。15点の検査3は三つ組が15個または16個、検査4は16個の系を参照する。17個の系も後続の生成には残す。検査2が16点で20～22個に絞る条件も、17点の生成には課さない。4検査の結果を仮定すると23点の反例は3通りの分割に絞られる。
- `LastShapes`、`ShapeCaps`、`ShapeClasses` は (11,7) の残る2型について、10点側の三つ組、次数、独立数6、局所上限を検証する。次数3の点の非隣接3点が三つ組になるかで両型を区別する。この次数分布の系が高々2類という `AtMostTwo` は外部列挙の仮定である。
- `ShapePattern`、`ShapeSizes`、`ShapeLabels` は、残す点の内部の三つ組と、元の10点側で使われずラベルを必要とする対を分ける。`ShapeRecords`、`ShapeRebuild`、`ShapeGrades` は制限を4種類の記録から復元し、19点では45個、20点では53個の三つ組を得る。点名を変更した後の独立9点も元の系の独立数の下限を与える。
- `ShapeCore`、`ShapeOrder`、`ShapeRanks` は16点の核の次数条件、左右の一斉交換と行の順序を扱う。`ShapeFree`、`ShapeTests`、`ShapeDistinct`、`ShapeMarks` はラベルと混合した三つ組の検査を扱う。星型で最後の点と追加の2点が作る三つ組には独立性を仮定しない。
- `ShapeGrow`、`ShapeScreen`、`ShapeInput`、`ShapeReduction` は行の昇順生成と選択した4点までの検査を扱う。`LastShapes.exclusion` は `AtMostTwo` と、条件を満たす19点・20点の各制限に独立9点が存在するという外部検査の結果 `TestEight` を使う。
- `SplitFive`、`SplitSix`、`SplitSeven` は3通りの分割から、検査5～8で排除する配置の必要条件を導く。検査5～7では元の系を使って行とラベルを表すが、元の系全体の独立数が8以下という仮定は検査結果に含めない。
- `FiniteTerms` の `FinalSplit.FiniteInputs` は検査1～8の帰結と代表分類の3条件を仮定する。分類の条件は11点10ブロックの代表、10点7ブロックの4代表または残りの次数分布への分類、その分布の同型類が高々2個であること。`FiniteInputs.exclude` はこれらから23点の反例を排除し、`FiniteInputs.terms` は27項をまとめて導く。
- `TwentyThree` の `System.upper23` は23点の三つ組数が83以下であることを示す。`System.range23` の下限79には、どの17点にも三つ組が28個以上あるという仮定がある。

1〜22点と26・27点は外部検査の仮定なしで証明済み。23〜25点の値は上記の有限検査と分類を仮定した結論である。Leanは外部プログラムの実行結果が各仮定を満たすことや実装全体の正しさを検証しない。公理検査でも定理の仮定は残る。
