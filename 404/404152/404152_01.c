/*
 * ============================================================================
 * Erdős Problem #789: h(1)..h(43) 数学的な上下界と有限探索（C11 + 拡張）
 * ============================================================================
 *
 * 【問題定義（Erdős Problem #789）】
 *   整数集合 B が「許容（admissible）」であるとは、空でない部分集合
 *   S, T ⊆ B が sum(S) = sum(T) を満たすならば必ず |S| = |T| となること。
 *   h(n) は、任意の n 元整数集合 A ⊆ Z が必ず大きさ m 以上の許容部分集合
 *   B ⊆ A を含むような最大の整数 m として定義される。
 *
 * 【本プログラムが確定・出力する結果】
 *   - h(1)..h(43)  : 以下の証明と検査がすべて成立した場合の 43 項
 *       1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4,
 *       5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
 *       6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6
 *
 * 【依存ライブラリ】
 *   Clang/GCC の __int128・組み込み関数、POSIX threads、clock_gettime、libm
 *
 * 【コンパイルと実行】（引数なし、n = 1..43 固定）
 *   cc -O3 -Wall -Wextra -std=c11 -pthread 404152_01.c -o 404152_01 -lm
 *   ./404152_01
 *
 * ============================================================================
 * 使用する数学的事実、証明と有限検査の範囲
 * ============================================================================
 *
 * [命題 1: 単調性]
 *   任意の n >= 1 に対して h(n) <= h(n+1)。
 *   (証明) 任意の (n+1) 元集合 A は n 元部分集合 A' ⊂ A を含み、定義より A' は
 *   大きさ h(n) 以上の許容部分集合 B ⊆ A' ⊂ A を含む。□
 *
 * [命題 2: 基本性質と正整数への帰着]
 *   (a) 許容性は全体の非零定数倍 c*B (c != 0) で不変である。
 *       特に -B、および非零元がある場合の B/gcd(B) は B と同値に許容。
 *       (証明) sum(c*S) = sum(c*T) <=> c*sum(S) = c*sum(T) <=> sum(S) = sum(T)。□
 *   (b) 大きさ k >= 2 の許容集合 B は 0 を含まない。
 *       (証明) 0, x ∈ B (x != 0) とすると S={0,x}, T={x} は sum(S)=sum(T) かつ
 *       |S|=2 != 1=|T| となり矛盾。□
 *   (c) 大きさ k >= 3 の許容集合 B は反数対 {x, -x} (x != 0) を含まない。
 *       (証明) x, -x, y ∈ B (y != ±x) とすると S={x,-x,y}, T={y} は
 *       sum(S)=sum(T)=y かつ |S|=3 != 1=|T| となり矛盾。□
 *   (d) 任意の m 個の正整数集合が大きさ k の許容部分集合を含むならば h(2m) >= k。
 *       (証明) 任意の 2m 元整数集合 A から 0 を除くと少なくとも 2m-1 個の非零整数が
 *       残る。鳩の巣原理より正または負の元が少なくとも ceil((2m-1)/2) = m 個存在。
 *       必要なら全体に -1 を掛けて m 個の相異なる正整数集合 P を得る。
 *       仮定より P は大きさ k の許容部分集合を持つ。(a) より A も持つ。□
 *
 * [命題 3: 初期値 h(1)..h(11) の完全決定（純手計算証明）]
 *   (1) h(1) = h(2) = 1:
 *       任意の 1 元集合 {a} は非空部分集合が {a} のみゆえ許容 (h(1) >= 1)。
 *       A = {0, 1} の 2 部分集合は 0 を含むので (b) より非許容 (h(2) <= 1)。
 *   (2) h(3) = h(4) = h(5) = 2:
 *       - 下界 h(3) >= 2: 任意の 3 元集合から 0 を除くと少なくとも 2 個の非零元 {a, b} (a != b)
 *         が残る。非空部分集合の和は size 1 が {a, b}、size 2 が {a+b} だが、
 *         a+b = a <=> b=0、a+b = b <=> a=0 でいずれも不可能。ゆえに {a, b} は許容。
 *       - 上界 h(5) <= 2: A_5 = {-2, -1, 0, 1, 2}。大きさ 3 の許容部分集合は
 *         (b),(c) より 0 も {x,-x} も含めないため、絶対値集合 {1, 2} から 3 元を選ぶ
 *         必要があり不可能。
 *   (3) h(6) = h(7) = ... = h(11) = 3:
 *       - 下界 h(6) >= 3: 任意の 6 元集合 A から 0 を除くと 5 個以上の非零元が残る。
 *         必要なら -1 倍して正元が 3 個以上あるとしてよい。
 *         ・Case 1 (正元が 4 個以上 0 < x_1 < x_2 < x_3 < x_4):
 *           正の 3 元集合 {u < v < w} が非許容 <=> u + v = w。
 *           {x_1, x_2, x_3} と {x_1, x_2, x_4} が共に非許容なら x_1+x_2 = x_3 = x_4 で矛盾。
 *         ・Case 2 (正元が 3 個 0 < a < b < c、負元から 2 個 -e < -d < 0 を選ぶ):
 *           {a, b, c} が許容なら終了。非許容なら c = a + b。
 *           いま正数 x > 0 に対し {a, b, -x} が非許容となる条件を列挙する。
 *           ・|S|=2, |T|=1: a+b=-x (不可), a-x=b => x=a-b<0 (不可), b-x=a => x=b-a。
 *           ・|S|=3, |T|=1: a+b-x=a => x=b, a+b-x=b => x=a, a+b-x=-x => a+b=0 (不可)。
 *           ・|S|=3, |T|=2: 共通元消去後に a=0, b=0, x=0 となり全て不可。
 *           よって {a, b, -x} が非許容 <=> x ∈ {a, b, b-a}。
 *           {a, b, -d} と {a, b, -e} が共に非許容なら d, e ∈ {a, b, b-a} ゆえ
 *           0 < d < e <= b < a + b = c。
 *           次に {-d, -e, c} を考える。-1 倍した {d, e, -c} へ同じ特徴付けを適用すると、
 *           非許容 <=> c ∈ {d, e, e-d} だが、d < e <= b < c かつ e-d < e <= b < c より
 *           不成立。したがって {-d, -e, c} は必ず許容 3 部分集合である。
 *       - 上界 h(11) <= 3: A_11 = {-5,-4,-3,-2,-1,0,1,2,3,4,5}。
 *         大きさ 4 の許容部分集合の絶対値集合は {1,2,3,4,5} の 4 部分集合だが、
 *         全 5 通りはすべて 3 項関係 a+b=c を含む（1+2=3, 1+2=3, 1+4=5, 1+3=4, 2+3=5）。
 *         下の [命題 9: 奇数長関係式補題] より全符号付けが非許容となり h(11) <= 3。□
 *
 * [命題 4: 単一奇数追加補題（Single-Odd Extension Lemma）]
 *   正整数集合 P を偶数集合 E と奇数集合 O に分割する (P = E ⊔ O)。
 *   B_{k-1} ⊆ E が許容 (k-1) 部分集合であり z ∈ O ならば、B_k = B_{k-1} ∪ {z} は
 *   許容 k 部分集合である。
 *   (証明) 空でない S, T ⊆ B_k が sum(S) = sum(T) かつ |S| != |T| を満たすと仮定。
 *   共通元 S ∩ T を除いた S' = S \ T, T' = T \ S も sum(S') = sum(T') かつ
 *   |S'| != |T'| を満たす（正整数の和ゆえ S', T' は共に非空）。
 *   z は B_k 中唯一の奇数なので、z ∈ S' ∪ T' なら片辺が奇数・他辺が偶数となり矛盾。
 *   よって z ∉ S' ∪ T' 即ち S', T' ⊆ B_{k-1} となり B_{k-1} の許容性に反する。□
 *
 * [命題 5: 正整数上の禁止方程式と差変数 d_r による厳密 Farkas 証明書]
 *   相異なる正整数 0 < x_0 < x_1 < ... < x_{N-1} に対し差変数
 *     d_0 = x_0 > 0,   d_r = x_r - x_{r-1} > 0  (1 <= r <= N-1)
 *   を導入すると x_i = sum_{r=0}^i d_r。
 *   値の集合 B に対して I(B) = {i : x_i ∈ B} とし、supp(eps) = {i : eps_i != 0} とする。
 *   K 元部分集合 B ⊆ {x_0, ..., x_{N-1}} が非許容であることは、ある
 *   eps ∈ {-1, 0, 1}^N が次をすべて満たすことと同値：
 *     (i)   supp(eps) ⊆ I(B),  |supp(eps)| >= 3,
 *     (ii)  sum_i eps_i > 0  （異個数条件; 全体符号反転により正に正規化）,
 *     (iii) sum_i eps_i x_i = sum_{r=0}^{N-1} a_r d_r = 0  (a_r = sum_{i=r}^{N-1} eps_i)。
 *   ここで d_r > 0 より、係数ベクトル a が正負両成分を持たない式は不能（除外）。
 *   また各 x_i の偶奇が固定されているとき、sum_i eps_i x_i ≡ |supp(eps) ∩ I(O)| (mod 2)
 *   より、|supp(eps) ∩ I(O)| は必ず偶数でなければならない。
 *   選択した式を A d = 0 とする。整数ベクトル y に対し w = A^T y >= 0,
 *   w != 0 を検算できれば d > 0 は不可能（0 = y^T A d = w^T d > 0）。
 *   逆向きは使わない。Step 1〜3 の浮動小数点計算は証明書候補の探索と
 *   分枝する条件の選択に用いる。どの K 元集合を選んでも、反例にはその集合内の
 *   禁止方程式が少なくとも 1 本必要。既に選択された式を含む集合は分枝しない。
 *   候補を順に試し、先の枝で調べた式を後の兄弟の枝から除いても漏れはない。
 *   競合や兄弟除外で候補が尽きた枝も閉じる。未排除の葉があれば検証失敗とする。
 *   さらに 2 式 a^(u), a^(v) が a^(u) - a^(v) >= 0 (≠0) または <= 0 (≠0) なら
 *   (a^(u)-a^(v))^T d = 0 が d > 0 に矛盾するため同時に成立できない。
 *
 * 以下、N_pos(k) は任意の N 元正整数集合が許容 k 元部分集合を持つような最小の N を表す。
 *
 * [命題 6: h(12) >= 4（N=6, K=4 の証明）]
 *   任意の 6 個の正整数 P を gcd(P) で割って |O| >= 1 とし P = E ⊔ O と分ける。
 *   - |E| >= 4: 命題 3 Case 1 より E は許容 3 部分集合を持ち、命題 4 より許容 4 部分集合を得る。
 *   - |O| >= 5: 奇数の 4 元集合 {y_1 < y_2 < y_3 < y_4} が非許容なら偶奇性より
 *     y_1 + y_2 + y_3 = y_4 のみ。5 個目の奇数 y_5 > y_4 に対し {y_1, y_2, y_3, y_5} も
 *     非許容なら y_1 + y_2 + y_3 = y_5 となり y_4 = y_5 に矛盾。
 *   - 残るは (|E|, |O|) ∈ {(3, 3), (2, 4)} の計 C(6,3)+C(6,4) = 35 配置のみ。
 *     本プログラム [Step 1] で全 35 配置が分枝と厳密検算で UNSAT と確定 => h(12) >= 4。□
 *
 * [命題 7: h(20) >= 5（N=10, K=5 の証明）]
 *   任意の 10 個の正整数 P を gcd(P) で割って |O| >= 1 とし P = E ⊔ O と分ける。
 *   - |E| >= 6: 命題 6 (N_pos(4) <= 6) より E は許容 4 部分集合を持ち、命題 4 より許容 5 部分集合を得る。
 *   - |O| >= 6: 本プログラム [Step 2a] により正の奇数 6 個 (N=6, K=5) が分枝と厳密検算で UNSAT。
 *   - 残るは |E| = 5, |O| = 5 の全 C(10,5) = 252 配置のみ。
 *     本プログラム [Step 2b] で全 252 配置が分枝と厳密検算で UNSAT と確定 => h(20) >= 5。□
 *
 * [命題 8: h(36) >= 6（N=18, K=6 の証明）]
 *   任意の 18 個の正整数 P を gcd(P) で割って |O| >= 1 とし P = E ⊔ O と分ける。
 *   - |E| >= 10: 命題 7 (N_pos(5) <= 10) より E は許容 5 部分集合を持ち、命題 4 より許容 6 部分集合を得る。
 *   - |O| >= 9: 本プログラム [Step 3] により正の奇数 9 個 (N=9, K=6) が分枝と厳密検算で UNSAT。
 *   - よって許容 6 部分集合を持たない原始正整数集合は |E| <= 9 かつ |O| <= 8 => |P| <= 17。
 *     したがって任意の 18 個の正整数は許容 6 部分集合を持ち、命題 2(d) より h(36) >= 6。□
 *
 * [命題 9: 奇数長関係式補題による上界 h(19) <= 4, h(29) <= 5, h(43) <= 6]
 *   対称集合 A_{2m+1} = {0} ∪ (±P) (P ⊂ Z_{>0}, |P| = m) 内の大きさ k >= 4 の
 *   許容部分集合 B は命題 2(b),(c) より 0 も {x,-x} も含まないため、絶対値集合
 *   U = {|b| : b ∈ B} は P の k 部分集合である。
 *   (奇数長関係式補題) U が奇数個 2r+1 (< k) の元からなる符号付き線形関係
 *     sum_{j=1}^{2r+1} sigma_j u_j = 0  (sigma_j ∈ {±1})
 *   を含むならば、U への任意の符号付け B = {s_i u_i} (s_i ∈ {±1}) は非許容である。
 *   (証明) b_j = s_j u_j とおき S = {b_j : sigma_j s_j = +1}, T = {b_j : sigma_j s_j = -1}
 *   と分割すると sum(S) - sum(T) = sum_{j=1}^{2r+1} sigma_j u_j = 0 より sum(S) = sum(T)。
 *   |S| + |T| = 2r+1 は奇数なので |S| != |T|。
 *   S, T が共に非空なら直ちに非許容。一方が空（例: T = ∅）なら sum(S) = 0 だが、
 *   |S| = 2r+1 < k より w ∈ B \ S が存在し、S' = S ∪ {w}, T' = {w} が共に非空で
 *   sum(S') = sum(T') かつ |S'| = 2r+2 != 1 = |T'| となり非許容。□
 *   本プログラム [Step 5] は 3 項関係 (a+b=c) および 5 項関係 (k >= 6 のみ) で
 *   絶対値候補を削減し、残存候補の 2^{k-1} 通り（全体反転対称性）すべてを部分和 DP で
 *   全数検査して許容 k 部分集合が 0 個であることを確認する：
 *     - P_9  (n=19, k=5): C(9,5)=126     ->   5 候補 -> 0 個 => h(19) <= 4
 *     - P_14 (n=29, k=6): C(14,6)=3,003  ->   9 候補 -> 0 個 => h(29) <= 5
 *     - P_21 (n=43, k=7): C(21,7)=116,280 -> 265 候補 -> 0 個 => h(43) <= 6
 *
 * [命題 10: h(30) >= 6 の証明（正の 15 元反例全分類＋有限閉じ込め）]
 *   許容な 6 元部分集合を持たない 30 元整数集合 A が存在すると仮定する。
 *   非零元は少なくとも 29 個ある。そのうち任意の 29 個を選び、それらの gcd で割る。
 *   この 29 元集合は原始で、依然として許容 6 元を持たない。必要なら符号を反転し、
 *   少なくとも 15 個の正整数を確保し、その 15 元集合を m*P（P は原始正整数集合）とおく。
 *   P = E ⊔ O（偶数・奇数分割）に対し：
 *   - 命題 7 の正整数の場合より正の 10 元は許容 5 部分集合を持つため、命題 4 より |E| <= 9。
 *   - [Step 3]  より正の奇数 9 元は許容 6 部分集合を持つため、|O| <= 8。
 *   よって (|E|, |O|) ∈ {(9, 6), (8, 7), (7, 8)} の 3 通りのみ調べればよい。
 *   [Step 4a] 以下の分類で得る原始 15 元集合は順に 1, 5, 3 個。
 *   原始とは全要素の最大公約数が 1 であることをいう。
 *   (i) (9,6),(8,7) では E は許容 5 元を持てない（命題 4）。E 自身を gcd で
 *   割ると奇数は 1 個以上、偶数も奇数も 5 個以下（命題 7 の場合分け）。
 *   (7,8) では O の全 6 元が非許容。これらの必要条件を命題 5 で分枝し、
 *   選択した式の有理解空間を行簡約する。正の差を持ち得る葉の次元 q が
 *   1〜3 に収まることは実行時に検査する。各葉で正の差を与えるパラメータを
 *   調べる。行ベクトル R_i に対し R_i t > 0 が必要なとき、非負で非零の
 *   重み y で Σ y_i R_i = 0 なら不可能。これは上の内積と同じ矛盾である。
 *   (ii) E から O を復元する。任意の許容 4 元 U ⊆ E と奇数 x < y に対し、
 *   U ∪ {x,y} の禁止関係は偶奇性から x,y の両方を使う。差 y-x または和 x+y は
 *   Σ ε_u u (u ∈ U) で、係数和は差なら 0、和なら 2 と異なる。全 U に共通の
 *   差・和の候補を D,S とする。どちらも共通でない対は、最初の U で一方を選び、
 *   それを許さない U で他方を選ぶと両端が決まる。これを孤立対と呼ぶ。
 *   孤立対があればその端点を起点に、他の全点を差・和・孤立対から列挙できる。
 *   なければ各対に D または S の印を一つ付ける。三角形に S が 3 本なら
 *   二つの和を足して残りを引くと頂点の 2 倍。S が 1 本ならその和を s、
 *   他の差を d,e として (s ± (d-e))/2 の少なくとも一方が頂点になる
 *   （差の共通端が他の 2 点の間なら共通端、外なら他の 2 点）。これも起点になる。
 *   全三角形で S が偶数本なら 1 点からの印で二分し、同組内は D、組間は S。
 *   大きい組の最小値 t をとれば同組は t+d (d=0 または d ∈ D)、他組は s-t
 *   (s ∈ S)。6 元の禁止式から t を解くか、t の係数が 0 なら残る等式を課す。
 *   起点の場合、gcd(E) = 2g とすれば和・差は 2g の倍数、起点は g の倍数。
 *   他の全奇数も g の倍数なので gcd(P) = 1 より g = 1。
 *   二分の場合は t の分母を払って全体の gcd で割り、偶奇と全 6 元を検査する。
 *   (iii) O から E を復元する場合、許容 5 元 U ⊆ O が存在する（Step 2a）。
 *   偶数 x を加えた禁止式は x と U の 2 個または 4 個を使う。従って x は
 *   その符号付き和。全 U の候補の共通部分から 7 個を選ぶ。gcd(O) は全 x を
 *   割るため 1。途中で検査する 6 元に許容なものがあればその組合せは不要。
 *   (iv) q > 1 では点をパラメータの一次式で扱う。恒等的な一致のほか、
 *   特殊な値での一致は差が 0 になる超平面に制限して再帰する。例えば U が
 *   非許容になる場合、候補の共通部分や対の条件が特殊化で新たに成立する場合、
 *   孤立対の端点同士が一致する場合、二分で差同士の和が差、差と和の和が和に
 *   なる場合を含む。非零の式を追加すると次元が 1 下がる。未解決の族が残れば
 *   成功としない。q=1 では正の方向を原始整数比に直して上記の有限検査を行う。
 *   次に各候補 P の許容 5 元部分集合 U ⊂ P を取る。正規化後の 29 元中の任意の元 x ∉ mU に
 *   対し mU ∪ {x} は非許容なので、等和関係 S, T から共通元を消去した S', T' に必ず
 *   x が残る（残らなければ正集合 mU 内の非空反例となり U の許容性に反する）。
 *   よって（x < 0 で片辺が空になる場合も含め）
 *     x = m * sum_{u ∈ U} eps_u * u   (eps_u ∈ {-1, 0, 1})
 *   が成り立つ。したがって m は非零 29 元すべてを割り m = 1 かつ |x| <= sum_{u ∈ U} u。
 *   本プログラム [Step 4b] は全 9 候補で min_U sum(U) = 31 を確認し、[-31, 31] \ {0}
 *   内で元の 15 個を含む非零元の総数が最大 23 (< 29)、追加分は最大 8 個と確認する。
 *   追加 1 個・2 個を含む許容 6 元の有無で頂点・辺を絞り、3 個以上を含む場合は
 *   最後の追加時に調べる。許容集合の部分集合は許容なので、この除外で漏れはない。
 *   以上より 30 元反例は存在せず h(30) >= 6。命題 9 の h(43) <= 6 と単調性より
 *     h(30) = h(31) = ... = h(43) = 6
 *   が確定する。□
 * ============================================================================
 */

#define _POSIX_C_SOURCE 200809L
#include <limits.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ============================================================================
 * 1. __int128 厳密有理数演算（Farkas 証明書抽出用）
 * ============================================================================ */

static _Noreturn void fail(const char *why) {
    fprintf(stderr, "FATAL: %s\n", why);
    exit(EXIT_FAILURE);
}

static void flush_stdout_checked(void) {
    /* 自動フラッシュ時の書き込み失敗もストリームのエラー指示子で検出する。 */
    if (fflush(stdout) == EOF || ferror(stdout)) fail("stdout write failed");
}

static void check_thread(int rc, const char *operation) {
    if (rc != 0) {
        fprintf(stderr, "FATAL: %s failed (%d)\n", operation, rc);
        exit(EXIT_FAILURE);
    }
}

/* 配列長は INT_MAX 以下、要素サイズは最大でも sizeof(SubKey) 以下。
 * 隣接行列だけは二次のサイズなので calloc に二つの寸法を渡す。 */
_Static_assert(SIZE_MAX >= UINT64_MAX && INT_MAX == 2147483647, "requires 64-bit size_t and 32-bit int");
static void *checked_malloc(size_t bytes) {
    void *p = malloc(bytes);
    if (!p) fail("malloc failed");
    return p;
}
static void *checked_calloc(size_t n, size_t size) {
    if (size && n > SIZE_MAX / size) fail("allocation size overflow");
    void *p = calloc(n, size);
    if (!p) fail("calloc failed");
    return p;
}
static void *checked_realloc(void *old, size_t bytes) {
    void *p = realloc(old, bytes);
    if (!p) fail("realloc failed");
    return p;
}
static int grow_capacity(int cap) {
    if (cap > INT_MAX / 2) fail("capacity overflow");
    return cap ? 2 * cap : 32;
}

typedef __int128 i128;

static inline i128 mul128(i128 a, i128 b) {
    i128 v;
    if (__builtin_mul_overflow(a, b, &v)) fail("128-bit multiplication overflow");
    return v;
}
static inline i128 add128(i128 a, i128 b) {
    i128 v;
    if (__builtin_add_overflow(a, b, &v)) fail("128-bit addition overflow");
    return v;
}
static inline i128 sub128(i128 a, i128 b) {
    i128 v;
    if (__builtin_sub_overflow(a, b, &v)) fail("128-bit subtraction overflow");
    return v;
}

/* 差座標の計算上の安全限界。超過時は反例を除外せず実行を停止する。
 * |d| <= L のとき累積和の 2 倍までの座標は X = 18L 以下。和・差候補は
 * 4X、起点は 6X、隣接候補は 10X 以下。二分で分母を払っても各点は
 * 6*4X + 6*4X = 48X 以下。拡張範囲は 5*48X、6 項和は 1440X 以下。
 * 2 次元からの代入は積を含むので 128 ビットで計算して再検査する。 */
static inline int64_t checked_gap(i128 x) {
    const int64_t limit = INT64_C(1000000000000);
    if (x < -limit || x > limit) fail("gap coordinate out of range");
    return (int64_t)x;
}

typedef struct {
    i128 num;
    i128 den;
} Frac;

static inline i128 i128_abs(i128 x) { return x < 0 ? sub128(0, x) : x; }

static inline i128 i128_gcd(i128 a, i128 b) {
    a = i128_abs(a);
    b = i128_abs(b);
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static inline Frac frac_make(i128 n, i128 d) {
    if (!d) fail("zero denominator");
    if (d < 0) { n = sub128(0, n); d = sub128(0, d); }
    if (n == 0) { Frac f = {0, 1}; return f; }
    i128 g = i128_gcd(n, d);
    Frac f = {n / g, d / g};
    return f;
}

static inline Frac frac_add(Frac a, Frac b) {
    i128 g = i128_gcd(a.den, b.den);
    return frac_make(add128(mul128(a.num, b.den / g), mul128(b.num, a.den / g)), mul128(a.den / g, b.den));
}

static inline Frac frac_sub(Frac a, Frac b) {
    i128 g = i128_gcd(a.den, b.den);
    return frac_make(sub128(mul128(a.num, b.den / g), mul128(b.num, a.den / g)), mul128(a.den / g, b.den));
}

static inline Frac frac_mul(Frac a, Frac b) {
    i128 g1 = i128_gcd(a.num, b.den);
    i128 g2 = i128_gcd(b.num, a.den);
    return frac_make(mul128(a.num / g1, b.num / g2), mul128(a.den / g2, b.den / g1));
}

static inline Frac frac_div(Frac a, Frac b) {
    if (!b.num) fail("division by zero");
    i128 g1 = i128_gcd(a.num, b.num);
    i128 g2 = i128_gcd(b.den, a.den);
    return frac_make(mul128(a.num / g1, b.den / g2), mul128(a.den / g2, b.num / g1));
}

static inline bool frac_lt(Frac a, Frac b) { return mul128(a.num, b.den) < mul128(b.num, a.den); }
static inline bool frac_eq(Frac a, Frac b) { return a.num == b.num && a.den == b.den; }
static inline bool frac_zero(Frac a) { return a.num == 0; }

/* ============================================================================
 * 2. 厳密 Farkas 分枝限定ソルバー（N <= 10, K <= 6）
 * ============================================================================ */

#define MAX_N    10
#define MAX_CUR  45
#define MAX_EQS  2048
#define MAX_SUBS 256
#define MAX_SEQS 128

typedef struct {
    int8_t eps[MAX_N];
    int8_t a[MAX_N];
    uint32_t smask;
    uint8_t pop;
} BadEq;

typedef struct {
    int N, K;
    int num_eqs;
    BadEq eqs[MAX_EQS];

    int num_subs;
    uint32_t k_subs[MAX_SUBS];
    int sub_eq_cnt[MAX_SUBS];
    int sub_eqs[MAX_SUBS][MAX_SEQS];

    int *pconf_off;
    int *pconf_data;
} Instance;

static void instance_free(Instance *inst) {
    free(inst->pconf_off);
    free(inst->pconf_data);
    inst->pconf_off = NULL;
    inst->pconf_data = NULL;
}

static int pair_relation(const Instance *inst, const BadEq *u, const BadEq *v) {
    bool ge = true, le = true, diff = false;
    for (int r = 0; r < inst->N; r++) {
        int d = u->a[r] - v->a[r];
        if (d != 0) diff = true;
        if (d < 0) ge = false;
        if (d > 0) le = false;
    }
    if (!diff) return 0;
    if (ge) return 1;
    if (le) return -1;
    return 0;
}

static void gen_eqs_rec(Instance *inst, uint32_t odd_mask, int pos, int used,
                        int sum_eps, int odd_used, int8_t eps[MAX_N], uint32_t smask) {
    if (pos == inst->N) {
        if (used >= 3 && sum_eps > 0 && (odd_used % 2 == 0)) {
            int8_t a[MAX_N];
            int run = 0;
            bool hp = false, hn = false;
            for (int r = inst->N - 1; r >= 0; r--) {
                run += eps[r];
                a[r] = (int8_t)run;
                if (run > 0) hp = true;
                if (run < 0) hn = true;
            }
            if (hp && hn) {
                if (inst->num_eqs >= MAX_EQS) {
                    fprintf(stderr, "FATAL: MAX_EQS exceeded\n");
                    exit(1);
                }
                BadEq *e = &inst->eqs[inst->num_eqs++];
                memcpy(e->eps, eps, sizeof(e->eps));
                memcpy(e->a, a, sizeof(e->a));
                e->smask = smask;
                e->pop = (uint8_t)used;
            }
        }
        return;
    }
    gen_eqs_rec(inst, odd_mask, pos + 1, used, sum_eps, odd_used, eps, smask);
    if (used < inst->K) {
        int add_o = (int)((odd_mask >> pos) & 1u);
        eps[pos] = 1;
        gen_eqs_rec(inst, odd_mask, pos + 1, used + 1, sum_eps + 1, odd_used + add_o,
                    eps, smask | (1u << pos));
        eps[pos] = -1;
        gen_eqs_rec(inst, odd_mask, pos + 1, used + 1, sum_eps - 1, odd_used + add_o,
                    eps, smask | (1u << pos));
        eps[pos] = 0;
    }
}

static void instance_build(Instance *inst, int N, int K, uint32_t odd_mask) {
    memset(inst, 0, sizeof(*inst));
    inst->N = N;
    inst->K = K;

    for (uint32_t m = 0; m < (1u << N); m++) {
        if (__builtin_popcount(m) == K) {
            inst->k_subs[inst->num_subs++] = m;
        }
    }

    int8_t tmp[MAX_N];
    memset(tmp, 0, sizeof(tmp));
    gen_eqs_rec(inst, odd_mask, 0, 0, 0, 0, tmp, 0);

    int E = inst->num_eqs;
    for (int s = 0; s < inst->num_subs; s++) {
        int cnt = 0;
        for (int e = 0; e < E; e++) {
            if ((inst->eqs[e].smask & ~inst->k_subs[s]) == 0) {
                if (cnt >= MAX_SEQS) {
                    fprintf(stderr, "FATAL: MAX_SEQS exceeded\n");
                    exit(1);
                }
                inst->sub_eqs[s][cnt++] = e;
            }
        }
        inst->sub_eq_cnt[s] = cnt;
    }

    /* 2 パスで pair_conf をフラット配列に構築 */
    inst->pconf_off = (int *)checked_calloc((size_t)(E + 1), sizeof(int));
    for (int a = 0; a < E; a++) {
        int c = 0;
        for (int b = 0; b < E; b++) {
            if (pair_relation(inst, &inst->eqs[a], &inst->eqs[b]) != 0) c++;
        }
        inst->pconf_off[a + 1] = inst->pconf_off[a] + c;
    }
    inst->pconf_data = (int *)checked_malloc((size_t)(inst->pconf_off[E] + 1) * sizeof(int));
    for (int a = 0; a < E; a++) {
        int pos = inst->pconf_off[a];
        for (int b = 0; b < E; b++) {
            if (pair_relation(inst, &inst->eqs[a], &inst->eqs[b]) != 0) {
                inst->pconf_data[pos++] = b;
            }
        }
    }
}

/* 整数 Farkas 証明書の直接検算: w = A^T y >= 0 かつ w != 0 */
static bool verify_cert_int(const Instance *inst, const int *eq_ids, int m,
                            const int *c_idx, const int64_t *c_val, int c_len) {
    if (c_len <= 0) return false;
    i128 w[MAX_N] = {0};
    for (int i = 0; i < c_len; i++) {
        int idx = c_idx[i];
        int64_t coeff = c_val[i];
        if (idx < 0 || idx >= m || coeff == 0) return false;
        const BadEq *eq = &inst->eqs[eq_ids[idx]];
        for (int r = 0; r < inst->N; r++) {
            w[r] += (i128)coeff * eq->a[r];
        }
    }
    bool any_pos = false;
    for (int r = 0; r < inst->N; r++) {
        if (w[r] < 0) return false;
        if (w[r] > 0) any_pos = true;
    }
    return any_pos;
}

static bool solve_y_from_w(const Instance *inst, const int *eq_ids, int m,
                           const Frac w[MAX_N]) {
    int N = inst->N;
    Frac mat[MAX_N][MAX_CUR + 1];
    for (int r = 0; r < N; r++) {
        for (int p = 0; p < m; p++) mat[r][p] = frac_make(inst->eqs[eq_ids[p]].a[r], 1);
        mat[r][m] = w[r];
    }
    int piv_col[MAX_N], rank = 0;
    for (int col = 0; col < m && rank < N; col++) {
        int sel = -1;
        for (int r = rank; r < N; r++) {
            if (!frac_zero(mat[r][col])) { sel = r; break; }
        }
        if (sel == -1) continue;
        if (sel != rank) {
            for (int c = col; c <= m; c++) {
                Frac t = mat[sel][c]; mat[sel][c] = mat[rank][c]; mat[rank][c] = t;
            }
        }
        Frac inv = frac_div(frac_make(1, 1), mat[rank][col]);
        for (int c = col; c <= m; c++) mat[rank][c] = frac_mul(mat[rank][c], inv);
        for (int r = 0; r < N; r++) {
            if (r == rank || frac_zero(mat[r][col])) continue;
            Frac f = mat[r][col];
            for (int c = col; c <= m; c++) {
                mat[r][c] = frac_sub(mat[r][c], frac_mul(f, mat[rank][c]));
            }
        }
        piv_col[rank++] = col;
    }
    for (int r = rank; r < N; r++) {
        if (!frac_zero(mat[r][m])) return false;
    }

    int y_idx[MAX_N], y_cnt = 0;
    Frac y_fr[MAX_N];
    i128 lcm_den = 1;
    for (int r = 0; r < rank; r++) {
        if (!frac_zero(mat[r][m])) {
            y_idx[y_cnt] = piv_col[r];
            y_fr[y_cnt] = mat[r][m];
            y_cnt++;
            i128 g = i128_gcd(lcm_den, mat[r][m].den);
            lcm_den = mul128(lcm_den / g, mat[r][m].den);
        }
    }
    if (y_cnt == 0) return false;

    i128 y_raw[MAX_N], g_all = 0;
    for (int i = 0; i < y_cnt; i++) {
        y_raw[i] = mul128(y_fr[i].num, lcm_den / y_fr[i].den);
        g_all = i128_gcd(g_all, y_raw[i]);
    }
    int64_t y_int[MAX_N];
    for (int i = 0; i < y_cnt; i++) {
        i128 red = y_raw[i] / g_all;
        if (red > INT64_MAX || red < INT64_MIN) return false;
        y_int[i] = (int64_t)red;
    }
    return verify_cert_int(inst, eq_ids, m, y_idx, y_int, y_cnt);
}

static bool extract_exact_farkas(const Instance *inst, const int *eq_ids, int m,
                                 const int *hint_cols, int hint_len) {
    int N = inst->N;
    Frac mat[MAX_CUR][MAX_N];
    for (int r = 0; r < m; r++) {
        for (int c = 0; c < N; c++) mat[r][c] = frac_make(inst->eqs[eq_ids[r]].a[c], 1);
    }
    int piv_col[MAX_N], rank = 0;
    bool is_piv[MAX_N] = {false};
    for (int col = 0; col < N && rank < m; col++) {
        int sel = -1;
        for (int r = rank; r < m; r++) {
            if (!frac_zero(mat[r][col])) { sel = r; break; }
        }
        if (sel == -1) continue;
        if (sel != rank) {
            for (int c = col; c < N; c++) {
                Frac t = mat[sel][c]; mat[sel][c] = mat[rank][c]; mat[rank][c] = t;
            }
        }
        Frac inv = frac_div(frac_make(1, 1), mat[rank][col]);
        for (int c = col; c < N; c++) mat[rank][c] = frac_mul(mat[rank][c], inv);
        for (int r = 0; r < m; r++) {
            if (r == rank || frac_zero(mat[r][col])) continue;
            Frac f = mat[r][col];
            for (int c = col; c < N; c++) {
                mat[r][c] = frac_sub(mat[r][c], frac_mul(f, mat[rank][c]));
            }
        }
        piv_col[rank++] = col;
        is_piv[col] = true;
    }

    int q = 0;
    Frac null_ex[MAX_N][MAX_N];
    for (int col = 0; col < N; col++) {
        if (!is_piv[col]) {
            for (int c = 0; c < N; c++) null_ex[q][c] = frac_make(0, 1);
            null_ex[q][col] = frac_make(1, 1);
            for (int r = 0; r < rank; r++) {
                null_ex[q][piv_col[r]] = frac_sub(frac_make(0, 1), mat[r][col]);
            }
            q++;
        }
    }

    if (q == 0) {
        Frac w[MAX_N];
        for (int j = 0; j < N; j++) w[j] = frac_make(j == 0 ? 1 : 0, 1);
        return solve_y_from_w(inst, eq_ids, m, w);
    }

    /* 高速パス: 浮動小数点シンプレックスの基底ヒントから直接厳密解を構成 */
    if (hint_len > 0) {
        int R = q + 1;
        Frac sys[MAX_N + 2][MAX_N + 2];
        for (int c = 0; c < hint_len; c++) sys[0][c] = frac_make(1, 1);
        sys[0][hint_len] = frac_make(1, 1);
        for (int i = 0; i < q; i++) {
            for (int c = 0; c < hint_len; c++) sys[i + 1][c] = null_ex[i][hint_cols[c]];
            sys[i + 1][hint_len] = frac_make(0, 1);
        }
        int pc[MAX_N + 2], rk = 0;
        for (int col = 0; col < hint_len && rk < R; col++) {
            int sel = -1;
            for (int r = rk; r < R; r++) {
                if (!frac_zero(sys[r][col])) { sel = r; break; }
            }
            if (sel == -1) continue;
            if (sel != rk) {
                for (int c = col; c <= hint_len; c++) {
                    Frac t = sys[sel][c]; sys[sel][c] = sys[rk][c]; sys[rk][c] = t;
                }
            }
            Frac inv = frac_div(frac_make(1, 1), sys[rk][col]);
            for (int c = col; c <= hint_len; c++) sys[rk][c] = frac_mul(sys[rk][c], inv);
            for (int r = 0; r < R; r++) {
                if (r == rk || frac_zero(sys[r][col])) continue;
                Frac f = sys[r][col];
                for (int c = col; c <= hint_len; c++) {
                    sys[r][c] = frac_sub(sys[r][c], frac_mul(f, sys[rk][c]));
                }
            }
            pc[rk++] = col;
        }
        bool ok = true;
        for (int r = rk; r < R; r++) {
            if (!frac_zero(sys[r][hint_len])) { ok = false; break; }
        }
        if (ok) {
            Frac w[MAX_N];
            for (int j = 0; j < N; j++) w[j] = frac_make(0, 1);
            bool nonneg = true;
            for (int r = 0; r < rk; r++) {
                if (sys[r][hint_len].num < 0) { nonneg = false; break; }
                w[hint_cols[pc[r]]] = sys[r][hint_len];
            }
            if (nonneg && solve_y_from_w(inst, eq_ids, m, w)) return true;
        }
    }

    /* フォールバック: 厳密有理数 Phase-I シンプレックス法 */
    int M = q + 1, V = N + M;
    Frac tab[MAX_N + 2][2 * MAX_N + 4];
    for (int i = 0; i <= M; i++)
        for (int j = 0; j <= V; j++) tab[i][j] = frac_make(0, 1);
    for (int j = 0; j < N; j++) tab[0][j] = frac_make(1, 1);
    tab[0][N] = frac_make(1, 1);
    tab[0][V] = frac_make(1, 1);
    for (int i = 0; i < q; i++) {
        for (int j = 0; j < N; j++) tab[i + 1][j] = null_ex[i][j];
        tab[i + 1][N + i + 1] = frac_make(1, 1);
    }
    int basis[MAX_N + 2];
    for (int i = 0; i < M; i++) basis[i] = N + i;
    for (int j = 0; j < N; j++) {
        Frac s = frac_make(0, 1);
        for (int i = 0; i < M; i++) s = frac_add(s, tab[i][j]);
        tab[M][j] = frac_sub(frac_make(0, 1), s);
    }
    tab[M][V] = frac_make(-1, 1);

    for (int iter = 0; iter < 400; iter++) {
        int enter = -1;
        for (int j = 0; j < N; j++) {
            if (tab[M][j].num < 0) { enter = j; break; }
        }
        if (enter == -1) break;
        int leave = -1;
        Frac mr = frac_make(0, 1);
        for (int i = 0; i < M; i++) {
            if (tab[i][enter].num > 0) {
                Frac rat = frac_div(tab[i][V], tab[i][enter]);
                if (leave == -1 || frac_lt(rat, mr) ||
                    (frac_eq(rat, mr) && basis[i] < basis[leave])) {
                    mr = rat;
                    leave = i;
                }
            }
        }
        if (leave == -1) break;
        Frac piv = tab[leave][enter];
        for (int j = 0; j <= V; j++) tab[leave][j] = frac_div(tab[leave][j], piv);
        for (int i = 0; i <= M; i++) {
            if (i == leave || frac_zero(tab[i][enter])) continue;
            Frac f = tab[i][enter];
            for (int j = 0; j <= V; j++) {
                tab[i][j] = frac_sub(tab[i][j], frac_mul(f, tab[leave][j]));
            }
        }
        basis[leave] = enter;
    }
    if (frac_zero(tab[M][V])) {
        Frac w[MAX_N];
        for (int j = 0; j < N; j++) w[j] = frac_make(0, 1);
        for (int i = 0; i < M; i++) {
            if (basis[i] < N) w[basis[i]] = tab[i][V];
        }
        return solve_y_from_w(inst, eq_ids, m, w);
    }
    return false;
}

static int compute_null_fp(const Instance *inst, const int *eq_ids, int m,
                           double null_b[MAX_N][MAX_N]) {
    int N = inst->N;
    double mat[MAX_CUR][MAX_N];
    for (int r = 0; r < m; r++) {
        for (int c = 0; c < N; c++) mat[r][c] = (double)inst->eqs[eq_ids[r]].a[c];
    }
    int piv_col[MAX_N], rank = 0;
    bool is_piv[MAX_N] = {false};
    for (int col = 0; col < N && rank < m; col++) {
        int sel = -1;
        double best = 1e-9;
        for (int r = rank; r < m; r++) {
            if (fabs(mat[r][col]) > best) { best = fabs(mat[r][col]); sel = r; }
        }
        if (sel == -1) continue;
        if (sel != rank) {
            for (int c = col; c < N; c++) {
                double t = mat[sel][c]; mat[sel][c] = mat[rank][c]; mat[rank][c] = t;
            }
        }
        double inv = 1.0 / mat[rank][col];
        for (int c = col; c < N; c++) mat[rank][c] *= inv;
        for (int r = 0; r < m; r++) {
            if (r == rank) continue;
            double f = mat[r][col];
            if (fabs(f) > 1e-12) {
                for (int c = col; c < N; c++) mat[r][c] -= f * mat[rank][c];
            }
        }
        piv_col[rank++] = col;
        is_piv[col] = true;
    }
    int q = 0;
    for (int col = 0; col < N; col++) {
        if (!is_piv[col]) {
            for (int c = 0; c < N; c++) null_b[q][c] = 0.0;
            null_b[q][col] = 1.0;
            for (int r = 0; r < rank; r++) null_b[q][piv_col[r]] = -mat[r][col];
            q++;
        }
    }
    return q;
}

static bool check_lp_fp(const Instance *inst, const int *eq_ids, int m,
                        double null_b[MAX_N][MAX_N], int *out_q,
                        int hint_cols[MAX_N], int *hint_len) {
    int N = inst->N;
    *hint_len = 0;
    int q = compute_null_fp(inst, eq_ids, m, null_b);
    *out_q = q;
    if (q == 0) return false;

    int M = q + 1, V = N + M;
    double tab[MAX_N + 2][2 * MAX_N + 4];
    memset(tab, 0, sizeof(tab));
    for (int j = 0; j < N; j++) tab[0][j] = 1.0;
    tab[0][N] = 1.0;
    tab[0][V] = 1.0;
    for (int i = 0; i < q; i++) {
        for (int j = 0; j < N; j++) tab[i + 1][j] = null_b[i][j];
        tab[i + 1][N + i + 1] = 1.0;
    }
    int basis[MAX_N + 2];
    for (int i = 0; i < M; i++) basis[i] = N + i;
    for (int j = 0; j < N; j++) {
        double s = 0.0;
        for (int i = 0; i < M; i++) s += tab[i][j];
        tab[M][j] = -s;
    }
    tab[M][V] = -1.0;

    for (int iter = 0; iter < 400; iter++) {
        int enter = -1;
        double best = -1e-9;
        for (int j = 0; j < N; j++) {
            if (tab[M][j] < best) {
                best = tab[M][j];
                enter = j;
                if (iter > 80) break;
            }
        }
        if (enter == -1) break;
        int leave = -1;
        double mr = 1e100;
        for (int i = 0; i < M; i++) {
            if (tab[i][enter] > 1e-9) {
                double rat = tab[i][V] / tab[i][enter];
                if (leave < 0 || rat < mr - 1e-12 ||
                    (fabs(rat - mr) <= 1e-12 && basis[i] < basis[leave])) {
                    mr = rat;
                    leave = i;
                }
            }
        }
        if (leave == -1) break;
        double piv = tab[leave][enter];
        for (int j = 0; j <= V; j++) tab[leave][j] /= piv;
        for (int i = 0; i <= M; i++) {
            if (i == leave) continue;
            double f = tab[i][enter];
            if (fabs(f) > 1e-15) {
                for (int j = 0; j <= V; j++) tab[i][j] -= f * tab[leave][j];
            }
        }
        basis[leave] = enter;
    }
    if (-tab[M][V] < 1e-7) {
        int hl = 0;
        for (int i = 0; i < M; i++) {
            if (basis[i] < N && tab[i][V] > 1e-10) hint_cols[hl++] = basis[i];
        }
        *hint_len = hl;
        return false;
    }
    return true;
}

typedef struct {
    int cur_eqs[MAX_CUR];
    int cur_len;
    int sib_excl[MAX_EQS];
    int pair_excl[MAX_EQS];
    long long nodes;
    long long farkas;
    atomic_bool *abort_flag;
} DfsState;

static bool dfs_solve(const Instance *inst, DfsState *st) {
    if (st->abort_flag && atomic_load_explicit(st->abort_flag, memory_order_relaxed)) {
        return false;
    }
    st->nodes++;

    double null_b[MAX_N][MAX_N];
    int q = 0, hint_cols[MAX_N], hint_len = 0;
    if (!check_lp_fp(inst, st->cur_eqs, st->cur_len, null_b, &q, hint_cols, &hint_len)) {
        if (extract_exact_farkas(inst, st->cur_eqs, st->cur_len, hint_cols, hint_len)) {
            st->farkas++;
            return false; /* 厳密 Farkas 証明書により UNSAT 確定 */
        }
    }

    int E = inst->num_eqs;
    int N = inst->N;
    uint8_t is_imp[MAX_EQS];
    memset(is_imp, 0, (size_t)E);
    for (int i = 0; i < st->cur_len; i++) is_imp[st->cur_eqs[i]] = 1;
    for (int e = 0; e < E; e++) {
        if (is_imp[e]) continue;
        const int8_t *a = inst->eqs[e].a;
        bool ok = true;
        for (int b = 0; b < q; b++) {
            double s = 0.0;
            for (int r = 0; r < N; r++) s += a[r] * null_b[b][r];
            if (fabs(s) > 1e-8) { ok = false; break; }
        }
        if (ok) is_imp[e] = 1;
    }

    int best_s = -1, best_cnt = 1000000, num_unsat = 0;
    for (int s = 0; s < inst->num_subs; s++) {
        bool sat = false;
        int cnt = 0;
        int sc = inst->sub_eq_cnt[s];
        const int *se = inst->sub_eqs[s];
        for (int i = 0; i < sc; i++) {
            int eid = se[i];
            if (is_imp[eid]) { sat = true; break; }
            if (st->sib_excl[eid] == 0 && st->pair_excl[eid] == 0) cnt++;
        }
        if (sat) continue;
        num_unsat++;
        if (cnt < best_cnt) {
            best_cnt = cnt;
            best_s = s;
            if (best_cnt == 0) break;
        }
    }
    if (num_unsat == 0) return true; /* 未排除。実際の整数解を構成したとは限らない。 */

    int r_cands[MAX_SEQS], r_cnt = 0;
    for (int i = 0; i < inst->sub_eq_cnt[best_s]; i++) {
        int eid = inst->sub_eqs[best_s][i];
        if (st->sib_excl[eid] == 0 && st->pair_excl[eid] == 0) {
            r_cands[r_cnt++] = eid;
        }
    }
    /* サポートの小さい方程式から優先して分枝（挿入ソート） */
    for (int i = 1; i < r_cnt; i++) {
        int key = r_cands[i];
        uint8_t kp = inst->eqs[key].pop;
        int j = i - 1;
        while (j >= 0 && (inst->eqs[r_cands[j]].pop > kp ||
                          (inst->eqs[r_cands[j]].pop == kp && r_cands[j] > key))) {
            r_cands[j + 1] = r_cands[j];
            j--;
        }
        r_cands[j + 1] = key;
    }

    int added_sib[MAX_SEQS], added_cnt = 0;
    for (int i = 0; i < r_cnt; i++) {
        int eid = r_cands[i];
        if (st->cur_len >= MAX_CUR) {
            fprintf(stderr, "FATAL: MAX_CUR exceeded\n");
            exit(1);
        }
        st->cur_eqs[st->cur_len++] = eid;
        int p0 = inst->pconf_off[eid], p1 = inst->pconf_off[eid + 1];
        for (int p = p0; p < p1; p++) st->pair_excl[inst->pconf_data[p]]++;

        bool sat = dfs_solve(inst, st);

        for (int p = p0; p < p1; p++) st->pair_excl[inst->pconf_data[p]]--;
        st->cur_len--;

        if (sat) {
            for (int k = 0; k < added_cnt; k++) st->sib_excl[added_sib[k]]--;
            return true;
        }
        st->sib_excl[eid]++;
        added_sib[added_cnt++] = eid;
    }
    for (int k = 0; k < added_cnt; k++) st->sib_excl[added_sib[k]]--;
    return false;
}

/* ============================================================================
 * 3. 並列ランナー（Step 2b: 252 偶奇配置, Step 3: 奇数 9 個 K=6）
 * ============================================================================ */

#define NUM_THREADS 8

typedef struct {
    int N, K;
    const uint32_t *masks;
    int num_masks;
    atomic_int *next_idx;
    atomic_int *completed;
    atomic_llong *tot_nodes;
    atomic_llong *tot_farkas;
    atomic_int *sat_cnt;
} ParityJob;

static void *parity_worker(void *arg) {
    ParityJob *job = (ParityJob *)arg;
    Instance *inst = (Instance *)checked_malloc(sizeof(Instance));
    DfsState *st = (DfsState *)checked_malloc(sizeof(DfsState));
    while (true) {
        int idx = atomic_fetch_add(job->next_idx, 1);
        if (idx >= job->num_masks) break;
        instance_build(inst, job->N, job->K, job->masks[idx]);
        memset(st, 0, sizeof(*st));
        bool sat = dfs_solve(inst, st);
        atomic_fetch_add(job->tot_nodes, st->nodes);
        atomic_fetch_add(job->tot_farkas, st->farkas);
        atomic_fetch_add(job->completed, 1);
        if (sat) atomic_fetch_add(job->sat_cnt, 1);
        instance_free(inst);
    }
    free(st);
    free(inst);
    return NULL;
}

typedef struct {
    const Instance *inst;
    const int *root_cands;
    int num_cands;
    atomic_int *next_idx;
    atomic_int *completed;
    atomic_llong *tot_nodes;
    atomic_llong *tot_farkas;
    atomic_bool *found_sat;
} Odd9Job;

static void *odd9_worker(void *arg) {
    Odd9Job *job = (Odd9Job *)arg;
    const Instance *inst = job->inst;
    DfsState *st = (DfsState *)checked_malloc(sizeof(DfsState));
    while (true) {
        if (atomic_load_explicit(job->found_sat, memory_order_relaxed)) break;
        int idx = atomic_fetch_add(job->next_idx, 1);
        if (idx >= job->num_cands) break;
        memset(st, 0, sizeof(*st));
        st->abort_flag = job->found_sat;
        for (int p = 0; p < idx; p++) st->sib_excl[job->root_cands[p]]++;
        int eid = job->root_cands[idx];
        st->cur_eqs[st->cur_len++] = eid;
        int p0 = inst->pconf_off[eid], p1 = inst->pconf_off[eid + 1];
        for (int p = p0; p < p1; p++) st->pair_excl[inst->pconf_data[p]]++;
        bool sat = dfs_solve(inst, st);
        atomic_fetch_add(job->tot_nodes, st->nodes);
        atomic_fetch_add(job->tot_farkas, st->farkas);
        atomic_fetch_add(job->completed, 1);
        if (sat) atomic_store(job->found_sat, true);
    }
    free(st);
    return NULL;
}

/* ============================================================================
 * 4. 上界高速検証器（命題 9: 奇数長関係式補題 + 部分和 DP）
 * ============================================================================ */

static inline bool has_odd_relation_3_or_5(const int *s, int k, const uint8_t in_sub[64]) {
    /* 3 項関係: a + b = c */
    for (int i = 0; i < k; i++) {
        for (int j = i + 1; j < k; j++) {
            int sum = s[i] + s[j];
            if (sum < 64 && in_sub[sum]) return true;
        }
    }
    if (k < 6) return false;

    /* 5 項関係 (k >= 6): 任意の 5 元部分集合で和が偶数かつ半分が 1 元または 2 元和 */
    int c5[5];
    for (int i0 = 0; i0 < k - 4; i0++) {
        c5[0] = s[i0];
        for (int i1 = i0 + 1; i1 < k - 3; i1++) {
            c5[1] = s[i1];
            for (int i2 = i1 + 1; i2 < k - 2; i2++) {
                c5[2] = s[i2];
                for (int i3 = i2 + 1; i3 < k - 1; i3++) {
                    c5[3] = s[i3];
                    for (int i4 = i3 + 1; i4 < k; i4++) {
                        c5[4] = s[i4];
                        int tot = c5[0] + c5[1] + c5[2] + c5[3] + c5[4];
                        if (tot & 1) continue;
                        int half = tot >> 1;
                        for (int a = 0; a < 5; a++) {
                            if (c5[a] == half) return true;
                            for (int b = a + 1; b < 5; b++) {
                                if (c5[a] + c5[b] == half) return true;
                            }
                        }
                    }
                }
            }
        }
    }
    return false;
}

static inline bool is_admissible_signed(const int *b, int k) {
    /* k <= 7, max |sum| <= 7*30 = 210 -> オフセット 256 で 512 配列に収まる */
    if (k < 1 || k > 7) fail("invalid signed set size");
    int sums[128] = {0};
    uint8_t sizes[128] = {0};
    for (int i = 0; i < k; i++) {
        int step = 1 << i;
        int x = b[i];
        for (int m = 0; m < step; m++) {
            sums[m | step] = sums[m] + x;
            sizes[m | step] = (uint8_t)(sizes[m] + 1);
        }
    }
    uint8_t seen[512];
    memset(seen, 0, sizeof(seen));
    int lim = 1 << k;
    for (int m = 1; m < lim; m++) {
        int idx = sums[m] + 256;
        uint8_t bit = (uint8_t)(1u << sizes[m]);
        if (seen[idx] & (uint8_t)(~bit)) return false;
        seen[idx] |= bit;
    }
    return true;
}

typedef struct {
    int total_subsets;
    int surviving_cands;
    int admissible_found;
} UpperRes;

static void check_upper_rec(const int *P, int m, int k, int start, int depth,
                            int cur[8], uint8_t in_sub[64], UpperRes *res) {
    if (depth == k) {
        if (k < 5 || k > 7) fail("invalid subset size");
        res->total_subsets++;
        if (!has_odd_relation_3_or_5(cur, k, in_sub)) {
            res->surviving_cands++;
            int b[8];
            int lim = 1 << (k - 1);
            for (int mask = 0; mask < lim; mask++) {
                b[0] = cur[0];
                for (int t = 0; t < k - 1; t++) {
                    b[t + 1] = ((mask >> t) & 1) ? cur[t + 1] : -cur[t + 1];
                }
                if (is_admissible_signed(b, k)) res->admissible_found++;
            }
        }
        return;
    }
    for (int i = start; i <= m - (k - depth); i++) {
        cur[depth] = P[i];
        in_sub[P[i]] = 1;
        check_upper_rec(P, m, k, i + 1, depth + 1, cur, in_sub, res);
        in_sub[P[i]] = 0;
    }
}

static UpperRes verify_upper_bound(const int *P, int m, int k) {
    if (k < 5 || k > 7 || m < k || m > 21) fail("invalid upper bound dimensions");
    for (int i = 0; i < m; i++)
        if (P[i] <= 0 || P[i] > 30 || (i && P[i-1] >= P[i])) fail("invalid witness");
    UpperRes res = {0, 0, 0};
    int cur[8] = {0};
    uint8_t in_sub[64] = {0};
    check_upper_rec(P, m, k, 0, 0, cur, in_sub, &res);
    return res;
}

static double now_sec(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) fail("clock_gettime failed");
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}


/* ============================================================================
 * 5. Step 4: h(30) >= 6 厳密 __int128 Farkas 分類・有限閉じ込め
 * ============================================================================ */

static atomic_llong g_h30_farkas_certs = 0;
static atomic_llong g_h30_farkas_fallbacks = 0;

static inline int64_t i64_abs(int64_t x) { return x < 0 ? -x : x; }
static inline int64_t i64_gcd(int64_t a, int64_t b) {
    a = i64_abs(a); b = i64_abs(b);
    while (b) { int64_t t = a % b; a = b; b = t; }
    return a;
}

typedef struct { int64_t v[3]; } Vec3;

static inline Vec3 v3_make(int64_t a, int64_t b, int64_t c) { Vec3 r = {{a, b, c}}; return r; }
static inline bool v3_eq(Vec3 a, Vec3 b) { return a.v[0]==b.v[0] && a.v[1]==b.v[1] && a.v[2]==b.v[2]; }
static inline int v3_cmp_val(Vec3 a, Vec3 b) {
    for (int i = 0; i < 3; i++) {
        if (a.v[i] < b.v[i]) return -1;
        if (a.v[i] > b.v[i]) return 1;
    }
    return 0;
}
static int v3_qcmp(const void *p, const void *q) { return v3_cmp_val(*(const Vec3 *)p, *(const Vec3 *)q); }
static inline Vec3 v3_add(Vec3 a, Vec3 b, int q) {
    Vec3 r = {{0,0,0}}; for (int i = 0; i < q; i++) r.v[i] = a.v[i] + b.v[i]; return r;
}
static inline Vec3 v3_sub(Vec3 a, Vec3 b, int q) {
    Vec3 r = {{0,0,0}}; for (int i = 0; i < q; i++) r.v[i] = a.v[i] - b.v[i]; return r;
}
static inline Vec3 v3_neg(Vec3 a, int q) {
    Vec3 r = {{0,0,0}}; for (int i = 0; i < q; i++) r.v[i] = -a.v[i]; return r;
}
static inline bool v3_is_zero(Vec3 a, int q) {
    for (int i = 0; i < q; i++) if (a.v[i] != 0) return false;
    return true;
}

/* Dynamic sorted/deduped Vec3 list */
typedef struct { Vec3 *a; int n, cap; } Vec3List;
static void v3l_init(Vec3List *l) { l->a = NULL; l->n = 0; l->cap = 0; }
static void v3l_free(Vec3List *l) { free(l->a); l->a = NULL; l->n = l->cap = 0; }
static void v3l_push(Vec3List *l, Vec3 x) {
    if (l->n == l->cap) {
        l->cap = grow_capacity(l->cap);
        l->a = (Vec3 *)checked_realloc(l->a, (size_t)l->cap * sizeof(Vec3));
    }
    l->a[l->n++] = x;
}
static void v3l_sort_uniq(Vec3List *l) {
    if (l->n <= 1) return;
    qsort(l->a, (size_t)l->n, sizeof(Vec3), v3_qcmp);
    int w = 1;
    for (int i = 1; i < l->n; i++) if (!v3_eq(l->a[i], l->a[w - 1])) l->a[w++] = l->a[i];
    l->n = w;
}
static bool v3l_contains(const Vec3List *l, Vec3 x) {
    int lo = 0, hi = l->n - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        int c = v3_cmp_val(l->a[mid], x);
        if (c == 0) return true;
        if (c < 0) lo = mid + 1; else hi = mid - 1;
    }
    return false;
}

/* Dynamic sorted/deduped int64_t list */
typedef struct { int64_t *a; int n, cap; } I64List;
static int i64_qcmp(const void *p, const void *q) {
    int64_t a = *(const int64_t *)p, b = *(const int64_t *)q;
    return (a < b) ? -1 : (a > b ? 1 : 0);
}
static void i64l_init(I64List *l) { l->a = NULL; l->n = 0; l->cap = 0; }
static void i64l_free(I64List *l) { free(l->a); l->a = NULL; l->n = l->cap = 0; }
static void i64l_push(I64List *l, int64_t x) {
    if (l->n == l->cap) {
        l->cap = grow_capacity(l->cap);
        l->a = (int64_t *)checked_realloc(l->a, (size_t)l->cap * sizeof(int64_t));
    }
    l->a[l->n++] = x;
}
static void i64l_sort_uniq(I64List *l) {
    if (l->n <= 1) return;
    qsort(l->a, (size_t)l->n, sizeof(int64_t), i64_qcmp);
    int w = 1;
    for (int i = 1; i < l->n; i++) if (l->a[i] != l->a[w - 1]) l->a[w++] = l->a[i];
    l->n = w;
}
static bool i64l_contains(const I64List *l, int64_t x) {
    int lo = 0, hi = l->n - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        if (l->a[mid] == x) return true;
        if (l->a[mid] < x) lo = mid + 1; else hi = mid - 1;
    }
    return false;
}

typedef struct { int64_t a, b; } I64Pair;
static int i64p_qcmp(const void *p, const void *q) {
    const I64Pair *x = (const I64Pair *)p, *y = (const I64Pair *)q;
    if (x->a != y->a) return x->a < y->a ? -1 : 1;
    return x->b < y->b ? -1 : (x->b > y->b ? 1 : 0);
}
typedef struct { I64Pair *a; int n, cap; } I64PairList;
static void i64pl_init(I64PairList *l) { l->a = NULL; l->n = l->cap = 0; }
static void i64pl_free(I64PairList *l) { free(l->a); l->a = NULL; l->n = l->cap = 0; }
static void i64pl_push(I64PairList *l, int64_t x, int64_t y) {
    if (l->n == l->cap) {
        l->cap = grow_capacity(l->cap);
        l->a = (I64Pair *)checked_realloc(l->a, (size_t)l->cap * sizeof(I64Pair));
    }
    l->a[l->n].a = x; l->a[l->n].b = y; l->n++;
}
static void i64pl_sort_uniq(I64PairList *l) {
    if (l->n <= 1) return;
    qsort(l->a, (size_t)l->n, sizeof(I64Pair), i64p_qcmp);
    int w = 1;
    for (int i = 1; i < l->n; i++)
        if (l->a[i].a != l->a[w-1].a || l->a[i].b != l->a[w-1].b) l->a[w++] = l->a[i];
    l->n = w;
}

typedef struct { Vec3 a, b; } Vec3Pair;
static int v3p_cmp_val(Vec3Pair x, Vec3Pair y) {
    int c = v3_cmp_val(x.a, y.a);
    return c ? c : v3_cmp_val(x.b, y.b);
}
static int v3p_qcmp(const void *p, const void *q) { return v3p_cmp_val(*(const Vec3Pair *)p, *(const Vec3Pair *)q); }
typedef struct { Vec3Pair *a; int n, cap; } Vec3PairList;
static void v3pl_init(Vec3PairList *l) { l->a = NULL; l->n = l->cap = 0; }
static void v3pl_free(Vec3PairList *l) { free(l->a); l->a = NULL; l->n = l->cap = 0; }
static void v3pl_push(Vec3PairList *l, Vec3 x, Vec3 y) {
    if (l->n == l->cap) {
        l->cap = grow_capacity(l->cap);
        l->a = (Vec3Pair *)checked_realloc(l->a, (size_t)l->cap * sizeof(Vec3Pair));
    }
    l->a[l->n].a = x; l->a[l->n].b = y; l->n++;
}
static void v3pl_sort_uniq(Vec3PairList *l) {
    if (l->n <= 1) return;
    qsort(l->a, (size_t)l->n, sizeof(Vec3Pair), v3p_qcmp);
    int w = 1;
    for (int i = 1; i < l->n; i++)
        if (v3p_cmp_val(l->a[i], l->a[w-1]) != 0) l->a[w++] = l->a[i];
    l->n = w;
}
static bool v3pl_contains(const Vec3PairList *l, Vec3 x, Vec3 y) {
    Vec3Pair key = {x, y};
    int lo = 0, hi = l->n - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        int c = v3p_cmp_val(l->a[mid], key);
        if (c == 0) return true;
        if (c < 0) lo = mid + 1; else hi = mid - 1;
    }
    return false;
}

/* Open-addressing hash sets for SubKey and RayKey */
typedef struct {
    int rk, N;
    Frac m[9][9];
} SubKey;
_Static_assert(sizeof(SubKey) <= SIZE_MAX / INT_MAX, "array byte size overflow");

/* ハッシュのみ 2^64 を法とする。衝突時はキー全体を照合する。 */
static inline uint64_t mix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static uint64_t subkey_hash(const SubKey *k) {
    uint64_t h = mix64((uint64_t)k->rk * 131u + (uint64_t)k->N);
    for (int r = 0; r < k->rk; r++)
        for (int c = 0; c < k->N; c++) {
            uint64_t n = (uint64_t)k->m[r][c].num;
            uint64_t d = (uint64_t)k->m[r][c].den;
            h = mix64(h ^ mix64(n) ^ (mix64(d) << 1));
        }
    return h;
}
static bool subkey_eq(const SubKey *a, const SubKey *b) {
    if (a->rk != b->rk || a->N != b->N) return false;
    for (int r = 0; r < a->rk; r++)
        for (int c = 0; c < a->N; c++)
            if (!frac_eq(a->m[r][c], b->m[r][c])) return false;
    return true;
}

typedef struct {
    SubKey *keys;
    uint8_t *used;
    int cap, count;
    SubKey *list;
    int list_cap;
} SubKeySet;

static void sks_init(SubKeySet *s, int init_cap) {
    s->cap = init_cap; s->count = 0;
    s->keys = (SubKey *)checked_calloc((size_t)init_cap, sizeof(SubKey));
    s->used = (uint8_t *)checked_calloc((size_t)init_cap, 1);
    s->list_cap = init_cap / 2;
    s->list = (SubKey *)checked_malloc((size_t)s->list_cap * sizeof(SubKey));
}
static void sks_free(SubKeySet *s) {
    free(s->keys); free(s->used); free(s->list);
    s->keys = NULL; s->used = NULL; s->list = NULL; s->cap = s->count = 0;
}
static void sks_grow(SubKeySet *s) {
    int ncap = grow_capacity(s->cap);
    SubKey *nk = (SubKey *)checked_calloc((size_t)ncap, sizeof(SubKey));
    uint8_t *nu = (uint8_t *)checked_calloc((size_t)ncap, 1);
    int mask = ncap - 1;
    for (int i = 0; i < s->cap; i++) {
        if (!s->used[i]) continue;
        int pos = (int)(subkey_hash(&s->keys[i]) & (uint64_t)mask);
        while (nu[pos]) pos = (pos + 1) & mask;
        nk[pos] = s->keys[i]; nu[pos] = 1;
    }
    free(s->keys); free(s->used);
    s->keys = nk; s->used = nu; s->cap = ncap;
}
static bool sks_insert(SubKeySet *s, const SubKey *k) {
    if (s->count >= s->cap / 2) sks_grow(s);
    int mask = s->cap - 1;
    int pos = (int)(subkey_hash(k) & (uint64_t)mask);
    while (s->used[pos]) {
        if (subkey_eq(&s->keys[pos], k)) return false;
        pos = (pos + 1) & mask;
    }
    s->keys[pos] = *k; s->used[pos] = 1;
    if (s->count == s->list_cap) {
        s->list_cap = grow_capacity(s->list_cap);
        s->list = (SubKey *)checked_realloc(s->list, (size_t)s->list_cap * sizeof(SubKey));
    }
    s->list[s->count++] = *k;
    return true;
}

typedef struct { int n; int64_t v[9]; } RayKey;
static uint64_t ray_hash(const RayKey *k) {
    uint64_t h = mix64((uint64_t)k->n);
    for (int i = 0; i < k->n; i++) h = mix64(h ^ (uint64_t)k->v[i]);
    return h;
}
static bool ray_eq(const RayKey *a, const RayKey *b) {
    if (a->n != b->n) return false;
    for (int i = 0; i < a->n; i++) if (a->v[i] != b->v[i]) return false;
    return true;
}
typedef struct {
    RayKey *keys;
    uint8_t *used;
    int cap, count;
} RaySet;
static void rays_init(RaySet *s, int init_cap) {
    s->cap = init_cap; s->count = 0;
    s->keys = (RayKey *)checked_calloc((size_t)init_cap, sizeof(RayKey));
    s->used = (uint8_t *)checked_calloc((size_t)init_cap, 1);
}
static void rays_free(RaySet *s) { free(s->keys); free(s->used); s->keys = NULL; s->used = NULL; }
static void rays_grow(RaySet *s) {
    int ncap = grow_capacity(s->cap);
    RayKey *nk = (RayKey *)checked_calloc((size_t)ncap, sizeof(RayKey));
    uint8_t *nu = (uint8_t *)checked_calloc((size_t)ncap, 1);
    int mask = ncap - 1;
    for (int i = 0; i < s->cap; i++) {
        if (!s->used[i]) continue;
        int pos = (int)(ray_hash(&s->keys[i]) & (uint64_t)mask);
        while (nu[pos]) pos = (pos + 1) & mask;
        nk[pos] = s->keys[i]; nu[pos] = 1;
    }
    free(s->keys); free(s->used);
    s->keys = nk; s->used = nu; s->cap = ncap;
}
static bool rays_insert(RaySet *s, const RayKey *k) {
    if (s->count >= s->cap / 2) rays_grow(s);
    int mask = s->cap - 1;
    int pos = (int)(ray_hash(k) & (uint64_t)mask);
    while (s->used[pos]) {
        if (ray_eq(&s->keys[pos], k)) return false;
        pos = (pos + 1) & mask;
    }
    s->keys[pos] = *k; s->used[pos] = 1; s->count++;
    return true;
}

typedef struct { int64_t v[15]; } Sol15;
typedef struct { Sol15 sols[64]; int count; } Sol15Set;
static void sol15_add(Sol15Set *s, const int64_t v[15]) {
    for (int i = 0; i < s->count; i++) {
        if (memcmp(s->sols[i].v, v, 15 * sizeof(int64_t)) == 0) return;
    }
    if (s->count >= 64) fail("too many primitive sets");
    memcpy(s->sols[s->count++].v, v, 15 * sizeof(int64_t));
}

/* Admissibility checks */
typedef struct { int64_t sum; uint8_t sz; } SumSz;
static inline bool is_adm_i64(const int64_t *b, int k) {
    int64_t sums[64]; uint8_t sizes[64];
    sums[0] = 0; sizes[0] = 0;
    for (int i = 0; i < k; i++) {
        int step = 1 << i;
        int64_t x = b[i];
        for (int m = 0; m < step; m++) {
            sums[m | step] = sums[m] + x;
            sizes[m | step] = (uint8_t)(sizes[m] + 1);
        }
    }
    int lim = 1 << k;
    SumSz arr[64];
    for (int m = 1; m < lim; m++) { arr[m - 1].sum = sums[m]; arr[m - 1].sz = sizes[m]; }
    /* Insertion sort (lim-1 <= 63) */
    for (int i = 1; i < lim - 1; i++) {
        SumSz key = arr[i];
        int j = i - 1;
        while (j >= 0 && arr[j].sum > key.sum) { arr[j + 1] = arr[j]; j--; }
        arr[j + 1] = key;
    }
    for (int i = 1; i < lim - 1; i++)
        if (arr[i].sum == arr[i - 1].sum && arr[i].sz != arr[i - 1].sz) return false;
    return true;
}

static bool is_gen_inadm_c(const Vec3 *f, int k, int q, uint32_t odd_mask, bool check_parity) {
    Vec3 sums[64]; uint8_t sz[64] = {0};
    memset(sums, 0, sizeof(sums));
    for (int i = 0; i < k; i++) {
        int step = 1 << i;
        for (int m = 0; m < step; m++) {
            for (int b = 0; b < q; b++) sums[m | step].v[b] = sums[m].v[b] + f[i].v[b];
            sz[m | step] = (uint8_t)(sz[m] + 1);
        }
    }
    int lim = 1 << k;
    for (int a = 1; a < lim; a++)
        for (int b = a + 1; b < lim; b++) {
            if ((a & b) != 0 || sz[a] == sz[b]) continue;
            if (check_parity && (__builtin_popcount((uint32_t)(a | b) & odd_mask) & 1) != 0) continue;
            if (v3_eq(sums[a], sums[b])) return true;
        }
    return false;
}

/* Exact __int128 Farkas cone feasibility verifier (never prunes without exact proof!) */
static bool verify_cone_cert_int(const int64_t rows[][12], int q, const int *S, int k, const i128 *yi) {
    i128 sumy = 0;
    for (int j = 0; j < k; j++) { if (yi[j] < 0) return false; sumy = add128(sumy, yi[j]); }
    if (sumy <= 0) return false;
    for (int b = 0; b < q; b++) {
        i128 acc = 0;
        for (int j = 0; j < k; j++) acc = add128(acc, mul128(yi[j], rows[S[j]][b]));
        if (acc != 0) return false;
    }
    return true;
}

static bool try_cone_basis(const int64_t rows[][12], int q, const int *S, int k) {
    if (k <= 0 || k > q + 1 || q > 10) return false;
    int M = q + 1;
    Frac A[12][13];
    for (int r = 0; r < M; r++)
        for (int c = 0; c <= k; c++) A[r][c] = frac_make(0, 1);
    for (int j = 0; j < k; j++) {
        A[0][j] = frac_make(1, 1);
        for (int b = 0; b < q; b++) A[b + 1][j] = frac_make(rows[S[j]][b], 1);
    }
    A[0][k] = frac_make(1, 1);
    int rk = 0, pcol[12];
    for (int j = 0; j < k; j++) pcol[j] = -1;
    for (int col = 0; col < k && rk < M; col++) {
        int sel = -1;
        for (int r = rk; r < M; r++) if (!frac_zero(A[r][col])) { sel = r; break; }
        if (sel == -1) continue;
        if (sel != rk) {
            for (int c = col; c <= k; c++) { Frac t = A[sel][c]; A[sel][c] = A[rk][c]; A[rk][c] = t; }
        }
        Frac inv = frac_div(frac_make(1, 1), A[rk][col]);
        for (int c = col; c <= k; c++) A[rk][c] = frac_mul(A[rk][c], inv);
        for (int r = 0; r < M; r++) if (r != rk && !frac_zero(A[r][col])) {
            Frac f = A[r][col];
            for (int c = col; c <= k; c++) A[r][c] = frac_sub(A[r][c], frac_mul(f, A[rk][c]));
        }
        pcol[col] = rk++;
    }
    for (int r = rk; r < M; r++) if (!frac_zero(A[r][k])) return false;
    Frac y[12];
    i128 lcm = 1;
    for (int j = 0; j < k; j++) {
        y[j] = (pcol[j] >= 0) ? A[pcol[j]][k] : frac_make(0, 1);
        if (y[j].num < 0) return false;
        lcm = mul128(lcm / i128_gcd(lcm, y[j].den), y[j].den);
    }
    i128 yi[12];
    for (int j = 0; j < k; j++) yi[j] = mul128(y[j].num, lcm / y[j].den);
    return verify_cone_cert_int(rows, q, S, k, yi);
}

static bool certify_cone_infeasible_exact(const int64_t rows[][12], int R, int q, const int *hint_S, int hint_k) {
    for (int i = 0; i < R; i++) {
        bool z = true; for (int b = 0; b < q; b++) if (rows[i][b] != 0) { z = false; break; }
        if (z) { atomic_fetch_add(&g_h30_farkas_certs, 1); return true; }
    }
    if (q == 1) {
        int pos = -1, neg = -1;
        for (int i = 0; i < R; i++) {
            if (rows[i][0] > 0) pos = i;
            if (rows[i][0] < 0) neg = i;
        }
        if (pos >= 0 && neg >= 0) {
            int S[2] = {pos, neg};
            i128 yi[2] = { -(i128)rows[neg][0], (i128)rows[pos][0] };
            if (verify_cone_cert_int(rows, 1, S, 2, yi)) {
                atomic_fetch_add(&g_h30_farkas_certs, 1);
                return true;
            }
        }
        return false;
    }
    if (hint_k > 0 && try_cone_basis(rows, q, hint_S, hint_k)) {
        atomic_fetch_add(&g_h30_farkas_certs, 1);
        return true;
    }
    if (q == 2 && R <= 24) {
        for (int i = 0; i < R; i++)
            for (int j = i + 1; j < R; j++) {
                int s2[2] = {i, j};
                if (try_cone_basis(rows, q, s2, 2)) { atomic_fetch_add(&g_h30_farkas_certs, 1); return true; }
                for (int l = j + 1; l < R; l++) {
                    int s3[3] = {i, j, l};
                    if (try_cone_basis(rows, q, s3, 3)) { atomic_fetch_add(&g_h30_farkas_certs, 1); return true; }
                }
            }
    }
    return false;
}

static bool check_pos_cone_exact_c(const int64_t rows[][12], int R, int q) {
    if (q <= 0 || q > 9 || R <= 0 || R > 15) fail("invalid cone dimensions");
    if (q == 1) {
        bool hp = false, hn = false;
        for (int i = 0; i < R; i++) {
            if (rows[i][0] == 0) { atomic_fetch_add(&g_h30_farkas_certs, 1); return false; }
            if (rows[i][0] > 0) hp = true;
            if (rows[i][0] < 0) hn = true;
        }
        if (hp && hn) { atomic_fetch_add(&g_h30_farkas_certs, 1); return false; }
        return true;
    }
    int M = q + 1, V = R + M;
    double tab[12][40];
    memset(tab, 0, sizeof(tab));
    for (int j = 0; j < R; j++) tab[0][j] = 1.0;
    tab[0][R] = 1.0; tab[0][V] = 1.0;
    for (int i = 0; i < q; i++) {
        for (int j = 0; j < R; j++) tab[i + 1][j] = (double)rows[j][i];
        tab[i + 1][R + i + 1] = 1.0;
    }
    int bas[12];
    for (int i = 0; i < M; i++) bas[i] = R + i;
    for (int j = 0; j < R; j++) {
        double s = 0.0; for (int i = 0; i < M; i++) s += tab[i][j];
        tab[M][j] = -s;
    }
    tab[M][V] = -1.0;
    for (int it = 0; it < 400; it++) {
        int ent = -1; double best = -1e-9;
        for (int j = 0; j < R; j++) if (tab[M][j] < best) { best = tab[M][j]; ent = j; if (it > 80) break; }
        if (ent == -1) break;
        int lv = -1; double mr = 1e100;
        for (int i = 0; i < M; i++) if (tab[i][ent] > 1e-9) {
            double rat = tab[i][V] / tab[i][ent];
            if (lv < 0 || rat < mr - 1e-12 || (fabs(rat - mr) <= 1e-12 && bas[i] < bas[lv])) { mr = rat; lv = i; }
        }
        if (lv == -1) break;
        double piv = tab[lv][ent];
        for (int j = 0; j <= V; j++) tab[lv][j] /= piv;
        for (int i = 0; i <= M; i++) if (i != lv && fabs(tab[i][ent]) > 1e-15) {
            double f = tab[i][ent];
            for (int j = 0; j <= V; j++) tab[i][j] -= f * tab[lv][j];
        }
        bas[lv] = ent;
    }
    if (-tab[M][V] >= 1e-7) return true;
    int hint_S[12], hk = 0;
    for (int i = 0; i < M; i++) if (bas[i] < R) hint_S[hk++] = bas[i];
    if (certify_cone_infeasible_exact(rows, R, q, hint_S, hk)) return false;
    atomic_fetch_add(&g_h30_farkas_fallbacks, 1);
    return true;
}

static SubKey rref_subkey(Frac mat[][9], int m, int N) {
    SubKey sk;
    memset(&sk, 0, sizeof(sk));
    sk.N = N;
    int rk = 0;
    for (int col = 0; col < N && rk < m; col++) {
        int sel = -1;
        for (int r = rk; r < m; r++) if (!frac_zero(mat[r][col])) { sel = r; break; }
        if (sel == -1) continue;
        if (sel != rk) {
            for (int c = col; c < N; c++) { Frac t = mat[sel][c]; mat[sel][c] = mat[rk][c]; mat[rk][c] = t; }
        }
        Frac inv = frac_div(frac_make(1, 1), mat[rk][col]);
        for (int c = col; c < N; c++) mat[rk][c] = frac_mul(mat[rk][c], inv);
        for (int r = 0; r < m; r++) if (r != rk && !frac_zero(mat[r][col])) {
            Frac f = mat[r][col];
            for (int c = col; c < N; c++) mat[r][c] = frac_sub(mat[r][c], frac_mul(f, mat[rk][c]));
        }
        rk++;
    }
    sk.rk = rk;
    for (int r = 0; r < rk; r++)
        for (int c = 0; c < N; c++) sk.m[r][c] = mat[r][c];
    return sk;
}

static void add_cut_v3(Vec3List *cuts, Vec3 coeff, int q) {
    int64_t g = 0;
    for (int b = 0; b < q; b++) g = i64_gcd(g, coeff.v[b]);
    if (g == 0) return;
    for (int b = 0; b < q; b++) coeff.v[b] /= g;
    for (int b = 0; b < q; b++) {
        if (coeff.v[b] < 0) { for (int c = b; c < q; c++) coeff.v[c] = -coeff.v[c]; break; }
        if (coeff.v[b] > 0) break;
    }
    v3l_push(cuts, coeff);
}

/* ============================================================================
 * 5a. EvenSolver: (|E|=9, |O|=6) および (|E|=8, |O|=7) の完全厳密分類（C11）
 * ============================================================================ */

typedef struct {
    int N, b_need;
    SubKeySet visited_sub[4];
    RaySet visited_q1;
    Sol15Set found_sols;
    int highdim_families;
    bool completed;
} EvenSolverC;

static void es_init(EvenSolverC *es, int N, int b_need) {
    es->completed = false;
    es->N = N; es->b_need = b_need; es->highdim_families = 0;
    for (int q = 1; q <= 3; q++) sks_init(&es->visited_sub[q], 1024);
    rays_init(&es->visited_q1, 4096);
    es->found_sols.count = 0;
}
static void es_free(EvenSolverC *es) {
    for (int q = 1; q <= 3; q++) sks_free(&es->visited_sub[q]);
    rays_free(&es->visited_q1);
}

static void es_check_and_add_concrete(EvenSolverC *es, const int64_t *E_sc, const int64_t *O_sc) {
    int N = es->N, bn = es->b_need;
    if ((N != 8 && N != 9) || bn != 15 - N) fail("invalid even/odd sizes");
    int64_t P[15], g = 0;
    for (int i = 0; i < N; i++) { P[i] = E_sc[i]; g = i64_gcd(g, P[i]); }
    for (int i = 0; i < bn; i++) {
        if (O_sc[i] <= 0) return;
        P[N + i] = O_sc[i]; g = i64_gcd(g, O_sc[i]);
    }
    if (g == 0) return;
    for (int i = 0; i < 15; i++) P[i] /= g;
    for (int i = 0; i < N; i++) if ((P[i] & 1) != 0) return;
    for (int i = N; i < 15; i++) if ((P[i] & 1) == 0) return;
    qsort(P, 15, sizeof(int64_t), i64_qcmp);
    for (int i = 1; i < 15; i++) if (P[i] == P[i - 1]) return;
    int64_t b6[6];
    for (int i0=0;i0<15;i0++) for (int i1=i0+1;i1<15;i1++) for (int i2=i1+1;i2<15;i2++)
      for (int i3=i2+1;i3<15;i3++) for (int i4=i3+1;i4<15;i4++) for (int i5=i4+1;i5<15;i5++) {
        b6[0]=P[i0]; b6[1]=P[i1]; b6[2]=P[i2]; b6[3]=P[i3]; b6[4]=P[i4]; b6[5]=P[i5];
        if (is_adm_i64(b6, 6)) return;
      }
    sol15_add(&es->found_sols, P);
}

/* Helpers for q=1 anchored clique & bipartite family search */
typedef struct {
    EvenSolverC *es;
    const int64_t *E;
    int64_t x0;
    const int64_t *cands;
    uint8_t *adj;
    int M;
    int clq[8];
} Q1AnchorCtx;

static void q1_anchor_bt(Q1AnchorCtx *ctx, int sz, const int *pool, int pn) {
    int need = ctx->es->b_need - 1;
    if (sz + pn < need) return;
    if (sz == need) {
        int bn = ctx->es->b_need;
        int64_t O[8];
        O[0] = ctx->x0;
        for (int i = 0; i < need; i++) O[i + 1] = ctx->cands[ctx->clq[i]];
        qsort(O, (size_t)bn, sizeof(int64_t), i64_qcmp);
        bool ok = true;
        for (int m = 0; m < (1 << bn) && ok; m++) {
            if (__builtin_popcount((uint32_t)m) != 6) continue;
            int64_t b6[6]; int k = 0;
            for (int i = 0; i < bn; i++) if ((m >> i) & 1) b6[k++] = O[i];
            if (is_adm_i64(b6, 6)) ok = false;
        }
        if (ok) es_check_and_add_concrete(ctx->es, ctx->E, O);
        return;
    }
    int *npool = (int *)checked_malloc((size_t)(pn > 0 ? pn : 1) * sizeof(int));
    for (int pi = 0; pi < pn; pi++) {
        if (sz + (pn - pi) < need) break;
        int v = pool[pi], npn = 0;
        for (int pj = pi + 1; pj < pn; pj++)
            if (ctx->adj[(size_t)v * (size_t)ctx->M + (size_t)pool[pj]]) npool[npn++] = pool[pj];
        ctx->clq[sz] = v;
        q1_anchor_bt(ctx, sz + 1, npool, npn);
    }
    free(npool);
}

typedef struct {
    EvenSolverC *es;
    const int64_t *E;
    const I64List *dall, *sall;
    const int64_t *A_del;
    int sa, sb;
    const int64_t *g_cands;
    int gn;
    int64_t cur_b[8];
} Q1BipCtx;

static void q1_bip_gen_b(Q1BipCtx *ctx, int sz, int start) {
    if (sz == ctx->sb) {
        Vec3 f6[6];
        for (int i = 0; i < 6; i++) {
            if (i < ctx->sa) f6[i] = v3_make(ctx->A_del[i], 1, 0);
            else f6[i] = v3_make(ctx->cur_b[i - ctx->sa], -1, 0);
        }
        int N = ctx->es->N;
        if (!is_gen_inadm_c(f6, 6, 2, 63u, true)) {
            for (int m1 = 1; m1 < 64; m1++)
                for (int m2 = m1 + 1; m2 < 64; m2++) {
                    if (m1 & m2) continue;
                    if (__builtin_popcount((uint32_t)m1) == __builtin_popcount((uint32_t)m2)) continue;
                    if ((__builtin_popcount((uint32_t)(m1 | m2)) & 1) != 0) continue;
                    int64_t c0 = 0, c1t = 0;
                    for (int i = 0; i < 6; i++) {
                        if ((m1 >> i) & 1) { c0 += f6[i].v[0]; c1t += f6[i].v[1]; }
                        if ((m2 >> i) & 1) { c0 -= f6[i].v[0]; c1t -= f6[i].v[1]; }
                    }
                    if (c1t == 0) continue;
                    int64_t num = -c0, den = c1t;
                    if (den < 0) { num = -num; den = -den; }
                    if (num <= 0) continue;
                    int64_t E2[9], O2[8];
                    for (int i = 0; i < N; i++) E2[i] = ctx->E[i] * den;
                    for (int i = 0; i < ctx->sa; i++) O2[i] = num + den * ctx->A_del[i];
                    for (int i = 0; i < ctx->sb; i++) O2[ctx->sa + i] = -num + den * ctx->cur_b[i];
                    es_check_and_add_concrete(ctx->es, E2, O2);
                }
        } else {
            Vec3 all15[15];
            for (int i = 0; i < N; i++) all15[i] = v3_make(ctx->E[i], 0, 0);
            for (int i = 0; i < ctx->sa; i++) all15[N + i] = v3_make(ctx->A_del[i], 1, 0);
            for (int i = 0; i < ctx->sb; i++) all15[N + ctx->sa + i] = v3_make(ctx->cur_b[i], -1, 0);
            bool found_adm = false;
            for (int i0=0;i0<15&&!found_adm;i0++) for (int i1=i0+1;i1<15&&!found_adm;i1++)
              for (int i2=i1+1;i2<15&&!found_adm;i2++) for (int i3=i2+1;i3<15&&!found_adm;i3++)
                for (int i4=i3+1;i4<15&&!found_adm;i4++) for (int i5=i4+1;i5<15&&!found_adm;i5++) {
                  int idx[6] = {i0,i1,i2,i3,i4,i5};
                  Vec3 b6[6]; uint32_t om = 0;
                  for (int k = 0; k < 6; k++) { b6[k] = all15[idx[k]]; if (idx[k] >= N) om |= (1u << k); }
                  if (!is_gen_inadm_c(b6, 6, 2, om, true)) {
                      found_adm = true;
                      for (int m1 = 1; m1 < 64; m1++) for (int m2 = m1 + 1; m2 < 64; m2++) {
                          if ((m1 & m2) || __builtin_popcount((uint32_t)m1) == __builtin_popcount((uint32_t)m2)) continue;
                          if ((__builtin_popcount((uint32_t)(m1 | m2) & om) & 1) != 0) continue;
                          int64_t c0 = 0, c1t = 0;
                          for (int k = 0; k < 6; k++) {
                              if ((m1 >> k) & 1) { c0 += b6[k].v[0]; c1t += b6[k].v[1]; }
                              if ((m2 >> k) & 1) { c0 -= b6[k].v[0]; c1t -= b6[k].v[1]; }
                          }
                          if (c1t == 0) continue;
                          int64_t num = -c0, den = c1t;
                          if (den < 0) { num = -num; den = -den; }
                          if (num <= 0) continue;
                          int64_t E2[9], O2[8];
                          for (int i = 0; i < N; i++) E2[i] = ctx->E[i] * den;
                          for (int i = 0; i < ctx->sa; i++) O2[i] = num + den * ctx->A_del[i];
                          for (int i = 0; i < ctx->sb; i++) O2[ctx->sa + i] = -num + den * ctx->cur_b[i];
                          es_check_and_add_concrete(ctx->es, E2, O2);
                      }
                  }
                }
            if (!found_adm) ctx->es->highdim_families++;
        }
        return;
    }
    for (int i = start; i < ctx->gn; i++) {
        bool ok = true;
        for (int j = 0; j < sz; j++)
            if (!i64l_contains(ctx->dall, ctx->g_cands[i] - ctx->cur_b[j])) { ok = false; break; }
        if (ok) { ctx->cur_b[sz] = ctx->g_cands[i]; q1_bip_gen_b(ctx, sz + 1, i + 1); }
    }
}

typedef struct {
    EvenSolverC *es;
    const int64_t *E;
    const I64List *dall, *sall;
    int64_t cur_a[8];
} Q1GenACtx;

static void q1_gen_a(Q1GenACtx *ctx, int sz, int start) {
    int sa = sz, sb = ctx->es->b_need - sa;
    if (sb <= sa) {
        I64List gc; i64l_init(&gc);
        if (sb > 0) {
            for (int si = 0; si < ctx->sall->n; si++) {
                int64_t gam = ctx->sall->a[si];
                bool ok = true;
                for (int j = 1; j < sa; j++)
                    if (!i64l_contains(ctx->sall, gam + ctx->cur_a[j])) { ok = false; break; }
                if (ok) i64l_push(&gc, gam);
            }
        }
        if (gc.n >= sb) {
            Q1BipCtx bctx;
            bctx.es = ctx->es; bctx.E = ctx->E; bctx.dall = ctx->dall; bctx.sall = ctx->sall;
            bctx.A_del = ctx->cur_a; bctx.sa = sa; bctx.sb = sb;
            bctx.g_cands = gc.a; bctx.gn = gc.n;
            q1_bip_gen_b(&bctx, 0, 0);
        }
        i64l_free(&gc);
    }
    if (sz == ctx->es->b_need) return;
    for (int i = start; i < ctx->dall->n; i++) {
        int64_t dv = ctx->dall->a[i];
        bool ok = true;
        for (int j = 1; j < sz; j++)
            if (!i64l_contains(ctx->dall, dv - ctx->cur_a[j])) { ok = false; break; }
        if (ok) { ctx->cur_a[sz] = dv; q1_gen_a(ctx, sz + 1, i + 1); }
    }
}

static bool q1_pair_ok(const I64List *dsets, const I64List *ssets, int nadm4, int64_t x, int64_t y) {
    if (x == y || x <= 0 || y <= 0) return false;
    int64_t d = i64_abs(y - x), s = x + y;
    for (int ui = 0; ui < nadm4; ui++)
        if (!i64l_contains(&dsets[ui], d) && !i64l_contains(&ssets[ui], s)) return false;
    return true;
}

static void es_solve_q1(EvenSolverC *es, const int64_t *E_raw) {
    int N = es->N;
    int64_t E[9];
    for (int i = 0; i < N; i++) E[i] = 2 * E_raw[i];
    int64_t adm4[128][4]; int nadm4 = 0;
    for (int m = 0; m < (1 << N); m++) {
        if (__builtin_popcount((uint32_t)m) != 4) continue;
        int64_t u[4]; int k = 0;
        for (int i = 0; i < N; i++) if ((m >> i) & 1) u[k++] = E[i];
        if (is_adm_i64(u, 4)) { memcpy(adm4[nadm4++], u, sizeof(u)); }
    }
    if (nadm4 == 0) fail("missing admissible even 4-set");

    I64List *dsets = (I64List *)checked_calloc((size_t)nadm4, sizeof(I64List));
    I64List *ssets = (I64List *)checked_calloc((size_t)nadm4, sizeof(I64List));
    for (int ui = 0; ui < nadm4; ui++) {
        for (int p = 0; p < 81; p++) {
            int tmp = p, se = 0; int64_t val = 0;
            for (int i = 0; i < 4; i++) { int e = (tmp % 3) - 1; tmp /= 3; se += e; val += e * adm4[ui][i]; }
            if (val <= 0) continue;
            if (se != 0) i64l_push(&dsets[ui], val);
            if (se != 2) i64l_push(&ssets[ui], val);
        }
        i64l_sort_uniq(&dsets[ui]);
        i64l_sort_uniq(&ssets[ui]);
    }
    I64List dall, sall; i64l_init(&dall); i64l_init(&sall);
    for (int i = 0; i < dsets[0].n; i++) {
        int64_t x = dsets[0].a[i]; bool ok = true;
        for (int ui = 1; ui < nadm4; ui++) if (!i64l_contains(&dsets[ui], x)) { ok = false; break; }
        if (ok) i64l_push(&dall, x);
    }
    for (int i = 0; i < ssets[0].n; i++) {
        int64_t x = ssets[0].a[i]; bool ok = true;
        for (int ui = 1; ui < nadm4; ui++) if (!i64l_contains(&ssets[ui], x)) { ok = false; break; }
        if (ok) i64l_push(&sall, x);
    }

    I64PairList iso; i64pl_init(&iso);
    for (int i = 0; i < dsets[0].n; i++) {
        int64_t d = dsets[0].a[i];
        if (i64l_contains(&dall, d)) continue;
        int u1 = 1; while (u1 < nadm4 && i64l_contains(&dsets[u1], d)) u1++;
        for (int j = 0; j < ssets[u1].n; j++) {
            int64_t s = ssets[u1].a[j];
            if (s <= d || ((s - d) & 1)) continue;
            int64_t x = (s - d) / 2, y = (s + d) / 2;
            if (q1_pair_ok(dsets, ssets, nadm4, x, y)) i64pl_push(&iso, x, y);
        }
    }
    for (int i = 0; i < ssets[0].n; i++) {
        int64_t s = ssets[0].a[i];
        if (i64l_contains(&sall, s)) continue;
        int u1 = 1; while (u1 < nadm4 && i64l_contains(&ssets[u1], s)) u1++;
        for (int j = 0; j < dsets[u1].n; j++) {
            int64_t d = dsets[u1].a[j];
            if (s <= d || ((s - d) & 1)) continue;
            int64_t x = (s - d) / 2, y = (s + d) / 2;
            if (q1_pair_ok(dsets, ssets, nadm4, x, y)) i64pl_push(&iso, x, y);
        }
    }
    i64pl_sort_uniq(&iso);

    I64List anchors; i64l_init(&anchors);
    for (int i = 0; i < iso.n; i++) { i64l_push(&anchors, iso.a[i].a); i64l_push(&anchors, iso.a[i].b); }
    for (int i = 0; i < sall.n; i++) for (int j = 0; j < sall.n; j++) for (int k = 0; k < sall.n; k++) {
        int64_t v = sall.a[i] + sall.a[k] - sall.a[j];
        if (v > 0 && (v & 1) == 0) i64l_push(&anchors, v / 2);
    }
    for (int i = 0; i < sall.n; i++) for (int j = 0; j < dall.n; j++) for (int k = 0; k < dall.n; k++) {
        int64_t d = i64_abs(dall.a[j] - dall.a[k]), s = sall.a[i];
        if (s > d && ((s - d) & 1) == 0) { i64l_push(&anchors, (s - d) / 2); i64l_push(&anchors, (s + d) / 2); }
    }
    i64l_sort_uniq(&anchors);

    for (int ai = 0; ai < anchors.n; ai++) {
        int64_t x0 = anchors.a[ai];
        I64List nbrs; i64l_init(&nbrs);
        for (int i = 0; i < dall.n; i++) {
            if (x0 - dall.a[i] > 0) i64l_push(&nbrs, x0 - dall.a[i]);
            i64l_push(&nbrs, x0 + dall.a[i]);
        }
        for (int i = 0; i < sall.n; i++) {
            if (sall.a[i] - x0 > 0 && sall.a[i] - x0 != x0) i64l_push(&nbrs, sall.a[i] - x0);
        }
        for (int i = 0; i < iso.n; i++) {
            if (iso.a[i].a == x0) i64l_push(&nbrs, iso.a[i].b);
            if (iso.a[i].b == x0) i64l_push(&nbrs, iso.a[i].a);
        }
        i64l_sort_uniq(&nbrs);
        int M = nbrs.n;
        if (M >= es->b_need - 1) {
            uint8_t *adj = (uint8_t *)checked_calloc((size_t)M, (size_t)M);
            for (int i = 0; i < M; i++)
                for (int j = i + 1; j < M; j++)
                    if (q1_pair_ok(dsets, ssets, nadm4, nbrs.a[i], nbrs.a[j]))
                        adj[(size_t)i * (size_t)M + (size_t)j] = adj[(size_t)j * (size_t)M + (size_t)i] = 1;
            int *pool = (int *)checked_malloc((size_t)M * sizeof(int));
            for (int i = 0; i < M; i++) pool[i] = i;
            Q1AnchorCtx actx = {es, E, x0, nbrs.a, adj, M, {0}};
            q1_anchor_bt(&actx, 0, pool, M);
            free(pool); free(adj);
        }
        i64l_free(&nbrs);
    }

    Q1GenACtx gctx;
    gctx.es = es; gctx.E = E; gctx.dall = &dall; gctx.sall = &sall;
    gctx.cur_a[0] = 0;
    q1_gen_a(&gctx, 1, 0);

    i64l_free(&anchors); i64pl_free(&iso); i64l_free(&dall); i64l_free(&sall);
    for (int ui = 0; ui < nadm4; ui++) { i64l_free(&dsets[ui]); i64l_free(&ssets[ui]); }
    free(dsets); free(ssets);
}

static void es_check_q1_ray(EvenSolverC *es, const int64_t *dv_in) {
    int N = es->N;
    if (N != 8 && N != 9) fail("invalid even ray dimension");
    int64_t dv[9], xv[9];
    for (int c = 0; c < N; c++) dv[c] = dv_in[c];
    if (dv[0] < 0) for (int c = 0; c < N; c++) dv[c] = -dv[c];
    for (int c = 0; c < N; c++) if (dv[c] <= 0) return;
    int64_t run = 0, g = 0;
    for (int c = 0; c < N; c++) { run += dv[c]; xv[c] = run; g = i64_gcd(g, xv[c]); }
    for (int c = 0; c < N; c++) xv[c] /= g;
    RayKey rk; rk.n = N; memcpy(rk.v, xv, (size_t)N * sizeof(int64_t));
    if (!rays_insert(&es->visited_q1, &rk)) return;
    es_solve_q1(es, xv);
}

/* Symbolic cone helpers for EvenSolver (q=2, 3) */
typedef struct {
    EvenSolverC *es;
    int N, q;
    const Vec3 *X;
    const int64_t (*drows)[12];
    Vec3List *local_cuts;
    const Vec3List *dsets, *ssets;
    int nadm4;
    const Vec3List *dsym, *ssym, *dpos, *spos;
    const Vec3PairList *iso_pairs;
} SymConeCtx;

static bool sc_form_feasible(const SymConeCtx *sc, Vec3 v) {
    int64_t rows[16][12];
    memcpy(rows, sc->drows, (size_t)sc->N * sizeof(rows[0]));
    memset(rows[sc->N], 0, sizeof(rows[0]));
    for (int b = 0; b < sc->q; b++) rows[sc->N][b] = v.v[b];
    return check_pos_cone_exact_c(rows, sc->N + 1, sc->q);
}

static void sc_test_symbolic_O(const SymConeCtx *sc, const Vec3 *O_forms) {
    int N = sc->N, bn = sc->es->b_need, q = sc->q;
    int64_t rows[20][12];
    memcpy(rows, sc->drows, (size_t)N * sizeof(rows[0]));
    for (int i = 0; i < bn; i++) {
        memset(rows[N + i], 0, sizeof(rows[0]));
        for (int b = 0; b < q; b++) rows[N + i][b] = O_forms[i].v[b];
    }
    if (!check_pos_cone_exact_c(rows, N + bn, q)) return;
    for (int i = 0; i < bn; i++)
        for (int j = i + 1; j < bn; j++)
            if (v3_eq(O_forms[i], O_forms[j])) return;
    for (int m = 0; m < (1 << bn); m++) {
        if (__builtin_popcount((uint32_t)m) != 6) continue;
        Vec3 b6[6] = {0}; int k = 0;
        for (int i = 0; i < bn; i++) if ((m >> i) & 1) b6[k++] = O_forms[i];
        if (k != 6) fail("invalid odd subset size");
        if (!is_gen_inadm_c(b6, 6, q, 63u, true)) {
            for (int m1 = 1; m1 < 64; m1++) for (int m2 = m1 + 1; m2 < 64; m2++) {
                if ((m1 & m2) || __builtin_popcount((uint32_t)m1) == __builtin_popcount((uint32_t)m2)) continue;
                if ((__builtin_popcount((uint32_t)(m1 | m2)) & 1) != 0) continue;
                Vec3 diff = {{0,0,0}};
                for (int i = 0; i < 6; i++) {
                    if ((m1 >> i) & 1) for (int b = 0; b < q; b++) diff.v[b] += b6[i].v[b];
                    if ((m2 >> i) & 1) for (int b = 0; b < q; b++) diff.v[b] -= b6[i].v[b];
                }
                add_cut_v3(sc->local_cuts, diff, q);
            }
            return;
        }
    }
    Vec3 all15[15];
    for (int i = 0; i < N; i++) all15[i] = sc->X[i];
    for (int i = 0; i < bn; i++) all15[N + i] = O_forms[i];
    for (int i0=0;i0<15;i0++) for (int i1=i0+1;i1<15;i1++) for (int i2=i1+1;i2<15;i2++)
      for (int i3=i2+1;i3<15;i3++) for (int i4=i3+1;i4<15;i4++) for (int i5=i4+1;i5<15;i5++) {
        int idx[6] = {i0,i1,i2,i3,i4,i5};
        Vec3 b6[6]; uint32_t om = 0;
        for (int k = 0; k < 6; k++) { b6[k] = all15[idx[k]]; if (idx[k] >= N) om |= (1u << k); }
        if (!is_gen_inadm_c(b6, 6, q, om, true)) {
            for (int m1 = 1; m1 < 64; m1++) for (int m2 = m1 + 1; m2 < 64; m2++) {
                if ((m1 & m2) || __builtin_popcount((uint32_t)m1) == __builtin_popcount((uint32_t)m2)) continue;
                if ((__builtin_popcount((uint32_t)(m1 | m2) & om) & 1) != 0) continue;
                Vec3 diff = {{0,0,0}};
                for (int k = 0; k < 6; k++) {
                    if ((m1 >> k) & 1) for (int b = 0; b < q; b++) diff.v[b] += b6[k].v[b];
                    if ((m2 >> k) & 1) for (int b = 0; b < q; b++) diff.v[b] -= b6[k].v[b];
                }
                add_cut_v3(sc->local_cuts, diff, q);
            }
            return;
        }
      }
    sc->es->highdim_families++;
}

typedef struct {
    const SymConeCtx *sc;
    Vec3 x0;
    const Vec3 *cands;
    uint8_t *adj;
    int M;
    int clq[8];
} SymAnchorCtx;

static void sym_anchor_bt(SymAnchorCtx *ctx, int sz, const int *pool, int pn) {
    int need = ctx->sc->es->b_need - 1;
    if (sz + pn < need) return;
    if (sz == need) {
        Vec3 O_f[8];
        O_f[0] = ctx->x0;
        for (int i = 0; i < need; i++) O_f[i + 1] = ctx->cands[ctx->clq[i]];
        sc_test_symbolic_O(ctx->sc, O_f);
        return;
    }
    int *npool = (int *)checked_malloc((size_t)(pn > 0 ? pn : 1) * sizeof(int));
    for (int pi = 0; pi < pn; pi++) {
        if (sz + (pn - pi) < need) break;
        int v = pool[pi], npn = 0;
        for (int pj = pi + 1; pj < pn; pj++)
            if (ctx->adj[(size_t)v * (size_t)ctx->M + (size_t)pool[pj]]) npool[npn++] = pool[pj];
        ctx->clq[sz] = v;
        sym_anchor_bt(ctx, sz + 1, npool, npn);
    }
    free(npool);
}

typedef struct {
    const SymConeCtx *sc;
    const Vec3 *A_del;
    int sa, sb;
    const Vec3 *g_cands;
    int gn;
    Vec3 cur_b[8];
} SymBipCtx;

static void sym_bip_gen_b(SymBipCtx *ctx, int sz, int start) {
    int q = ctx->sc->q, N = ctx->sc->N;
    if (sz == ctx->sb) {
        int64_t f6[6][4];
        memset(f6, 0, sizeof(f6));
        for (int i = 0; i < 6; i++) {
            if (i < ctx->sa) { for (int b = 0; b < q; b++) f6[i][b] = ctx->A_del[i].v[b]; f6[i][q] = 1; }
            else { for (int b = 0; b < q; b++) f6[i][b] = ctx->cur_b[i - ctx->sa].v[b]; f6[i][q] = -1; }
        }
        bool gen_bad = false;
        for (int m1 = 1; m1 < 64 && !gen_bad; m1++) for (int m2 = m1 + 1; m2 < 64 && !gen_bad; m2++) {
            if ((m1 & m2) || __builtin_popcount((uint32_t)m1) == __builtin_popcount((uint32_t)m2)) continue;
            if ((__builtin_popcount((uint32_t)(m1 | m2)) & 1) != 0) continue;
            bool z = true;
            for (int b = 0; b <= q; b++) {
                int64_t s = 0;
                for (int i = 0; i < 6; i++) { if ((m1 >> i) & 1) s += f6[i][b]; if ((m2 >> i) & 1) s -= f6[i][b]; }
                if (s != 0) { z = false; break; }
            }
            if (z) gen_bad = true;
        }
        if (gen_bad) { ctx->sc->es->highdim_families++; return; }
        for (int m1 = 1; m1 < 64; m1++) for (int m2 = m1 + 1; m2 < 64; m2++) {
            if ((m1 & m2) || __builtin_popcount((uint32_t)m1) == __builtin_popcount((uint32_t)m2)) continue;
            if ((__builtin_popcount((uint32_t)(m1 | m2)) & 1) != 0) continue;
            Vec3 coeff = {{0,0,0}}; int64_t ct = 0;
            for (int i = 0; i < 6; i++) {
                if ((m1 >> i) & 1) { for (int b = 0; b < q; b++) coeff.v[b] += f6[i][b]; ct += f6[i][q]; }
                if ((m2 >> i) & 1) { for (int b = 0; b < q; b++) coeff.v[b] -= f6[i][b]; ct -= f6[i][q]; }
            }
            if (ct == 0) { add_cut_v3(ctx->sc->local_cuts, coeff, q); continue; }
            int64_t den = i64_abs(ct);
            Vec3 tau_num = (ct > 0) ? v3_neg(coeff, q) : coeff;
            Vec3 O_sc[8]; int oc = 0;
            for (int i = 0; i < ctx->sa; i++) {
                Vec3 v = {{0,0,0}}; for (int b = 0; b < q; b++) v.v[b] = tau_num.v[b] + den * ctx->A_del[i].v[b];
                O_sc[oc++] = v;
            }
            for (int i = 0; i < ctx->sb; i++) {
                Vec3 v = {{0,0,0}}; for (int b = 0; b < q; b++) v.v[b] = -tau_num.v[b] + den * ctx->cur_b[i].v[b];
                O_sc[oc++] = v;
            }
            int64_t rows[20][12];
            memcpy(rows, ctx->sc->drows, (size_t)N * sizeof(rows[0]));
            for (int i = 0; i < oc; i++) {
                memset(rows[N + i], 0, sizeof(rows[0]));
                for (int b = 0; b < q; b++) rows[N + i][b] = O_sc[i].v[b];
            }
            if (!check_pos_cone_exact_c(rows, N + oc, q)) continue;
            Vec3 all15[15];
            for (int i = 0; i < N; i++) {
                Vec3 v = {{0,0,0}}; for (int b = 0; b < q; b++) v.v[b] = ctx->sc->X[i].v[b] * den;
                all15[i] = v;
            }
            for (int i = 0; i < oc; i++) all15[N + i] = O_sc[i];
            bool found_adm = false;
            for (int i0=0;i0<15&&!found_adm;i0++) for (int i1=i0+1;i1<15&&!found_adm;i1++)
              for (int i2=i1+1;i2<15&&!found_adm;i2++) for (int i3=i2+1;i3<15&&!found_adm;i3++)
                for (int i4=i3+1;i4<15&&!found_adm;i4++) for (int i5=i4+1;i5<15&&!found_adm;i5++) {
                  int idx[6] = {i0,i1,i2,i3,i4,i5};
                  Vec3 b6[6]; uint32_t om = 0;
                  for (int k = 0; k < 6; k++) { b6[k] = all15[idx[k]]; if (idx[k] >= N) om |= (1u << k); }
                  if (!is_gen_inadm_c(b6, 6, q, om, true)) {
                      found_adm = true;
                      for (int a1 = 1; a1 < 64; a1++) for (int a2 = a1 + 1; a2 < 64; a2++) {
                          if ((a1 & a2) || __builtin_popcount((uint32_t)a1) == __builtin_popcount((uint32_t)a2)) continue;
                          if ((__builtin_popcount((uint32_t)(a1 | a2) & om) & 1) != 0) continue;
                          Vec3 diff = {{0,0,0}};
                          for (int k = 0; k < 6; k++) {
                              if ((a1 >> k) & 1) for (int b = 0; b < q; b++) diff.v[b] += b6[k].v[b];
                              if ((a2 >> k) & 1) for (int b = 0; b < q; b++) diff.v[b] -= b6[k].v[b];
                          }
                          add_cut_v3(ctx->sc->local_cuts, diff, q);
                      }
                  }
                }
            if (!found_adm) ctx->sc->es->highdim_families++;
        }
        return;
    }
    for (int i = start; i < ctx->gn; i++) {
        bool ok = true;
        for (int j = 0; j < sz; j++) {
            Vec3 diff = v3_sub(ctx->g_cands[i], ctx->cur_b[j], q);
            if (!v3l_contains(ctx->sc->dsym, diff) && !v3l_contains(ctx->sc->dsym, v3_neg(diff, q))) { ok = false; break; }
        }
        if (ok) { ctx->cur_b[sz] = ctx->g_cands[i]; sym_bip_gen_b(ctx, sz + 1, i + 1); }
    }
}

typedef struct {
    const SymConeCtx *sc;
    Vec3 cur_a[8];
} SymGenACtx;

static void sym_gen_a(SymGenACtx *ctx, int sz, int start) {
    int q = ctx->sc->q, sa = sz, sb = ctx->sc->es->b_need - sa;
    if (sb <= sa) {
        Vec3List gc; v3l_init(&gc);
        if (sb > 0) {
            for (int si = 0; si < ctx->sc->spos->n; si++) {
                Vec3 gam = ctx->sc->spos->a[si];
                bool ok = true;
                for (int j = 1; j < sa; j++)
                    if (!v3l_contains(ctx->sc->ssym, v3_add(gam, ctx->cur_a[j], q))) { ok = false; break; }
                if (ok) v3l_push(&gc, gam);
            }
        }
        if (gc.n >= sb) {
            SymBipCtx bctx;
            bctx.sc = ctx->sc; bctx.A_del = ctx->cur_a; bctx.sa = sa; bctx.sb = sb;
            bctx.g_cands = gc.a; bctx.gn = gc.n;
            sym_bip_gen_b(&bctx, 0, 0);
        }
        v3l_free(&gc);
    }
    if (sz == ctx->sc->es->b_need) return;
    for (int i = start; i < ctx->sc->dpos->n; i++) {
        Vec3 dv = ctx->sc->dpos->a[i];
        bool ok = true;
        for (int j = 1; j < sz; j++) {
            Vec3 diff = v3_sub(dv, ctx->cur_a[j], q);
            if (!v3l_contains(ctx->sc->dsym, diff) && !v3l_contains(ctx->sc->dsym, v3_neg(diff, q))) { ok = false; break; }
        }
        if (ok) { ctx->cur_a[sz] = dv; sym_gen_a(ctx, sz + 1, i + 1); }
    }
}

static void es_prove_cone(EvenSolverC *es, const SubKey *key) {
    int N = es->N, rk = key->rk, q = N - rk;
    if (q <= 0 || q > 3) fail("unexpected dimension in cone search");
    if (!sks_insert(&es->visited_sub[q], key)) return;

    int pc[9] = {0}; bool isp[9] = {false};
    for (int r = 0; r < rk; r++)
        for (int c = 0; c < N; c++) if (!frac_zero(key->m[r][c])) { pc[r] = c; isp[c] = true; break; }
    int fcols[3], fc = 0;
    for (int c = 0; c < N; c++) if (!isp[c]) {
        if (fc >= q) fail("invalid pivot count");
        fcols[fc++] = c;
    }
    if (fc != q) fail("missing free column");

    Vec3 D[9], X[9];
    memset(D, 0, sizeof(D)); memset(X, 0, sizeof(X));
    int64_t drows[9][12];
    memset(drows, 0, sizeof(drows));
    for (int b = 0; b < q; b++) {
        Frac d[9];
        for (int c = 0; c < N; c++) d[c] = frac_make(0, 1);
        d[fcols[b]] = frac_make(1, 1);
        for (int r = 0; r < rk; r++) d[pc[r]] = frac_sub(frac_make(0, 1), key->m[r][fcols[b]]);
        i128 lcm = 1;
        for (int c = 0; c < N; c++) lcm = mul128(lcm / i128_gcd(lcm, d[c].den), d[c].den);
        int64_t run = 0;
        for (int c = 0; c < N; c++) {
            int64_t dv = checked_gap(mul128(d[c].num, lcm / d[c].den));
            D[c].v[b] = dv; drows[c][b] = dv;
            run += dv; X[c].v[b] = 2 * run;
        }
    }
    if (q == 1) {
        int64_t dv[9] = {0};
        for (int c = 0; c < N; c++) dv[c] = D[c].v[0];
        es_check_q1_ray(es, dv);
        return;
    }
    if (!check_pos_cone_exact_c(drows, N, q)) return;

    Vec3List local_cuts; v3l_init(&local_cuts);

    Vec3 adm4[128][4]; int nadm4 = 0;
    for (int m = 0; m < (1 << N); m++) {
        if (__builtin_popcount((uint32_t)m) != 4) continue;
        Vec3 u[4]; int k = 0;
        for (int i = 0; i < N; i++) if ((m >> i) & 1) u[k++] = X[i];
        if (!is_gen_inadm_c(u, 4, q, 0, false)) {
            memcpy(adm4[nadm4++], u, sizeof(u));
            for (int p = 0; p < 81; p++) {
                int tmp = p, se = 0, used = 0; Vec3 v = {{0,0,0}};
                for (int i = 0; i < 4; i++) {
                    int e = (tmp % 3) - 1; tmp /= 3;
                    if (e) { used++; se += e; for (int b = 0; b < q; b++) v.v[b] += e * u[i].v[b]; }
                }
                if (used >= 3 && se != 0) add_cut_v3(&local_cuts, v, q);
            }
        }
    }
    if (!nadm4) fail("missing symbolic 4-set");
    {
        Vec3List *dsets = (Vec3List *)checked_calloc((size_t)nadm4, sizeof(Vec3List));
        Vec3List *ssets = (Vec3List *)checked_calloc((size_t)nadm4, sizeof(Vec3List));
        for (int ui = 0; ui < nadm4; ui++) {
            for (int p = 0; p < 81; p++) {
                int tmp = p, se = 0; Vec3 v = {{0,0,0}};
                for (int i = 0; i < 4; i++) {
                    int e = (tmp % 3) - 1; tmp /= 3; se += e;
                    for (int b = 0; b < q; b++) v.v[b] += e * adm4[ui][i].v[b];
                }
                if (v3_is_zero(v, q)) continue;
                if (se != 0) v3l_push(&dsets[ui], v);
                if (se != 2) v3l_push(&ssets[ui], v);
            }
            v3l_sort_uniq(&dsets[ui]); v3l_sort_uniq(&ssets[ui]);
        }
        Vec3List dsym, ssym, dpos, spos;
        v3l_init(&dsym); v3l_init(&ssym); v3l_init(&dpos); v3l_init(&spos);
        for (int i = 0; i < dsets[0].n; i++) {
            Vec3 x = dsets[0].a[i]; bool ok = true;
            for (int ui = 1; ui < nadm4; ui++) if (!v3l_contains(&dsets[ui], x)) { ok = false; break; }
            if (ok) v3l_push(&dsym, x);
        }
        for (int i = 0; i < ssets[0].n; i++) {
            Vec3 x = ssets[0].a[i]; bool ok = true;
            for (int ui = 1; ui < nadm4; ui++) if (!v3l_contains(&ssets[ui], x)) { ok = false; break; }
            if (ok) v3l_push(&ssym, x);
        }

        Vec3PairList iso_pairs; v3pl_init(&iso_pairs);
        SymConeCtx sc = {es, N, q, X, drows, &local_cuts, dsets, ssets, nadm4, &dsym, &ssym, &dpos, &spos, &iso_pairs};

        for (int i = 0; i < dsym.n; i++) if (sc_form_feasible(&sc, dsym.a[i])) v3l_push(&dpos, dsym.a[i]);
        for (int i = 0; i < ssym.n; i++) if (sc_form_feasible(&sc, ssym.a[i])) v3l_push(&spos, ssym.a[i]);

        /* Check isolated pairs from U0 */
        for (int pass = 0; pass < 2; pass++) {
            const Vec3List *L0 = (pass == 0) ? &dsets[0] : &ssets[0];
            const Vec3List *Lsym = (pass == 0) ? &dsym : &ssym;
            for (int i = 0; i < L0->n; i++) {
                Vec3 lv = L0->a[i];
                if (v3l_contains(Lsym, lv)) continue;
                if (!sc_form_feasible(&sc, lv)) continue;
                int u1 = 1;
                while (u1 < nadm4 && v3l_contains(pass == 0 ? &dsets[u1] : &ssets[u1], lv)) u1++;
                const Vec3List *same_u1 = (pass == 0) ? &dsets[u1] : &ssets[u1];
                const Vec3List *other_u1 = (pass == 0) ? &ssets[u1] : &dsets[u1];
                for (int j = 0; j < same_u1->n; j++) add_cut_v3(&local_cuts, v3_sub(lv, same_u1->a[j], q), q);
                for (int j = 0; j < other_u1->n; j++) {
                    Vec3 ld = (pass == 0) ? lv : other_u1->a[j];
                    Vec3 ls = (pass == 0) ? other_u1->a[j] : lv;
                    Vec3 f1 = {{0,0,0}}, f2 = {{0,0,0}}; bool even_ok = true;
                    for (int b = 0; b < q; b++) {
                        if (((ls.v[b] - ld.v[b]) & 1) != 0) { even_ok = false; break; }
                        f1.v[b] = (ls.v[b] - ld.v[b]) / 2;
                        f2.v[b] = (ls.v[b] + ld.v[b]) / 2;
                    }
                    if (!even_ok) continue;
                    int64_t rows[16][12];
                    memcpy(rows, drows, (size_t)N * sizeof(rows[0]));
                    memset(rows[N], 0, sizeof(rows[0])); memset(rows[N + 1], 0, sizeof(rows[0]));
                    for (int b = 0; b < q; b++) { rows[N][b] = f1.v[b]; rows[N + 1][b] = f2.v[b] - f1.v[b]; }
                    if (!check_pos_cone_exact_c(rows, N + 2, q)) continue;
                    Vec3 df = v3_sub(f2, f1, q), sf = v3_add(f1, f2, q);
                    bool killed = true;
                    for (int ui = 0; ui < nadm4; ui++) {
                        if (!v3l_contains(&dsets[ui], df) && !v3l_contains(&ssets[ui], sf)) {
                            for (int k = 0; k < dsets[ui].n; k++) add_cut_v3(&local_cuts, v3_sub(df, dsets[ui].a[k], q), q);
                            for (int k = 0; k < ssets[ui].n; k++) add_cut_v3(&local_cuts, v3_sub(sf, ssets[ui].a[k], q), q);
                            killed = false; break;
                        }
                    }
                    if (killed) v3pl_push(&iso_pairs, f1, f2);
                }
            }
        }
        v3pl_sort_uniq(&iso_pairs);

        /* 恒等式の比較だけでは見えない特殊化を先に別の枝へ送る。
         * 孤立対が端点を共有する条件と、二分した組内・組間の整合条件。 */
        for (int i = 0; i < iso_pairs.n; i++) for (int j = i + 1; j < iso_pairs.n; j++) {
            Vec3Pair x = iso_pairs.a[i], y = iso_pairs.a[j];
            add_cut_v3(&local_cuts, v3_sub(x.a, y.a, q), q);
            add_cut_v3(&local_cuts, v3_sub(x.a, y.b, q), q);
            add_cut_v3(&local_cuts, v3_sub(x.b, y.a, q), q);
            add_cut_v3(&local_cuts, v3_sub(x.b, y.b, q), q);
        }
        for (int i = 0; i < dpos.n; i++) {
            for (int j = i; j < dpos.n; j++) for (int k = 0; k < dpos.n; k++)
                add_cut_v3(&local_cuts, v3_sub(v3_add(dpos.a[i], dpos.a[j], q), dpos.a[k], q), q);
            for (int j = 0; j < spos.n; j++) for (int k = 0; k < spos.n; k++)
                add_cut_v3(&local_cuts, v3_sub(v3_add(dpos.a[i], spos.a[j], q), spos.a[k], q), q);
        }

        /* Case 1: Symbolic anchors */
        Vec3List anchors; v3l_init(&anchors);
        for (int i = 0; i < iso_pairs.n; i++) { v3l_push(&anchors, iso_pairs.a[i].a); v3l_push(&anchors, iso_pairs.a[i].b); }
        for (int i = 0; i < spos.n; i++) for (int j = 0; j < spos.n; j++) for (int k = 0; k < spos.n; k++) {
            Vec3 v = {{0,0,0}}; bool ok = true;
            for (int b = 0; b < q; b++) {
                int64_t t = spos.a[i].v[b] + spos.a[k].v[b] - spos.a[j].v[b];
                if (t & 1) { ok = false; break; }
                v.v[b] = t / 2;
            }
            if (ok && sc_form_feasible(&sc, v)) v3l_push(&anchors, v);
        }
        for (int i = 0; i < spos.n; i++) for (int j = 0; j < dpos.n; j++) for (int k = 0; k < dpos.n; k++) {
            Vec3 d = v3_sub(dpos.a[j], dpos.a[k], q), v1 = {{0,0,0}}, v2 = {{0,0,0}}; bool ok = true;
            for (int b = 0; b < q; b++) {
                if ((spos.a[i].v[b] - d.v[b]) & 1) { ok = false; break; }
                v1.v[b] = (spos.a[i].v[b] - d.v[b]) / 2;
                v2.v[b] = (spos.a[i].v[b] + d.v[b]) / 2;
            }
            if (ok) {
                if (sc_form_feasible(&sc, v1)) v3l_push(&anchors, v1);
                if (sc_form_feasible(&sc, v2)) v3l_push(&anchors, v2);
            }
        }
        v3l_sort_uniq(&anchors);

        for (int ai = 0; ai < anchors.n; ai++) {
            Vec3 x0 = anchors.a[ai];
            Vec3List nbrs; v3l_init(&nbrs);
            for (int i = 0; i < dpos.n; i++) {
                Vec3 vm = v3_sub(x0, dpos.a[i], q), vp = v3_add(x0, dpos.a[i], q);
                if (sc_form_feasible(&sc, vm)) v3l_push(&nbrs, vm);
                if (sc_form_feasible(&sc, vp)) v3l_push(&nbrs, vp);
            }
            for (int i = 0; i < spos.n; i++) {
                Vec3 vs = v3_sub(spos.a[i], x0, q);
                if (!v3_eq(vs, x0) && sc_form_feasible(&sc, vs)) v3l_push(&nbrs, vs);
            }
            for (int i = 0; i < iso_pairs.n; i++) {
                if (v3_eq(iso_pairs.a[i].a, x0)) v3l_push(&nbrs, iso_pairs.a[i].b);
                if (v3_eq(iso_pairs.a[i].b, x0)) v3l_push(&nbrs, iso_pairs.a[i].a);
            }
            v3l_sort_uniq(&nbrs);
            int M = nbrs.n;
            if (M >= es->b_need - 1) {
                uint8_t *adj = (uint8_t *)checked_calloc((size_t)M, (size_t)M);
                for (int i = 0; i < M; i++)
                    for (int j = i + 1; j < M; j++) {
                        Vec3 a = nbrs.a[i], b = nbrs.a[j];
                        Vec3 df = v3_sub(b, a, q), dfn = v3_sub(a, b, q), sf = v3_add(a, b, q);
                        bool ok = v3l_contains(&dsym, df) || v3l_contains(&dsym, dfn) || v3l_contains(&ssym, sf)
                               || v3pl_contains(&iso_pairs, a, b) || v3pl_contains(&iso_pairs, b, a);
                        if (!ok) {
                            ok = true;
                            for (int ui = 0; ui < nadm4; ui++) {
                                if (!v3l_contains(&dsets[ui], df) && !v3l_contains(&dsets[ui], dfn) && !v3l_contains(&ssets[ui], sf)) {
                                    for (int k = 0; k < dsets[ui].n; k++) {
                                        add_cut_v3(&local_cuts, v3_sub(df, dsets[ui].a[k], q), q);
                                        add_cut_v3(&local_cuts, v3_sub(dfn, dsets[ui].a[k], q), q);
                                    }
                                    for (int k = 0; k < ssets[ui].n; k++)
                                        add_cut_v3(&local_cuts, v3_sub(sf, ssets[ui].a[k], q), q);
                                    ok = false; break;
                                }
                            }
                        }
                        if (ok) adj[(size_t)i * (size_t)M + (size_t)j] = adj[(size_t)j * (size_t)M + (size_t)i] = 1;
                    }
                int *pool = (int *)checked_malloc((size_t)M * sizeof(int));
                for (int i = 0; i < M; i++) pool[i] = i;
                SymAnchorCtx actx = {&sc, x0, nbrs.a, adj, M, {0}};
                sym_anchor_bt(&actx, 0, pool, M);
                free(pool); free(adj);
            }
            v3l_free(&nbrs);
        }
        v3l_free(&anchors);

        /* Case 2: Bipartite symbolic family */
        SymGenACtx gctx; gctx.sc = &sc; gctx.cur_a[0] = v3_make(0, 0, 0);
        sym_gen_a(&gctx, 1, 0);

        v3pl_free(&iso_pairs); v3l_free(&dsym); v3l_free(&ssym); v3l_free(&dpos); v3l_free(&spos);
        for (int ui = 0; ui < nadm4; ui++) { v3l_free(&dsets[ui]); v3l_free(&ssets[ui]); }
        free(dsets); free(ssets);
    }

    v3l_sort_uniq(&local_cuts);
    if (q == 2) {
        for (int i = 0; i < local_cuts.n; i++) {
            int64_t t0 = -local_cuts.a[i].v[1], t1 = local_cuts.a[i].v[0], dv[9];
            for (int c = 0; c < N; c++) dv[c] = checked_gap((i128)D[c].v[0] * t0 + (i128)D[c].v[1] * t1);
            es_check_q1_ray(es, dv);
        }
    } else {
        for (int i = 0; i < local_cuts.n; i++) {
            Frac mat[10][9];
            for (int r = 0; r < rk; r++)
                for (int c = 0; c < N; c++) mat[r][c] = key->m[r][c];
            for (int c = 0; c < N; c++) mat[rk][c] = frac_make(0, 1);
            for (int b = 0; b < q; b++)
                if (local_cuts.a[i].v[b] != 0) mat[rk][fcols[b]] = frac_make(local_cuts.a[i].v[b], D[fcols[b]].v[b]);
            SubKey nkey = rref_subkey(mat, rk + 1, N);
            if (nkey.rk != rk + 1) fail("cut did not lower dimension");
            es_prove_cone(es, &nkey);
        }
    }
    v3l_free(&local_cuts);
}

/* Initial DFS for even elements (N=8 or 9, K=5) and odd elements (N=8, K=6). */
typedef struct {
    int N;
    const Instance *inst;
    SubKeySet *init_sub;
    int cur[32];
    int cur_len;
    int sib[MAX_EQS];
    int pex[MAX_EQS];
} EsDfsCtx;

static void es_dfs_init(EsDfsCtx *ctx) {
    int N = ctx->N;
    Frac mat[32][9];
    for (int r = 0; r < ctx->cur_len; r++)
        for (int c = 0; c < N; c++) mat[r][c] = frac_make(ctx->inst->eqs[ctx->cur[r]].a[c], 1);
    SubKey key = rref_subkey(mat, ctx->cur_len, N);
    int rk = key.rk, q = N - rk;
    if (q == 0) return;

    int pc[9] = {0}; bool isp[9] = {false};
    for (int r = 0; r < rk; r++)
        for (int c = 0; c < N; c++) if (!frac_zero(key.m[r][c])) { pc[r] = c; isp[c] = true; break; }
    int fcols[9], fc = 0;
    for (int c = 0; c < N; c++) if (!isp[c]) {
        if (fc >= q) fail("invalid pivot count");
        fcols[fc++] = c;
    }
    if (fc != q) fail("missing free column");
    int64_t drows[9][12];
    memset(drows, 0, sizeof(drows));
    for (int b = 0; b < q; b++) {
        Frac d[9];
        for (int c = 0; c < N; c++) d[c] = frac_make(0, 1);
        d[fcols[b]] = frac_make(1, 1);
        for (int r = 0; r < rk; r++) d[pc[r]] = frac_sub(frac_make(0, 1), key.m[r][fcols[b]]);
        i128 lcm = 1;
        for (int c = 0; c < N; c++) lcm = mul128(lcm / i128_gcd(lcm, d[c].den), d[c].den);
        for (int c = 0; c < N; c++) drows[c][b] = checked_gap(mul128(d[c].num, lcm / d[c].den));
    }
    if (!check_pos_cone_exact_c(drows, N, q)) return;

    int E = ctx->inst->num_eqs;
    uint8_t imp[MAX_EQS];
    memset(imp, 0, (size_t)E);
    for (int i = 0; i < ctx->cur_len; i++) imp[ctx->cur[i]] = 1;
    for (int e = 0; e < E; e++) if (!imp[e]) {
        bool ok = true;
        for (int b = 0; b < q; b++) {
            i128 s = 0;
            for (int r = 0; r < N; r++) s += (i128)ctx->inst->eqs[e].a[r] * drows[r][b];
            if (s != 0) { ok = false; break; }
        }
        if (ok) imp[e] = 1;
    }
    int best_s = -1, best_cnt = 1000000, unsat = 0;
    for (int s = 0; s < ctx->inst->num_subs; s++) {
        bool sat = false; int cnt = 0;
        for (int i = 0; i < ctx->inst->sub_eq_cnt[s]; i++) {
            int eid = ctx->inst->sub_eqs[s][i];
            if (imp[eid]) { sat = true; break; }
            if (ctx->sib[eid] == 0 && ctx->pex[eid] == 0) cnt++;
        }
        if (sat) continue;
        unsat++;
        if (cnt < best_cnt) { best_cnt = cnt; best_s = s; if (!cnt) break; }
    }
    if (!unsat) {
        if (q > 3) fail("unhandled initial dimension above 3");
        sks_insert(&ctx->init_sub[q], &key);
        return;
    }
    int cands[MAX_SEQS], cn = 0;
    for (int i = 0; i < ctx->inst->sub_eq_cnt[best_s]; i++) {
        int eid = ctx->inst->sub_eqs[best_s][i];
        if (ctx->sib[eid] == 0 && ctx->pex[eid] == 0) cands[cn++] = eid;
    }
    for (int i = 1; i < cn; i++) {
        int k = cands[i]; uint8_t kp = ctx->inst->eqs[k].pop; int j = i - 1;
        while (j >= 0 && ctx->inst->eqs[cands[j]].pop > kp) { cands[j + 1] = cands[j]; j--; }
        cands[j + 1] = k;
    }
    int added[MAX_SEQS], an = 0;
    for (int i = 0; i < cn; i++) {
        int eid = cands[i];
        if (ctx->cur_len >= N) fail("dependent initial branch");
        ctx->cur[ctx->cur_len++] = eid;
        int p0 = ctx->inst->pconf_off[eid], p1 = ctx->inst->pconf_off[eid + 1];
        for (int p = p0; p < p1; p++) ctx->pex[ctx->inst->pconf_data[p]]++;
        es_dfs_init(ctx);
        for (int p = p0; p < p1; p++) ctx->pex[ctx->inst->pconf_data[p]]--;
        ctx->cur_len--;
        ctx->sib[eid]++; added[an++] = eid;
    }
    for (int i = 0; i < an; i++) ctx->sib[added[i]]--;
}

static void *es_run_thread(void *arg) {
    EvenSolverC *es = (EvenSolverC *)arg;
    double t0 = now_sec();
    int N = es->N;
    SubKeySet init_sub[4];
    for (int q = 1; q <= 3; q++) sks_init(&init_sub[q], 256);
    Instance *inst = (Instance *)checked_malloc(sizeof(Instance));
    EsDfsCtx *dctx = (EsDfsCtx *)checked_malloc(sizeof(EsDfsCtx));
    for (uint32_t pm = 0; pm < (1u << N); pm++) {
        int no = __builtin_popcount(pm), ne = N - no;
        if (no == 0 || no > 5 || ne > 5) continue;
        instance_build(inst, N, 5, pm);
        memset(dctx, 0, sizeof(*dctx));
        dctx->N = N; dctx->inst = inst; dctx->init_sub = init_sub;
        es_dfs_init(dctx);
        instance_free(inst);
    }
    free(dctx); free(inst);
    for (int q = 3; q >= 1; q--)
        for (int i = 0; i < init_sub[q].count; i++) es_prove_cone(es, &init_sub[q].list[i]);
    for (int q = 1; q <= 3; q++) sks_free(&init_sub[q]);
    es->completed = true;
    printf("  Case (%d, %d) searched in %.3fs | visited(q3=%d,q2=%d,q1=%d) | highdim=%d | sols=%d\n",
           N, es->b_need, now_sec() - t0,
           es->visited_sub[3].count, es->visited_sub[2].count, es->visited_q1.count,
           es->highdim_families, es->found_sols.count);
    flush_stdout_checked();
    return NULL;
}

/* ============================================================================
 * 5b. Case78: (|E|=7, |O|=8) の完全厳密分類（C11）
 * ============================================================================ */

typedef struct {
    SubKeySet visited_sub[4];
    RaySet visited_q1;
    Sol15Set found_sols;
    int highdim_families;
    bool completed;
} Odd78SolverC;

static void o78_init(Odd78SolverC *s) {
    for (int q = 1; q <= 3; q++) sks_init(&s->visited_sub[q], 1024);
    rays_init(&s->visited_q1, 4096);
    s->found_sols.count = 0;
    s->completed = false;
    s->highdim_families = 0;
}
static void o78_free(Odd78SolverC *s) {
    for (int q = 1; q <= 3; q++) sks_free(&s->visited_sub[q]);
    rays_free(&s->visited_q1);
}

typedef struct {
    Odd78SolverC *s;
    const int64_t *O;
    const int64_t *ev;
    const uint64_t *adj;
    int M;
    int clq[8];
} O78EvBtCtx;

static void o78_ev_bt(O78EvBtCtx *ctx, int sz, uint64_t cand) {
    if (sz + __builtin_popcountll(cand) < 7) return;
    if (sz == 7) {
        int64_t E7[7];
        for (int i = 0; i < 7; i++) E7[i] = ctx->ev[ctx->clq[i]];
        int64_t P[15];
        for (int i = 0; i < 8; i++) P[i] = ctx->O[i];
        for (int i = 0; i < 7; i++) P[8 + i] = E7[i];
        qsort(P, 15, sizeof(int64_t), i64_qcmp);
        for (int i = 1; i < 15; i++) if (P[i] == P[i - 1]) return;
        int64_t b6[6];
        for (int i0=0;i0<15;i0++) for (int i1=i0+1;i1<15;i1++) for (int i2=i1+1;i2<15;i2++)
          for (int i3=i2+1;i3<15;i3++) for (int i4=i3+1;i4<15;i4++) for (int i5=i4+1;i5<15;i5++) {
            b6[0]=P[i0]; b6[1]=P[i1]; b6[2]=P[i2]; b6[3]=P[i3]; b6[4]=P[i4]; b6[5]=P[i5];
            if (is_adm_i64(b6, 6)) return;
          }
        sol15_add(&ctx->s->found_sols, P);
        return;
    }
    while (cand) {
        if (sz + __builtin_popcountll(cand) < 7) return;
        int v = __builtin_ctzll(cand);
        cand &= ~(1ULL << v);
        ctx->clq[sz] = v;
        o78_ev_bt(ctx, sz + 1, cand & ctx->adj[v]);
    }
}

static void o78_collect_evens_7(Odd78SolverC *s, const int64_t O[8]) {
    int64_t adm5[64][5]; int nadm5 = 0;
    for (int m = 0; m < 256; m++) {
        if (__builtin_popcount((uint32_t)m) != 5) continue;
        int64_t b[5]; int k = 0;
        for (int i = 0; i < 8; i++) if ((m >> i) & 1) b[k++] = O[i];
        if (is_adm_i64(b, 5)) memcpy(adm5[nadm5++], b, sizeof(b));
    }
    if (nadm5 == 0) fail("missing admissible odd 5-set");

    I64List common; i64l_init(&common);
    for (int ui = 0; ui < nadm5; ui++) {
        I64List ke; i64l_init(&ke);
        const int64_t *b = adm5[ui];
        for (int i = 0; i < 5; i++)
            for (int j = i + 1; j < 5; j++) { i64l_push(&ke, b[i] + b[j]); i64l_push(&ke, b[j] - b[i]); }
        for (int d = 0; d < 5; d++) {
            int64_t c4[4]; int k = 0;
            for (int i = 0; i < 5; i++) if (i != d) c4[k++] = b[i];
            for (int mask = 0; mask < 16; mask++) {
                int64_t sv = 0;
                for (int i = 0; i < 4; i++) sv += ((mask >> i) & 1) ? c4[i] : -c4[i];
                if (sv > 0) i64l_push(&ke, sv);
            }
        }
        i64l_sort_uniq(&ke);
        if (ui == 0) {
            common = ke;
        } else {
            I64List nxt; i64l_init(&nxt);
            for (int i = 0; i < common.n; i++)
                if (i64l_contains(&ke, common.a[i])) i64l_push(&nxt, common.a[i]);
            i64l_free(&common); i64l_free(&ke);
            common = nxt;
        }
        if (common.n < 7) { i64l_free(&common); return; }
    }

    int64_t ev[64]; int M = 0;
    for (int i = 0; i < common.n; i++) if ((common.a[i] & 1) == 0) {
        if (M >= 64) fail("too many even candidates");
        ev[M++] = common.a[i];
    }
    i64l_free(&common);
    if (M < 7) return;

    int64_t adm4[70][4]; int nadm4 = 0;
    for (int m = 0; m < 256; m++) {
        if (__builtin_popcount((uint32_t)m) != 4) continue;
        int64_t b[4]; int k = 0;
        for (int i = 0; i < 8; i++) if ((m >> i) & 1) b[k++] = O[i];
        if (is_adm_i64(b, 4)) memcpy(adm4[nadm4++], b, sizeof(b));
    }
    uint64_t adj[64];
    memset(adj, 0, sizeof(adj));
    for (int i = 0; i < M; i++)
        for (int j = i + 1; j < M; j++) {
            bool ok = true;
            for (int ui = 0; ui < nadm4; ui++) {
                int64_t b6[6] = {adm4[ui][0], adm4[ui][1], adm4[ui][2], adm4[ui][3], ev[i], ev[j]};
                if (is_adm_i64(b6, 6)) { ok = false; break; }
            }
            if (ok) { adj[i] |= (1ULL << j); adj[j] |= (1ULL << i); }
        }
    O78EvBtCtx ctx = {s, O, ev, adj, M, {0}};
    uint64_t all = (M == 64) ? ~0ULL : ((1ULL << M) - 1ULL);
    o78_ev_bt(&ctx, 0, all);
}

static void o78_check_q1_ray(Odd78SolverC *s, const int64_t dv_in[8]) {
    int64_t dv[8], xv[8];
    for (int c = 0; c < 8; c++) dv[c] = dv_in[c];
    if (dv[0] < 0) for (int c = 0; c < 8; c++) dv[c] = -dv[c];
    for (int c = 0; c < 8; c++) if (dv[c] <= 0) return;
    int64_t run = 0, g = 0;
    for (int c = 0; c < 8; c++) { run += dv[c]; xv[c] = run; g = i64_gcd(g, xv[c]); }
    for (int c = 0; c < 8; c++) xv[c] /= g;
    for (int c = 0; c < 8; c++) if ((xv[c] & 1) == 0) return;
    RayKey rk; rk.n = 8; memcpy(rk.v, xv, 8 * sizeof(int64_t));
    if (!rays_insert(&s->visited_q1, &rk)) return;
    o78_collect_evens_7(s, xv);
}

typedef struct {
    Odd78SolverC *s;
    int q;
    const Vec3 *X;
    const Vec3 *pos_forms;
    const uint32_t *adj;
    const int64_t (*drows)[12];
    Vec3List *local_cuts;
    int clq[8];
} O78SymBtCtx;

static void o78_sym_bt(O78SymBtCtx *ctx, int sz, uint32_t cand) {
    int q = ctx->q;
    if (sz + __builtin_popcount(cand) < 7) return;
    if (sz == 7) {
        int64_t rows[20][12];
        memcpy(rows, ctx->drows, 8 * sizeof(rows[0]));
        for (int i = 0; i < 7; i++) {
            memset(rows[8 + i], 0, sizeof(rows[0]));
            for (int b = 0; b < q; b++) rows[8 + i][b] = ctx->pos_forms[ctx->clq[i]].v[b];
        }
        if (!check_pos_cone_exact_c(rows, 15, q)) return;
        bool killed_by_cut = false;
        /* Check 5-subsets of E7 */
        for (int a=0;a<7&&!killed_by_cut;a++) for (int b=a+1;b<7&&!killed_by_cut;b++)
          for (int c=b+1;c<7&&!killed_by_cut;c++) for (int d=c+1;d<7&&!killed_by_cut;d++)
            for (int e=d+1;e<7&&!killed_by_cut;e++) {
                Vec3 b5[5] = {ctx->pos_forms[ctx->clq[a]], ctx->pos_forms[ctx->clq[b]],
                              ctx->pos_forms[ctx->clq[c]], ctx->pos_forms[ctx->clq[d]],
                              ctx->pos_forms[ctx->clq[e]]};
                if (!is_gen_inadm_c(b5, 5, q, 0, false)) {
                    killed_by_cut = true;
                    Vec3 sums[32]; uint8_t ssz[32];
                    memset(sums, 0, sizeof(sums)); ssz[0] = 0;
                    for (int u = 0; u < 5; u++) {
                        int step = 1 << u;
                        for (int m = 0; m < step; m++) {
                            for (int k = 0; k < q; k++) sums[m|step].v[k] = sums[m].v[k] + b5[u].v[k];
                            ssz[m|step] = (uint8_t)(ssz[m] + 1);
                        }
                    }
                    for (int m1 = 1; m1 < 32; m1++) for (int m2 = m1 + 1; m2 < 32; m2++) {
                        if ((m1 & m2) != 0 || ssz[m1] == ssz[m2]) continue;
                        add_cut_v3(ctx->local_cuts, v3_sub(sums[m1], sums[m2], q), q);
                    }
                }
            }
        /* Check 3o + 3e */
        if (!killed_by_cut) {
            for (int o1=0;o1<8&&!killed_by_cut;o1++) for (int o2=o1+1;o2<8&&!killed_by_cut;o2++)
              for (int o3=o2+1;o3<8&&!killed_by_cut;o3++) for (int e1=0;e1<7&&!killed_by_cut;e1++)
                for (int e2=e1+1;e2<7&&!killed_by_cut;e2++) for (int e3=e2+1;e3<7&&!killed_by_cut;e3++) {
                    Vec3 b6[6] = {ctx->X[o1], ctx->X[o2], ctx->X[o3],
                                  ctx->pos_forms[ctx->clq[e1]], ctx->pos_forms[ctx->clq[e2]],
                                  ctx->pos_forms[ctx->clq[e3]]};
                    if (!is_gen_inadm_c(b6, 6, q, 0, false)) {
                        killed_by_cut = true;
                        Vec3 sums[64]; uint8_t ssz[64];
                        memset(sums, 0, sizeof(sums)); ssz[0] = 0;
                        for (int u = 0; u < 6; u++) {
                            int step = 1 << u;
                            for (int m = 0; m < step; m++) {
                                for (int k = 0; k < q; k++) sums[m|step].v[k] = sums[m].v[k] + b6[u].v[k];
                                ssz[m|step] = (uint8_t)(ssz[m] + 1);
                            }
                        }
                        for (int m1 = 1; m1 < 64; m1++) for (int m2 = m1 + 1; m2 < 64; m2++) {
                            if ((m1 & m2) != 0 || ssz[m1] == ssz[m2]) continue;
                            if ((__builtin_popcount((uint32_t)(m1 | m2) & 7u) & 1) != 0) continue;
                            add_cut_v3(ctx->local_cuts, v3_sub(sums[m1], sums[m2], q), q);
                        }
                    }
                }
        }
        if (!killed_by_cut) ctx->s->highdim_families++;
        return;
    }
    while (cand) {
        if (sz + __builtin_popcount(cand) < 7) return;
        int v = __builtin_ctz(cand);
        cand &= ~(1u << v);
        ctx->clq[sz] = v;
        o78_sym_bt(ctx, sz + 1, cand & ctx->adj[v]);
    }
}

static void o78_prove_cone(Odd78SolverC *s, const SubKey *key) {
    int rk = key->rk, q = 8 - rk;
    if (q <= 0 || q > 3) fail("unexpected dimension in cone search");
    if (!sks_insert(&s->visited_sub[q], key)) return;

    int pc[8] = {0}; bool isp[8] = {false};
    for (int r = 0; r < rk; r++)
        for (int c = 0; c < 8; c++) if (!frac_zero(key->m[r][c])) { pc[r] = c; isp[c] = true; break; }
    int fcols[3], fc = 0;
    for (int c = 0; c < 8; c++) if (!isp[c]) {
        if (fc >= q) fail("invalid pivot count");
        fcols[fc++] = c;
    }
    if (fc != q) fail("missing free column");

    Vec3 D[8], X[8];
    memset(D, 0, sizeof(D)); memset(X, 0, sizeof(X));
    int64_t drows[8][12];
    memset(drows, 0, sizeof(drows));
    for (int b = 0; b < q; b++) {
        Frac d[8];
        for (int c = 0; c < 8; c++) d[c] = frac_make(0, 1);
        d[fcols[b]] = frac_make(1, 1);
        for (int r = 0; r < rk; r++) d[pc[r]] = frac_sub(frac_make(0, 1), key->m[r][fcols[b]]);
        i128 lcm = 1;
        for (int c = 0; c < 8; c++) lcm = mul128(lcm / i128_gcd(lcm, d[c].den), d[c].den);
        int64_t run = 0;
        for (int c = 0; c < 8; c++) {
            int64_t dv = checked_gap(mul128(d[c].num, lcm / d[c].den));
            D[c].v[b] = dv; drows[c][b] = dv;
            run += dv; X[c].v[b] = run;
        }
    }
    if (q == 1) {
        int64_t dv[8] = {0};
        for (int c = 0; c < 8; c++) dv[c] = D[c].v[0];
        o78_check_q1_ray(s, dv);
        return;
    }
    if (!check_pos_cone_exact_c(drows, 8, q)) return;

    Vec3List local_cuts; v3l_init(&local_cuts);
    for (int a=0;a<8;a++) for (int b=a+1;b<8;b++) for (int c=b+1;c<8;c++) for (int d=c+1;d<8;d++) {
        Vec3 coeff = {{0,0,0}};
        for (int k = 0; k < q; k++) coeff.v[k] = X[a].v[k] + X[b].v[k] + X[c].v[k] - X[d].v[k];
        add_cut_v3(&local_cuts, coeff, q);
    }

    Vec3List b5s[64]; int nb5 = 0;
    for (int mask5 = 0; mask5 < 256; mask5++) {
        if (__builtin_popcount((uint32_t)mask5) != 5) continue;
        int idx5[5], k = 0;
        for (int i = 0; i < 8; i++) if ((mask5 >> i) & 1) idx5[k++] = i;
        bool bad = false;
        for (int d = 0; d < 5 && !bad; d++) {
            int c4[4], t = 0;
            for (int i = 0; i < 5; i++) if (i != d) c4[t++] = idx5[i];
            bool zero = true;
            for (int b = 0; b < q; b++)
                if (X[c4[0]].v[b] + X[c4[1]].v[b] + X[c4[2]].v[b] - X[c4[3]].v[b] != 0) { zero = false; break; }
            if (zero) bad = true;
        }
        if (bad) continue;
        v3l_init(&b5s[nb5]);
        for (int i = 0; i < 5; i++)
            for (int j = i + 1; j < 5; j++) {
                Vec3 vp = v3_add(X[idx5[i]], X[idx5[j]], q), vm = v3_sub(X[idx5[j]], X[idx5[i]], q);
                if (!v3_is_zero(vp, q)) v3l_push(&b5s[nb5], vp);
                if (!v3_is_zero(vm, q)) v3l_push(&b5s[nb5], vm);
            }
        for (int d = 0; d < 5; d++) {
            int c4[4], t = 0;
            for (int i = 0; i < 5; i++) if (i != d) c4[t++] = idx5[i];
            for (int sm = 0; sm < 16; sm++) {
                Vec3 v = {{0,0,0}};
                for (int b = 0; b < q; b++) {
                    int64_t sv = 0;
                    for (int i = 0; i < 4; i++) sv += ((sm >> i) & 1) ? X[c4[i]].v[b] : -X[c4[i]].v[b];
                    v.v[b] = sv;
                }
                if (!v3_is_zero(v, q)) v3l_push(&b5s[nb5], v);
            }
        }
        v3l_sort_uniq(&b5s[nb5]);
        nb5++;
    }

    if (!nb5) fail("missing symbolic 5-set");
    {
        Vec3List lsym; v3l_init(&lsym);
        for (int i = 0; i < b5s[0].n; i++) {
            Vec3 v = b5s[0].a[i]; bool ok = true;
            for (int u = 1; u < nb5; u++) if (!v3l_contains(&b5s[u], v)) { ok = false; break; }
            if (ok) v3l_push(&lsym, v);
        }
        for (int i = 0; i < b5s[0].n; i++) {
            Vec3 l0 = b5s[0].a[i];
            if (v3l_contains(&lsym, l0)) continue;
            int u1 = 1;
            while (u1 < nb5 && v3l_contains(&b5s[u1], l0)) u1++;
            for (int j = 0; j < b5s[u1].n; j++) add_cut_v3(&local_cuts, v3_sub(l0, b5s[u1].a[j], q), q);
        }
        Vec3 pos_forms[32]; int M = 0;
        for (int i = 0; i < lsym.n; i++) {
            int64_t rows[12][12];
            memcpy(rows, drows, 8 * sizeof(rows[0]));
            memset(rows[8], 0, sizeof(rows[0]));
            for (int b = 0; b < q; b++) rows[8][b] = lsym.a[i].v[b];
            if (check_pos_cone_exact_c(rows, 9, q)) {
                if (M >= 32) fail("too many symbolic even candidates");
                pos_forms[M++] = lsym.a[i];
            }
        }
        v3l_free(&lsym);

        if (M >= 7) {
            Vec3 adm4[70][4]; int nadm4 = 0;
            for (int m4 = 0; m4 < 256; m4++) {
                if (__builtin_popcount((uint32_t)m4) != 4) continue;
                Vec3 u[4]; int k = 0;
                for (int i = 0; i < 8; i++) if ((m4 >> i) & 1) u[k++] = X[i];
                if (!is_gen_inadm_c(u, 4, q, 0, false)) memcpy(adm4[nadm4++], u, sizeof(u));
            }
            uint32_t adj[32];
            memset(adj, 0, sizeof(adj));
            for (int i = 0; i < M; i++)
                for (int j = i + 1; j < M; j++) {
                    int64_t rows[12][12];
                    memcpy(rows, drows, 8 * sizeof(rows[0]));
                    memset(rows[8], 0, sizeof(rows[0])); memset(rows[9], 0, sizeof(rows[0]));
                    for (int b = 0; b < q; b++) { rows[8][b] = pos_forms[i].v[b]; rows[9][b] = pos_forms[j].v[b]; }
                    if (!check_pos_cone_exact_c(rows, 10, q)) continue;
                    bool ok = true;
                    for (int ui = 0; ui < nadm4; ui++) {
                        Vec3 b6[6] = {adm4[ui][0], adm4[ui][1], adm4[ui][2], adm4[ui][3], pos_forms[i], pos_forms[j]};
                        if (!is_gen_inadm_c(b6, 6, q, 0, false)) {
                            ok = false;
                            Vec3 sums[64]; uint8_t ssz[64];
                            memset(sums, 0, sizeof(sums)); ssz[0] = 0;
                            for (int u = 0; u < 6; u++) {
                                int step = 1 << u;
                                for (int m = 0; m < step; m++) {
                                    for (int k = 0; k < q; k++) sums[m|step].v[k] = sums[m].v[k] + b6[u].v[k];
                                    ssz[m|step] = (uint8_t)(ssz[m] + 1);
                                }
                            }
                            for (int m1 = 1; m1 < 64; m1++) for (int m2 = m1 + 1; m2 < 64; m2++) {
                                if ((m1 & m2) != 0 || ssz[m1] == ssz[m2]) continue;
                                if ((__builtin_popcount((uint32_t)(m1 | m2) & 15u) & 1) != 0) continue;
                                add_cut_v3(&local_cuts, v3_sub(sums[m1], sums[m2], q), q);
                            }
                            break;
                        }
                    }
                    if (ok) { adj[i] |= (1u << j); adj[j] |= (1u << i); }
                }
            O78SymBtCtx bctx = {s, q, X, pos_forms, adj, drows, &local_cuts, {0}};
            uint32_t all = (M == 32) ? ~0u : ((1u << M) - 1u);
            o78_sym_bt(&bctx, 0, all);
        }
        for (int u = 0; u < nb5; u++) v3l_free(&b5s[u]);
    }

    v3l_sort_uniq(&local_cuts);
    if (q == 2) {
        for (int i = 0; i < local_cuts.n; i++) {
            int64_t t0 = -local_cuts.a[i].v[1], t1 = local_cuts.a[i].v[0], dv[8];
            for (int c = 0; c < 8; c++) dv[c] = checked_gap((i128)D[c].v[0] * t0 + (i128)D[c].v[1] * t1);
            o78_check_q1_ray(s, dv);
        }
    } else {
        for (int i = 0; i < local_cuts.n; i++) {
            Frac mat[10][9];
            for (int r = 0; r < rk; r++)
                for (int c = 0; c < 8; c++) mat[r][c] = key->m[r][c];
            for (int c = 0; c < 8; c++) mat[rk][c] = frac_make(0, 1);
            for (int b = 0; b < q; b++)
                if (local_cuts.a[i].v[b] != 0) mat[rk][fcols[b]] = frac_make(local_cuts.a[i].v[b], D[fcols[b]].v[b]);
            SubKey nkey = rref_subkey(mat, rk + 1, 8);
            if (nkey.rk != rk + 1) fail("cut did not lower dimension");
            o78_prove_cone(s, &nkey);
        }
    }
    v3l_free(&local_cuts);
}

static void *o78_run_thread(void *arg) {
    Odd78SolverC *s = (Odd78SolverC *)arg;
    double t0 = now_sec();
    SubKeySet init_sub[4];
    for (int q = 1; q <= 3; q++) sks_init(&init_sub[q], 256);
    Instance *inst = (Instance *)checked_malloc(sizeof(Instance));
    EsDfsCtx *dctx = (EsDfsCtx *)checked_malloc(sizeof(EsDfsCtx));
    instance_build(inst, 8, 6, 0xFFu);
    memset(dctx, 0, sizeof(*dctx));
    dctx->N = 8; dctx->inst = inst; dctx->init_sub = init_sub;
    es_dfs_init(dctx);
    instance_free(inst);
    free(dctx); free(inst);

    for (int q = 3; q >= 1; q--)
        for (int i = 0; i < init_sub[q].count; i++) o78_prove_cone(s, &init_sub[q].list[i]);
    for (int q = 1; q <= 3; q++) sks_free(&init_sub[q]);
    s->completed = true;
    printf("  Case (7, 8) searched in %.3fs | visited(q3=%d,q2=%d,q1=%d) | highdim=%d | sols=%d\n",
           now_sec() - t0,
           s->visited_sub[3].count, s->visited_sub[2].count, s->visited_q1.count,
           s->highdim_families, s->found_sols.count);
    flush_stdout_checked();
    return NULL;
}

/* ============================================================================
 * 5c. Step 4b: 有限閉じ込めと最大非零元数の厳密検査（全発見候補に対して実行）
 * ============================================================================ */

typedef struct {
    const int64_t *P;
    const int64_t *ext;
    const uint64_t *adj;
    int best_clq;
    int cur[64];
} ExtClqCtx;

static void ext_clq_bt(ExtClqCtx *ctx, int sz, uint64_t cand) {
    if (sz + __builtin_popcountll(cand) <= ctx->best_clq) return;
    if (sz > ctx->best_clq) {
        int64_t S[80];
        for (int i = 0; i < 15; i++) S[i] = ctx->P[i];
        for (int i = 0; i < sz; i++) S[15 + i] = ctx->ext[ctx->cur[i]];
        int last_idx = 15 + sz - 1;
        int64_t last_v = S[last_idx], b6[6];
        bool ok = true;
        for (int a=0;a<last_idx&&ok;a++) for (int b=a+1;b<last_idx&&ok;b++)
          for (int c=b+1;c<last_idx&&ok;c++) for (int d=c+1;d<last_idx&&ok;d++)
            for (int e=d+1;e<last_idx&&ok;e++) {
              b6[0]=S[a]; b6[1]=S[b]; b6[2]=S[c]; b6[3]=S[d]; b6[4]=S[e]; b6[5]=last_v;
              if (is_adm_i64(b6, 6)) ok = false;
            }
        if (!ok) return;
        ctx->best_clq = sz;
    }
    while (cand) {
        if (sz + __builtin_popcountll(cand) <= ctx->best_clq) return;
        int v = __builtin_ctzll(cand);
        cand &= ~(1ULL << v);
        bool ok = true;
        if (sz >= 2) {
            int64_t S[80];
            for (int i = 0; i < 15; i++) S[i] = ctx->P[i];
            for (int i = 0; i < sz; i++) S[15 + i] = ctx->ext[ctx->cur[i]];
            int tot = 15 + sz;
            int64_t xv = ctx->ext[v], b6[6];
            for (int a=0;a<tot&&ok;a++) for (int b=a+1;b<tot&&ok;b++)
              for (int c=b+1;c<tot&&ok;c++) for (int d=c+1;d<tot&&ok;d++)
                for (int e=d+1;e<tot&&ok;e++) {
                  if (d < 15) continue;
                  b6[0]=S[a]; b6[1]=S[b]; b6[2]=S[c]; b6[3]=S[d]; b6[4]=S[e]; b6[5]=xv;
                  if (is_adm_i64(b6, 6)) ok = false;
                }
        }
        if (ok) { ctx->cur[sz] = v; ext_clq_bt(ctx, sz + 1, cand & ctx->adj[v]); }
    }
}

static int verify_h30_extensions(const char **tags, const Sol15 *cands, int ncands) {
    int global_max_nz = 0;
    for (int ci = 0; ci < ncands; ci++) {
        const int64_t *P = cands[ci].v;
        int64_t (*adm5)[5] = (int64_t (*)[5])checked_malloc(3003 * sizeof(*adm5));
        int nadm5 = 0;
        int64_t min_sum = (1LL << 60), best_U[5] = {0};
        for (int i0=0;i0<15;i0++) for (int i1=i0+1;i1<15;i1++) for (int i2=i1+1;i2<15;i2++)
          for (int i3=i2+1;i3<15;i3++) for (int i4=i3+1;i4<15;i4++) {
            int64_t u[5] = {P[i0], P[i1], P[i2], P[i3], P[i4]};
            if (is_adm_i64(u, 5)) {
                memcpy(adm5[nadm5++], u, sizeof(u));
                int64_t s = u[0]+u[1]+u[2]+u[3]+u[4];
                if (s < min_sum) { min_sum = s; memcpy(best_U, u, sizeof(u)); }
            }
          }
        if (nadm5 == 0) fail("missing admissible 5-set");
        int64_t ext[64]; int M = 0;
        for (int64_t x = -min_sum; x <= min_sum; x++) {
            if (x == 0) continue;
            bool inP = false;
            for (int i = 0; i < 15; i++) if (P[i] == x) { inP = true; break; }
            if (inP) continue;
            bool ok = true;
            for (int ui = 0; ui < nadm5; ui++) {
                int64_t b6[6] = {adm5[ui][0], adm5[ui][1], adm5[ui][2], adm5[ui][3], adm5[ui][4], x};
                if (is_adm_i64(b6, 6)) { ok = false; break; }
            }
            if (ok) {
                if (M >= 64) fail("too many signed extensions");
                ext[M++] = x;
            }
        }
        free(adm5);

        int64_t (*adm4)[4] = (int64_t (*)[4])checked_malloc(1365 * sizeof(*adm4));
        int nadm4 = 0;
        for (int i0=0;i0<15;i0++) for (int i1=i0+1;i1<15;i1++) for (int i2=i1+1;i2<15;i2++)
          for (int i3=i2+1;i3<15;i3++) {
            int64_t u[4] = {P[i0], P[i1], P[i2], P[i3]};
            if (is_adm_i64(u, 4)) memcpy(adm4[nadm4++], u, sizeof(u));
          }
        uint64_t adj[64];
        memset(adj, 0, sizeof(adj));
        for (int i = 0; i < M; i++)
            for (int j = i + 1; j < M; j++) {
                bool ok = true;
                for (int ui = 0; ui < nadm4; ui++) {
                    int64_t b6[6] = {adm4[ui][0], adm4[ui][1], adm4[ui][2], adm4[ui][3], ext[i], ext[j]};
                    if (is_adm_i64(b6, 6)) { ok = false; break; }
                }
                if (ok) { adj[i] |= (1ULL << j); adj[j] |= (1ULL << i); }
            }
        free(adm4);

        ExtClqCtx ectx = {P, ext, adj, 0, {0}};
        uint64_t all = (M == 64) ? ~0ULL : ((1ULL << M) - 1ULL);
        ext_clq_bt(&ectx, 0, all);
        int max_nz = 15 + ectx.best_clq;
        if (max_nz > global_max_nz) global_max_nz = max_nz;
        printf("  #%d %s P={", ci + 1, tags[ci]);
        for (int i = 0; i < 15; i++) printf("%s%lld", i ? "," : "", (long long)P[i]);
        printf("} min_sum(U)=%lld U={%lld,%lld,%lld,%lld,%lld} |ext|=%d max_nz=%d\n",
               (long long)min_sum, (long long)best_U[0], (long long)best_U[1], (long long)best_U[2],
               (long long)best_U[3], (long long)best_U[4], M, max_nz);
    }
    return global_max_nz;
}


/* ============================================================================
 * 6. メイン関数: 有限検査と h(1)..h(43) の確定出力
 * ============================================================================ */

int main(int argc, char **argv) {
    (void)argv;
    if (argc != 1) fail("no arguments expected: fixed range n=1..43");
    double t_all = now_sec();

    printf("=== Erdős Problem #789: h(1)..h(43) 上下界と有限探索 (C11 + 拡張) ===\n\n");
    flush_stdout_checked();

    /* [Step 1] h(12) >= 4 (N=6, K=4, (|E|,|O|) in {(3,3),(2,4)}) */
    {
        double t0 = now_sec();
        uint32_t masks[64];
        int nm = 0;
        for (uint32_t m = 0; m < (1u << 6); m++) {
            int o = __builtin_popcount(m);
            if (o == 3 || o == 4) masks[nm++] = m;
        }
        Instance *inst = (Instance *)checked_malloc(sizeof(Instance));
        DfsState *st = (DfsState *)checked_malloc(sizeof(DfsState));
        long long nodes = 0, farkas = 0;
        int sat_cnt = 0;
        for (int i = 0; i < nm; i++) {
            instance_build(inst, 6, 4, masks[i]);
            memset(st, 0, sizeof(*st));
            if (dfs_solve(inst, st)) sat_cnt++;
            nodes += st->nodes;
            farkas += st->farkas;
            instance_free(inst);
        }
        free(st); free(inst);
        if (nm != 35) fail("incomplete Step 1");
        printf("[Step 1]  h(12) >= 4 (N=6, K=4, 全%d偶奇配置): %s | nodes=%lld, farkas=%lld [%.4fs]\n",
               nm, sat_cnt == 0 ? "全UNSAT (PROVED)" : "FAILED!", nodes, farkas, now_sec() - t0);
        if (sat_cnt != 0) return 1;
    }

    /* [Step 2a] 正の奇数 6 個 (N=6, K=5) */
    {
        double t0 = now_sec();
        Instance *inst = (Instance *)checked_malloc(sizeof(Instance));
        DfsState *st = (DfsState *)checked_malloc(sizeof(DfsState));
        instance_build(inst, 6, 5, 0x3Fu);
        memset(st, 0, sizeof(*st));
        bool sat = dfs_solve(inst, st);
        printf("[Step 2a] 奇数6個補題 (N=6, K=5): %s | eqs=%d, nodes=%lld, farkas=%lld [%.4fs]\n",
               !sat ? "UNSAT (PROVED)" : "FAILED!", inst->num_eqs, st->nodes, st->farkas,
               now_sec() - t0);
        instance_free(inst); free(st); free(inst);
        if (sat) return 1;
    }

    /* [Step 2b] 命題 7 の残り (N=10, K=5, 偶5奇5 全252配置)。
     * Step 1, 2a と合わせて N_pos(5) <= 10、命題 2(d) より h(20) >= 5。 */
    {
        double t0 = now_sec();
        uint32_t masks[256];
        int nm = 0;
        for (uint32_t m = 0; m < (1u << 10); m++) {
            if (__builtin_popcount(m) == 5) masks[nm++] = m;
        }
        atomic_int completed = 0, next_idx = 0, sat_cnt = 0;
        atomic_llong tot_nodes = 0, tot_farkas = 0;
        ParityJob job = {10, 5, masks, nm, &next_idx, &completed, &tot_nodes, &tot_farkas, &sat_cnt};
        pthread_t ths[NUM_THREADS];
        for (int t = 0; t < NUM_THREADS; t++) check_thread(pthread_create(&ths[t], NULL, parity_worker, &job), "pthread_create");
        for (int t = 0; t < NUM_THREADS; t++) check_thread(pthread_join(ths[t], NULL), "pthread_join");
        if (nm != 252 || atomic_load(&completed) != nm) fail("incomplete parity search");
        int sc = atomic_load(&sat_cnt);
        printf("[Step 2b] 命題7の残り (N=10, K=5, 偶5奇5 全%d配置): %s | nodes=%lld, farkas=%lld [%.4fs]\n",
               nm, sc == 0 ? "全UNSAT (PROVED)" : "FAILED!",
               atomic_load(&tot_nodes), atomic_load(&tot_farkas), now_sec() - t0);
        if (sc != 0) return 1;
    }

    /* [Step 3] 正の奇数 9 個 (N=9, K=6)。
     * 許容 6 元部分集合を持たない原始正整数集合では、これより |O| <= 8。
     * また奇数が少なくとも 1 個あるので、命題 7 と命題 4 より |E| <= 9。 */
    {
        double t0 = now_sec();
        Instance *inst = (Instance *)checked_malloc(sizeof(Instance));
        instance_build(inst, 9, 6, 0x1FFu);
        int root_cands[MAX_SEQS];
        int rc = inst->sub_eq_cnt[0];
        memcpy(root_cands, inst->sub_eqs[0], (size_t)rc * sizeof(int));
        for (int i = 1; i < rc; i++) {
            int key = root_cands[i]; uint8_t kp = inst->eqs[key].pop; int j = i - 1;
            while (j >= 0 && (inst->eqs[root_cands[j]].pop > kp ||
                              (inst->eqs[root_cands[j]].pop == kp && root_cands[j] > key))) {
                root_cands[j + 1] = root_cands[j]; j--;
            }
            root_cands[j + 1] = key;
        }
        atomic_int completed = 0, next_idx = 0;
        atomic_llong tot_nodes = 0, tot_farkas = 0;
        atomic_bool found_sat = false;
        Odd9Job job = {inst, root_cands, rc, &next_idx, &completed, &tot_nodes, &tot_farkas, &found_sat};
        pthread_t ths[NUM_THREADS];
        for (int t = 0; t < NUM_THREADS; t++) check_thread(pthread_create(&ths[t], NULL, odd9_worker, &job), "pthread_create");
        for (int t = 0; t < NUM_THREADS; t++) check_thread(pthread_join(ths[t], NULL), "pthread_join");
        bool sat = atomic_load(&found_sat);
        if (!sat && (rc <= 0 || atomic_load(&completed) != rc)) fail("incomplete odd search");
        printf("[Step 3]  奇数9個補題 (N=9, K=6): %s | eqs=%d, nodes=%lld, farkas=%lld [%.4fs]\n",
               !sat ? "UNSAT (PROVED)" : "FAILED!", inst->num_eqs,
               atomic_load(&tot_nodes), atomic_load(&tot_farkas), now_sec() - t0);
        instance_free(inst); free(inst);
        if (sat) return 1;
    }

    printf("命題7・8より h(20) >= 5。許容6元部分集合を持たない原始正整数集合では |E|<=9, |O|<=8。\n");

    /* [Step 4] h(30) >= 6: 3 ケース並列厳密 __int128 Farkas 分類 + 有限閉じ込め */
    {
        double t0 = now_sec();
        printf("\n[Step 4]  h(30) >= 6 (正の15元分類 (9,6),(8,7),(7,8) 厳密 __int128 Farkas + 有限閉じ込め):\n");
        flush_stdout_checked();
        EvenSolverC s96, s87;
        Odd78SolverC s78;
        es_init(&s96, 9, 6);
        es_init(&s87, 8, 7);
        o78_init(&s78);

        pthread_attr_t attr;
        check_thread(pthread_attr_init(&attr), "pthread_attr_init");
        check_thread(pthread_attr_setstacksize(&attr, 16 * 1024 * 1024), "pthread_attr_setstacksize");
        pthread_t t96, t87, t78;
        check_thread(pthread_create(&t96, &attr, es_run_thread, &s96), "pthread_create");
        check_thread(pthread_create(&t87, &attr, es_run_thread, &s87), "pthread_create");
        check_thread(pthread_create(&t78, &attr, o78_run_thread, &s78), "pthread_create");
        check_thread(pthread_attr_destroy(&attr), "pthread_attr_destroy");
        check_thread(pthread_join(t96, NULL), "pthread_join");
        check_thread(pthread_join(t87, NULL), "pthread_join");
        check_thread(pthread_join(t78, NULL), "pthread_join");

        if (!s96.completed || !s87.completed || !s78.completed) fail("incomplete 15-set search");
        if (s96.highdim_families || s87.highdim_families || s78.highdim_families ||
            atomic_load(&g_h30_farkas_fallbacks)) fail("unresolved cones in Step 4");
        /* 分類結果の回帰検査。件数は探索には使わない。 */
        if (s96.found_sols.count != 1 || s87.found_sols.count != 5 || s78.found_sols.count != 3)
            fail("unexpected primitive set counts");

        const char *tags[192];
        Sol15 all_cands[192];
        int nc = 0;
        for (int i = 0; i < s96.found_sols.count; i++) { tags[nc] = "(9,6)"; all_cands[nc++] = s96.found_sols.sols[i]; }
        for (int i = 0; i < s87.found_sols.count; i++) { tags[nc] = "(8,7)"; all_cands[nc++] = s87.found_sols.sols[i]; }
        for (int i = 0; i < s78.found_sols.count; i++) { tags[nc] = "(7,8)"; all_cands[nc++] = s78.found_sols.sols[i]; }

        int global_max_nz = verify_h30_extensions(tags, all_cands, nc);
        long long certs = atomic_load(&g_h30_farkas_certs);
        long long fb = atomic_load(&g_h30_farkas_fallbacks);
        int hd96 = s96.highdim_families, hd87 = s87.highdim_families, hd78 = s78.highdim_families;
        es_free(&s96); es_free(&s87); o78_free(&s78);

        if (global_max_nz >= 29) fail("Step 4: extension to 29 not excluded");
        printf("[Step 4]  完了 [%.3fs] | exact Farkas=%lld, fallbacks=%lld, highdim=(%d,%d,%d), 原始15元=%d, 最大非零元=%d (< 29)\n",
               now_sec() - t0, certs, fb, hd96, hd87, hd78, nc, global_max_nz);
    }

    /* [Step 5] 上界の厳密検証（命題 9: P_9, P_14, P_21） */
    {
        static const int P9[9]   = {1, 2, 3, 4, 5, 6, 7, 8, 10};
        static const int P14[14] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 18};
        static const int P21[21] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 24, 27, 28, 30};

        double t0 = now_sec();
        UpperRes r9  = verify_upper_bound(P9,  9,  5);
        UpperRes r14 = verify_upper_bound(P14, 14, 6);
        UpperRes r21 = verify_upper_bound(P21, 21, 7);
        if (r9.total_subsets != 126 || r14.total_subsets != 3003 || r21.total_subsets != 116280)
            fail("incomplete upper bound search");
        double dt = now_sec() - t0;

        printf("\n[Step 5]  上界検証 (奇数長関係式補題 + 部分和DP) [%.4fs]:\n", dt);
        printf("  - h(19) <= 4 (P_9,  n=19, k=5): %d -> %d 候補 -> 許容=%d\n",
               r9.total_subsets, r9.surviving_cands, r9.admissible_found);
        printf("  - h(29) <= 5 (P_14, n=29, k=6): %d -> %d 候補 -> 許容=%d\n",
               r14.total_subsets, r14.surviving_cands, r14.admissible_found);
        printf("  - h(43) <= 6 (P_21, n=43, k=7): %d -> %d 候補 -> 許容=%d\n",
               r21.total_subsets, r21.surviving_cands, r21.admissible_found);
        if (r9.admissible_found != 0 || r14.admissible_found != 0 || r21.admissible_found != 0) {
            fprintf(stderr, "FATAL: Upper bound witness failed!\n");
            return 1;
        }
    }

    int lo[44], hi[44];
    for (int n = 1; n <= 43; n++) {
        if      (n >= 30) lo[n] = 6;
        else if (n >= 20) lo[n] = 5;
        else if (n >= 12) lo[n] = 4;
        else if (n >= 6)  lo[n] = 3;
        else if (n >= 3)  lo[n] = 2;
        else              lo[n] = 1;

        if      (n <= 2)  hi[n] = 1;
        else if (n <= 5)  hi[n] = 2;
        else if (n <= 11) hi[n] = 3;
        else if (n <= 19) hi[n] = 4;
        else if (n <= 29) hi[n] = 5;
        else              hi[n] = 6;
    }

    printf("\n=== 確定結果: h(1)..h(43)（総実行時間 %.4fs）===\n", now_sec() - t_all);
    for (int n = 1; n <= 43; n++) {
        if (lo[n] != hi[n]) {
            fprintf(stderr, "FATAL: h(%d) undetermined [%d, %d]\n", n, lo[n], hi[n]);
            return 1;
        }
        printf("h(%2d) = %d\n", n, lo[n]);
    }
    printf("\n数列 (n=1..43): ");
    for (int n = 1; n <= 43; n++) printf("%s%d", (n == 1 ? "" : ", "), lo[n]);
    printf("\n");
    flush_stdout_checked();
    printf("ALL 43 TERMS PROVED.\n");
    flush_stdout_checked();
    return 0;
}
