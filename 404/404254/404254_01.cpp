// OEIS A404254. Erdős–Rogers function f_{3,5}(n), n = 1..21.
// C++17 (Clang/GCC), no input files. Six workers for the order-18 search.
// clang++ -std=c++17 -O3 -pthread 404254_01.cpp -o 404254_01 && ./404254_01
//
// b(G) は単純グラフ G の三角形のない誘導部分グラフの最大頂点数。
// F(n) = f_{3,5}(n) は K5 を含まない n 点グラフでの b(G) の最小値。
// 空の辺集合も許すので有限非空な集合の最小値である。
// 頂点を削ると K5 は生じず、残った点の間の辺は変わらない。
// よって最小値を達成するグラフから1点削れば F(n-1) <= F(n)。
// 以下、区間の左端で下界を証明し、右端で実例の b(G) を求める。
// 両者が一致した区間だけを採用する。この実装が反例候補を全探索するのは
// 18点の下界だけ。21点の下界もここでは18点から導く。
// 18点の全探索を使わず21点で直接 F(21)=7 を示す別証明は
// 404254_a21_proof.md を参照。下界は第1〜4節と付録、上界は第5〜6節。
//
// 【下界 1,2,5,6】1点、2点は三角形を含まない。5点では非辺の両端に
// 他の1点を加えればよい。6点では補グラフに互いに素な2辺があれば
// その4点を取り、三角形があればその3点に1点を加える。どちらも元の
// グラフで三角形がない。両方なければ補グラフの全辺を1点で覆える。
// 実際、交わる2辺の共通端点を避け両辺に交わる辺は三角形を作り、
// 1辺以下なら自明。覆う点を除くと元のグラフに K5 ができ矛盾。
//
// 【共通補題】三角形のないグラフの6,9,14点には順に独立な3,4,5点がある。
// 6点では1点の隣接先3点を取るか、非隣接先3点の中の非辺と元の点を取る。
// 9点で独立4点がないなら各近傍は独立なので次数は高々3、非近傍
// (自身を除く) は独立3点がなく高々5点。全点が次数3では次数和が奇数で不可。
// 14点で独立5点がないなら同様に次数は高々4で、非近傍9点以上から
// 独立4点が取れ、中心と合わせて矛盾。補グラフに移ると K5 のない
// 14点には独立3点がある。18点で K5 も三角形のない7点もないなら、
// 独立4点があると残る14点の独立3点と合わせて二部グラフになり矛盾。
// 従って18点の反例の独立数は高々3。
//
// 【10点の下界5】反例 G に独立3点があれば残る7点の非辺と合わせて
// 三角形のない5点になる。従って補グラフ T には三角形も独立5点もない。
// 5閉路もない。弦があれば三角形、なければ G でも5閉路になるからである。
// T で最大次数 d の点 v を取る。近傍は独立なので d<=4。距離2の集合 D
// 内に辺 xy があると vpx,vqy で p=q なら三角形、他は5閉路になる。
// よって D と v は合わせて独立で |D|<=3。v、近傍、D の外の点は
// 6-d 点以上で近傍と辺がない。d=4 ならその1点、d=3 なら非隣接な2点
// (3点に三角形なし) を近傍に足せば独立5点。d<=2 なら各成分は道、
// 孤立点か閉路。奇閉路は長さ7以上で高々1個なので高々1点の削除で
// 二部グラフとなり、一方の部に5点以上ある。いずれも矛盾。
//
// 【14点の下界6】反例 G の補グラフ T は独立数4以下で、どの6点にも
// 独立3点がある。T に K4 があれば外の10点中の1辺と合わせて後者に
// 反する。同じ理由で T のどの二つの三角形も交わる。共通補題より
// 三角形は存在する。
//
// (A) 全三角形が z を通るとする。J=T-z は三角形がなく、各近傍は独立。
// 次数3以下の点があれば J の非近傍9点以上から独立4点が取れて矛盾。
// よって J は4正則。各道 xyw は5閉路に入る。実際、両端の近傍が同じなら
// 両端と近傍の外の7点から独立3点を取り両端を足せる。異なるなら近傍の
// 和集合は5点以上なので辺がある。両近傍は独立なので辺は二つの差集合を
// つなぎ、道を5閉路に延ばせる。D=N_T(z) 内に長さ2の道があると、その
// 5閉路と z の6点に独立3点がない (z を使えば残り候補は隣り合う2点)。
// また D 内に孤立点があれば J でのその隣接先4点と z が独立。従って
// D は互いに素な t 辺からなり、D と J-D の間の辺数は 6t。
// J-D の各点の T での非近傍は9点。そこに独立4点はないから共通補題で
// 三角形があり、これは z と D の1辺。従ってその点はこの1辺を両端とも
// 見逃し、他の各辺でも高々一端しか見ない (J に三角形なし)。
// 6t <= (13-2t)(t-1) は 2t^2-9t+13<=0 となり判別式 -23 で不可能。
//
// (B) 共通点がなければ1点で交わる三角形 abc,ade がある。さもなくば
// 二つを abc,abd とし、cd は K4 禁止から非辺で、両三角形と辺を共有する
// 三角形は全て ab を使う。次に a を通らない三角形は bc,de の各組から
// 1点ずつ取る (3点なら a と K4)。改名して bdf とし Q=abd と置く。
// 各辺に Q の外の点と作る三角形がある。Q とちょうど1点で交わる三角形は
// 対辺を使うその三角形の外の点も含み、その点が Q と K4 を作る。
// よって全三角形が Q の少なくとも2点を含む。Q の各辺の外の共通近傍は
// K4 禁止より Q の残りの点と合わせて独立で、高々3点。三角形に属する
// 点は高々 3+3*3=12 点となる。
//
// ここで G の最大次数は9以下と示す。近傍は K4 がなく、どの6点にも
// 三角形がある。K4 のないグラフでどの k 点にも三角形がある条件を P(k)
// と書く。近傍は三角形がなく次数は k-1 以下。中心と近傍内の全辺を覆う
// 点集合を除くと P(k-1) が成立 (中心を戻しても三角形を作れないため)。
// ・5点の P(4) は不可。p が s,t を見逃すと残りを u,v として stu,stv が
//   三角形。uv は非辺なので p,s,u,v に三角形なし。従って全点が次数3で矛盾。
// ・7点の P(5) は4正則。次数3以下なら近傍の辺を高々1点で覆え、
//   5点の P(4) になる。8点の P(5) も不可 (次数上限4で各7点が4正則)。
// ・10点の P(6) なら各近傍は5閉路。実際、5点以下で三角形がなく、
//   5閉路でなければ奇閉路がなく二部グラフ (各成分で最短距離の偶奇で
//   分ける。同じ側の辺は最短路木の偶数長の道と奇閉路を作る)。
//   近傍に辺がなければ残り9点が P(5)。あれば小さい側の高々2点で覆い、
//   中心とその側を除く。残る7点以上で P(5) だが、反対側の辺に接した点は
//   2辺以上を失い次数3以下で矛盾。全近傍が5閉路なら三角形数が 50/3。
// これを G の各近傍に適用すると主張が従う。
//
// よって T の最小次数は4以上。三角形に属さない任意の点 v の近傍 L は
// 独立でちょうど4点。非近傍 R は9点で独立4点がなく、三角形を含む。
// R の各点は L の少なくとも1点に隣接する。L の点 l が R の三角形の2点を
// 見ると、残り1点の L 内の隣接先 m は K4 禁止より l と異なる。その三角形と
// v,l,m の6点で独立3点には l,m が両方必要だが、三角形の全点が塞がれる。
// よって L の各点は R の各三角形を高々1点しか見ない。R の三角形には Q の
// 2点以上があり、残る Q の点も v でも L の点でもない。従って Q は R 内で、
// L の点は Q の2点を見られず、どの三角形にも属さない。これは任意の v に
// ついて成立するので、L の各点にも適用すると L と Q に辺がない。
// L に Q の1点を加えて独立5点となり矛盾。以上で両場合を尽くした。

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <future>
#include <limits>
#include <map>
#include <memory>
#include <stdexcept>
#include <vector>

namespace {
using std::vector;
static_assert(std::numeric_limits<int>::digits >= 31, "need 32-bit int");
constexpr int limit = 1 << 12;
int sizeOf(int x) { return __builtin_popcount(static_cast<unsigned>(x)); }
int first(int x) { return __builtin_ctz(static_cast<unsigned>(x)); } // x != 0
void require(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}

struct Graph {
    int n = 0;
    int row[21]{};
    void join(int i, int j) {
        row[i] |= 1 << j;
        row[j] |= 1 << i;
    }
    bool edge(int i, int j) const { return (row[i] & (1 << j)) != 0; }
};

// 右端ごとにグラフを構成する。全5点集合で K5 がないことを検算する。
// 三角形のない集合の部分集合も三角形を含まないので、
// 小さい順に存在を調べて最初の失敗の一つ前 (失敗なしなら n) が b(G)。
// 各 k 点集合を昇順で重複なく調べ、該当する集合があればそこで止める。
// n<=21 なのでマスクは int に収まる。
template<class Visit>
bool someSubset(int n, int k, const Visit& test) {
    int a[21]{};
    auto choose = [&](auto& self, int at, int start) -> bool {
        if (at == k) return test(a);
        for (int i = start; i <= n - (k-at); ++i) {
            a[at] = i;
            if (self(self, at+1, i+1)) return true;
        }
        return false;
    };
    return choose(choose, 0, 0);
}

int verify(const Graph& a) {
    require(a.n >= 1 && a.n <= 21, "bad witness order");
    for (int i=0; i<a.n; ++i) {
        require(!a.edge(i,i) && (a.row[i] >> a.n) == 0, "invalid vertex mask");
        for (int j=0; j<i; ++j)
            require(a.edge(i,j) == a.edge(j,i), "asymmetric adjacency");
    }
    require(!someSubset(a.n,5,[&](const int* s) {
        for (int i=0; i<5; ++i) for (int j=0; j<i; ++j)
            if (!a.edge(s[i],s[j])) return false;
        return true;
    }), "witness contains K5");
    int b=0;
    while (b<a.n && someSubset(a.n,b+1,[&](const int* s) {
        for (int i=0; i<=b; ++i) for (int j=0; j<i; ++j)
            if (a.edge(s[i],s[j])) for (int k=0; k<j; ++k)
                if (a.edge(s[i],s[k]) && a.edge(s[j],s[k])) return false;
        return true;
    })) ++b;
    std::fprintf(stderr,"upper: n=%d, K5-free, b(G)=%d\n",a.n,b);
    return b;
}

// 1点は自明。K4 では3点で必ず三角形、孤立点を足すと b は1増える。
Graph cliqueFour(bool isolated) {
    Graph a{isolated ? 5 : 4};
    for (int i=0; i<4; ++i) for (int j=0; j<i; ++j) a.join(i,j);
    return a;
}

// 【9,13点の上界】補グラフを T とする。9閉路では独立集合の各点の直後は
// 別々の未選択点なので独立5点なし。任意の5点は道の集まりを誘導し、
// 二部の片側に独立3点がある。従って元のグラフは K5 がなく b<=4。
// 13点では T で距離1,5を結ぶ。0 の近傍 1,5,8,12 は独立で、平行移動で
// 三角形なし。独立5点なら巡回順の間隔は各2以上、和13なので並べ替えて
// 22225,22234,22333 のどれか。最初は5、後二つは隣り合う2と3があり
// (22234 では3の両隣を4にできない)、距離5の辺ができる。従って元の
// グラフに K5 はなく、T の任意の6点に独立3点があるので b<=5。
Graph circular(int n) {
    require(n==9 || n==13,"bad order for circular graph");
    Graph a{n};
    for (int i=0; i<n; ++i) for (int j=0; j<i; ++j) {
        const int d=std::min(i-j,n-i+j);
        if (d!=1 && !(n==13 && d==5)) a.join(i,j);
    }
    return a;
}

// 【17点の構成】法5で a_i=i, b_i=5+i, p=10, q=11。内側 I は p と全 a、
// q と全 b、a,b 各列の5閉路、添字差 ±2 の a,b 間の辺からなる。
// H=I+pq。外側 W は x_1,y_1,x_2,y_2,w の順で、内部は x_i y_i の2辺。
// w は H の全点を見る。x_i は三角形 T_i={p,a_(2i-1),a_(2i)} 以外、
// y_i は同様の U_i={q,b_(2i-1),b_(2i)} 以外の H の全点を見る。
//
// I で p,q の近傍は各列の5閉路。a_0 の近傍も p,a_1,b_3,b_2,a_4 の
// 順に5閉路をなし、他の a,b は添字の平行移動と p,q を含む列交換で従う。
// p,q の対と各 a_i,b_i の対は非隣接で共通近傍なし。
// 従って各点の非近傍は対の点とその5近傍の車輪で独立数2。I の独立数は
// 高々3。三角形のない7点 S があれば各点は近傍の5閉路から高々2点しか
// 取れず、内部辺数は高々7。5正則なので残り R の内部辺数は S より5少なく
// 高々2 (両側の次数和の差は10)。従って R の5点に孤立点があり他の4点は
// その非近傍の車輪上。中心を含んでも含まなくても3辺以上あり矛盾。
// pq は三角形を増やさず、I の近傍には三角形がないから H は K4 を含まない。
// K5 には外の1辺が必要だが x_i,y_i の共通近傍は T_i,U_i を除いた6点。
// 両列に同じ連続3添字が残り、各列の道の両端を交差させて結ぶ6閉路なので
// 三角形がなく、K5 はできない。
//
// 三角形のない集合で内側を X とする。外が0点なら |X|<=6。w を使えば
// X は独立で高々3点。他の外の点が見逃す三角形を D とすると D 内は高々2点、
// X-D は独立なので |X|<=5。外の辺を取ると X は T_i,U_i に限られ高々4点。
// 外が2点で w も辺もなく |X|=5 なら、見逃す三角形 D,E から各2点が必要。
// X-E が独立なので X∩D の2点の一方は E に入り、共有点 r は構成から唯一。
// r を除いた4点は独立 (D,E に残る1点ずつは r と三角形を作れず、
// 他の対は X-D か X-E の中) となり矛盾。
// 外が3点で w がなければ外の辺があり、3点目は T_i,U_i の一方を全て
// 見るので |X|<=3。外が4点で w があれば外の辺もあり X は各三角形から
// 高々1点。w がなければ両辺があり X は {p,q} 内。外が5点ならさらに
// w と pq の三角形を避け |X|<=1。以上で合計は常に6以下。
Graph build17() {
    Graph a{17};
    constexpr int p=10, q=11, w=16;
    a.join(p,q);
    for (int i=0; i<5; ++i) {
        a.join(p,i);
        a.join(q,5+i);
        a.join(i,(i+1)%5);
        a.join(5+i,5+(i+1)%5);
        a.join(i,5+(i+2)%5);
        a.join(i,5+(i+3)%5);
    }
    for (int v=0; v<12; ++v) a.join(w,v);
    for (int i=1; i<=2; ++i) {
        const int x=10+2*i, y=x+1;
        a.join(x,y);
        for (int v=0; v<12; ++v) {
            if (v!=p && v!=2*i-1 && v!=2*i) a.join(x,v);
            if (v!=q && v!=5+2*i-1 && v!=5+2*i) a.join(y,v);
        }
    }
    return a;
}

// 【21点の構成】法7で A_i=i, B_i=7+i, C_i=14+i。A は距離3だけ、
// C は距離2だけが非辺。B は距離3だけが辺。A_i,C_i が見ない B の添字は
// それぞれ {i-2,i-1}, {i,i-2}。A_i が見る C は i,i+1,i+3。
// 以下 013 等は添字集合。3列の同時平行移動のみを使う。
//
// A,C は7閉路の補グラフなのでクリークは高々3点 (閉路で連続点を避ける)。
// A_0 が見る C は013、C_0 が見る A は046 で三角形なし。{0,1,3} の
// 相異なる2点の順序付き差は非零6元を一度ずつ取るため、異なる A の2点に
// 共通の C は1点。よって A,C 合わせても K4 なし。K5 には B の辺、例えば
// 03 が必要。共通近傍は A の036 と C の146、列内の辺は06 と14 のみで、
// 他列の共通隣接先 C_0 と A_1 は範囲外。従って三角形なしで K5 はない。
//
// 三角形のない集合で各列の選択数を a,b,c とする。a,c<=4 (7閉路の
// 任意の5点は道の集まりで独立3点あり)。以下、選んだ辺の共通隣接先は
// 除く。特に B_j があれば、A の j+1,j+2 以外、C の j,j+2 以外の
// 選択点は各列内で独立になる。b>=1 で B_0 を選ぶと a<=3。4点なら
// 12 と 03456 内の非辺 03,04,36 のいずれかが必要で、0 か3が12と三角形。
//
// c=4 なら C の補グラフで独立3点のない4点は道4点か離れた2辺。
// 距離2の対に分けると始点の差は ±1,±3 に限られ、順を選び移動して
// 0123 か0246。各列の候補から C の各辺の共通隣接先を除くと次の通り。
// 最終列では指定の B と選択済み C の間の各辺の共通隣接先も除く。
//   C      辺          A      B   B の各1点を足したときの A (B の順)
//   0123   01 03 12 23 3456   01  46 / 35
//   0246   04 06 26    01235  04  012 / 35
// b=0 なら345は三角形、後の行では12と35がそれぞれ C_2,C_6 と三角形で
// a<=3。b=1 なら012は三角形なので a<=2。b=2 なら最終列の共通部分は空。
// 以下 c<=3 とし、b<=1 は解決済み。
//
// B の選択が独立なら残る b は2,3。2点を移動して01か02とできる。
// a=3 の場合を記す。右列は A 内と A,B 間の選択辺の共通隣接先を
// C から除いた結果 (各 A_i については i,i+1,i+3 だけを見ればよい)。
//    B      A     C候補
//    01     023   25
//           024   26
//           124   136
//           125   03
//           236   15
//    02     236   12
// 01 の共通隣接先 A の0456から2点なら非辺04と残り2。1点なら A の123
// から2点を取る。12には1と非隣接な4,5、23には3と非隣接な0,6、13には
// 両方と非隣接な候補なし。123自体は三角形。02 では A の12,34,056 は
// 各々選択した B のある点の近傍内のクリーク。各群1点ずつで056の点は
// 他の両点に非隣接なので6と23に限る。表で136も36が B_0 と三角形。
// よって b=2 なら a+c<=5。
// b=3 なら閉路上の間隔は2,2,3歩で移動して012。a=3 なら表の02の行で
// A_6,B_1 が C_2 を除くので c<=1。c=3 なら C は02,13,24 の各対に
// 交わる (各 B の近傍で独立は高々2点)。2 がないと04が B_1 と三角形。
// 2 があれば13の外の他の点は B_1 と C_2 により0,4に限るが、0は1,3の
// いずれとも B_2 と三角形、4は同様に B_0 と三角形。よって123のみ。
// C_1,C_3 は B_0,B_2 の双方を見て各 A は少なくとも一方の B を見る。
// この C の2点をともに見ない A は46だけで、46は B_1 と三角形なので a<=1。
//
// B に辺があるなら03として A は1245、C は0235に限る。{A_1,A_2,C_2}
// は B_3 の近傍の三角形、{A_4,A_5,C_5} も B_0 で同様なので各1点以下。
// C_0,C_3 を足しても a+c<=4。従って b<=3 は済んだ。
// 各 A,C の B 内の非隣接対は距離1,2の全14対に一対一に対応する。
// 使える対は選んだ B の全辺を覆う必要がある。B は7閉路なので一部を
// 選ぶと道の集まりになり、成分数は未選択点数以下。P_i を i 点の道とする。
// b=4: P4 は順に1..4とすると被覆13,23,24中23は辺なので高々2対。
// P3+孤立点なら道036の辺36が A_2,C_0,C_2 を除き上記候補から高々3点。
// 2辺なら未選択の隙間は1,2点で移動して03,25。各辺の一端ずつを取る
// 02,05,23,35 は C_0,C_5,A_4,C_3 に対応し A_4,C_5 は B_0 と三角形。
// 1辺と孤立2点なら閉路順0362514より辺03と孤立点1,2。C_0,C_3 は
// B_2 と三角形なので高々一方で、上の2組からも各1点以下。従って a+c<=3。
// b=5: P5 は2,4番目のみ、P4+孤立点は上と同じ、P3+P2 は中央と他方の
// 一端で、いずれも高々2対。b>=6 では互いに素な3辺を覆えず追加不可。
// 以上で a+b+c<=7。B 全体は三角形のない7点でもある。
Graph build21() {
    Graph a{21};
    for (int i=0; i<7; ++i) {
        for (int j=0; j<i; ++j) {
            const int d=std::min(i-j,7-i+j);
            if (d==3) a.join(7+i,7+j);
            else a.join(i,j);
            if (d!=2) a.join(14+i,14+j);
        }
        for (int j=0; j<7; ++j) {
            const int step=(j-i+7)%7;
            if (step!=5 && step!=6) a.join(i,7+j);
            if (step!=0 && step!=5) a.join(14+i,7+j);
            if (step==0 || step==1 || step==3) a.join(i,14+j);
        }
    }
    return a;
}

// 同型なら各頂点の次数と、隣接先の次数別個数は一致する。13点以下なので
// 各個数は4ビットに収まる。この不変量は比較候補の絞り込みにしか使わない。
// 頂点を順に未使用の頂点に対応させ、既対応点への全ての辺・非辺を照合。
// 全単射を実際に見つけた場合に限り一方を捨てる。
using Key = std::array<std::uint64_t,13>;
Key labels(const Graph& a) {
    Key k{};
    for (int i=0; i<a.n; ++i) {
        k[static_cast<unsigned>(i)] = static_cast<unsigned>(sizeOf(a.row[i]));
        for (int s=a.row[i]; s; s &= s-1)
            k[static_cast<unsigned>(i)] += std::uint64_t{1} << (4*sizeOf(a.row[first(s)]));
    }
    return k;
}

bool isomorphic(const Graph& a, const Key& ka, const Graph& b, const Key& kb) {
    int image[13]{};
    auto match = [&](auto& self, int i, int freeMask) -> bool {
        if (!freeMask) return true;
        for (int s=freeMask; s; s &= s-1) {
            int j=first(s);
            if (ka[static_cast<unsigned>(i)] != kb[static_cast<unsigned>(j)]) continue;
            int z=0;
            while (z<i && a.edge(i,z)==b.edge(j,image[z])) ++z;
            if (z<i) continue;
            image[i]=j;
            if (self(self,i+1,freeMask ^ (1<<j))) return true;
        }
        return false;
    };
    return match(match,0,(1<<a.n)-1);
}

// K4 なし、独立4点なし、三角形のない7点なし、の3条件は頂点削除で保たれる。
// よって前段の各代表に新しい1点を加え、全ての隣接先 X を試せば網羅できる。
// 実際、任意の許容グラフから1点を削り、残りを代表に写すと、削った点の
// 隣接先もその代表のある部分集合に写る。同型の重複を消しても存在は変わらない。
vector<Graph> grow(const vector<Graph>& old) {
    vector<Graph> result;
    std::map<Key,vector<std::size_t>> buckets;
    vector<Key> keys;
    for (const Graph& a : old) {
        const int n=a.n;
        require(n>=1 && n<=12,"generation range");
        const int full=(1<<n)-1;
        bool edge[limit]{}, triangle[limit]{}, triple[limit]{};
        vector<int> six;
        // 最小点 i を含まない場合は r の結果を使う。含む三角形には
        // i の隣接先の辺、含む独立3点には非隣接先の非辺が必要十分。
        for (int s=1; s<=full; ++s) {
            const int i=first(s), r=s&(s-1);
            edge[s]=edge[r] || (a.row[i]&r);
            triangle[s]=triangle[r] || edge[r&a.row[i]];
            triple[s]=triple[r];
            for (int t=r&~a.row[i]; t && !triple[s]; t &= t-1)
                if ((t&(t-1)) & ~a.row[first(t)]) triple[s]=true;
            if (!triangle[s] && sizeOf(s)==6) six.push_back(s);
        }
        for (int x=0; x<=full; ++x) {
            // 新点を含む K4、独立4点、三角形のない7点を順に禁止する。
            // 旧6点に三角形がないとき、新点と三角形を作るには X 内の辺が必要。
            if (triangle[x] || triple[full^x]) continue;
            bool ok=true;
            for (int t : six) if (!edge[t&x]) { ok=false; break; }
            if (!ok) continue;
            Graph b=a;
            ++b.n;
            for (int t=x; t; t &= t-1) b.join(n,first(t));
            const Key k=labels(b);
            Key sorted=k;
            std::sort(sorted.begin(),sorted.end());
            auto& group=buckets[sorted];
            bool seen=false;
            for (auto j : group)
                if (isomorphic(b,k,result[j],keys[j])) { seen=true; break; }
            if (!seen) {
                group.push_back(result.size());
                result.push_back(b);
                keys.push_back(k);
            }
        }
    }
    return result;
}

// H は下位 d ビット、既配置の M は d から順に、中心は V 番。
// 各スレッドで作業領域を分離し、対の表はヒープ上で再利用する。
struct Search {
    static constexpr int V=17, center=1<<V;
    int d, H, g[18];
    bool independent[limit], triangle[limit], hasThree[limit];
    unsigned char pairs[limit][limit];

    bool hasEdge(int s) {
        for (; s; s &= s-1) if (g[first(s)] & s) return true;
        return false;
    }
    bool hasTriangle(int s) {
        for (; s; s &= s-1) if (hasEdge(g[first(s)] & s)) return true;
        return false;
    }

    // used は三角形を含まず、p の各点は単独なら追加できる。i の採用後に
    // 禁止される j は i,j が隣接し used に共通の隣接点があるものだけ。
    // 既に試した点を除いて再帰すれば、各選び方を小さい順に尽くせる。
    template<int k> bool canExtend(int p, int used) {
        if constexpr (k == 1) return p != 0;
        else {
            while (sizeOf(p) >= k) {
                int i = first(p);
                p &= p-1;
                int r = p & g[i];
                for (int q = g[i] & used; q && r; q &= q-1) r &= ~g[first(q)];
                if (canExtend<k-1>((p & ~g[i]) | r, used | (1 << i))) return true;
            }
            return false;
        }
    }

    vector<int> initial() {
        vector<int> five, six, choices;
        // 部分集合から1点を除いた結果を再利用。独立3点があれば
        // 集合がその3点自身か、余分な1点を除いてもその3点を含む。
        independent[0] = true;
        triangle[0] = hasThree[0] = false;
        for (int s = 1; s <= H; ++s) {
            int i = first(s), r = s & (s-1);
            independent[s] = independent[r] && !(g[i] & r);
            triangle[s] = triangle[r] || !independent[g[i] & r];
            hasThree[s] = independent[s] && sizeOf(s) == 3;
            for (int q = s; q && !hasThree[s]; q &= q-1)
                hasThree[s] = hasThree[s ^ (q & -q)];
            if (!triangle[s] && sizeOf(s) == 5) five.push_back(s);
            if (!triangle[s] && sizeOf(s) == 6) six.push_back(s);
        }
        // 中心 v と非隣接な集合 M は独立3点を含めない（v と独立4点）。
        // よって各点の M 内の非隣接先はクリークで高々4点、M 内の次数は
        // max(0, |M|-5) 以上。最大次数 d から H に使える次数を制限する。
        // 新点が見ない H に独立3点があれば独立4点、三角形のない6点で
        // 新点が辺を見なければ禁止7点。H には K4 がない。中心を含む
        // 7点で新点が1点なら、残り5点の H 内の辺が中心と三角形を作る。
        int fullDegree=0;
        for (int i=0; i<d; ++i) if (sizeOf(g[i])==d) fullDegree |= 1<<i;
        for (int x = 0; x <= H; ++x) {
            if ((x & fullDegree) || hasThree[H ^ x] || sizeOf(x) > d - std::max(0, V-d-5)) continue;
            bool ok = true;
            for (int t : six) if (independent[t & x]) { ok = false; break; }
            if (ok) choices.push_back(x);
        }
        std::sort(choices.begin(), choices.end(), [](int a, int b) {
            return sizeOf(a) < sizeOf(b);
        });
        // 新点対の許可ビット 1=非辺、2=辺。辺なら共通近傍の三角形で K5、
        // 非辺なら両方が見ない2点の非辺で独立4点。残り5点が H 内で
        // 三角形なしの場合、各新点がその中の辺を見ず、かつ新点同士が
        // 非隣接か5点内に共通の隣接先がないときに限り禁止7点になる。
        // 残りが中心と H の4点なら H の4点中の辺が中心と三角形を作る。
        // 同じ隣接先を持つ異なる2点もあり得るので対角成分も計算する。
        for (int x : choices) for (int y : choices) if (x <= y) {
            int both = x & y;
            bool yes = !triangle[both], no = true;
            int missed = H & ~(x | y);
            for (int q = missed; q; q &= q-1)
                if ((q & (q-1)) & ~g[first(q)]) { no = false; break; }
            for (int t : five) if (independent[t & x] && independent[t & y]) {
                no = false;
                if (!(t & both)) { yes = false; break; }
            }
            pairs[x][y] = pairs[y][x] = static_cast<unsigned char>(no + 2*yes);
        }
        return choices;
    }

    // 旧頂点に対する新点 n,n+1 の隣接先が x,y。各新点単独の検査は
    // 済んでいるので、新点を両方含む禁止集合だけを調べればよい。
    // M の最初の2点では初期の対検査が全てなので、この関数を省略できる。
    // 呼出時 g[n] と旧点への逆向きの辺は設定済み。n+1 は未配置。
    // g の行とマスクは18点以内で、中心 V と新点 n,n+1 は異なる。
    bool allowed(int n, int x, int y, bool link) {
        int both = x & y, earlier = ((1 << n)-1) & ~H;
        for (int r = earlier; r; r &= r-1) {
            int z = first(r);
            bool a = x & (1 << z), b = y & (1 << z);
            if (link && a && b) continue;
            if (!link && !a && !b) return false;  // independent with center
            // M の3点が三角形でないとき、中心と H の独立3点を合わせた
            // 7点内の三角形は、M の辺とそれを見る H の点でしか作れない。
            int covered = (link ? both : 0) | (((a ? x : 0) | (b ? y : 0)) & g[z]);
            if (hasThree[H & ~covered]) return false;
        }
        // H だけで行った K5 と独立4点の対検査を既配置の M にも広げる。
        // 中心を含む独立4点は上の M の独立3点の検査で尽くした。
        if (link && hasTriangle(both)) return false;
        if (!link) {
            int missed = ((1 << n)-1) & ~(x | y);
            for (int r = missed; r; r &= r-1)
                if ((r & (r-1)) & ~g[first(r)]) return false;
        }
        int B = 1 << n, C = B << 1;
        g[n+1] = y;
        for (int u = y; u; u &= u-1) g[first(u)] |= C;
        bool ok = true;
        int pool = (((1 << n)-1) | center) & ~(link ? both : 0);
        // 残り5点に既配置の M がなければ初期の対検査で十分。あれば
        // その最小番号 z を固定する。新点間の辺は g に記入せず、辺が
        // あるときは両端を見る全点を pool から先に除く。これでその辺を
        // 含む三角形はできない。z と新点の辺を見る点も除き、あと4点探す。
        for (int r = pool & earlier; r && ok; r &= r-1) {
            int z = first(r), w = 1 << z;
            pool ^= w;
            int t = pool & ~(g[z] & (((x & w) ? x : 0) | ((y & w) ? y : 0)));
            if (canExtend<4>(t, B | C | w)) ok = false;
        }
        for (int u = y; u; u &= u-1) g[first(u)] ^= C;
        g[n+1] = 0;
        return ok;
    }

    // opts は次の1点の接続先候補。H 内の次数順を同順位も含め固定し、
    // 最初に現れる型 x を選んだら、残りは x 自身以降の型を使えばよい。
    // 未配置点を並べ替えられ、同じ型の反復も許すからである。各型を
    // x への辺の有無で分けた後も同じ議論ができる。最大次数を超える
    // 接続は許さない。最後の候補まで残れば全条件を満たす。
    bool search(int n, const vector<int>& opts) {
        if (opts.empty()) return false;
        // 各候補は既配置点との全ての辺を指定済みで、単独で追加可能。
        // 最後の1点なら未配置点同士の辺は残らず、1候補でもあれば反例。
        if (n == V-1) return true;
        const int B = 1 << n, remaining = V-n;
        int blocked = 0, supply = 0;
        for (int i = 0; i < n; ++i) {
            if (sizeOf(g[i]) == d) blocked |= 1 << i;
            if (i < d) supply += d - sizeOf(g[i]);
        }
        // supply は H の各点に追加できる辺数の合計。次の型の H 内の
        // 次数が c なら、順序により残り全点も c 以上を必要とする。
        // 必要量が supply を超えたら、それ以降の型もまとめて除外できる。
        // 内側のループは x の後の全候補を作る。y は直後とは限らず、
        // より軽い候補を先に置いてから使える。y を含む完成形は、y が
        // |y∩H|、x を含む他の remaining-1 点が各 cost 以上を使う。
        // この合計下限だけで判定する。y の重みは後ほど小さくならない。
        // 例: 残り3点、容量13、重み4,4,5なら5も残す。4+2*5は下限でない。
        vector<int> next;
        for (std::size_t i = 0; i < opts.size(); ++i) {
            int x = opts[i], cost = sizeOf(x & H);
            if (cost * remaining > supply) break;
            g[n] = x;
            int block = blocked;
            for (int u = x; u; u &= u-1) {
                int v = first(u);
                g[v] |= B;
                if (sizeOf(g[v]) == d) block |= 1 << v;
            }
            next.clear();
            for (std::size_t j = i; j < opts.size(); ++j) {
                int y = opts[j];
                if (cost * (remaining-1) + sizeOf(y & H) > supply) break;
                if (block & y) continue;
                int rel = pairs[x & H][y & H];
                if ((rel & 2) && sizeOf(x) < d && sizeOf(y) < d &&
                    (n == d || allowed(n,x,y,true))) next.push_back(y | B);
                if ((rel & 1) && (n == d || allowed(n,x,y,false))) next.push_back(y);
            }
            if (search(n+1,next)) return true;
            for (int u = x; u; u &= u-1) g[first(u)] ^= B;
            g[n] = 0;
        }
        return false;
    }

    bool extend(const Graph& a) {
        require(a.n>=4 && a.n<=12, "extension range");
        d=a.n;
        H=(1<<d)-1;
        std::fill(g,g+18,0);
        // 初期グラフは H に万能点を1点加えたもの。中心を含む K5 には
        // H 内の K4 が必要で、中心を含む独立4点もない。中心を含む
        // 7点の残り6点には辺があり（独立4点なし）、中心と三角形を作る。
        g[V]=H;
        for (int i=0; i<d; ++i) g[i]=a.row[i] | center;
        return search(d,initial());
    }
};

// 18点で「K5 なし、どの7点にも三角形あり」が不可能なら、全ての
// K5 のない18点グラフに三角形のない7点があり F(18)>=7。
// 反例の独立数は冒頭の共通補題より3以下。次数3以下の点があれば
// その非近傍14点以上から独立3点が取れ、中心と独立4点になり矛盾。
// 最大次数 d の点 v の近傍は K4 があれば v と K5 になるので、grow の
// 3条件を満たす。13点の代表が空なら、13点以上の近傍も13点を抜き出して
// 矛盾。従って 4<=d<=12 の全代表からの延長を調べれば十分である。
void proveLower18() {
    vector<Graph> level{Graph{1}}, roots;
    for (int d=2; d<=13; ++d) {
        level=grow(level);
        std::fprintf(stderr,"n=18: neighborhood order=%d classes=%zu\n",d,level.size());
        if (d>=4 && d<=12) roots.insert(roots.end(),level.begin(),level.end());
    }
    require(level.empty(), "neighborhood order 13 not excluded");
    // 件数は脱落検知用の照合値。探索の上限にも枝刈りにも使わない。
    require(roots.size()==20151, "unexpected number of neighborhood classes");
    constexpr int workers=6;
    std::atomic<std::size_t> cursor{0};
    vector<std::future<std::size_t>> jobs;
    // 各代表を一度ずつ配る。失敗や例外は get() で呼出側に伝える。
    for (int t=0; t<workers; ++t) {
        jobs.push_back(std::async(std::launch::async,[&]() {
            auto worker=std::make_unique<Search>();
            std::size_t done=0;
            for (;;) {
                const auto i=cursor.fetch_add(1);
                if (i>=roots.size()) break;
                require(!worker->extend(roots[i]), "possible counterexample at n=18");
                ++done;
            }
            return done;
        }));
    }
    std::size_t checked=0;
    for (auto& job : jobs) checked+=job.get();
    require(checked==roots.size(), "incomplete search");
    std::fprintf(stderr,"n=18: exhausted %zu classes, no counterexample\n",checked);
}

void solve() {
    const auto start=std::chrono::steady_clock::now();
    int result[22]{};
    int next=1;
    // 右端の実例から得た b(G) と左端の証明済み下界を照合する。
    // 区間が重ならず、欠けず、最後まで一致した場合だけ21項を出す。
    auto interval = [&](int left, int lower, const Graph& right) {
        require(left==next && left<=right.n && right.n<=21, "invalid interval");
        const int upper=verify(right);
        require(lower==upper, "bounds disagree");
        while (next<=right.n) result[next++]=upper;
    };
    interval(1,1,Graph{1});
    interval(2,2,cliqueFour(false));
    interval(5,3,cliqueFour(true));
    interval(6,4,circular(9));
    interval(10,5,circular(13));
    interval(14,6,build17());
    proveLower18();
    interval(18,7,build21());
    require(next==22, "incomplete sequence");

    const double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::fprintf(stderr,"verified f_{3,5}(1..21) in %.2f s\n",sec);
    for (int n=1; n<=21; ++n)
        require(std::printf("%s%d",n==1 ? "" : ", ",result[n])>0,"output failure");
    require(std::putchar('\n')!=EOF && std::fflush(stdout)==0 && !std::ferror(stdout),
            "output failure");
}
} // namespace

int main() {
    try {
        solve();
        return 0;
    } catch (const std::exception& e) {
        std::fprintf(stderr,"FAIL: %s\n",e.what());
        return 1;
    }
}
