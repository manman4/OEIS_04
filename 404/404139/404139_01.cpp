// Erdős problem 813, h(1),...,h(24). C++17 (Clang/GCC), no input files.
// clang++ -O3 -std=c++17 -pthread 404139_01.cpp -o 404139_01 && ./404139_01
//
// h(n) は、どの7点にも三角形がある単純グラフのクリーク数の最小値。
// 【単調性】頂点を削っても残る7点の辺は変わらず、クリーク数は増えない。
// よって区間の左端での下界と右端での上界が一致すれば全区間で等号。
// 1..6 は空の辺集合でよく、1点は必ずクリーク。7点以上なら下界は3。
//
// 【独立数の制限】6点には三角形か独立な3点がある。1点の隣接先か
// 非隣接先に3点を選ぶ。前者なら辺があれば三角形、なければ独立。
// 後者なら非辺があれば元の点と独立、なければ三角形。
// K4 も独立な3点もないグラフでは各点の非隣接先はクリークで高々3点。
// 隣接先には三角形も独立な3点もないので高々5点。9点なら全次数が5で、
// 次数和が辺数の2倍になることに反する。従って9点には K4 か独立な3点。
// 同様に K5 も独立な3点もない14点では、非隣接先は高々4点、隣接先は
// 9点以上で K4 を含み、中心と K5 を作る。よってこれも不可能。
// 従って13点の K4 禁止、18点の K5 禁止のいずれでも、独立な4点が
// あれば残る9点または14点に独立な3点がある。両者の和は二部グラフで
// 三角形のない7点になる。従って両探索とも独立数を3以下に制限できる。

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
    int row[24]{};
    void join(int i, int j) {
        row[i] |= 1 << j;
        row[j] |= 1 << i;
    }
    bool edge(int i, int j) const { return (row[i] & (1 << j)) != 0; }
};

// 実例は探索の枝刈りとは別に直接検査する。頂点を番号の増加順に選ぶので、
// k 点集合を重複なく列挙できる。test が真になればその場で終了し、
// 全集合で偽なら false を返す。k 点クリークがあり k+1 点クリークがなければ最大は k。
template<class Visit>
bool someSubset(int n, int k, const Visit& test) {
    int a[7]{};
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
    for (int i=0; i<a.n; ++i) {
        require(!a.edge(i,i) && (a.row[i] >> a.n) == 0, "invalid vertex mask");
        for (int j=0; j<i; ++j)
            require(a.edge(i,j) == a.edge(j,i), "asymmetric adjacency");
    }
    auto clique = [&](int r) {
        return someSubset(a.n,r,[&](const int* s) {
            for (int i=0; i<r; ++i) for (int j=0; j<i; ++j)
                if (!a.edge(s[i],s[j])) return false;
            return true;
        });
    };
    int k=1;
    while (k<=5 && clique(k+1)) ++k;
    require(k<=5, "witness contains K6");
    require(!someSubset(a.n,7,[&](const int* s) {
        for (int i=0; i<7; ++i) for (int j=0; j<i; ++j)
            if (a.edge(s[i],s[j])) for (int z=0; z<j; ++z)
                if (a.edge(s[i],s[z]) && a.edge(s[j],s[z])) return false;
        return true;
    }), "triangle-free seven vertices");
    std::fprintf(stderr, "verified n=%d, clique number=%d, every 7-set OK\n",a.n,k);
    return k;
}

// 20点を5点ずつ4組に分け、各組に対応する特殊点を1点ずつ加える。
// 組0,1と組2,3を対とする。この規則は実例の構成にだけ使用する。
// 上界の証明は verify で全7点集合と全6点集合を調べることによる。
Graph build24() {
    Graph a{24};
    for (int i=0; i<24; ++i) for (int j=i+1; j<24; ++j) {
        bool link;
        if (i>=20) link = (i-20)/2 == (j-20)/2;
        else if (j>=20) link = i/5 != j-20;
        else {
            const int delta = (j-i)%5;
            const bool consecutive = delta==1 || delta==4;
            if (i/5 == j/5) link = consecutive;
            else if (i/10 == j/10) link = !consecutive;
            else link = delta != 0;
        }
        if (link) a.join(i,j);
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
    int d, H, V, center, g[18];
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
        if (n == V-1) {
            g[n] = opts.front();
            for (int i=0; i<n; ++i) if ((g[n]>>i)&1) g[i] |= 1<<n;
            return true;
        }
        const int B = 1 << n, remaining = V-n;
        int blocked = 0, supply = 0;
        for (int i = 0; i < n; ++i) {
            if (sizeOf(g[i]) == d) blocked |= 1 << i;
            if (i < d) supply += d - sizeOf(g[i]);
        }
        // supply は x を置く前の H の各点の残り次数の合計。型 t から H への
        // 辺数を c(t) = sizeOf(t & H) とする。opts は c(t) の非減少順。
        // 外側で x を選ぶと、未配置の remaining 点は x を含め各々 c(x) 本以上を
        // 必要とするので、c(x) * remaining <= supply が必要。
        // 内側で x の次に y を選ぶと、残る remaining-1 点は y を含め各々 c(y) 本以上を
        // 必要とするので、c(x) + c(y) * (remaining-1) <= supply が必要。
        // どちらも左辺はループ内で減らないため、不等式が破れた時点で打ち切れる。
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
                if (sizeOf(y & H) * (remaining-1) + cost > supply) break;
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

    bool extend(const Graph& a, int order, Graph& witness) {
        require((order==17 || order==18) && a.n>=4 && a.n<=12, "extension range");
        d=a.n;
        H=(1<<d)-1;
        V=order-1;
        center=1<<V;
        std::fill(g,g+18,0);
        // 初期グラフは H に万能点を1点加えたもの。中心を含む K5 には
        // H 内の K4 が必要で、中心を含む独立4点もない。中心を含む
        // 7点の残り6点には辺があり（独立4点なし）、中心と三角形を作る。
        g[V]=H;
        for (int i=0; i<d; ++i) g[i]=a.row[i] | center;
        if (!search(d,initial())) return false;
        witness.n=order;
        std::copy(g,g+order,witness.row);
        return true;
    }
};

// 17点では上界用の実例を1個見つければ十分。18点用と同じ制約を
// 課して d=12 だけを試す。失敗から下界を推論せず、成功時に直接検査する。
int upper17(const vector<Graph>& level) {
    auto worker=std::make_unique<Search>();
    Graph witness;
    for (const Graph& a : level) if (worker->extend(a,17,witness)) {
        return verify(witness);
    }
    throw std::runtime_error("missing 17-vertex witness");
}

// 18点の反例の最大次数 d は4以上。次数3以下の点があれば、
// 非隣接先14点以上から独立な3点が取れ、その点と独立4点になる。
// 最大次数の点 v の近傍 H は K4 を含まない（v と K5）。独立4点も
// 三角形のない7点もなく、従って grow で得た代表のどれかに同型。
// 13点の段階で空なら、13点以上の H も13点を抜き出せば矛盾する。
// よって全代表で M を埋められないことが h(18) >= 5 の証明になる。
void lower18(const vector<Graph>& roots) {
    constexpr int workers=6;
    std::atomic<std::size_t> cursor{0};
    vector<std::future<std::size_t>> jobs;
    // 各代表を一度ずつ配る。失敗や例外は get() で呼出側に伝える。
    for (int t=0; t<workers; ++t) {
        jobs.push_back(std::async(std::launch::async,[&]() {
            auto worker=std::make_unique<Search>();
            Graph witness;
            std::size_t done=0;
            for (;;) {
                const auto i=cursor.fetch_add(1);
                if (i>=roots.size()) break;
                require(!worker->extend(roots[i],18,witness), "possible counterexample at n=18");
                ++done;
            }
            return done;
        }));
    }
    std::size_t checked=0;
    for (auto& job : jobs) checked+=job.get();
    require(checked==roots.size() && checked!=0, "incomplete search");
    std::fprintf(stderr,"n=18: exhausted %zu neighborhood classes, no K5-free extension\n",checked);
}

void solve() {
    const auto start=std::chrono::steady_clock::now();
    // 下界は大きい n へ、実例による上界は小さい n へ伝わる。
    // どの n でも上下が一致した場合だけ、得られた値をまとめて出す。
    int lo[25]{}, hi[25]{};
    std::fill(hi,hi+25,25);
    auto lower = [&](int n, int value) {
        for (int i=n; i<=24; ++i) lo[i]=std::max(lo[i],value);
    };
    auto upper = [&](int n, int value) {
        for (int i=1; i<=n; ++i) hi[i]=std::min(hi[i],value);
    };
    lower(1,1);
    upper(6,verify(Graph{6}));
    lower(7,3);
    vector<Graph> level{Graph{1}}, roots;
    for (int n=2; n<=13; ++n) {
        level=grow(level);
        std::fprintf(stderr,"neighborhood order=%d classes=%zu\n",n,level.size());
        if (n>=4 && n<=12) roots.insert(roots.end(),level.begin(),level.end());
        if (n==12) {
            require(!level.empty(),"missing 12-vertex witness");
            upper(n,verify(level.front()));
            upper(17,upper17(level));
        }
    }
    // 13点の反例なら冒頭の議論で独立数も3以下。空なら h(13) >= 4。
    require(level.empty(),"13-vertex lower bound failed");
    lower(13,4);
    upper(24,verify(build24()));
    lower18(roots);
    lower(18,5);
    for (int n=1; n<=24; ++n) require(lo[n]==hi[n], "bounds disagree");

    // 検査済みの上下界と単調性を適用する。途中で失敗した場合は出力しない。
    const double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::fprintf(stderr,"verified h(1)..h(24) in %.2f s\n",sec);
    for (int n=1; n<=24; ++n) {
        require(std::printf("%s%d",n==1 ? "" : ", ",lo[n])>0,"output failure");
    }
    require(std::putchar('\n')!=EOF && std::fflush(stdout)==0,"output failure");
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
