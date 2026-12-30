// A404254, auxiliary checks for a(25). Internal modes of 404254_a25.py.
// See 404254_a25_proof.md for the reductions and graph conventions.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
static_assert(numeric_limits<int>::digits >= 31);

namespace seeds {
void require(bool ok, const char *msg) {
  if (!ok)
    throw runtime_error(msg);
}
int pc(int x) { return __builtin_popcount(static_cast<unsigned>(x)); }
int idx(int x) {
  return __builtin_ctz(static_cast<unsigned>(x));
} // nonempty masks only
int readInt() {
  int x;
  require(bool(cin >> x), "missing integer");
  return x;
}
void readGraph(int *g, int n) {
  for (int i = 0; i < n; i++) {
    g[i] = readInt();
    require(0 <= g[i] && g[i] < (1 << n) && !(g[i] >> i & 1), "invalid mask");
    for (int j = 0; j < i; j++)
      require((g[i] >> j & 1) == (g[j] >> i & 1), "asymmetry");
  }
}
void writeGraph(const int *g, int n) {
  for (int i = 0; i < n; i++)
    cout << g[i] << (i + 1 == n ? '\n' : ' ');
}
// Candidates p have already been filtered against all edges inside chosen.
namespace templates {
// A is the neighborhood of the chosen center inside H, B its nonneighbors.
// X[j] is the A-mask for B[j], D the current degrees in A (including the
// center).
struct G {
  int a[9];
};
vector<G> v[9];
constexpr int n = 14;
int low, high, d, m, F, A[9], B[9], D[9], X[9];
bool ind[256], cl[256], no3[256], tfB[256];
int compat[128][128];

void output() {

  int g[16] = {};
  g[0] = F << 1;
  for (int i = 0; i < d; i++)
    g[i + 1] = 1 + (A[i] << 1);
  for (int j = 0; j < m; j++) {
    g[d + 1 + j] = (B[j] << (d + 1)) | (X[j] << 1);
    for (int t = X[j]; t; t &= t - 1)
      g[1 + idx(t)] |= 1 << (d + 1 + j);
  }
  writeGraph(g, n);
}
bool valid(int u) {
  // B triples with a common neighbor in A
  for (int r = B[u] & ((1 << u) - 1); r; r &= r - 1) {
    int j = idx(r);
    for (int q = B[j] & r; q; q &= q - 1)
      if (X[u] & X[j] & X[idx(q)])
        return false;
  }
  // Last B-vertex u. Remove common neighbors of B-edges. With the
  // center, the A-part must be independent, otherwise test every B mask.
  for (int s = 1 << u; s < 2 << u; s++)
    if (tfB[s]) {
      int k = pc(s);
      if (8 - k > d && 7 - k > 3)
        continue;
      int pool = F;
      for (int r = s; r; r &= r - 1) {
        int j = idx(r);
        for (int q = B[j] & r; q; q &= q - 1)
          pool &= ~(X[j] & X[idx(q)]);
      }
      if (pc(pool) < 8 - k && (7 - k > 3 || pc(pool) < 7 - k))
        continue;
      for (int a = pool;; a = (a - 1) & pool) {
        if (pc(a) == 7 - k && ind[a])
          return false;
        if (!a) {
          if (k == 8)
            return false;
          break;
        }
        if (pc(a) != 8 - k)
          continue;
        bool hit = false;
        for (int r = s; r; r &= r - 1)
          if (!ind[a & X[idx(r)]]) {
            hit = true;
            break;
          }
        if (!hit)
          return false;
      }
    }
  return true;
}
struct List {
  int len = 0, a[128];
};
void rec(int u, List *opt) {
  if (u == m) {
    output();
    return;
  }
  List nxt[9];
  for (int z = 0; z < opt[u].len; z++) {
    int x = X[u] = opt[u].a[z];
    // Future rows must respect both upper degrees and attainable lower degrees.
    int block = 0, must = 0;
    bool ok = true;
    for (int i = 0; i < d; i++) {
      int p = D[i] + ((x >> i) & 1);
      if (p > high || p + m - 1 - u < low) {
        ok = false;
        break;
      }
      if (p == high)
        block |= 1 << i;
      if (p + m - 1 - u == low)
        must |= 1 << i;
    }
    if (!ok)
      continue;
    for (int j = u + 1; j < m; j++) {
      int c = 0;
      int rel = (B[u] >> j & 1) ? 1 : 2;
      for (int i = 0; i < opt[j].len; i++) {
        int y = opt[j].a[i];
        if ((y & block) || (y & must) != must || !(compat[x][y] & rel))
          continue;
        nxt[j].a[c++] = y;
      }
      nxt[j].len = c;
      if (!c) {
        ok = false;
        break;
      }
    }
    if (!ok || !valid(u))
      continue;
    for (int r = x; r; r &= r - 1)
      D[idx(r)]++;
    rec(u + 1, nxt);
    for (int r = x; r; r &= r - 1)
      D[idx(r)]--;
  }
}
void run(G g, G h) {
  int p[9];
  for (int i = 0; i < m; i++)
    p[i] = i;
  sort(p, p + m, [&](int i, int j) { return pc(h.a[i]) < pc(h.a[j]); });
  for (int i = 0; i < m; i++) {
    B[i] = 0;
    for (int j = 0; j < m; j++)
      if (j != i && !(h.a[p[i]] >> p[j] & 1))
        B[i] |= 1 << j;
  }
  for (int i = 0; i < d; i++) {
    A[i] = g.a[i];
    D[i] = 1 + pc(A[i]);
  }
  for (int s = 0; s <= F; s++) {
    ind[s] = cl[s] = no3[s] = true;
    for (int q = s; q; q &= q - 1) {
      int t = A[idx(q)];
      if (t & q)
        ind[s] = false;
      if ((q & (q - 1)) & ~t)
        cl[s] = false;
    }
  }
  // no3 = no independent triple. Compatibility bits refer to a B-edge /
  // nonedge.
  for (int s = 0; s <= F; s++) {
    for (int q = s; q; q &= q - 1)
      if (!cl[(q & (q - 1)) & ~A[idx(q)]])
        no3[s] = false;
    for (int j = 0; j <= F; j++)
      compat[s][j] = ind[s & j] + 2 * cl[F ^ (s | j)];
  }
  for (int s = 0; s < 1 << m; s++) {
    tfB[s] = true;
    for (int q = s; q; q &= q - 1)
      for (int r = q & B[idx(q)]; r; r &= r - 1)
        if (B[idx(r)] & r)
          tfB[s] = false;
  }
  List a[9];
  for (int i = 0; i < m; i++) {
    for (int x = 0; x <= F; x++)
      if (no3[F ^ x] && pc(x) + pc(B[i]) <= high && pc(x) + pc(B[i]) >= low &&
          (d < 7 || !ind[x]))
        a[i].a[a[i].len++] = x;
    if (!a[i].len)
      return;
  }
  rec(0, a);
}

void generate(int count, bool maximum) {
  for (int i = 0; i < count; i++) {
    int u = readInt();
    require(u >= 5 && u <= 8, "seed size");
    G g{};
    readGraph(g.a, u);
    v[u].push_back(g);
  }
  for (d = 5; d <= 7; d++) {
    low = maximum ? 5 : d;
    high = maximum ? d : 7;
    m = n - 1 - d;
    F = (1 << d) - 1;
    for (G g : v[d])
      for (G h : v[m])
        run(g, h);
  }
}
} // namespace templates
void runSeeds(bool maximum) {
  int count = readInt();
  require(count == 36, "expected 36 seeds");
  templates::generate(count, maximum);
  cin >> ws;
  require(cin.eof() && !cin.bad(), "trailing seed data");
}
} // namespace seeds

// One independent-four center, its neighborhood and up to seven nonneighbors.
namespace high {
int sizeOf(int x) { return __builtin_popcount(static_cast<unsigned>(x)); }
int first(int x) { return __builtin_ctz(static_cast<unsigned>(x)); }
constexpr int F = (1 << 14) - 1;
int g[14], independence[F + 1];
bool hasEdge[F + 1], hasTriangle[F + 1];
vector<int> tf[8], masks, outsideMasks;
void init() {
  for (auto &v : tf)
    v.clear();
  masks.clear();
  outsideMasks.clear();
  for (int s = 1; s <= F; s++) {
    int r = s & (s - 1), i = first(s), p = g[i] & r;
    hasEdge[s] = hasEdge[r] || p;
    hasTriangle[s] = hasTriangle[r] || hasEdge[p];
    independence[s] = max(independence[r], 1 + independence[r & ~g[i]]);
    if (!hasTriangle[s] && sizeOf(s) <= 7)
      tf[sizeOf(s)].push_back(s);
  }
  for (int s = 0; s <= F; s++) {
    bool compatible = true;
    for (int q : tf[7])
      if (!hasEdge[s & q]) {
        compatible = false;
        break;
      }
    if (compatible) {
      masks.push_back(s);
      if (independence[F ^ s] <= 2)
        outsideMasks.push_back(s);
    }
  }
}
vector<int> adj[F + 1], missSix[F + 1], missFive[F + 1];
struct MaskSet {
  bitset<F + 1> bits;
  auto operator[](int s) { return bits[static_cast<size_t>(s)]; }
};
MaskSet compatible[F + 1];
void build() {
  for (int x : masks) {
    if (!hasTriangle[x])
      throw runtime_error("triangle-free mask");
    adj[x].clear();
  }
  for (int x : masks) {
    missFive[x].clear();
    missSix[x].clear();
    for (int q : tf[5])
      if (!hasEdge[x & q])
        missFive[x].push_back(q);
    for (int q : tf[6])
      if (!hasEdge[x & q])
        missSix[x].push_back(q);
    for (int y : masks) {
      if (x >= y)
        continue;
      bool good = !hasTriangle[x & y];
      if (good)
        for (int q : missSix[x])
          if (!(x & y & q) && !hasEdge[y & q]) {
            good = false;
            break;
          }
      if (good) {
        adj[x].push_back(y);
        adj[y].push_back(x);
      }
      compatible[x][y] = compatible[y][x] = good;
    }
  }
}
uint64_t extensions[4], fourCliques;
int cliqueMasks[4];
// A fifth vertex sees exactly the subset m of the four-clique.
bool fitsClique(int x, int m) {
  for (int r = m; r; r &= r - 1)
    if (!compatible[x][cliqueMasks[first(r)]])
      return false;
  for (int i = 0; i < 4; i++) {
    int y = cliqueMasks[i];
    bool link = m >> i & 1;
    if (!link)
      for (int q : missSix[y])
        if (!hasEdge[q & x])
          return false;
    for (int j = 0; j < i; j++) {
      int z = cliqueMasks[j];
      bool link2 = m >> j & 1;
      if (link && link2) {
        if (hasEdge[x & y & z])
          return false;
        for (int l = 0; l < j; l++)
          if ((m >> l & 1) && (x & y & z & cliqueMasks[l]))
            return false;
      } else {
        int p = (y & z) | (link ? x & y : 0) | (link2 ? x & z : 0);
        for (int q : missFive[y])
          if (!(p & q) && !hasEdge[q & x] && !hasEdge[q & z])
            return false;
      }
    }
  }
  return true;
}
struct Choice {
  int x, m;
};
int graph[22];
// Candidates p already avoid completing a triangle with two selected points.
bool triangleFreeExtension(int s, int p, int k) {
  if (k == 1)
    return p != 0;
  while (sizeOf(p) >= k) {
    int i = first(p);
    p &= p - 1;
    int q = p;
    for (int r = graph[i] & s; r; r &= r - 1)
      q &= ~(graph[i] & graph[first(r)]);
    if (triangleFreeExtension(s | (1 << i), q, k - 1))
      return true;
  }
  return false;
}
bool clique(int s, int k) {
  if (k == 1)
    return s != 0;
  while (sizeOf(s) >= k) {
    int i = first(s);
    s &= s - 1;
    if (clique(s & graph[i], k - 1))
      return true;
  }
  return false;
}
void addVertex(int i, int x) {
  graph[i] = x;
  for (int r = x; r; r &= r - 1)
    graph[first(r)] |= 1 << i;
}
void removeVertex(int i) {
  for (int r = graph[i]; r; r &= r - 1)
    graph[first(r)] &= ~(1 << i);
  graph[i] = 0;
}
// Any new forbidden eight using at least two M points has a unique
// second largest M index. Singletons were tested when constructing masks.
bool valid(int n) {
  int x = graph[n];
  if (clique(x, 4))
    return false;
  for (int i = 15; i < n; i++) {
    int p = (1 << i) - 1;
    if (x >> i & 1)
      p &= ~(x & graph[i]);
    if (triangleFreeExtension((1 << i) | (1 << n), p, 6))
      return false;
  }
  return true;
}
// Try two more linked vertices, the first with >=2 links to the clique.
// The last vertex can have no links to the clique at all.
void extendClique() {
  if (fourCliques == numeric_limits<uint64_t>::max())
    throw runtime_error("clique counter overflow");
  ++fourCliques;
  vector<Choice> strong, weak, zero;
  for (int m = 1; m < 15; m++)
    if (sizeOf(m) >= 2) {
      for (int x : adj[cliqueMasks[first(m)]])
        if (fitsClique(x, m))
          strong.push_back({x, m});
    }
  if (strong.empty())
    return;
  extensions[0]++;
  if (strong.size() > numeric_limits<uint64_t>::max() - extensions[1])
    throw runtime_error("extension counter overflow");
  extensions[1] += strong.size();
  weak = strong;
  for (int m : {1, 2, 4, 8})
    for (int x : adj[cliqueMasks[first(m)]])
      if (fitsClique(x, m))
        weak.push_back({x, m});
  for (int i = 0; i < 14; i++)
    graph[i] = g[i];
  addVertex(14, F);
  for (int i = 0; i < 4; i++)
    addVertex(15 + i, cliqueMasks[i] | (((1 << i) - 1) << 15));
  bool have = false;
  for (auto u : strong) {
    addVertex(19, u.x | (u.m << 15));
    for (auto v : weak)
      for (int e1 = 0; e1 <= 1; e1++) {
        addVertex(20, v.x | (v.m << 15) | (e1 << 19));
        if (valid(20)) {
          if (extensions[2] == numeric_limits<uint64_t>::max()) throw runtime_error("counter overflow");
          extensions[2]++;
          if (!have) {
            have = true;
            zero = weak;
            for (int w : masks)
              if (fitsClique(w, 0))
                zero.push_back({w, 0});
          }
          for (auto w : zero)
            for (int h = 0; h < 4; h++) {
              addVertex(21, w.x | (w.m << 15) | (h << 19));
              if (valid(21)) {
                extensions[3]++;
                throw runtime_error("K4 survived");
              }
              removeVertex(21);
            }
        }
        removeVertex(20);
      }
    removeVertex(19);
  }
}
// Increasing mask order removes only permutations of the clique.
void enumerateCliques() {
  for (int x : masks)
    for (int y : adj[x])
      if (y > x) {
        vector<int> cand;
        for (int z : adj[y])
          if (z > y && !hasEdge[x & y & z] && compatible[x][z]) {
            for (int w : cand)
              if (!(w & x & y & z) && !hasEdge[w & x & z] &&
                  !hasEdge[w & y & z] && compatible[w][z]) {
                cliqueMasks[0] = x;
                cliqueMasks[1] = y;
                cliqueMasks[2] = z;
                cliqueMasks[3] = w;
                extendClique();
              }
            cand.push_back(z);
          }
      }
}
bool pages(int a0, int b, int x, int y) {
  for (int q : missSix[x])
    if (!hasEdge[q & y])
      return false;
  for (int q : missFive[x])
    if (!hasEdge[q & y]) {
      if (!hasEdge[q & a0] && !(q & a0 & (x | y)))
        return false;
      if (!hasEdge[q & b] && !(q & b & (x | y)))
        return false;
    }
  return true;
}

uint64_t sunCount[3];
// A triangle outside the independent triple. Each edge must have
// a different neighbor from the independent triple. d[i] misses vertex i.
void sun() {
  for (int x : outsideMasks)
    for (int y : adj[x])
      if (x < y && independence[F ^ y] <= 2) {
        vector<int> c;
        for (int z : adj[y])
          if (!hasEdge[x & y & z] && compatible[x][z])
            c.push_back(z);
        for (int z : c)
          if (y < z && independence[F ^ z] <= 2) {
            sunCount[0]++;
            vector<int> d[3];
            for (int p : c)
              if (pages(x, y, z, p))
                d[2].push_back(p);
            if (d[2].empty())
              continue;
            for (int u : adj[z]) {
              if (compatible[x][u] && !hasEdge[x & z & u] && pages(x, z, y, u))
                d[1].push_back(u);
              if (compatible[y][u] && !hasEdge[y & z & u] && pages(y, z, x, u))
                d[0].push_back(u);
            }
            if (d[0].empty() || d[1].empty())
              continue;
            sunCount[1]++;
            for (int i = 0; i < 14; i++)
              graph[i] = g[i];
            addVertex(14, F);
            addVertex(15, x);
            addVertex(16, y | (1 << 15));
            addVertex(17, z | (3 << 15));
            for (int p : d[2]) {
              addVertex(18, p | (3 << 15));
              for (int r : d[1]) {
                addVertex(19, r | (5 << 15));
                if (valid(19)) {
                  if (sunCount[2] == numeric_limits<uint64_t>::max()) throw runtime_error("counter overflow");
                  sunCount[2]++;
                  for (int s : d[0]) {
                    addVertex(20, s | (6 << 15));
                    if (valid(20))
                      throw runtime_error("triangle survived");
                    removeVertex(20);
                  }
                }
                removeVertex(19);
              }
              removeVertex(18);
            }
          }
      }
}

void runCase() {
  for (int i = 0; i < 14; i++) {
    if (!(cin >> g[i]) || g[i] < 0 || g[i] > F || (g[i] >> i & 1))
      throw runtime_error("invalid template");
    for (int j = 0; j < i; j++)
      if ((g[i] >> j & 1) != (g[j] >> i & 1))
        throw runtime_error("asymmetry");
  }
  cin >> ws;
  if (!cin.eof() || cin.bad())
    throw runtime_error("trailing template data");
  init();
  build();
  enumerateCliques();
  sun();
  cout << fourCliques;
  for (auto value : extensions)
    cout << " " << value;
  for (auto value : sunCount)
    cout << " " << value;
  cout << '\n';
}

} // namespace high

// Grow complements of non-neighborhoods, then test small degrees.
namespace low {
using Mask = unsigned;
using Index = size_t;
using Triple = array<Index, 3>;
using List = vector<Index>;
using Counts = array<uint64_t, 10>;
constexpr Mask bit(unsigned i) { return 1U << i; }
unsigned sizeOf(Mask x) { return static_cast<unsigned>(__builtin_popcount(x)); }
unsigned first(Mask x) { return static_cast<unsigned>(__builtin_ctz(x)); }
bool multiple(Mask x) { return x != 0 && (x & (x-1)) != 0; }
void require(bool ok, const string& msg) { if (!ok) throw runtime_error(msg); }

struct Graph {
    unsigned n;
    Mask all;
    Mask t[16]{}, g[16]{};
    explicit Graph(const string& s) {
        require(!s.empty() && s[0]>=64 && s[0]<=78, "order outside 1..15");
        n = static_cast<unsigned>(s[0]-63);
        all = bit(n)-1;
        unsigned len = n*(n-1)/2;
        require(s.size()==1+(len+5)/6, "bad length");
        for (char c:s) require(c>=63 && c<=126, "bad graph6 byte");
        unsigned p = 0;
        for (unsigned i=0;i<n;i++) for (unsigned j=0;j<i;j++,p++) {
            if (static_cast<unsigned>(s[1+p/6]-63) & bit(5-p%6)) {
                t[i] |= bit(j);
                t[j] |= bit(i);
            }
        }
        if (len%6) require(!(static_cast<unsigned>(s.back()-63)&(bit(6-len%6)-1)), "padding");
        for (unsigned i=0;i<n;i++) g[i]=all ^ bit(i) ^ t[i];
    }

    bool clique4(Mask pool, unsigned left=4) const {
        if (left==1) return pool!=0;
        while (sizeOf(pool)>=left) {
            unsigned i=first(pool);
            pool &= pool-1;
            if (clique4(pool & g[i],left-1)) return true;
        }
        return false;
    }

    // T has no independent five and each edge is in at most one triangle.
    void grow(const string& s) const {
        unsigned maxD=0;
        for (unsigned i=0;i<n;i++) maxD=max(maxD,sizeOf(t[i]));
        for (Mask x=0;x<=all;x++) {
            unsigned d=sizeOf(x);
            if (d<maxD || d>7) continue;
            bool ok=true;
            for (Mask a=x;a;a&=a-1) {
                unsigned i=first(a);
                Mask r=x&t[i];
                if (sizeOf(t[i])>=d || multiple(r) || (r && (t[i]&t[first(r)]))) {
                    ok=false;
                    break;
                }
            }
            if (!ok || clique4(all^x)) continue;
            string z=s;
            ++z[0];
            unsigned p=n*(n-1)/2;
            for (unsigned i=0;i<n;i++,p++) {
                if (p%6==0) z+='?';
                if (x&bit(i)) z[1+p/6]+=static_cast<char>(bit(5-p%6));
            }
            cout<<z<<'\n';
        }
    }
};

struct Candidate { Index id; Mask links; };
struct Search : Graph {
    using Graph::Graph;
    // Subsets are classified in increasing order, including the empty set.
    // In G[M], E, TRI, FOUR mean that a clique of the specified size occurs.
    enum : unsigned { E=1, TRI=2, FOUR=4, NONEDGE=8, IND3=16, VALID=32 };
    vector<unsigned> flags;
    array<vector<Mask>,7> tf;
    vector<Mask> masks;
    vector<List> partners;

    bool classify() {
        flags.assign(all+1,0);
        for (Mask a=1;a<=all;a++) {
            unsigned i=first(a);
            Mask r=a&(a-1), y=r&g[i], z=r&t[i];
            unsigned f=flags[r];
            if (y) f|=E;
            if (flags[y]&E) f|=TRI;
            if (flags[y]&TRI) f|=FOUR;
            if (z) f|=NONEDGE;
            if (flags[z]&NONEDGE) f|=IND3;
            flags[a]=f;
            if (!(f&TRI)) {
                unsigned k=sizeOf(a);
                if (k>=7) return false;
                if (k>=4) tf[k].push_back(a);
            }
        }
        return (flags[all]&IND3)!=0;
    }

    bool hits(Mask x, Mask s) const { return (flags[x&s]&E)!=0; }
    bool independentPairOK(Mask x, Mask y) const {
        Mask r=all^(x|y);
        for (Mask a=r;a;a&=a-1) {
            unsigned i=first(a);
            Mask j=t[i]&r;
            if (multiple(j) || (j && (flags[all^bit(i)^j]&IND3))) return false;
        }
        return true;
    }
    bool independentTripleOK(Mask x, Mask y, Mask z) const {
        Mask r=all^(x|y|z);
        if (multiple(r) || (r && (flags[all^r]&IND3))) return false;
        for (Mask a:tf[4]) if (!hits(x,a) && !hits(y,a) && !hits(z,a)) return false;
        return true;
    }

    // Sorted lists include self-pairs when two distinct vertices may use
    // the same mask. For a nonedge, both masks cannot miss the same TF5.
    void buildPairs() {
        partners.assign(masks.size(),{});
        for (Index i=0;i<masks.size();i++) {
            vector<Mask> missed;
            for (Mask a:tf[5]) if (!hits(masks[i],a)) missed.push_back(a);
            for (Index j=0;j<=i;j++) {
                if (!independentPairOK(masks[i],masks[j])) continue;
                if (any_of(missed.begin(),missed.end(),[&](Mask a){return !hits(masks[j],a);})) continue;
                partners[i].push_back(j);
                if (i!=j) partners[j].push_back(i);
            }
        }
    }
    bool nonedge(Index i, Index j) const {
        return binary_search(partners[i].begin(),partners[i].end(),j);
    }
    bool adjacent(Index i, Index j) const { return !(flags[masks[i]&masks[j]]&TRI); }
    template<class Visit> void triples(Visit visit) const {
        for (Index i=0;i<masks.size();i++) for (Index j:partners[i]) {
            if (j>i) break;
            for (Index k:partners[j]) {
                if (k>j) break;
                if (nonedge(i,k) && independentTripleOK(masks[i],masks[j],masks[k]))
                    visit(Triple{i,j,k});
            }
        }
    }

    bool compatible(const Triple& u, Candidate a, Candidate b) const {
        Mask shared=masks[a.id]&masks[b.id];
        if (!(flags[shared]&TRI)) {
            bool canJoin=true;
            for (Mask r=a.links&b.links;r;r&=r-1)
                if (hits(shared,masks[u[first(r)]])) canJoin=false;
            if (canJoin) return true;
        }
        Mask missing=7U^(a.links|b.links);
        if (multiple(missing) || !nonedge(a.id,b.id)) return false;
        return !missing || independentTripleOK(masks[a.id],masks[b.id],masks[u[first(missing)]]);
    }

    // Degree budget remaining on the three independent vertices in H.
    using Budget=array<unsigned,3>;
    bool extend(const Triple& u, const vector<Candidate>& pool, unsigned left, Budget cap) const {
        if (!left) return true;
        Mask required=7;
        for (auto a:pool) required &= a.links;
        for (unsigned i=0;i<3;i++) if ((required&bit(i)) && cap[i]<left) return false;
        for (Index j=0;j<pool.size();j++) {
            Candidate a=pool[j];
            Budget next=cap;
            bool enough=true;
            for (unsigned i=0;i<3;i++) if (a.links&bit(i)) {
                if (!next[i]) { enough=false; break; }
                --next[i];
            }
            if (!enough) continue;
            vector<Candidate> rest;
            if (left>1) for (Index k=j;k<pool.size();k++)
                if (compatible(u,a,pool[k])) rest.push_back(pool[k]);
            if (extend(u,rest,left-1,next)) return true;
        }
        return false;
    }

    void nineNeighbors(const Triple& u, Counts& c) const {
        vector<Candidate> pool;
        for (Index r=0;r<masks.size();r++) {
            Mask canSee=0,canMiss=0;
            for (unsigned q=0;q<3;q++) {
                if (adjacent(r,u[q])) canSee |= bit(q);
                if (nonedge(r,u[q])) canMiss |= bit(q);
            }
            for (Mask e=1;e<=7;e++) {
                Mask missing=7U^e;
                if ((e&~canSee) || (missing&~canMiss)) continue;
                if (multiple(missing) && !independentTripleOK(masks[r],
                    masks[u[first(missing)]],masks[u[first(missing&(missing-1))]])) continue;
                pool.push_back({r,e});
                ++c[8];
            }
        }
        Budget cap{};
        for (unsigned i=0;i<3;i++) cap[i]=13-sizeOf(masks[u[i]]);
        if (extend(u,pool,6,cap)) ++c[9];
    }

    Counts check() {
        Counts c{};
        c[0]=1;
        if (!classify()) return c;
        c[1]=1;
        vector<Mask> valid;
        for (Mask x=0;x<=all;x++) {
            if ((flags[x]&FOUR) || (flags[all^x]&IND3)) continue;
            if (all_of(tf[6].begin(),tf[6].end(),[&](Mask a){return hits(x,a);})) {
                valid.push_back(x);
                flags[x]|=VALID;
            }
        }
        if (valid.empty()) return c;
        c[2]=1;
        if (n==15) { ++c[9]; return c; }
        // Use maximal masks ONLY to test existence of independent pairs/triples.
        for (Mask x:valid) {
            Mask more=all^x;
            while (more && !(flags[x|bit(first(more))]&VALID)) more &= more-1;
            if (!more) masks.push_back(x);
        }
        buildPairs();
        if (all_of(partners.begin(),partners.end(),[](const List& a){return a.empty();})) return c;
        c[3]=1;
        triples([&](Triple){ ++c[5]; });
        c[4]=(c[5]!=0);
        if (!c[4]) return c;
        if (n==14) { ++c[9]; return c; }
        // Rebuild all relations using actual masks before testing edges or degrees.
        masks.swap(valid);
        buildPairs();
        triples([&](Triple u){ ++c[7]; nineNeighbors(u,c); });
        require(c[7]>0,"missing exact triple");
        c[6]=1;
        return c;
    }
};

void runCases(string mode) {
    string s;
    require(mode=="grow" || mode=="check","unknown mode");
    bool any=false;
    while (getline(cin,s)) {
        any=true;
        if (mode=="grow") Graph(s).grow(s);
        else {
            Search h(s);
            require(h.n>=13,"expected order 13..15");
            auto c=h.check();
            cout<<s;
            for (auto x:c) cout<<' '<<x;
            cout<<'\n';
        }
    }
    require(any && cin.eof() && !cin.bad(),"empty or unreadable input");
}

} // namespace low

int main(int argc, char **argv) try {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  if (argc != 2)
    throw runtime_error("one mode required");
  string mode = argv[1];
  if (mode == "max" || mode == "min")
    seeds::runSeeds(mode == "max");
  else if (mode == "high")
    high::runCase();
  else
    low::runCases(mode);
  cout.flush();
  if (!cout)
    throw runtime_error("output failed");
} catch (const exception &e) {
  cerr << "FAIL: " << e.what() << '\n';
  return 1;
}
