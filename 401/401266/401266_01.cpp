// A401266. Minimum independence number of a partial Steiner triple system.
// C++17 helper for 401266_01.py. Run the Python driver to compute n = 1..27.
// The finite checks rule out a 23-point system with independence number <= 8.
// A triple is a bit mask of points. In checks 3 and 4 the shared links
// also carry a mask of unused pairs and the index of the uncovered point.
// The stage inputs are internal records produced by the driver in this run.
// The helper reads and writes records on standard streams, not saved tables.

#include <nauty/nauty.h>
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <initializer_list>
#include <iostream>
#include <limits>
#include <map>
#include <memory>
#include <mutex>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <utility>
#include <vector>

static_assert(WORDSIZE == 64, "64-bit nauty words required");
static_assert(sizeof(std::size_t) >= 8, "64-bit indices required");

// Delete a maximum-degree point and reconstruct its row. In the
// alternative matching generator, allow every row size instead.

namespace systems {
using Family = std::vector<int>;
using List = std::vector<Family>;
constexpr int bound = 17;  // largest base passed to Extend
int cap[bound+1];

int count(int x) { return __builtin_popcount(static_cast<unsigned>(x)); }
int first(int x) { return __builtin_ctz(static_cast<unsigned>(x)); }

// Two classes are kept separate: points and triples. Called only on the main thread.
Family canonical(const Family& h, int n) {
    int m = n + static_cast<int>(h.size());
    if (m > WORDSIZE) throw std::runtime_error("one-word nauty limit");
    graph g[WORDSIZE]{}, cg[WORDSIZE]{};
    int lab[WORDSIZE], ptn[WORDSIZE], orbits[WORDSIZE];
    for (int i = 0; i < m; ++i) {
        lab[i] = i;
        ptn[i] = (i+1 != n && i+1 != m);
    }
    for (int j = n; j < m; ++j) {
        for (int s = h[static_cast<std::size_t>(j-n)]; s; s &= s-1) {
            int i = first(s);
            ADDONEEDGE(g,i,j,1);
        }
    }
    DEFAULTOPTIONS_GRAPH(options);
    options.getcanon = TRUE;
    options.defaultptn = FALSE;
    statsblk stats;
    densenauty(g,lab,ptn,orbits,&options,&stats,1,m,cg);
    if (stats.errstatus) throw std::runtime_error("nauty failure");
    Family result;
    for (int j = n; j < m; ++j) {
        int t = 0;
        for (int i = 0; i < n; ++i)
            if (ISELEMENT(cg+j,i)) t |= 1 << i;
        if (count(t) != 3) throw std::runtime_error("incidence error");
        result.push_back(t);
    }
    std::sort(result.begin(),result.end());
    return result;
}

struct Extend {
    int n, degree[bound]{}, adj[bound]{}, third[bound][bound]{};
    Family h, pool[11];
    List& out;
    bool anySize;

    // Enumerate all independent eight-sets in increasing order of point indices.
    void independent(int mask, int choices, int need) {
        if (!need) { pool[0].push_back(mask); return; }
        while (count(choices) >= need) {
            int x = first(choices);
            choices &= choices-1;
            int next = choices;
            for (int s = mask; s; s &= s-1) next &= ~third[x][first(s)];
            independent(mask | (1<<x),next,need-1);
        }
    }

    // For each still unhit eight-set try a first hit, excluding earlier siblings.
    // When all sets have been hit, include every remaining matching completion.
    void search(int mask, int need, int level) {
        const auto& pending = pool[level];
        if (pending.empty() && (!need || anySize)) out.push_back(h);
        if (!need) return;
        int best = 1000, q = mask;
        for (int v : pending) {
            int s = v & mask, choices = 0;
            for (int t = s; t && choices < best; t &= t-1)
                choices += count(adj[first(t)] & s);
            if (!choices) return;
            if (choices < best) {
                q = s;
                best = choices;
                if (best == 1) break;
            }
        }
        int backup[bound], changed = 0;
        for (int s = q; s; s &= s-1) {
            int x = first(s), options = adj[x] & q;
            if (!options) continue;
            backup[x] = adj[x];
            changed |= 1<<x;
            for (int t = options; t; t &= t-1) {
                int pair = (1<<x) | (t & -t);
                adj[x] &= ~(t & -t);
                auto& rest = pool[level+1];
                rest.clear();
                for (int v : pending) {
                    if ((v & pair) != pair) {
                        rest.push_back(v);
                        if (need == 1) break;
                    }
                }
                if (need == 1 && !rest.empty()) continue;
                h.push_back(pair | (1<<n));
                search(mask ^ pair,need-1,level+1);
                h.pop_back();
            }
        }
        for (int s = changed; s; s &= s-1) {
            int x = first(s);
            adj[x] = backup[x];
        }
    }

    Extend(const Family& base, int points, List& results, bool any = false)
        : n(points), h(base), out(results), anySize(any) {
        for (int x = 0; x < n; ++x) adj[x] = (1<<x)-1;
        for (int b : h) {
            for (int s = b; s; s &= s-1) {
                int x = first(s);
                ++degree[x];
                adj[x] &= ~b;
                for (int t = b ^ (1<<x); t; t &= t-1) {
                    int y = first(t);
                    third[x][y] = b ^ (1<<x) ^ (1<<y);
                }
            }
        }
        int low = any ? n/2 : *std::max_element(degree,degree+n);
        int high = any ? n/2 : std::min(n/2,cap[n+1]-static_cast<int>(h.size()));
        bool ready = false;
        for (int d = low; d <= high; ++d) {
            int mask = 0;
            for (int x = 0; x < n; ++x)
                if (any || degree[x] < d) mask |= 1<<x;
            if (count(mask) < 2*d) continue;
            if (!ready) { independent(0,(1<<n)-1,8); ready = true; }
            search(mask,d,0);
        }
    }
};
} // namespace systems

// Check 1 and the last step of check 2. Six outside points require
// six edge-disjoint matchings hitting all independent eight-sets.
namespace six {
using systems::Family;
using systems::List;
using systems::count;
using systems::first;
using systems::cap;
using systems::Extend;
using systems::canonical;
List generate(void (*visit)(int, const List&) = nullptr) {
    cap[17] = 27;
    for (int k = 17; k > 8; --k) cap[k-1] = cap[k]*(k-3)/k;
    if (cap[8] > 1) throw std::runtime_error("expand seed list");
    List types(1);
    if (cap[8] == 1) types.push_back({7});
    for (int k = 8; k <= 17; ++k) {
        int bySize[40]{};
        for (const auto& h : types) ++bySize[h.size()];
        std::cerr << k << " cap=" << cap[k] << " classes=" << types.size();
        for (int i=0;i<=cap[k];++i) if (bySize[i]) std::cerr << " " << i << ":" << bySize[i];
        std::cerr << std::endl;
        if (visit) visit(k, types);
        if (k == 17) break;
        std::set<Family> seen;
        constexpr std::size_t batch = 500;
        for (std::size_t start = 0; start < types.size(); start += batch) {
            std::atomic<std::size_t> next{start};
            const auto end = std::min(start+batch,types.size());
            std::array<List,6> work;
            std::vector<std::thread> threads;
            auto run = [&](List& out) {
                for (;;) {
                    auto i = next.fetch_add(1);
                    if (i >= end) break;
                    Extend job(types[i],k,out);
                }
            };
            for (auto& list : work) threads.emplace_back(run,std::ref(list));
            for (auto& t : threads) t.join();
            for (const auto& list : work)
                for (const auto& v : list) seen.insert(canonical(v,k+1));
        }
        types.assign(seen.begin(),seen.end());
    }

    return types;
}

// For 20..28 triples there are 52..76 available pairs, not always <= 64.
using Mask = __uint128_t;
int bits(Mask a) {
    return __builtin_popcountll(static_cast<uint64_t>(a))
         + __builtin_popcountll(static_cast<uint64_t>(a >> 64));
}
int indexOf(Mask bit) {
    if (!bit) throw std::logic_error("zero edge");
    const auto lo = static_cast<uint64_t>(bit);
    return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll(static_cast<uint64_t>(bit >> 64));
}

struct Covers {
    int third[17][17]{};
    Mask pairBit[17][17]{}, conflict[128]{}, all = 0;
    std::vector<Mask> pending[9], rows;
    bool possible = true;

    // Each independent eight-set needs a distinct available edge for each row.
    void independent(int used, int free, int left, Mask pairs) {
        if (!left) {
            if (bits(pairs) < 6) possible = false;
            pending[0].push_back(pairs);
            return;
        }
        while (count(free) >= left) {
            const int x = first(free);
            free &= free - 1;
            int next = free;
            Mask have = pairs;
            for (int t = used; t; t &= t-1) {
                const int y = first(t);
                next &= ~third[x][y];
                have |= pairBit[x][y];
            }
            independent(used | (1<<x), next, left-1, have);
        }
    }

    // Every full solution contains a first edge in the chosen unhit set.
    // Enough to keep a hitting submatching, even if it is not inclusion-minimal.
    void search(int level, Mask avail, Mask chosen) {
        if (pending[level].empty()) {
            rows.push_back(chosen);
            return;
        }
        if (level == 8) return;
        Mask options = avail;
        for (Mask w : pending[level]) {
            Mask hits = avail & w;
            if (!hits) return;
            if (level == 7) {
                options &= hits;
                if (!options) return;
            } else if (bits(hits) < bits(options)) options = hits;
        }
        for (; options; options &= options-1) {
            Mask edge = options & (~options + 1);
            avail &= ~edge;
            Mask next = avail & ~conflict[indexOf(edge)];
            auto& rest = pending[level+1];
            rest.clear();
            for (Mask w : pending[level]) if (!(edge & w)) rest.push_back(w);
            search(level+1, next, chosen | edge);
        }
    }

    bool pack(std::size_t start, std::size_t left, Mask used) const {
        if (!left) return true;
        for (auto i = start; i + left <= rows.size(); ++i)
            if (!(used & rows[i]) && pack(i+1, left-1, used | rows[i])) return true;
        return false;
    }

    explicit Covers(const Family& h) {
        if (h.size()<20 || h.size()>28) throw std::runtime_error("unexpected triple count");
        for (int t : h) {
            if (t<=0 || t>=(1<<17) || count(t)!=3) throw std::runtime_error("invalid triple");
            for (int a=t; a; a&=a-1) {
                int i=first(a);
                for (int b=t^(1<<i); b; b&=b-1) {
                    int j=first(b);
                    if (third[i][j]) throw std::runtime_error("repeated pair");
                    third[i][j]=t^(1<<i)^(1<<j);
                }
            }
        }
        int k=0;
        Mask touch[17]{};
        for (int i=0; i<17; ++i) for (int j=0; j<i; ++j) if (!third[i][j]) {
            if (k>=128) throw std::logic_error("pair mask overflow");
            Mask e=Mask(1)<<k++;
            pairBit[i][j]=pairBit[j][i]=e;
            all |= e;
            touch[i] |= e;
            touch[j] |= e;
        }
        for (int i=0; i<17; ++i) for (int j=0; j<i; ++j)
            if (pairBit[i][j]) conflict[indexOf(pairBit[i][j])] = touch[i] | touch[j];
        independent(0,(1<<17)-1,8,0);
        if (pending[0].empty()) throw std::logic_error("no independent eight-set");
        if (possible) search(0, all, 0);
    }
};

// Independent control: Extend tries all sizes and retains all completions.
// Compare the decision on each input, not the number of partial rows.
bool fullPack(const List& rows, std::size_t end, int left, const Family& used) {
    if (!left) return true;
    while (end>=static_cast<std::size_t>(left)) {
        const auto& row=rows[--end];
        Family merged=used;
        for (int e : row) {
            if (std::find(used.begin(),used.end(),e)!=used.end()) break;
            merged.push_back(e);
        }
        if (merged.size()==used.size()+row.size() && fullPack(rows,end,left-1,merged)) return true;
    }
    return false;
}

List completions(const Family& h) {
    List rows;
    Extend enumerate(h,17,rows,true);
    for (auto& r:rows) r.erase(r.begin(),r.begin()+static_cast<std::ptrdiff_t>(h.size()));
    return rows;
}
} // namespace six

// Check 2. Restore a maximum-degree point to reach 28 triples.
namespace five {
using systems::Family;
using systems::List;
using systems::count;
using systems::first;
using W=std::uint64_t;
struct Sweep {
 int block[17][17]{},dg[17]{},endpoints[60]{},n,need;
 W edges[17][17]{},conflict[60]{},full=0;
 std::vector<W> pool[9],results;
 bool independent(int mask,int choices,int left,W held) {
    if(left==0){
        pool[0].push_back(held);
        return __builtin_popcountll(held)>=22-n;
    }
    while(count(choices)>=left){
       int x=first(choices); choices &= choices-1;
       int next=choices; W q=held;
       for(int s=mask;s;s&=s-1){
           int y=first(s); next&=~block[x][y];q|=edges[x][y];
       }
       if(!independent(mask|(1<<x),next,left-1,q))return false;
    }
    return true;
 }
 void dfs(W avail,W selected,int l,W options){
    if(n==17 && pool[l].empty()){results.push_back(selected);return;}
    if(l==need-1){
       for(W w:pool[l])if(!(avail&=w))return;
       for(;avail;avail&=avail-1)results.push_back(selected|(avail & (~avail + 1)));
       return;
    }
    for(;options;options&=options-1){
       W e=options & (~options + 1);
       avail&=~e;
       W next=avail & ~conflict[__builtin_ctzll(e)];
       auto& rest=pool[l+1];
       rest.clear();
       W q=next;int best=65;
       for(W w:pool[l]){
           if(w&e)continue;
           W b=next&w;
           if(!b){q=0;best=0;break;}
           int c=__builtin_popcountll(b);
           if(c<best){q=b;best=c;}
           rest.push_back(w);
       }
       if(q||(n==17&&rest.empty()&&best==65))dfs(next,selected|e,l+1,q);
    }
 }
 bool pack(std::size_t i,std::size_t left,W used){
    for(;i+left<=results.size();++i)
       if(!(results[i]&used) && (left==1||pack(i+1,left-1,used|results[i])))return true;
    return false;
 }
 bool solve(const Family& h,int size){
    n=size; need=n==16?28-static_cast<int>(h.size()):8;
    if(need>8||need<1)throw std::logic_error("need");
    for(int b:h)for(int t=b;t;t&=t-1){
       int i=first(t);
       if(++dg[i]>need)return false;
       for(int r=b^(1<<i);r;r&=r-1){
           int j=first(r);block[i][j]=b^(1<<i)^(1<<j);
       }
    }
    int a=0;
    for(int i=0;i<n;++i)for(int j=0;j<i;++j){
       if(block[i][j])continue;
       if(a>=60)throw std::logic_error("pairs");
       edges[i][j]=edges[j][i]=W(1)<<a;
       endpoints[a]=(1<<i)|(1<<j);
       if(n==17||(dg[i]<need&&dg[j]<need))full|=W(1)<<a;
       ++a;
    }
    if(!independent(0,(1<<n)-1,8,0))return false;
    W q=full;
    for(W w:pool[0])if(__builtin_popcountll(w&full)<__builtin_popcountll(q))q=w&full;
    if(!q)return false;
    if(n==17&&pool[0].empty()){results.assign(5,0);return true;}
    W touch[17]{};
    for(int i=0;i<a;++i)for(int b=endpoints[i];b;b&=b-1)touch[first(b)]|=W(1)<<i;
    for(int i=0;i<a;++i)for(int b=endpoints[i];b;b&=b-1)conflict[i]|=touch[first(b)];
    dfs(full,0,0,q);
    return true;
 }
};
} // namespace five

// Check 3. The unused four-cycle lies inside the 15-point restriction.
namespace cycle {
using systems::Family;
using systems::List;
using systems::count;
using systems::first;
using systems::Extend;
using W = std::uint64_t;

// Bits of W correspond to unused pairs in R. Each matching must hit
// every independent 8-set, even before imposing the two-point tests.
struct Sweep {
 int block[17][17]{},dg[17]{},endpoints[64]{},n,need;
 W edges[17][17]{},conflict[64]{},full=0;
 std::vector<W> pool[9],results;
 bool independent(int mask,int choices,int left,W held) {
    if(left==0){
        pool[0].push_back(held);
        return true;
    }
    while(count(choices)>=left){
       int x=first(choices); choices &= choices-1;
       int next=choices; W q=held;
       for(int s=mask;s;s&=s-1){
           int y=first(s); next&=~block[x][y];q|=edges[x][y];
       }
       if(!independent(mask|(1<<x),next,left-1,q))return false;
    }
    return true;
 }
 void dfs(W avail,W selected,int l,W options){

    if(l==need-1){
       for(W w:pool[l])if(!(avail&=w))return;
       for(;avail;avail&=avail-1)results.push_back(selected|(avail & (~avail + 1)));
       return;
    }
    for(;options;options&=options-1){
       W e=options & (~options + 1);
       avail&=~e;
       W next=avail & ~conflict[__builtin_ctzll(e)];
       auto& rest=pool[l+1];
       rest.clear();
       W q=next;int best=65;
       for(W w:pool[l]){
           if(w&e)continue;
           W b=next&w;
           if(!b){q=0;break;}
           int c=__builtin_popcountll(b);
           if(c<best){q=b;best=c;}
           rest.push_back(w);
       }
       if(q)dfs(next,selected|e,l+1,q);
    }
 }
 void init(const Family& h){
    n=15; need=6;
    if(need>8||need<1)throw std::logic_error("need");
    for(int b:h)for(int t=b;t;t&=t-1){
       int i=first(t);
       ++dg[i];
       for(int r=b^(1<<i);r;r&=r-1){
           int j=first(r);block[i][j]=b^(1<<i)^(1<<j);
       }
    }
    int a=0;
    for(int i=0;i<n;++i)for(int j=0;j<i;++j){
       if(block[i][j])continue;
       if(a>=64)throw std::logic_error("pairs");
       edges[i][j]=edges[j][i]=W(1)<<a;
       endpoints[a]=(1<<i)|(1<<j);
       full|=W(1)<<a;
       ++a;
    }
    independent(0,(1<<n)-1,8,0);
    W touch[17]{};
    for(int i=0;i<a;++i)for(int b=endpoints[i];b;b&=b-1)touch[first(b)]|=W(1)<<i;
    for(int i=0;i<a;++i)for(int b=endpoints[i];b;b&=b-1)conflict[i]|=touch[first(b)];
 }
};
struct Link{
 W mask;int miss;std::vector<W> rest;
};
using Row=std::vector<int>;
struct Test{
 Sweep g;
 struct Links: std::vector<Link>{ Link& operator[](int i){return at(static_cast<size_t>(i));} }; Links links;
 Row high[15], low;
 int pts(W edge)const{
  int r=0;while(edge){r|=g.endpoints[__builtin_ctzll(edge)];edge&=edge-1;}return r;
 }
 void gen(int size){
  g.need=size;g.results.clear();
  W q=g.full;
  for(W w:g.pool[0])if(__builtin_popcountll(w)<__builtin_popcountll(q))q=w;
  if(q)g.dfs(g.full,0,0,q);
  for(W w:g.results){
   int v=32767^pts(w); int id=(int)links.size();
   links.push_back({w,v,{}});
   if(size==7)high[first(v)].push_back(id);else low.push_back(id);
  }
 }
 // For 7-sets in R the mask of unused pairs need not include every vertex.
 std::vector<std::pair<W,int>> i7;
 void independent(int mask,int choices,int need,W edges){
  if(!need){i7.push_back({edges,mask});return;}
  while(count(choices)>=need){
   int x=first(choices);choices&=choices-1;int next=choices;W w=edges;
   for(int t=mask;t;t&=t-1){int y=first(t);w|=g.edges[x][y];next &= ~g.block[x][y];}
   independent(mask|(1<<x),next,need-1,w);
  }
 }
 // If ij is completed by a point of R, extra is the bit of this point.
 // Otherwise ij is covered inside S and extra is zero.
 bool rel(int i,int j,int extra=0){
  auto&a=links[i];auto&b=links[j];if(a.mask&b.mask)return false;
  for(W k:a.rest){auto [w,s]=i7[k];if(!(w&b.mask)&&!(s&extra))return false;}
  return true;
 }
 long long stats[10]{};
 // Eight triples: the four uncovered pairs of S form a perfect matching.
 // Choose the pair containing the greatest remaining selected link ID.
 bool pairs(const Row& L,int left){
  if(L.size()<2u*(unsigned)left)return false;
  for(int i:L){
   Row N;
   for(int j:L){
    if(j>=i)break;
    if(links[i].miss!=links[j].miss||!rel(i,j,links[i].miss))continue;
    if(left==1)return true;
    if(N.empty()){
      for(int z:L){
        if(z>=i)break;
        if(rel(i,z)) N.push_back(z);
      }
    }
    Row Y;
    for(int k:N)if(rel(j,k))Y.push_back(k);
    if(pairs(Y,left-1))return true;
   }
  }
  return false;
 }
 bool run(const Family& h){
  g.init(h);
  if(h.size()==16)gen(6);
  gen(7);
#ifdef CROSS_CHECK
  // Alternate matching generator, using point masks and mutable adjacency.
  List out;
  Extend second(h,15,out,true);
  std::vector<W> ref,actual;
  for(const auto& ext:out){
    const auto add=ext.size()-h.size();
    if(add!=7 && !(h.size()==16 && add==6))continue;
    W w=0;
    for(auto t=h.size();t<ext.size();++t){
      int pair=ext[t]^32768;
      int i=first(pair),j=first(pair&(pair-1));
      w|=g.edges[i][j];
    }
    ref.push_back(w);
  }
  for(const auto& l:links)actual.push_back(l.mask);
  std::sort(ref.begin(),ref.end());std::sort(actual.begin(),actual.end());
  if(ref!=actual)throw std::logic_error("matching lists differ");
#endif
  independent(0,32767,7,0);
  for(auto&l:links)for(W k=0;k<i7.size();++k)if(!(l.mask&i7[k].first))l.rest.push_back(k);
  stats[0]=(long long)low.size();stats[1]=(long long)(links.size()-low.size());
  if(h.size()==15){
    Row Z;for(int i=0;i<(int)links.size();++i)Z.push_back(i);
    return pairs(Z,4);
  }
  // Seven triples: three degree-two points have mutually uncovered pairs.
  // The completion points of ab, ac, bc must be distinct. Each low link
  // misses one further point, shared with its own degree-three partner.
  for(int a:low)for(int b:low){
   if(b>=a)break;
   int ab=links[a].miss&links[b].miss;
   if(!ab||(links[a].mask&links[b].mask))continue;
   for(int p=ab;p;p&=p-1){
    int z=p&-p; if(!rel(a,b,z))continue;
    ++stats[2];
    for(int c:low){
     if(c>=b)break;
     int ac=links[a].miss&links[c].miss&~z,bc=links[b].miss&links[c].miss&~z;
     if(!ac||!bc||((links[a].mask|links[b].mask)&links[c].mask))continue;
     for(int t=ac;t;t&=t-1)for(int u=bc;u;u&=u-1){
      int y=t&-t,x=u&-u;
      if(x==y||!rel(a,c,y)||!rel(b,c,x))continue;
      ++stats[3];
      int A=links[a].miss^z^y,B=links[b].miss^z^x,C=links[c].miss^x^y;
      Row ca,cb,cc;
      auto candidates=[&](int i,int j,int k,int m,Row& out){
       for(int v:high[first(m)])if(rel(i,v,m)&&rel(j,v)&&rel(k,v))out.push_back(v);
      };
      candidates(a,b,c,A,ca);if(ca.empty())continue;
      candidates(b,a,c,B,cb);if(cb.empty())continue;
      candidates(c,a,b,C,cc);if(cc.empty())continue;
      ++stats[4];
      // The last two points must form an uncovered pair. Both are
      // adjacent inside S to all six of the points already considered.
      Row tail[15];
      for(int pnt=0;pnt<15;++pnt)
       for(int j:high[pnt])if(rel(a,j)&&rel(b,j)&&rel(c,j))tail[pnt].push_back(j);
      for(int r:ca)for(int s:cb)if(rel(r,s))for(int v:cc)if(rel(v,r)&&rel(v,s)){
        ++stats[5];
        for(auto& row:tail){
          Row valid;
          for(auto j:row)if(rel(r,j)&&rel(s,j)&&rel(v,j)){
            for(auto k:valid)if(rel(j,k,links[j].miss))return true;
            valid.push_back(j);
          }
        }
      }
     }
    }
   }
  }
  return false;
 }
};
} // namespace cycle

// Check 4. The unused four-cycle lies only partially in the restriction.
namespace partial {
using systems::Family;
using systems::List;
using systems::count;
using systems::first;
using Word = std::uint64_t;
using Bits = std::vector<Word>;
using Index = std::size_t;
constexpr int full = (1 << 15) - 1;
Word bit(Index i) { return Word(1) << i; }
Index pos(Word w) { return static_cast<Index>(__builtin_ctzll(w)); }
#define check(ok) do { if (!(ok)) throw std::logic_error("invalid enumeration at " + std::to_string(__LINE__)); } while (false)

struct Subset { int points; Word pairs; };
struct Link {
    Word edges;
    int hole;
    Bits avoid7, avoid6, adjacent;
    std::vector<Index> partners;
};
struct Search {
    int degree[15]{}, forbidden[15]{};
    Word edge[15][15]{};
    std::vector<Subset> sets[9];
    std::vector<Link> links;
    int seed = 0;
    Index words = 0;
    Index chosen[7]{};

    void init(const Family& h) {
        for (int t : h) {
            check(count(t) == 3 && !(t & ~full));
            for (int u=t; u; u &= u-1) {
                int x=first(u), others=t^(1<<x);
                check(!(forbidden[x]&others));
                forbidden[x] |= others;
                ++degree[x];
            }
        }
        Index id=0;
        for (int i=0; i<15; ++i) for (int j=0; j<i; ++j)
            if (!(forbidden[i] & (1<<j))) edge[i][j]=edge[j][i]=bit(id++);
        check(id==57);
        for (int s=0; s<=full; ++s) {
            const int k=count(s);
            if (k<5 || k>9) continue;
            if (std::any_of(h.begin(), h.end(), [s](int t){return (s&t)==t;})) continue;
            check(k<=8);
            Word pairs=0;
            for (int p=s; p; p&=p-1)
                for (int q=p&(p-1); q; q&=q-1) pairs |= edge[first(p)][first(q)];
            sets[k].push_back({s,pairs});
        }
    }

    // Match the first free vertex, having already fixed the one omitted point.
    void match(int freeSet, int hole, Word mask) {
        if (!freeSet) {
            for (auto s : sets[8]) if (!(s.pairs & mask)) return;
            links.push_back({mask,hole,{},{},{},{}});
            return;
        }
        int x=first(freeSet), rest=freeSet&(freeSet-1);
        for (int p=rest & ~forbidden[x]; p; p &= p-1) {
            int y=first(p);
            match(rest^(1<<y),hole,mask|edge[x][y]);
        }
    }

    Bits avoiding(int k,Word mask) const {
        Bits a((sets[k].size()+63)/64);
        for (Index j=0;j<sets[k].size();++j)
            if (!(sets[k][j].pairs & mask)) a[j/64] |= bit(j%64);
        return a;
    }
    bool pairOK(Index i, Index j, bool partners) const {
        const auto& a=links[i]; const auto& b=links[j];
        if (a.edges & b.edges) return false;
        for (Index w=0;w<a.avoid7.size();++w) {
            Word common=a.avoid7[w]&b.avoid7[w];
            if (!partners && common) return false;
            for (; common; common&=common-1)
                if (!(sets[7][64*w+pos(common)].points & (1<<a.hole))) return false;
        }
        return true;
    }

    // When two link vertices are partners, their pair is used with
    // their common hole in R. Every other selected link is tested here.
    bool three(Index i, Index j, Index k, int extra) const {
        const auto& a=links[i].avoid6;
        const auto& b=links[j].avoid6;
        const auto& c=links[k].avoid6;
        for (Index w=0;w<a.size();++w) {
            Word common=a[w]&b[w]&c[w];
            if (common && !extra) return false;
            for (; common; common&=common-1)
                if (!(sets[6][64*w+pos(common)].points & extra)) return false;
        }
        return true;
    }

    const Bits& neighbors(Index i) {
        auto& r=links[i].adjacent;
        if (r.empty()) {
            r.resize(words);
            for (Index j=0; j<links.size(); ++j)
                if (pairOK(i,j,false)) r[j/64] |= bit(j%64);
        }
        return r;
    }

    bool last(Index v) {
        chosen[6]=v;
        int used[7]={2,1,8,4,32,16,0};
        for (int i=0;i<7;++i) for (int j=i+1;j<7;++j) for (int k=j+1;k<7;++k) {
            if (i/2==j/2 || j/2==k/2) continue;
            if (three(chosen[i],chosen[j],chosen[k],0)) continue;
            // Some independent six-set avoids all three links. Thus
            // this transversal triple must be present in S.
            if ((used[i]&((1<<j)|(1<<k))) || (used[j]&(1<<k))) return false;
            used[i] |= (1<<j)|(1<<k);
            used[j] |= 1<<k;
        }
        return true;
    }
    bool four(Index i,Index j,Index a,Index b) const {
        Word m=links[i].edges|links[j].edges|links[a].edges|links[b].edges;
        int e=(1<<links[i].hole)|(1<<links[a].hole);
        for (auto s:sets[5]) if (!(s.pairs&m) && !(s.points&e)) return false;
        return true;
    }

    // Pairs occupy slots (4,5), (2,3), (0,1), followed by one singleton.
    // Only the last two pairs are ordered relative to one another.
    bool select(int n, const Bits& pool, Index upper) {
        for (Index w=0; w<words; ++w) for (Word u=pool[w];u;u&=u-1) {
            Index i=64*w+pos(u);
            if (i>=upper) break;
            const Link& a=links[i];
            if (a.partners.empty() || (n==3 && !(seed & (1<<a.hole)))) continue;
            Bits common=neighbors(i);
            for (Index h=0;h<words;++h) common[h] &= pool[h];
            for (Index j:a.partners) {
                if (!(pool[j/64]&bit(j%64))) continue;
                int extra=1<<a.hole;
                bool ok=true;
                for (int r=2*n; r<6 && ok; r+=2)
                    ok=three(i,j,chosen[r],extra) && three(i,j,chosen[r+1],extra)
                       && four(i,j,chosen[r],chosen[r+1]);
                if (!ok) continue;
                chosen[2*n-2]=i; chosen[2*n-1]=j;
                const Bits& adj=neighbors(j);
                Bits next(words);
                int left=0;
                for (Index h=0; h<words; ++h) {
                    for (Word q=common[h]&adj[h];q;q&=q-1) {
                        Index k=64*h+pos(q);
                        if (!three(i,j,k,extra)) continue;
                        if (n==1) {
                            if (last(k)) return true;
                        } else {
                            next[h] |= bit(k%64);
                            ++left;
                        }
                    }
                }
                if (left>=2*n-1 && select(n-1,next,n==3?links.size():i)) return true;
            }
        }
        return false;
    }

    // init(h) must have run. Supply all seven-edge links grouped by hole.
    int selectPrepared() {
        int twos=0;
        for (int d:degree) {
            if (d<2) return 0;
            if (d==2) ++twos;
        }
        if (twos>1) return 0;
        if (twos) {
            links.erase(std::remove_if(links.begin(),links.end(),
                [this](const Link& a){return degree[a.hole]<4;}),links.end());
        }
        // Start with a paired label in a set of total surplus >= 2.
        std::vector<std::pair<int,int>> order;
        int freq[15]{};
        for (const auto& a:links) ++freq[a.hole];
        for (int i=0;i<15;++i) if (degree[i]>=4) order.emplace_back(freq[i],i);
        int total=0;
        std::sort(order.begin(),order.end());
        for (auto p:order) {
            seed |= 1<<p.second;
            total += degree[p.second]-3;
            if (total>=2) break;
        }
        check(total>=2);
        words=(links.size()+63)/64;
        for (Index i=0;i<links.size();++i) {
            Link& a=links[i];
            a.avoid7=avoiding(7,a.edges);
            a.avoid6=avoiding(6,a.edges);
            for (Index j=i;j>0 && links[j-1].hole==a.hole;--j)
                if (pairOK(i,j-1,true)) a.partners.push_back(j-1);
        }
        return select(3,Bits(words,~Word(0)),links.size()) ? 2 : 1;
    }
};
} // namespace partial
#undef check

// Share the 15- and 16-point layers without removing any generation seeds.
namespace layers {
using six::Family;
using six::List;
using Index = std::size_t;

void require(bool ok, const char *why) {
    if (!ok) throw std::runtime_error(why);
}

// A failed invariant in a worker must also stop the whole run.
template<class Fn> void parallel(Index n, Fn run) {
    std::atomic<Index> cursor{0}, done{0};
    std::vector<std::thread> threads;
    for (int t=0; t<6; ++t) threads.emplace_back([&] {
        for (;;) {
            const Index i=cursor++;
            if (i>=n) return;
            run(i);
            const Index k=++done;
            if (k%(n>10000 ? 50000 : 100)==0 || k==n)
                std::cerr << k << "/" << n << " bases\n";
        }
    });
    for (auto& t:threads) t.join();
    require(done==n,"incomplete layer");
}

void checkSmall17(const List& all) {
    require(all.size()==82044,"17-point class count");
    std::cerr << "[1] 17 points, <=27 triples\n";
    parallel(all.size(),[&](Index i){
        const Family& h=all[i];
        require(h.size()<=27,"17-point cap");
        six::Covers c(h);
        require(!c.pack(0,6,0),"six edge-disjoint covering matchings (<=27)");
#ifdef CROSS_CHECK
        const auto rows=six::completions(h);
        require(!six::fullPack(rows,rows.size(),6,{}),"full covers (<=27)");
#endif
    });
}

// Six edge-disjoint covering matchings on 17 points restrict to six on
// 16 points. The reconstruction row gives a seventh. Different matchings
// may share vertices. Each independent eight-set therefore needs at least
// 7 unused pairs on 16 points and 6 on 17. The weaker 6/5 sieve is valid.
List tails;
void check28(const List& level) {
    require(level.size()==884181,"16-point class count");
    std::vector<Index> ids;
    for (Index i=0;i<level.size();++i) {
        require(level[i].size()<=22,"16-point cap");
        if (level[i].size()>=20) ids.push_back(i);
    }
    require(ids.size()==884115,"16-point input count");
    std::cerr << "[2] restore 28 triples, then test five and six covers\n";
    std::atomic<Index> raw{0};
    std::mutex lock;
    parallel(ids.size(),[&](Index i){
        const Family& h=level[ids[i]];
        five::Sweep base;
        if (!base.solve(h,16)) return;
        for (auto row:base.results) {
            Family g=h;
            for (;row;row&=row-1)
                g.push_back((1<<16)|base.endpoints[__builtin_ctzll(row)]);
            require(g.size()==28,"incomplete reconstruction");
            ++raw;
            five::Sweep test;
            if (!test.solve(g,17) || !test.pack(0,5,0)) continue;
            // Check each survivor immediately, even if the count changes.
            six::Covers c(g);
            const auto rows=six::completions(g);
            require(six::fullPack(rows,rows.size(),5,{}),"five-cover disagreement");
            require(!c.pack(0,6,0) && !six::fullPack(rows,rows.size(),6,{}),
                    "six edge-disjoint covering matchings (28)");
            std::lock_guard<std::mutex> guard(lock);
            tails.push_back(g);
        }
    });
    std::cerr << "[2] restored=" << raw << " pack5=" << tails.size() << " pack6=0\n";
    require(raw==4044704 && tails.size()==2,"unexpected 28-triple counts");
}

// Keep the 17-triple bases in the layer for subsequent generation.
// Only the two tests below take a filtered view.
void check15(const List& level) {
    std::vector<Index> ids;
    for (Index i=0;i<level.size();++i) {
        const auto b=level[i].size();
        require(b<=17,"15-point cap");
        if (b==15 || b==16) ids.push_back(i);
    }
    std::cerr << "[3,4] shared 15-point matchings\n";
    std::atomic<Index> small{0},large{0},low{0},high{0},skipped{0},excluded{0};
    parallel(ids.size(),[&](Index i){
        const Family& h=level[ids[i]];
        cycle::Test t;
        require(!t.run(h),"cycle survived check 3");
        if (h.size()==15) {
            ++small;
            skipped+=t.links.size();
            return;
        }
        ++large;
        low+=t.low.size();
        partial::Search s;
        s.init(h);
        // Check the actual bit assignment before sharing masks. Check 4
        // scans adjacent equal-hole groups, so group by hole explicitly.
        for (int x=0;x<15;++x) for (int y=0;y<x;++y)
            require(t.g.edges[x][y]==s.edge[x][y],"unused-pair numbering");
        for (int z=0;z<15;++z) for (int j:t.high[z]) {
            const auto& l=t.links[j];
            require(l.miss==(1<<z) && __builtin_popcountll(l.mask)==7,"invalid link");
            s.links.push_back({l.mask,z,{},{},{},{}});
        }
        const auto n=s.links.size();
        require(n+t.low.size()==t.links.size(),"missing links");
        high+=n;
#ifdef CROSS_CHECK
        partial::Search ref;
        ref.init(h);
        for (int z=0;z<15;++z) ref.match(partial::full^(1<<z),z,0);
        auto keys=[](const auto& search){
            std::vector<std::pair<int,std::uint64_t>> a;
            for (const auto& l:search.links) a.emplace_back(l.hole,l.edges);
            std::sort(a.begin(),a.end());
            return a;
        };
        require(keys(ref)==keys(s),"shared link mismatch");
#endif
        int status=s.selectPrepared();
        require(status==0 || status==1,"partial cycle survived check 4");
        if (!status) ++excluded;
    });
    std::cerr << "[3] bases=" << small << "+" << large << " links7(15)=" << skipped
              << " links6(16)=" << low << " links7(16)=" << high
              << "\n[4] degree exclusions=" << excluded << " remaining=" << large-excluded << '\n';
    require(small==44 && large==1185 && skipped==77090 && low==549495 &&
            high==3467955 && excluded==536,"unexpected 15-point counts");
}

void visit(int k,const List& level) {
    if (k==15) check15(level);
    if (k==16) check28(level);
}

int run() {
    checkSmall17(six::generate(visit));
    // Pass only this run's two fresh records to the Python control.
    require(tails.size()==2,"missing reconstruction stage");
    auto& out = std::cout;
    for (const auto& h:tails) {
        for (int t:h) out << t << ' ';
        out << '\n';
    }
    out.flush();
    require(bool(out),"output failed");
    return 0;
}
} // namespace layers

// Check 5. Generate the sides for all three splits, then test (12,6).
namespace split {
using systems::Family;
using systems::List;
using systems::count;
using systems::first;
using systems::canonical;
using Index = std::size_t;
using Word = std::uint64_t;
using Words = std::vector<Word>;
constexpr int X = (1<<11)-1, all = (1<<16)-1;
constexpr int A = 1<<14, B = 1<<15;

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

int inside(const Family& h, int s) {
    int b = 0;
    for (int t : h) b += (t & s) == t;
    return b;
}

void validate(const Family& h, int mask) {
    int used[16]{};
    for (int t : h) {
        require(count(t)==3 && !(t & ~mask), "invalid triple");
        for (int p=t; p; p&=p-1) {
            int i=first(p), rest=t^(1<<i);
            require(!(used[i]&rest), "repeated pair");
            used[i] |= rest;
        }
    }
}

// Enumerate all matchings, also allowing an unmatched point at each step.
// There is no degree test for the new point. The size caps suffice.
struct Restore {
    int point, room, used[11]{};
    Family h, six;
    std::set<Family>& next;

    Restore(int n, int limit, const Family& old, std::set<Family>& result)
        : point(n), room(limit-static_cast<int>(old.size())), h(old), next(result) {
        for (int t:h) for (int p=t;p;p&=p-1) used[first(p)] |= t;
        for (int s=1;s<(1<<n);++s)
            if (count(s)==6 && !inside(h,s)) six.push_back(s);
        visit((1<<n)-1,0);
    }

    void visit(int free, int added) {
        if (!free || added==room) {
            for (int s:six) if (!inside(h,s|(1<<point))) return;
            next.insert(canonical(h,point+1));
            return;
        }
        int x=first(free), rest=free&(free-1);
        visit(rest,added);
        for (int p=rest & ~used[x];p;p&=p-1) {
            int y=p&-p;
            h.push_back((1<<point)|(1<<x)|y);
            visit(rest^y,added+1);
            h.pop_back();
        }
    }
};

bool localBounds(int n, const Family& h) {
    bool ok=true;
    for (int s=1;s<(1<<n);++s) {
        int k=count(s);
        if (k<6 || k>8) continue;
        int b=inside(h,s);
        require(k!=7 || b>0,"independent seven");
        if (n==10 && ((k==6 && b>3) || (k==7 && b>5) || (k==8 && b>6))) ok=false;
        if (n==11 && ((k==7 && b>6) || (k==8 && b>7))) ok=false;
    }
    return ok;
}

void writeFamily(std::ostream& out, int n, const Family& h) {
    out << n;
    for (int t:h) out << ' ' << t;
    out << '\n';
}

List generateSides(std::ostream& out) {
    int limit[12]{};
    limit[11]=12;
    for (int n=11;n>6;--n) limit[n-1]=limit[n]*(n-3)/n;
    require(limit[6]==0,"incorrect seed");
    List level(1), result;
    for (int n=7;n<=11;++n) {
        std::set<Family> next;
        for (const Family& h:level) Restore(n-1,limit[n],h,next);
        level.assign(next.begin(),next.end());
        if (n<10) continue;
        int total[13]{}, passed[13]{};
        for (const Family& h:level) {
            validate(h,(1<<n)-1);
            require(h.size()<=12,"side size");
            ++total[h.size()];
            if (!localBounds(n,h)) continue;
            ++passed[h.size()];
            writeFamily(out,n,h);
            if (n==11 && h.size()==12) result.push_back(h);
        }
        for (int i=0;i<=12;++i) if (total[i])
            std::cerr << "n=" << n << " triples=" << i << " classes=" << total[i]
                      << " passed=" << passed[i] << '\n';
    }
    return result;
}

// Each point of the isolated triple has one pair in X and two distinct
// neighbors in X, one for a and one for b. Fixing both anchors and this
// point forbids an independent six-set avoiding the neighbors and pair.
struct Row { int pair, a, b; };
bool pairOK(Row r, Row s, const Family& five, const Family& six) {
    if (r.pair==s.pair || r.a==s.a || r.b==s.b) return false;
    int left=r.a|s.a, right=r.b|s.b;
    for (int u:five)
        if (!(u&(left|right)) && (u&r.pair)!=r.pair && (u&s.pair)!=s.pair)
            return false;
    for (int u:six)
        if ((!(u&left) || !(u&right)) && (u&r.pair)!=r.pair && (u&s.pair)!=s.pair)
            return false;
    return true;
}

List cores(const Family& h) {
    Family five,six;
    std::vector<Row> rows;
    for (int u=1;u<=X;++u) {
        if (count(u)==5 && !inside(h,u)) five.push_back(u);
        if (count(u)==6 && !inside(h,u)) six.push_back(u);
    }
    for (int e=1;e<=X;++e) {
        if (count(e)!=2 || std::any_of(h.begin(),h.end(),[e](int t){return (t&e)==e;})) continue;
        for (int a=1;a<=X;a*=2) if (!(e&a))
            for (int b=1;b<=X;b*=2) if (!(b&(a|e))) {
                bool ok=true;
                for (int u:six) if (!(u&(a|b)) && (u&e)!=e) {ok=false;break;}
                if (ok) rows.push_back({e,a,b});
            }
    }
    List result;
    for (Row x:rows) if (x.a<x.b)
        for (Row y:rows) if (x.pair<y.pair && pairOK(x,y,five,six))
            for (Row z:rows) if (y.pair<z.pair && pairOK(x,z,five,six) && pairOK(y,z,five,six)) {
                Family f=h;
                f.push_back(7<<11);
                int d=1<<11;
                for (Row r:{x,y,z}) {
                    f.push_back(d|r.pair);
                    f.push_back(d|A|r.a);
                    f.push_back(d|B|r.b);
                    d*=2;
                }
                validate(f,all);
                require(f.size()==22,"core size");
                result.push_back(f);
            }
    return result;
}

// A bit denotes one of the 53 pairs left after deleting the pairs of the
// 22 triples and the unused pair ab. Other unused pairs can be left available.
struct Test {
    int adj[16]{};
    Word edge[16][16]{};
    Words seven,eight,centers,leaves;

    Word pairs(int s) const {
        Word mask=0;
        for (int p=s;p;p&=p-1) {
            int x=first(p);
            for (int q=adj[x]&s&((1<<x)-1);q;q&=q-1) mask |= edge[x][first(q)];
        }
        return mask;
    }

    // Fix the omitted pair before recursion; match the smallest free vertex.
    void match(int free, Word edges, Words& dest) const {
        if (!free) {
            for (Word m:eight) if (!(m&edges)) return;
            dest.push_back(edges);
            return;
        }
        int x=first(free), rest=free&(free-1);
        for (int p=rest&adj[x];p;p&=p-1)
            match(rest^(p&-p),edges|edge[x][first(p)],dest);
    }

    // A compatible pair covers all independent seven-sets. This condition
    // is used only if the outside pair occurs in an outside triple.
    bool compatible(Word a, Word b) const {
        if (a&b) return false;
        for (Word m:seven) if (!(m&(a|b))) return false;
        return true;
    }

    bool twoGroups(Word center) const {
        Words near;
        for (Word m:leaves) if (compatible(m,center)) near.push_back(m);
        if (near.size()<6) return false;
        Words groups;
        for (Index i=0;i<near.size();++i) {
            Words after;
            for (Index j=i+1;j<near.size();++j)
                if (compatible(near[i],near[j])) after.push_back(near[j]);
            for (Index j=0;j<after.size();++j)
                for (Index k=0;k<j;++k) if (compatible(after[j],after[k])) {
                    Word g=near[i]|after[j]|after[k];
                    for (Word v:groups) if (!(v&g)) return true;
                    groups.push_back(g);
                }
        }
        return false;
    }

    bool possible(const Family& h) {
        int degrees[16]{};
        Family forbidden[16];
        for (int i=0;i<16;++i) adj[i]=all^(1<<i);
        for (int t:h) for (int p=t;p;p&=p-1) {
            int i=first(p);
            adj[i] &= ~t;
            ++degrees[i];
            if (i==first(t)) forbidden[i].push_back(t^(1<<i));
        }
        adj[14] &= ~B;
        adj[15] &= ~A;
        int holes=0;
        for (int i=0;i<11;++i) {
            if (degrees[i]<3 || degrees[i]>5) return false;
            if (degrees[i]>=4) holes |= 1<<i;
        }
        if (count(holes)<9) return false;
        int num=0;
        for (int i=0;i<16;++i) for (int j=0;j<i;++j) if (adj[i]&(1<<j)) {
            require(num<53,"pair overflow");
            edge[i][j]=edge[j][i]=Word(1)<<num++;
        }
        require(num==53,"pair count");
        // Removing the smallest point leaves a smaller mask. A new triple
        // must have that point as its smallest element.
        bool independent[1<<16]{true};
        for (int s=1;s<=all;++s) {
            if (!independent[s&(s-1)]) continue;
            const auto& v=forbidden[first(s)];
            if (std::any_of(v.begin(),v.end(),[s](int p){return (p&s)==p;})) continue;
            independent[s]=true;
            int k=count(s);
            if (k==9) return false;
            if (k==8) eight.push_back(pairs(s));
            if (k==7) seven.push_back(pairs(s));
        }
        match(all,0,centers);
        if (centers.empty()) return false;
        for (int p=holes;p;p&=p-1)
            for (int q=p&(p-1);q;q&=q-1)
                match(all^(p&-p)^(q&-q),0,leaves);
        for (Word m:centers) if (twoGroups(m)) return true;
        return false;
    }
};

int run() {
    // Send the sides (orders 10 and 11) followed by the cores (order 16).
    const List bases=generateSides(std::cout);
    Index active=0, tested=0, survivors=0;
    for (const auto& h:bases) {
        const auto list=cores(h);
        if (!list.empty()) ++active;
        for (const auto& f:list) {
            writeFamily(std::cout,16,f);
            Test test;
            if (test.possible(f)) {
                ++survivors;
                writeFamily(std::cerr,16,f);
            }
            if (++tested%1000==0) std::cerr << "tested " << tested << std::endl;
        }
    }
    std::cout.flush();
    require(bool(std::cout),"split output failed");
    std::cerr << "bases=" << bases.size() << " active=" << active
              << " tested=" << tested << " survivors=" << survivors << std::endl;
    return bases.size()==1558 && active==157 && tested==11693 && !survivors ? 0 : 1;
}
} // namespace split

// Check 6. Split (10,8).
namespace ten {
// T bits: Y = 0..9, D = 10..12, a = 13, b = 14.
// W indices 3..10 are in the separate numbering of X.

using namespace std;
using Word = uint64_t;
static_assert(numeric_limits<unsigned>::digits == 32);
constexpr int full = 32767, a = 8192, b = 16384;
constexpr int F[5][2] = {{3,10},{4,9},{5,8},{6,7},{8,9}};
int pop(int s) { return __builtin_popcount(unsigned(s)); }
int lo(int s) { return __builtin_ctz(unsigned(s)); } // s != 0
int hi(int s) { return 31 - __builtin_clz(unsigned(s)); } // s != 0
int bit(int i) { return 1 << i; }
void check(bool ok, const char* why) {
    if (!ok) throw runtime_error(why);
}

struct Independent { Word edges; int points; };
struct Matching {
    Word edges;
    // One bit per independent set containing no edge of this matching.
    Word free7[32], free6[64];
};

struct Core {
    int mode = 0, assignments = 0;
    int adj[15]{}, excess[10]{};
    Word edge[15][15]{};
    vector<Independent> ind[9];
    Word avoids[15][2][64]{};
    int lab[11][11]{}, miss[11]{};
    int order[8] = {10,8,9,3,4,5,6,7};
    map<int, vector<Matching>> cache;
    const vector<Matching>* groups[11]{};
    const Matching* selected[11]{};

    Word induced(int s) const {
        Word mask = 0;
        for (int p = s; p; p &= p-1) {
            int x = lo(p);
            for (int j = s & adj[x]; j; j &= j-1) mask |= edge[x][lo(j)];
        }
        return mask;
    }

    bool setup(const vector<int>& h, int m) {
        mode = m;
        int total = 0;
        for (int j = 0; j < 10; ++j) {
            int d = 0;
            for (int t : h) d += (t >> j) & 1;
            if (d < 3 || d > 6) return false;
            excess[j] = d - 3;
            total += excess[j];
        }
        check(total == 4 + (mode != 0), "label sum");
        // Store each allowed pair only at its larger endpoint.
        vector<int> bad[15];
        for (int i = 0; i < 15; ++i) adj[i] = bit(min(i,10)) - 1;
        for (int t : h) {
            for (int p = t; p; p &= p-1) adj[lo(p)] &= ~t;
            bad[lo(t)].push_back(t & (t-1));
        }
        int id = 0;
        for (int i = 0; i < 15; ++i) {
            for (int p = adj[i]; p; p &= p-1) {
                check(id < 64, "edge mask capacity");
                edge[i][lo(p)] = Word(1) << id++;
            }
        }
        check(id == 53 - (mode != 0), "pair count");
        // Removing the least point leaves a smaller mask already tested.
        bool ok[32768] = {true};
        for (int s = 1; s <= full; ++s) {
            int rest = s & (s-1);
            if (!ok[rest]) continue;
            const auto& links = bad[lo(s)];
            if (any_of(links.begin(), links.end(), [rest](int e){ return (rest & e) == e; }))
                continue;
            ok[s] = true;
            int k = pop(s);
            check(k < 9, "independent nine in input");
            if (k >= 6) ind[k].push_back({induced(s),s});
        }
        for (int k : {6,7}) {
            check(ind[k].size() <= (k == 6 ? 4096u : 2048u), "subset mask capacity");
            for (size_t r = 0; r < ind[k].size(); ++r)
                for (int i = 0; i < 15; ++i)
                    if (!(ind[k][r].points & bit(i)))
                        avoids[i][k-6][r/64] |= Word(1) << (r%64);
        }
        return true;
    }

    void build(int s, Word edges, vector<Matching>& list) const {
        if (s) {
            int x = hi(s);
            for (int p = s & adj[x]; p; p &= p-1)
                build(s ^ bit(x) ^ bit(lo(p)), edges | edge[x][lo(p)], list);
            return;
        }
        for (const auto& t : ind[8]) if (!(edges & t.edges)) return;
        list.push_back({edges,{},{}});
        auto& z = list.back();
        for (int k : {6,7}) {
            Word* dest = k == 6 ? z.free6 : z.free7;
            for (size_t r = 0; r < ind[k].size(); ++r)
                if (!(ind[k][r].edges & edges)) dest[r/64] |= Word(1) << (r%64);
        }
    }

    const vector<Matching>& options(int mask) {
        auto it = cache.try_emplace(mask);
        if (it.second) build(full ^ mask, 0, it.first->second);
        return it.first->second;
    }

    bool pairOK(int x, int y, const Matching& e) const {
        int l = lab[x][y];
        for (size_t p = 0; p*64 < ind[7].size(); ++p) {
            Word left = e.free7[p] & selected[y]->free7[p];
            if (left && (!l || (left & avoids[lo(l)][1][p]))) return false;
        }
        return true;
    }

    bool threeOK(int x, int y, int z, const Matching& e) const {
        int triple = bit(x) | bit(y) | bit(z);
        for (int t : {56,328,400,608,648,1104,1184}) if (t == triple) return true;
        int labels = lab[x][y] | lab[x][z] | lab[y][z];
        for (size_t p = 0; p*64 < ind[6].size(); ++p) {
            Word left = e.free6[p] & selected[y]->free6[p] & selected[z]->free6[p];
            for (int q = labels; left && q; q &= q-1) left &= avoids[lo(q)][0][p];
            if (left) return false;
        }
        return true;
    }

    bool search(int k, Word used) {
        if (k == 8) return true;
        int x = order[k];
        for (const auto& e : *groups[x]) {
            if (e.edges & used) continue;
            bool good = true;
            for (int i = 0; i < k && good; ++i) {
                good = pairOK(x, order[i], e);
                for (int j = 0; j < i && good; ++j)
                    good = threeOK(x, order[i], order[j], e);
            }
            if (!good) continue;
            selected[x] = &e;
            if (search(k+1, used | e.edges)) return true;
        }
        return false;
    }

    void label(int x, int y, int p) { lab[x][y] = lab[y][x] = p; }

    bool fill(int k, int skip) {
        if (k == 5) {
            ++assignments;
            for (int i = 10; i >= 3; --i) {
                groups[i] = &options(miss[i]);
                if (groups[i]->empty()) return false;
            }
            sort(order, order+8, [&](int x, int y){ return groups[x]->size() < groups[y]->size(); });
            return search(0,0);
        }
        if (k == skip) return fill(k+1,skip);
        int x = F[k][0], y = F[k][1];
        for (int j = 0; j < 10; ++j) {
            int p = bit(j);
            if (!excess[j] || ((miss[x] | miss[y]) & p)) continue;
            --excess[j];
            miss[x] |= p;
            miss[y] |= p;
            label(x,y,p);
            if (fill(k+1,skip)) return true;
            ++excess[j];
            miss[x] ^= p;
            miss[y] ^= p;
            label(x,y,0);
        }
        return false;
    }

    bool run() {
        // Two fixed labels from X. miss also includes globally unused pairs to T.
        miss[8] = bit(11);
        miss[9] = bit(12);
        miss[10] = bit(11) | bit(12);
        label(8,10,bit(11));
        label(9,10,bit(12));
        if (!mode) {
            for (int i = 0; i < 5; ++i) for (int l = 0; l < 2; ++l) {
                int x = F[i][l], y = F[i][l^1];
                miss[x] |= a;
                miss[y] |= b;
                if (fill(0,i)) return true;
                miss[x] ^= a;
                miss[y] ^= b;
            }
        } else {
            int p = bit(9+mode); // c in D misses b; d in W misses a and c
            for (int x = 3; x <= 10; ++x) if (!(miss[x] & p)) {
                miss[x] |= a | p;
                if (fill(0,-1)) return true;
                miss[x] ^= a | p;
            }
        }
        return false;
    }
};

int run() {
    vector<string> lines;
    string line;
    while (getline(cin,line)) {
        check(lines.size() < 51585, "too many inputs");
        lines.push_back(line);
    }
    check(cin.eof() && lines.size() == 51585, "incomplete input");
    atomic<size_t> cursor{0};
    int done = 0, counts[3]{}, passed[3]{}, totals[3]{}, survivors = 0;
    mutex mu;
    auto task = [&]() {
        for (;;) {
            size_t id = cursor++;
            if (id >= lines.size()) break;
            istringstream in(lines[id]);
            int mode, expected;
            check(bool(in >> mode >> expected) && mode >= 0 && mode <= 2, "bad header");
            vector<int> h(17);
            int prev = 0, seen[15]{};
            for (int& t : h) {
                check(bool(in >> t) && t > prev && t <= full && pop(t) == 3, "bad triple");
                prev = t;
                for (int p = t; p; p &= p-1) {
                    int x = lo(p);
                    check(!(seen[x] & t), "repeated pair");
                    seen[x] |= t ^ bit(x);
                }
            }
            in >> ws;
            check(in.eof(), "extra data");
            Core q;
            bool pass = q.setup(h,mode);
            bool hit = pass && q.run();
            if (!hit) check((pass ? q.assignments : -1) == expected, "label count mismatch");
            lock_guard<mutex> guard(mu);
            ++counts[mode];
            passed[mode] += pass;
            totals[mode] += q.assignments;
            if (hit) {
                ++survivors;
                cout << "surviving input " << lines[id] << endl;
            }
            if (++done % 5000 == 0) cerr << done << " / " << lines.size() << endl;
        }
    };
    vector<thread> threads;
    for (int j = 0; j < 5; ++j) threads.emplace_back(task);
    for (auto& th : threads) th.join();
    cout << "mode inputs degree_pass assignments\n";
    for (int m = 0; m < 3; ++m)
        cout << m << " " << counts[m] << " " << passed[m] << " " << totals[m] << "\n";
    cout << "done " << done << " survivors " << survivors << endl;
    return done != 51585 || survivors != 0 || !cout;
}
} // namespace ten

// Check 7. Split (11,7), four types with a degree-one point.
namespace seven {
// X = 0..10, anchors a,b = 11,12, D = 13..15.

using namespace std;
using Mask = uint64_t;
constexpr int X = 2047, full = 65535;
int bit(int i) { return 1 << i; }
int low(int s) { return __builtin_ctz(unsigned(s)); } // nonzero s
void require(bool ok, const char* msg) {
    if (!ok) throw runtime_error(msg);
}

struct Input {
    int r;
    vector<int> triples;
};

struct Vertex {
    Mask edges;
    vector<Mask> missed; // bit i iff independent seven i contains no matching edge
};

struct Test {
    int adj[16]{};
    Mask code[16][16]{};
    vector<Mask> seven, eight;
    vector<Vertex> vertices;
    vector<vector<size_t>> nbr;

    Mask inside(int s) const {
        Mask edges = 0;
        for (int p = s; p; p &= p-1) {
            int x = low(p);
            for (int q = adj[x] & s; q; q &= q-1) edges |= code[x][low(q)];
        }
        return edges;
    }

    void setup(const Input& in) {
        vector<int> links[16];
        // Only edges with at least one end in X. Store at larger endpoint.
        for (int i = 0; i < 16; ++i) adj[i] = bit(min(i,11)) - 1;
        for (int t : in.triples) {
            links[low(t)].push_back(t & (t-1));
            for (int p = t; p; p &= p-1) {
                int x = low(p);
                adj[x] &= ~t;
            }
        }
        int id = 0;
        for (int i = 0; i < 16; ++i) {
            for (int q = adj[i]; q; q &= q-1) {
                require(id < 64, "edge mask overflow");
                code[i][low(q)] = Mask(1) << id++;
            }
        }
        require(id == 65 - 3*in.r, "edge count");
        bool independent[65536] = {true};
        for (int s = 1; s <= full; ++s) {
            int rest = s & (s-1);
            if (!independent[rest]) continue;
            const auto& row = links[low(s)];
            if (any_of(row.begin(), row.end(), [rest](int e){ return (e & rest) == e; }))
                continue;
            independent[s] = true;
            int k = __builtin_popcount(unsigned(s));
            require(k < 9, "independent nine in input");
            if (k == 7) seven.push_back(inside(s));
            if (k == 8) eight.push_back(inside(s));
        }
    }

    void accept(Mask edges) {
        for (Mask m : eight) if (!(edges & m)) return;
        Vertex v{edges, vector<Mask>((seven.size()+63)/64)};
        for (size_t i = 0; i < seven.size(); ++i)
            if (!(edges & seven[i])) v.missed[i/64] |= Mask(1) << (i%64);
        vertices.push_back(std::move(v));
    }

    // Assign the five points outside X, then choose two disjoint X edges.
    // The remaining two points of X are exactly the two omitted points.
    void build(int i, int free, Mask edges) {
        if (i >= 11) {
            for (int p = adj[i] & free; p; p &= p-1) {
                int j = low(p);
                build(i-1, free ^ bit(j), edges | code[i][j]);
            }
            return;
        }
        for (int p = free; p; p &= p-1) {
            int x = low(p);
            for (int q = adj[x] & free; q; q &= q-1) {
                int y = low(q);
                int rest = (free ^ bit(y)) & (bit(x)-1);
                for (int t = rest; t; t &= t-1) {
                    int u = low(t);
                    for (int v = adj[u] & rest; v; v &= v-1)
                        accept(edges | code[x][y] | code[u][low(v)]);
                }
            }
        }
    }

    bool compatible(size_t i, size_t j) const {
        const auto& u = vertices[i];
        const auto& v = vertices[j];
        if (u.edges & v.edges) return false;
        for (size_t k = 0; k < u.missed.size(); ++k)
            if (u.missed[k] & v.missed[k]) return false;
        return true;
    }

    bool permits(initializer_list<size_t> cycle) const {
        Mask used = 0;
        for (size_t v : cycle) {
            if (used & vertices[v].edges) return false; // includes opposite vertices
            used |= vertices[v].edges;
        }
        return true;
    }

    // 0: no edge, 1: no two-edge path, 2: no triangle or square,
    // 3: opposite matching edges overlap, 4: survives (stop with error).
    int run(const Input& in) {
        setup(in);
        build(15, X, 0);
        const size_t n = vertices.size();
        nbr.resize(n);
        int stage = 0;
        for (size_t i = 0; i < n; ++i) for (size_t j = 0; j < i; ++j) {
            if (!compatible(i,j)) continue;
            nbr[i].push_back(j);
            nbr[j].push_back(i);
            stage = 1;
        }
        for (size_t i = 0; i < n; ++i) {
            if (nbr[i].size() < 2) continue;
            if (in.r == 4) return 4;
            stage = max(stage, 2);
            for (size_t j : nbr[i]) for (size_t k : nbr[i]) {
                if (j >= k) continue;
                for (size_t l : nbr[j]) {
                    if (l == i) continue;
                    if (l == k) {
                        stage = 3;
                        if (permits({i,j,k})) return 4;
                    } else if (find(nbr[k].begin(), nbr[k].end(), l) != nbr[k].end()) {
                        stage = 3;
                        if (permits({i,j,l,k})) return 4;
                    }
                }
            }
        }
        return stage;
    }
};

int run() {
    vector<Input> tasks;
    string line;
    while (getline(cin,line)) {
        istringstream row(line);
        Input in{};
        require(bool(row >> in.r) && (in.r == 4 || in.r == 5), "bad type");
        int seen[16]{}, prev = 0;
        for (int i = 0; i < 18 + in.r; ++i) {
            int t;
            require(bool(row >> t) && t > prev && t <= full && __builtin_popcount(unsigned(t)) == 3,
                    "bad triple");
            for (int p = t; p; p &= p-1) {
                int x = low(p);
                require(!(t & seen[x]), "repeated pair");
                seen[x] |= t ^ bit(x);
            }
            prev = t;
            in.triples.push_back(t);
        }
        row >> ws;
        require(row.eof(), "trailing data");
        require(tasks.size() < 84956, "too many inputs");
        tasks.push_back(std::move(in));
    }
    require(cin.eof() && tasks.size() == 84956, "incomplete input");

    atomic<size_t> cursor{0};
    vector<int> result(tasks.size(),-1);
    auto work = [&]() {
        for (;;) {
            size_t i = cursor++;
            if (i >= tasks.size()) break;
            Test test;
            result[i] = test.run(tasks[i]);
            if (i % 10000 == 0) cerr << "input " << i << " / " << tasks.size() << endl;
        }
    };
    vector<thread> threads;
    for (int j = 0; j < 5; ++j) threads.emplace_back(work);
    for (auto& t : threads) t.join();

    int counts[6][5]{}, total[6]{};
    for (size_t i = 0; i < tasks.size(); ++i) {
        int r = tasks[i].r, stage = result[i];
        require(stage >= 0 && stage <= 4, "unfinished input");
        ++total[r];
        ++counts[r][stage];
        if (stage >= 3) {
            cout << "stage " << stage << " triples";
            for (int t : tasks[i].triples) cout << ' ' << t;
            cout << '\n';
        }
    }
    for (int r : {4,5}) {
        cout << "r=" << r << " total=" << total[r] << " stages";
        for (int v : counts[r]) cout << ' ' << v;
        cout << endl;
    }
    return !cout || total[4] != 1542 || total[5] != 83414 || counts[4][4] || counts[5][4];
}
} // namespace seven

// Check 8. Split (11,7), the two remaining types.
namespace last {
using I=std::size_t;
using namespace std;
using W=uint64_t;
int bit(int i){return 1<<i;}
int lo(int s){return __builtin_ctz(unsigned(s));}
int pc(int s){return __builtin_popcount(unsigned(s));}
using H=array<int,11>;
using R=array<int,4>;
// One Y point gives a matching on X + a,b: the a-edge, b-edge, then
// two or three XX edges. m[k] marks independent base k-sets missing
// every edge of this matching. The fifth edge is zero for degree two.
struct Row{
 int e[5]{},mask=0;
 bool avoids(int s)const{for(int x:e)if(x&&(x&s)==x)return false;return true;}
 bool dis(const Row&v)const{for(int x:e)if(x)for(int y:v.e)if(y==x)return false;return true;}
 W m[9][21]{};
};
// Extra degree-two point, with X labels on its three pairs to D.
struct Opt{I id;int l[3];};
struct Base{
 vector<int> ind[9];
 vector<Row> u;

 W away[9][2048][21]{};
 I words[9]{};
 vector<vector<W>> n3;
 I nw=0;
 I n=0;
 vector<vector<int>> lab;
 vector<vector<uint8_t>> adj;
 H base{};
 vector<vector<int>> found;
 void grow(const vector<int>& pairs,int left,I start,Row& row,int used,int pos){
   if(left){
     for(I i=start;i<pairs.size();i++)if(!(pairs[i]&used)){
       row.e[pos]=pairs[i];
       grow(pairs,left-1,i+1,row,used|pairs[i],pos+1);
     }
     return;
   }
   for(int a=2047^used;a;a&=a-1)for(int b=(2047^used)^(a&-a);b;b&=b-1){
     row.e[0]=2048|(a&-a);
     row.e[1]=4096|(b&-b);
     row.mask=used|row.e[0]|row.e[1];
     bool good=true;
     for(int s:ind[8])if(row.avoids(s)){good=false;break;}
     if(good)u.push_back(row);
   }
 }
 void generate(const H& h){
   base=h;
   vector<int> pairs;
   for(int p=1;p<2048;p++)if(pc(p)==2){
     bool good=true;
     for(int t:h)if((p&t)==p)good=false;
     if(good)pairs.push_back(p);
   }
   Row row{};
   grow(pairs,2,0,row,0,2);
   n=u.size();
   grow(pairs,3,0,row,0,2);
 }
 // Bits 0..10: X, 11,12: a,b, 13..15: D, 16 onward: further Y points.
 void record(const I* d,const Opt& x,const Opt& y,const Opt* z,I w,int p,int l,int m,int r){
   vector<int> out(base.begin(),base.end());
   auto attach=[&](I i,int v){for(int e:u[i].e)if(e)out.push_back(e|bit(v));};
   out.push_back(57344);
   for(int i=0;i<3;i++)attach(d[i],13+i);
   const Opt* more[]={&x,&y,z};
   for(int j=0;j<(z?3:2);j++){
      attach(more[j]->id,16+j);
      for(int i=0;i<3;i++)out.push_back(bit(16+j)|bit(13+i)|more[j]->l[i]);
   }
   if(z){
      attach(w,19);
      out.push_back(bit(19)|bit(16)|l);
      out.push_back(bit(19)|bit(17)|m);
      out.push_back(bit(19)|bit(18)|r);
   }else{
      attach(w,18);
      out.push_back(bit(18)|bit(13+p)|l);
      out.push_back(bit(18)|bit(16)|bit(17));
   }
   found.push_back(std::move(out));
 }
 // For a pair of Y points with disjoint edge lists:
 // adj is the test when the third point is outside the base.
 // lab is the set of possible X labels otherwise. Such a label must
 // belong to every independent 7-set missed by both matchings.
 // n3 stores the first test against degree-three rows as a bitset.
 void setup(const H& h){
  for(int s=0;s<8192;s++)if(pc(s)>=5&&pc(s)<=8){
    bool ok=true;for(int t:h)if((t&s)==t)ok=false;
    if(ok)ind[pc(s)].push_back(s);
  }
  generate(h);
  for(int k=5;k<=8;k++){
   words[k]=I((ind[k].size()+63)/64);
   if(words[k]>21)abort();
   for(size_t j=0;j<ind[k].size();j++){
    int s=ind[k][j];
    if(k<=6)for(int p=2047&~s;p;p=(p-1)&~s&2047)away[k][p][j/64]|=W(1)<<(j%64);
    away[k][0][j/64]|=W(1)<<(j%64);
    for(auto& a:u)if(a.avoids(s))a.m[k][j/64]|=W(1)<<(j%64);
   }
  }
  lab.assign(n,vector<int>(n));adj.assign(n,vector<uint8_t>(n));
  for(I i=0;i<n;i++){
   auto& a=u[i];
   for(I j=0;j<i;j++){
    auto& b=u[j];if(!a.dis(b))continue;
    int p=2047&~(a.mask|b.mask);bool good=true;
    for(I z=0;z<words[7];z++)for(W r=a.m[7][z]&b.m[7][z];r;r&=r-1){
      good=false;if(p)p&=ind[7][z*64+I(__builtin_ctzll(r))];if(!p)break;
    }
    lab[i][j]=lab[j][i]=p;
    adj[i][j]=adj[j][i]=good;
   }
  }
  nw=(u.size()-n+63)/64;
  n3.assign(n,vector<W>(nw));
  for(I i=0;i<n;i++)for(I j=n;j<u.size();j++){
    bool good=true;
    for(I z=0;z<words[7];z++)if(u[i].m[7][z]&u[j].m[7][z]){good=false;break;}
    if(good&&u[i].dis(u[j])) n3[i][(j-n)/64]|=W(1)<<((j-n)%64);
  }
 }
 // Three (four) Y points containing no Y triple cannot miss any
 // independent 6-set (5-set) avoiding all their pair labels.
 bool ok(I i,I j,I k,int label)const{
  for(I z=0;z<words[6];z++)if(u[i].m[6][z]&u[j].m[6][z]&u[k].m[6][z]&away[6][label][z])return false;
  return true;
 }
 bool ok4(I i,I j,I k,I l,int label)const{
  for(I z=0;z<words[5];z++)if(u[i].m[5][z]&u[j].m[5][z]&u[k].m[5][z]&u[l].m[5][z]&away[5][label][z])return false;
  return true;
 }
 bool pairOK(const Opt&x,const Opt&y,const I* d)const{
   I i=x.id,j=y.id;
   if(!adj[i][j])return false;
   for(int p=0;p<3;p++){
     if(x.l[p]==y.l[p]||!ok(i,j,d[p],x.l[p]|y.l[p]))return false;
     for(int q=0;q<p;q++)
       if(!ok4(i,j,d[p],d[q],x.l[p]|y.l[p]|x.l[q]|y.l[q]))return false;
   }
   return true;
 }

 // Star: D=034, x,y=5,6. The degree-three point 9 completes xy,
 // and has just one X-labelled pair to D (at slot p, representing 0).
 // In particular never test {x,y,9} as an independent triple.
 bool third(const Opt& x,const Opt& y,I* d){
   I before=found.size();
   I i=x.id,j=y.id;
   for(I h=0;h<nw;h++){
      W common=n3[i][h]&n3[j][h];
      if(!common)continue;
      for(int p=0;p<3;p++){
        I a=d[(p+1)%3],b=d[(p+2)%3],c=d[p];
        for(W m=common&n3[a][h]&n3[b][h];m;m&=m-1){
           I w=n+h*64+I(__builtin_ctzll(m));
           int lab0=2047&~(x.l[p]|y.l[p]|u[w].mask|u[c].mask);
           if(!lab0||!u[w].dis(u[c])||!ok(w,a,b,0))continue;
           for(I z=0;z<words[7]&&lab0;z++)
             for(W r=u[c].m[7][z]&u[w].m[7][z];r;r&=r-1)
               lab0&=ind[7][z*64+I(__builtin_ctzll(r))];
           for(int q=lab0;q;q&=q-1){
              int t=q&-q;
              if(!ok(w,a,c,t)||!ok(w,b,c,t))continue;
              bool all=true;
              for(int z=0;z<3&&all;z++){
                 int zz=z==p?t:0;
                 if(!ok(w,i,d[z],zz|x.l[z])||!ok(w,j,d[z],zz|y.l[z]))all=false;
                 for(int k=0;k<z&&all;k++){
                    int l=zz|(k==p?t:0);
                    if(!ok4(w,i,d[z],d[k],l|x.l[z]|x.l[k])||!ok4(w,j,d[z],d[k],l|y.l[z]|y.l[k]))all=false;
                 }
              }
              if(all)record(d,x,y,nullptr,w,p,t,0,0);
           }
        }
      }
   }
   return found.size()!=before;
 }

 // Triangle plus isolate: D=345, x,y,z=0,1,2. Point 9 needs three
 // distinct X labels to these extra points and none to D.
 // These are necessary tests only. Output every completion for Python.
 bool ninth(const Opt&x,const Opt&y,const Opt&z,const I*d){
   I before=found.size();
   const Opt* arr[3]={&x,&y,&z};
   for(I h=0;h<nw;h++){
     for(W m=n3[d[0]][h]&n3[d[1]][h]&n3[d[2]][h];m;m&=m-1){
        I w=n+h*64+I(__builtin_ctzll(m));
        int p[3]{};
        for(int i=0;i<3;i++){
          auto& o=*arr[i];
          if(!u[o.id].dis(u[w]))break;
          p[i]=2047&~(u[o.id].mask|u[w].mask|o.l[0]|o.l[1]|o.l[2]);
          for(I q=0;q<words[7]&&p[i];q++)
            for(W r=u[o.id].m[7][q]&u[w].m[7][q];r;r&=r-1)
              p[i]&=ind[7][q*64+I(__builtin_ctzll(r))];
          if(!p[i])break;
        }
        for(int a=p[0];a;a&=a-1)for(int b=p[1]&~(a&-a);b;b&=b-1)
        for(int c=p[2]&~((a&-a)|(b&-b));c;c&=c-1)record(d,x,y,&z,w,0,a&-a,b&-b,c&-c);
     }
   }
   return found.size()!=before;
 }
 // Extras are unordered in the induced restriction. Each linked pair
 // to D needs an X label, and labels at one vertex must be distinct.
 // The return bits mark existence at four stages; never stop at a hit.
 int solve(I* d){
   vector<Opt> v;
   const auto &a=lab[d[0]],&b=lab[d[1]],&c=lab[d[2]];
   for(I w=0;w<n;w++){
     if(!a[w]||!b[w]||!c[w])continue;
     for(int x=a[w];x;x&=x-1)for(int y=b[w]&~(x&-x);y;y&=y-1){
       int one=x&-x,two=y&-y;
       if(!ok(w,d[0],d[1],one|two))continue;
       for(int z=c[w]&~(one|two);z;z&=z-1){
         int three=z&-z;
         if(ok(w,d[0],d[2],one|three)&&ok(w,d[1],d[2],two|three))
           v.push_back({w,{one,two,three}});
       }
     }
   }
   int best=0;
   for(size_t i=0;i<v.size();i++)for(size_t j=0;j<i;j++)if(pairOK(v[i],v[j],d)){
      best|=1; if(third(v[i],v[j],d))best|=4;
      for(size_t k=0;k<j;k++)if(pairOK(v[j],v[k],d)&&pairOK(v[i],v[k],d)){ best|=2; if(ninth(v[i],v[j],v[k],d))best|=8;}
   }
   return best;
 }
};
// Same input as the split checker. Only the 11-point, 11-triple sides enter here.
void require(bool b){if(!b){cerr<<"invalid input or inconsistent count\n";exit(1);}}
using Counts=array<W,11>;
struct Result{Counts counts{};vector<vector<int>> found;};
void run(const H& h,Result& out){
 auto ptr=make_unique<Base>(); auto& b=*ptr;
 b.setup(h);
 auto& s=out.counts;
 s[0]=b.n;s[1]=b.u.size()-b.n;
 int deg[11]{};
 for(int t:h)for(int x=0;x<11;x++)deg[x]+=(t>>x)&1;
 vector<vector<I>> nb(b.n);
 for(I i=0;i<b.n;i++)for(I j=0;j<i;j++)if(b.adj[i][j])nb[i].push_back(j);
 for(I i=0;i<b.n;i++)for(I j:nb[i])for(I k:nb[j])if(b.adj[i][k]){
   ++s[2];
   I d[]={i,j,k};
   array<R,3> orig{},rev{};
   for(I t=0;t<3;t++){
     const int* e=b.u[d[t]].e;
     orig[t]={e[0],e[1],e[2],e[3]};
     rev[t]={2048|(e[1]&2047),4096|(e[0]&2047),e[2],e[3]};
   }
   // D is unordered. Swap a,b globally, retaining at least one
   // orientation. The star check tries all three choices of slot p.
   sort(orig.begin(),orig.end());sort(rev.begin(),rev.end());
   if(rev<orig)continue;
   ++s[3];
   // The remaining seven Y vertices can raise each X degree by at most 7.
   // Only two X vertices can have final degree 10 instead of 11.
   int forced=0;bool good=true;
   for(int x=0;x<11;x++){
     int q=deg[x];
     for(I id:d)q+=(b.u[id].mask>>x)&1;
     if(q<3||q>7)good=false;
     forced+=q==3;
   }
   if(!good||forced>2)continue;
   ++s[4];
   int mask=b.solve(d);
   for(int t=0;t<4;t++)if(mask&bit(t))++s[5+I(t)];
 }
 for(auto& v:b.found){require(v.size()==45||v.size()==53);++s[v.size()==45?9:10];}
 out.found=std::move(b.found);
}
int run(){
 string line;vector<H> inputs;
 map<pair<int,I>,I> sizes;
 std::set<vector<int>> seen;
 while(getline(cin,line)){
   istringstream in(line);int n=0;in>>n;
   require((n==10||n==11) && seen.size()<1751);
   vector<int> h;
   while(in>>ws&&!in.eof()){
     require(h.size()<12);
     int e=0;in>>e;require(!in.fail()&&e>0&&e<bit(n)&&pc(e)==3);
     for(int t:h)require(pc(t&e)<=1);
     h.push_back(e);
   }
   require(in.eof()&&!in.bad());
   sort(h.begin(),h.end());
   auto key=h;key.push_back(n);require(seen.insert(key).second);
   sizes[{n,h.size()}]++;
   if(n!=11||h.size()!=11)continue;
   for(int v=1;v<2048;v++)if(pc(v)==7){
     bool hit=false;for(int t:h)if((t&v)==t)hit=true;
     require(hit);
   }
   H a{};copy(h.begin(),h.end(),a.begin());inputs.push_back(a);
 }
 require(cin.eof()&&!cin.bad()&&sizes.size()==6&&sizes[{10,6}]==1&&sizes[{10,7}]==6&&
         sizes[{10,8}]==72&&sizes[{11,10}]==1&&inputs.size()==113&&sizes[{11,12}]==1558);
 vector<Result> res(inputs.size());
 atomic<I> next{0},done{0};atomic<W> cnt{0};vector<thread> th;
 auto start=chrono::steady_clock::now();
 for(int t=0;t<5;t++)th.emplace_back([&]{
   while(true){
     I i=next++;
     if(i>=inputs.size())return;
     run(inputs[i],res[i]);cnt+=res[i].counts[4];
     I f=++done;
     if(f%10==0||f==inputs.size())cerr<<f<<" bases, "<<cnt.load()<<" seeds, "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" s\n";
   }
 });
 for(auto& t:th)t.join();
 Counts total{};
 for(auto& a:res)for(I i=0;i<total.size();i++)total[i]+=a.counts[i];
 cerr<<"rows2 rows3 raw canonical tested pairs triangles starSeeds triangleSeeds star19 triangle20\n";
 for(W x:total)cerr<<x<<" ";
 cerr<<endl;
 require(done==113&&total[0]==113684&&total[1]==583704&&total[2]==10094308&&total[3]==5047154&&total[4]==5043580);
 for(auto& a:res)for(auto& v:a.found){
   cout<<(v.size()==45?19:20);
   for(int t:v)cout<<" "<<t;
   cout<<"\n";
 }
 cout.flush();require(bool(cout));
 return 0;
}
} // namespace last

int main(int argc, char** argv) {
    if (argc == 2) {
        const std::string stage(argv[1]);
        if (stage == "layers") return layers::run();
        if (stage == "split") return split::run();
        if (stage == "ten") return ten::run();
        if (stage == "seven") return seven::run();
        if (stage == "final") return last::run();
    }
    std::cerr << "Run python3 -B 401266_01.py for the complete sequence.\n";
    return 2;
}
