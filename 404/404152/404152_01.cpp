// OEIS A404152, Erdős problem 789. h(1)..h(43), C++17, no input files.
// clang++ -O3 -std=c++17 -pthread 404152_01.cpp -o 404152_01 && ./404152_01
// 入力・保存済みの計算結果は不要。標準出力は上下界が全部一致したときの数列だけ。
// 許容 = 和の等しい非空部分集合は同じ要素数を持つ。重なりは許す。
// h(n) は相異なる整数 n 個から選べる許容集合の大きさの最大保証値。
//
// 下界の準備。0 があれば除き、必要なら全体を反転すると 2m 個から正の m 個が取れる。
// 全体の反転や非零定数倍は全ての等和関係を保つ。正の m 個から許容な k 個を
// 選べないという仮定を、各 k 元部分集合につき一つの節（等式の選言）に直す。
// 等式で錐を切断しながら第二群の元を降順に追加し、
// 15 個まで残る原始ベクトルを直接調べる。仮想反例の入力値に上限は設けない。
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <iterator>
#include <utility>
#include <numeric>
#include <thread>
#include <vector>

namespace {
using namespace std;
static_assert(sizeof(int)>=4 && sizeof(unsigned)>=4);
constexpr int cap = 15;
struct Ray {
    int x[cap+1]{};  // x[0] is a permanent zero
    bool operator<(const Ray& b) const {
        return lexicographical_compare(begin(x),end(x),begin(b.x),end(b.x));
    }
    bool operator==(const Ray& b) const { return equal(begin(x),end(x),begin(b.x)); }
};
using Cone = vector<Ray>;
using Layer = vector<Cone>;
[[noreturn]] void fail(const char* s) {
    cerr << "FAIL " << s << endl;
    exit(1);
}
int pop(unsigned m) { return __builtin_popcount(m); }
unsigned bit(int i) { return 1U << (i-1); }
struct Equation {
    // 両辺非空で計 6 項以下なので各辺は高々 5 項。余白は x[0]=0。
    int p[5]{}, q[5]{};
    auto terms() const {
        return 10-count(begin(p),end(p),0)-count(begin(q),end(q),0);
    }
    int eval(const Ray& r) const {
        int t = 0;
        for (int j=0;j<5;++j) t+=r.x[p[j]]-r.x[q[j]];
        return t;
    }
};
using Clause = vector<Equation>;

// 第一群は昇順、第二群は降順。群間の大小は自由で、両群があれば偶奇が異なる。
// prev は同じ群の一つ小さい元（最小なら 0）。odd=0 では偶奇を制限しない。
struct Shape {
    int n, first, k;
    unsigned odd;
    int prev(int i) const { return i<=first ? i-1 : (i==n ? 0 : i+1); }
    unsigned support(const Ray& r) const {
        unsigned m=0;
        for(int i=1;i<=n;++i) {
            if(r.x[i]<r.x[prev(i)]) fail("negative gap");
            if(r.x[i]>r.x[prev(i)]) m|=bit(i);
        }
        return m;
    }
    vector<Clause> clauses() const {
        vector<Clause> result;
        for(unsigned s=1;s<(1U<<n);++s) {
            if(pop(s)!=k || (first<n && !(s&bit(n)))) continue;
            // 追加時は新しい元を含む節だけでよい。偶数から始めたとき、
            // 奇数 1 個の 6 元集合は既に不許容とした偶数 5 個を含む。
            if(first<n && k==6 && !(odd&1U) && pop(s&odd)==1) continue;
            Clause c;
            // 共通項を消しても正値性により両辺非空。逆に添字の重ならない
            // 2 組が等和で左の項数が多ければ違反。奇数は両側で計偶数個必要。
            for(unsigned a=s;a;a=(a-1)&s) {
                const unsigned rest=s^a;
                for(unsigned b=rest;b;b=(b-1)&rest) {
                    if(pop(a)<=pop(b) || pop((a|b)&odd)%2!=0) continue;
                    Equation e;
                    int i=0,j=0;
                    for(int h=1;h<=n;++h) {
                        if(a&bit(h)) e.p[i++]=h;
                        if(b&bit(h)) e.q[j++]=h;
                    }
                    // 各群で元を正の差の累積和に直すと、差の係数は大きい方
                    // からの累積係数。全て非負なら非零の行は必ず正になる。
                    int sum=0; bool negative=false;
                    for(int z=n;z>0;--z) {
                        int h=z<=first?z:first+1+n-z;
                        if(h==first) sum=0;
                        sum+=int(bool(a&bit(h)))-int(bool(b&bit(h)));
                        if(sum<0) negative=true;
                    }
                    if(negative) c.push_back(e);
                }
            }
            // 短い等式を先に試す。節の順序も速度だけに影響する。
            stable_sort(c.begin(),c.end(),[](const Equation& a,const Equation& b) {
                return a.terms()<b.terms();
            });
            result.push_back(std::move(c));
        }
        if(n==first)reverse(result.begin(),result.end());
        return result;
    }
    // 差を非負に緩めた閉錐を元の値で保存。初期生成元は一つの差だけが 1。
    Cone initial() const {
        Cone r;
        for(int i=1;i<=n;++i) {
            Ray v;
            for(int j=i;j<=n;++j) v.x[j]=1;
            r.push_back(v);
        }
        return r;
    }
    // 第二群の先頭は自由な非負変数。以降は 0 <= x[n] <= x[n-1]。
    // 各旧生成元についてこの両端を取れば十分。任意の非負結合の最後の
    // 座標は、両端の結合を同じ割合で混ぜて区間のどこにでも設定できる。
    Cone extend(Cone c) const {
        if(n==first+1) {
            Ray v; v.x[n]=1; c.push_back(v);
        } else {
            auto m=c.size();
            for(size_t i=0;i<m;++i)if(c[i].x[n-1]) {
                Ray v=c[i]; v.x[n]=v.x[n-1]; c.push_back(v);
            }
        }
        return c;
    }
};

// L=0 との交わりは L=0 の旧生成元と L(u)>0>L(v) の対の L(u)v-L(v)u
// で生成される。実際、非負結合で L=0 なら正負の寄与を同量ずつ対に分解できる。
// 台は差が正の位置。台が他の台を真に含む生成元から、小さい台の生成元を
// 非負性が保てる限界まで引くと、残りも全等式を満たし、台が真に小さくなる。
// 残りの非負結合に現れる台はその中に含まれるため、台の大きさで帰納すると
// 極小の台だけで足りる。全台の和集合が全位置を覆うことと、全差が正の点の
// 存在は同値（生成元を全部足せばよい）。同一の原始生成元は一つにまとめる。
// 座標は 10^8 以下を検査。L は最大 6 項で絶対値 <= 6*10^8、切断の分子も
// <= 12*10^16。上限超過は探索の打ち切りによる誤判定を避けるため異常終了。
Cone intersect(const Cone& c,const Shape& s,const Equation& e) {
    vector<int> d;
    vector<unsigned> supp;
    for(const Ray& r:c) { d.push_back(e.eval(r)); supp.push_back(s.support(r)); }
    struct Pair { unsigned mask; size_t i,j; };
    vector<Pair> gens;
    for(size_t i=0;i<c.size();++i) {
        if(!d[i]) gens.push_back({supp[i],i,i});
        if(d[i]>0) for(size_t j=0;j<c.size();++j)
            if(d[j]<0) gens.push_back({supp[i]|supp[j],i,j});
    }
    Cone out;
    unsigned cover=0;
    for(auto [m,i,j]:gens) {
        bool keep=true;
        for(auto z:gens) if(z.mask!=m && !(z.mask&~m)) { keep=false; break; }
        if(!keep) continue;
        cover|=m;
        if(i==j) { out.push_back(c[i]); continue; }
        int64_t raw[cap+1]{}, g=0;
        for(int h=1;h<=s.n;++h) {
            raw[h]=int64_t(d[i])*c[j].x[h]-int64_t(d[j])*c[i].x[h];
            g=gcd(g,raw[h]);
        }
        if(!g) fail("zero ray");
        Ray v;
        for(int h=1;h<=s.n;++h) {
            const int64_t y=raw[h]/g;
            if(y<0 || y>100000000) fail("coordinate outside checked arithmetic");
            v.x[h]=static_cast<int>(y);
        }
        out.push_back(v);
    }
    if(cover!=(1U<<s.n)-1) return {};
    sort(out.begin(),out.end());
    out.erase(unique(out.begin(),out.end()),out.end());
    return out;
}

struct Search {
    Shape s;
    const vector<Clause>& clauses;
    Layer result;
    uint64_t calls=0;
    void visit(const Cone& c) {
        ++calls;
        if(c.size()==1 && s.odd) {
            // 原始生成元の座標の整数結合で 1 が作れるため整数点の倍率は整数。
            // 奇数の元があれば倍率も奇数で、元の偶奇は生成元と一致する。
            const Ray& r=c.front();
            unsigned mask=0;
            for(int i=1;i<=s.n;++i) if(r.x[i]%2) mask|=bit(i);
            if(mask!=s.odd) return;
        }
        // 恒等的に 0 の行がある節は満足済み。全生成元で同じ弱符号で
        // 非零の行は全差が正の点で消えない。その点から非零評価の生成元の
        // 微小な正倍を引いても全差非負で、既存の等式も保つためである。
        // 未充足の節を一つ選び、正負両方を取る全行に分岐。0 本なら矛盾。
        // 切るたび次元が下がる。比較中の節を途中で飛ばしても、既に全行を
        // 数えた別の未充足節で分岐し、子で全節を再検査するので漏れはない。
        array<const Equation*,729> options,tmp;
        size_t best=options.size();
        for(const auto& group:clauses) {
            size_t count=0;
            bool done=false;
            for(const Equation& e:group) {
                int sign=0;
                for(const auto& r:c) {
                    const int t=e.eval(r);
                    if(t) sign|=t>0?1:2;
                    if(sign==3) break;
                }
                if(!sign) { done=true; break; }
                if(sign==3) tmp[count++]=&e;
                if(count>=best) break; // this clause cannot improve the choice
            }
            if(done || count>=best) continue;
            if(count==0) return;
            best=count;
            copy_n(tmp.begin(),best,options.begin());
            if(best<=2) break;
        }
        if(best==options.size()) { result.push_back(c); return; }
        for(size_t j=0;j<best;++j) {
            Cone b=intersect(c,s,*options[j]);
            if(!b.empty()) visit(b);
        }
    }
};

Layer run(Shape s,const Layer& input,const char* label) {
    auto start=chrono::steady_clock::now();
    const auto clauses=s.clauses();
    for(const auto& g:clauses) if(g.size()>=729) fail("oversized clause");
    // 入力の各錐を 1 回ずつ処理。合流後は同一の生成元リストだけをまとめる。
    const size_t workers=min<size_t>(8,input.size());
    vector<thread> threads;
    vector<Layer> parts(workers);
    atomic<size_t> next{0};
    atomic<uint64_t> total{0};
    for(size_t id=0;id<workers;++id) threads.emplace_back([&,id] {
        Search job{s,clauses,{},0};
        for(;;) {
            const size_t i=next.fetch_add(1);
            if(i>=input.size())break;
            if(s.first==s.n) job.visit(s.initial());
            else job.visit(s.extend(input[i]));
        }
        total+=job.calls;
        parts[id]=std::move(job.result);
    });
    for(auto& t:threads)t.join();
    Layer out;
    for(auto& part:parts)
        for(auto& c:part)out.push_back(std::move(c));
    sort(out.begin(),out.end());
    out.erase(unique(out.begin(),out.end()),out.end());
    const auto secs=chrono::duration<double>(chrono::steady_clock::now()-start).count();
    cerr<<label<<" positive="<<s.n<<" in="<<input.size()<<" nodes="<<total.load()
        <<" single="<<count_if(out.begin(),out.end(),[](const Cone& c){return c.size()==1;})<<" cones="<<out.size()<<" seconds="<<secs<<endl;
    return out;
}
using List=vector<int>;

// ここからは具体的な集合だけを扱う。全非空部分集合を、最後の元を
// 入れるかどうかで倍々に生成し、各和で初めて見た項数と照合する。
// 128 は直接検査の配列用。超えた場合は候補を飛ばさず計算全体を失敗させる。
constexpr int bound=128;
bool good(const int* a,int k) {
    if(k<1 || k>7) fail("subset size");
    constexpr int offset=7*bound;
    unsigned char size[2*offset+1]{};
    int sums[128]{};
    for(int i=0;i<k;++i) {
        if(a[i]<-bound || a[i]>bound) fail("direct check range");
        for(int j=0;j<(1<<i);++j) {
            int t=sums[j]+a[i];
            sums[(1<<i)+j]=t;
            auto& old=size[offset+t];
            int len=pop(static_cast<unsigned>(j))+1;
            if(old && old!=len) return false;
            old=static_cast<unsigned char>(len);
        }
    }
    return true;
}

// 昇順の添字で重複なく全組合せを調べる。true のときだけ途中で止める。
template<class F>
bool some(const List& a,int k,int* out,const F& test,size_t start=0) {
    if(!k) return test();
    for(size_t i=start;i+static_cast<size_t>(k)<=a.size();++i) {
        *out=a[i];
        if(some(a,k-1,out+1,test,i+1)) return true;
    }
    return false;
}

// 上界例 {0} ∪ P ∪ (-P) に許容な k 個 (k>=3) がないことを検査。
// 0 と x は {x} と {0,x} で違反。対 {x,-x} も第三の元を両辺に足すと違反。
// 従って絶対値を k 個選んで符号を付ければ尽くせる。全体反転で先頭は正。
// さらに真部分集合の奇数個で ± の和が 0 なら、元の符号を吸収して等和に
// 直すと両辺の項数が異なる。片辺が空なら外の元を両辺に足せる。全体の和が
// 0 の場合にはこの議論は使えないので、最後は必ず非空の定義で判定する。
int upper(const List& p,int k) {
    if(k<3 || k>7 || p.empty() || p.front()<1 || p.back()>bound ||
       adjacent_find(p.begin(),p.end(),greater_equal<int>())!=p.end()) fail("witness");
    int a[7],v[7];
    if(some(p,k,a,[&] {
        int sum[128]{};
        const unsigned full=(1U<<k)-1;
        for(unsigned m=1;m<full;++m) {
            sum[m]=sum[m&(m-1)]+a[__builtin_ctz(m)];
            // 添字の重ならない等和で、台の大きさが奇数かつ k 未満なら除外。
            if(pop(m)%2==0) continue;
            for(unsigned b=(m-1)&m;b;b=(b-1)&m)
                if(sum[b]==sum[m^b]) return false;
        }
        for(unsigned m=0;m<=full;m+=2) {
            for(int i=0;i<k;++i) v[i]=(m&(1U<<i))?-a[i]:a[i];
            if(good(v,k)) return true;
        }
        return false;
    })) fail("admissible subset in upper witness");
    return 2*static_cast<int>(p.size())+1;
}

// 追加点 x を含む 6 個だけが新しい。許容な 6 個が一度でもできたら、
// その後に元を足しても消えないのでその枝は除ける。
bool allowed(const List& a,int x) {
    int t[6];
    t[5]=x;
    return !some(a,5,t,[&]{return good(t,6);});
}

bool reaches29(List& a,const List& choices,size_t i) {
    if(a.size()>=29) return true;
    for(;a.size()+choices.size()-i>=29;++i) {
        if(!allowed(a,choices[i])) continue;
        a.push_back(choices[i]);
        if(reaches29(a,choices,i+1)) return true;
        a.pop_back();
    }
    return false;
}

// 残った正の 15 個は全て一本の原始生成元 P の正整数倍 mP であることを検査。
// P 中の許容な 5 個 U に対し、ほかの任意の元 x を mU に加えると違反。
// 等式で x が両辺にあれば消去でき、残りの片側だけ空は正値性で不可能。
// 両側にない場合も許容性に反する。従って x は mU の係数 0,±1 の和。
// よって m は 29 個全てを割り、正規化により m=1。さらに |x|<=sum(U)。
// これは各 P から導いた範囲であり、仮想反例の元の大きさには制限を置かない。
void rejectExtensions(const Cone& c) {
    if(c.size()!=1) fail("unresolved cone");
    List p(c.front().x+1,c.front().x+16);
    sort(p.begin(),p.end());
    if(p.front()<1 || p.back()>bound || adjacent_find(p.begin(),p.end())!=p.end())
        fail("invalid positive tuple");
    int t[6], limit=bound+1;
    if(some(p,6,t,[&]{return good(t,6);})) fail("unexpected positive six");
    some(p,5,t,[&]{
        if(good(t,5)) limit=min(limit,accumulate(t,t+5,0));
        return false;
    });
    if(limit>bound) fail("no verified extension bound");
    List choices;
    for(int x=-limit;x<=limit;++x)
        if(x && !binary_search(p.begin(),p.end(),x) && allowed(p,x))
            choices.push_back(x);
    // 非零 29 個に届くには候補から 14 個必要。添字順の全ての選び方を
    // 調べ、残数不足か既に許容な 6 個が生じた枝だけを捨てる。
    if(reaches29(p,choices,0)) fail("29 nonzero points survive");
    cerr<<"  sum bound="<<limit<<" candidates="<<choices.size()<<" extensions to 29=0\n";
}

void exclude(Shape s,const char* label) {
    if(!run(s,Layer(1),label).empty()) fail("lower bound unproved");
}

void lower30() {
    // 反例の非零 29 個を絶対値の gcd で割り、全体反転も使って正の 15 個を
    // 選ぶ。全体には奇数がある。正の偶数から許容な 5 個を取れるなら、その
    // 奇数（負でもよい）を足せる。等和なら両辺で奇数の有無が一致し、除くと
    // 正値性により両辺が空か、許容性により項数が等しい。従って偶数 5 個の
    // 各組は不許容。正の 10 個の補題により正の偶数は高々 9 個。
    // 次の検査で正の奇数も高々 8 個。よって (偶,奇)=(8,7),(7,8),(9,6)。
    exclude({9,9,6,511U},"nine odds");
    for(int evens:{8,7,9}) {
        bool oddFirst=evens==7;
        int first=oddFirst?8:evens;
        unsigned low=(1U<<first)-1;
        const char* label=oddFirst?"O8":(evens==8?"E8":"E9");
        Layer layer=run({first,first,oddFirst?6:5,oddFirst?low:0U},Layer(1),label);
        // 第一群に偶数を置けば、その内部の 6 個は既に違反する 5 個を含む。
        // 奇数から始めるときは偶数だけの 5 個の条件を省いても必要条件のまま。
        for(int n=first+1;n<=15;++n) {
            unsigned odd=oddFirst ? low : (((1U<<n)-1)^low);
            layer=run({n,first,6,odd},layer,label);
        }
        for(const auto& c:layer) rejectExtensions(c);
    }
}

void solve() {
    const auto start=chrono::steady_clock::now();
    // 許容性は部分集合に遺伝し、母集合から小さい母集合を取れるので h は非減少。
    // 左端の下界と右端の上界を独立に反映し、一致しない項があれば出力しない。
    int lo[44]{},hi[44]{};
    fill_n(hi,44,44);
    auto lower=[&](int n,int k){for(int i=n;i<=43;++i) lo[i]=max(lo[i],k);};
    auto atMost=[&](int n,int k){for(int i=1;i<=n;++i) hi[i]=min(hi[i],k);};

    // 単元集合は許容。3 個には非零の 2 個があり、x,y,x+y は相異なる。
    lower(1,1);
    lower(3,2);
    // 非零 3 個の違反は共通項を消すと対 {x,-x}、または 2 個の和が第 3 の元。
    // 非零 5 個を全体反転も使い正が 3 個以上とする。正が 4 個以上なら小さい
    // 2 個の和と異なる大きい元を選べる。正が a<b<c のみなら c=a+b の場合
    // を考えればよい。各負数 -t が a,b とも b,c とも違反するには
    // t∈{a,b,b-a}∩{b,c,c-b}={a,b}。負数は -a,-b だが {c,-a,-b} は
    // 許容（総和 0 だけでは違反しない）。6 個から非零 5 個を取ればよい。
    lower(6,3);
    exclude({6,6,4,0},"six positives");
    lower(12,4);
    exclude({10,10,5,0},"ten positives");
    lower(20,5);
    lower30();
    lower(30,6);

    atMost(2,1); // {0,1} の全体は {1} と {0,1} により不許容。
    atMost(upper({1,2},3),2);
    atMost(upper({1,2,3,4,5},4),3);
    atMost(upper({1,2,3,4,5,6,7,8,10},5),4);
    atMost(upper({1,2,3,4,5,6,7,8,9,10,12,15,16,18},6),5);
    atMost(upper({1,2,3,4,5,6,7,8,9,10,11,12,14,15,16,18,20,24,27,28,30},7),6);
    for(int i=1;i<=43;++i) if(lo[i]!=hi[i]) fail("bounds differ");
    cerr<<"h(1..43) verified in "
        <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" s\n";
    for(int i=1;i<=43;++i) cout<<(i==1?"":", ")<<lo[i];
    cout<<endl;
}
} // namespace

int main() {
    solve();
    return std::cout ? 0 : 1;
}
