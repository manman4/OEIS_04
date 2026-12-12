/*
 * A403580 (Erdos Problem 792). a(n) is the largest k such that every
 * n-element set of integers contains a sum-free subset of size k.
 * A subset S is sum-free if x + y = z has no solution in S, including
 * solutions with x = y. The ambient set may contain zero. Any subset
 * containing zero violates the condition because 0 + 0 = 0.
 *
 * clang++ -O3 -std=c++17 -pthread -Wall -Wextra -Wpedantic -Wconversion \
 *   -Wshadow -Werror 403580_01.cpp -o 403580_01
 *
 * ./403580_01 [N] [--start N0] [--threads T] [--seconds S] [--bounds-only]
 * Defaults: N=21, N0=1, T=8, S=30 seconds per term. S=0 disables the limit.
 * N <= 1,000,000 for bounds. Exact search is attempted only for n <= 31.
 * The time limit is checked periodically inside the search and is soft.
 * stdout gives "n value" or "lo <= a(n) <= hi". stderr reports search time,
 * node rate, time per 100 million further nodes at that rate, and the time
 * remaining in the chosen budget. Total node count is unknown in advance.
 * Exit 0 if all requested terms are exact, 3 if any interval remains, or 2
 * on error. No input data file, output file, or checkpoint is required.
 *
 * Bounds. Write F(m) for the guarantee on m distinct nonzero integers.
 * Since zero can be adjoined without affecting the maximum, a(n)=F(n-1).
 * Removing one element also gives 0 <= a(n+1)-a(n) <= 1.
 * F(0)=0 and F(1)=F(2)=1. For m>=3, the signed bound is
 * F(m) >= ceil((m+2)/3). Bourgain proved the positive-integer version
 * (Israel J. Math. 97 (1997), 71-92, Proposition 1.3,
 * https://doi.org/10.1007/BF02774027). The signed proof adapts the
 * middle-third argument of Shakan (arXiv:2207.14210v1, Sections 2-4,
 * https://arxiv.org/abs/2207.14210), counting absolute values with
 * multiplicity so that both members of an opposite pair are counted.
 * In particular, a(n) >= ceil((n+1)/3) for n>=4.
 *
 * The stronger bound F(m)>=6 for m>=13 uses a separately verified lemma:
 * any 13 distinct nonzero reals contain a sum-free 6-subset. A hypothetical
 * counterexample would have a Schur relation in each of its 1716 six-element
 * subsets. In the proof, the sign and opposite-pair cases give Boolean
 * constraints on these relations. Rational certificates justify additional
 * clauses, and checked LRAT proofs rule out satisfying assignments.
 * For an independent computational report of F(13)=6, see
 * https://www.erdosproblemaday.com/day/792-f13-equals-6
 * The implementation applies both lower bounds directly.
 * Upper bounds combine pairwise disjoint dilates of explicit blocks.
 * A sum-free subset meets each block in at most that block's capacity,
 * which is computed here by exact subset search. Extra elements can be
 * deleted. The 28-element block is from M. Lewko, J. Integer Seq. 13
 * (2010), Article 10.8.3. The other blocks are given explicitly below.
 *
 * Exact decision. Adapted from the parallel Schur-relation search written
 * for Problem 792. To refute F(m) >= k, find m distinct nonzero integers
 * with no sum-free k-subset. A k-subset free of all imposed relations
 * must have some new x_i+x_j=x_t in a refutation. Branch over all such
 * equations, using first-occurrence labels for independent unused
 * variables. All permutations of a delegated branch's fresh labels are
 * covered by that branch and may be excluded in later siblings. Workers
 * copy the exclusions on assignment and have task-local caches. Reading
 * delegated searches at their assignment positions gives the same
 * exhaustive order of logical cases. Queue exhaustion and no running
 * workers are both required to raise the lower bound.
 *
 * When active coordinates have fixed ratios, each extra value must
 * destroy every free (k-1)-subset of the active values. It must be a sum
 * (including a double), difference, or half in each such subset, giving
 * a finite intersection after doubling the active coordinates. If no
 * such subset exists, continue the ordinary relation search. A concrete
 * upper-bound example is checked again against its actual integer sums.
 *
 * Arithmetic. With h independent equation rows, the minors used by
 * fraction-free elimination are bounded by 2^h: decompose each equation
 * row as (e_i-e_t)+e_j, and each resulting unit/incidence minor is 0 or
 * +/-1. At m<=30 the elimination numerator is bounded by 2^60.
 * Witness specialization uses at most 30 coefficients each of magnitude
 * <= 2^29 and substitution integers <= 465. Fixed-ratio coordinates
 * and candidates are bounded by 2^30, since at least one label is fresh.
 * Thus candidate sums and witness sums also fit signed 64 bits.
 * Bit indices are <32 and forced subsets have at most 30 elements.
 * Bound-only DP uses indices <=1,000,000 and bounds <=n-1.
 */
#include <algorithm>
#include <array>
#include <atomic>
#include <charconv>
#include <chrono>
#include <condition_variable>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <exception>
#include <limits>
#include <mutex>
#include <numeric>
#include <optional>
#include <stdexcept>
#include <string_view>
#include <thread>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {
constexpr unsigned cap = 30;
using Int = std::int64_t;
using Mask = std::uint32_t;
using Row = std::array<Int,cap>;
using Matrix = std::array<Row,cap>;
struct Eq { unsigned i,j,t; };
unsigned m, k;
using Clock=std::chrono::steady_clock;

constexpr Mask bit(unsigned i) { return Mask{1} << i; }
unsigned first(Mask b) { return static_cast<unsigned>(__builtin_ctz(b)); }
unsigned count(Mask b) { return static_cast<unsigned>(__builtin_popcount(b)); }

// A child covers all renamings of its fresh labels. Exclude these from
// later siblings, including when that child is delegated to another worker.
struct Ban {
    Eq eq;
    unsigned active;
};
using Table = std::array<std::array<Mask,cap>,cap>;
thread_local Table forbidden{};
thread_local std::vector<Ban> bans;
// Keep the elimination matrices off the smaller stacks of worker threads.
thread_local std::vector<Matrix> scratch;

struct Task {
    Matrix x;
    unsigned dimension;
    Int scale;
    unsigned active;
    Table exclusions;
};

// The queue and active counter are changed under the same lock. Only an
// empty queue with no running tasks certifies exhaustion.
struct Scheduler {
    std::mutex mutex;
    std::condition_variable changed;
    std::deque<Task> queue;
    unsigned active=0;
    unsigned threads=1;
    std::atomic<bool> full{false};
    std::atomic<bool> stop{false};
    std::exception_ptr error;
    std::optional<Row> result;
    std::uint64_t nodes=0;
    std::uint64_t completed=0;
    Clock::time_point begin,next_report,deadline;
    bool timed_out=false;

    void reset(unsigned thread_count,Clock::time_point limit) {
        queue.clear();
        active=0;
        threads=thread_count;
        full=false;
        stop=false;
        error=nullptr;
        result.reset();
        nodes=0;
        completed=0;
        timed_out=false;
        begin=Clock::now();
        next_report=begin+std::chrono::seconds(5);
        deadline=limit;
    }

    void cancel_if_due() {
        if (deadline==Clock::time_point::max() || Clock::now()<deadline) return;
        std::lock_guard<std::mutex> lock(mutex);
        timed_out=true;
        stop=true;
        changed.notify_all();
    }

    bool split(const Matrix &x,unsigned d,Int scale,unsigned s) {
        if (threads==1 || d<4 || full.load(std::memory_order_relaxed)) return false;
        {
            std::lock_guard<std::mutex> lock(mutex);
            if (queue.size()>=threads*4) return false;
            queue.push_back({x,d,scale,s,forbidden});
            full.store(queue.size()>=threads*4,std::memory_order_relaxed);
        }
        changed.notify_one();
        return true;
    }

    bool take(Task &task) {
        std::unique_lock<std::mutex> lock(mutex);
        changed.wait(lock,[this]{return stop || !queue.empty() || active==0;});
        if (stop || queue.empty()) return false;
        task=std::move(queue.front());
        queue.pop_front();
        full.store(false,std::memory_order_relaxed);
        ++active;
        return true;
    }

    void finish() {
        std::lock_guard<std::mutex> lock(mutex);
        --active;
        if (completed==std::numeric_limits<std::uint64_t>::max())
            throw std::overflow_error("completed work count");
        ++completed;
        if (active==0 && queue.empty()) changed.notify_all();
    }

    void found(const Row &values) {
        std::lock_guard<std::mutex> lock(mutex);
        if (!result) result=values;
        stop=true;
        changed.notify_all();
    }

    void fail(std::exception_ptr e) {
        std::lock_guard<std::mutex> lock(mutex);
        if (!error) error=e;
        stop=true;
        changed.notify_all();
    }

    void report(unsigned delta) {
        std::lock_guard<std::mutex> lock(mutex);
        if (nodes>std::numeric_limits<std::uint64_t>::max()-delta)
            throw std::overflow_error("node count");
        nodes+=delta;
        const auto now=Clock::now();
        if (now<next_report) return;
        const double elapsed=std::chrono::duration<double>(now-begin).count();
        const double rate=static_cast<double>(nodes)/elapsed;
        std::fprintf(stderr,"n=%u k=%u elapsed=%.1fs nodes=%llu rate=%.0f/s "
                     "active=%u queued=%zu completed=%llu",
                     m+1,k,elapsed,static_cast<unsigned long long>(nodes),rate,
                     active,queue.size(),static_cast<unsigned long long>(completed));
        if (rate>0) std::fprintf(stderr," next_100M_at_rate=%.1fs",1e8/rate);
        if (deadline!=Clock::time_point::max())
            std::fprintf(stderr," budget_left=%.1fs",
                         std::max(0.0,std::chrono::duration<double>(deadline-now).count()));
        std::fputc('\n',stderr);
        next_report=now+std::chrono::seconds(5);
    }
};
Scheduler scheduler;
thread_local unsigned pending=0;
struct Cancelled {};

void count_node() {
    if (scheduler.stop.load(std::memory_order_relaxed)) throw Cancelled{};
    ++pending;
    if (pending % 1024==0) {
        scheduler.cancel_if_due();
        if (scheduler.stop.load(std::memory_order_relaxed)) throw Cancelled{};
        if (pending==16384) {
            scheduler.report(pending);
            pending=0;
        }
    }
}


void update_orbit(Ban ban,bool remove) {
    const auto [i,j,t]=ban.eq;
    const unsigned s=ban.active;
    // Previously banned orbits are invariant under permutations of
    // [s,m), so a new orbit is disjoint from all of them.
    const Mask mask=t<s ? bit(t) : (bit(m)-bit(s));
    for(unsigned a=i;a<(i<s?i+1:m);++a) {
        const unsigned begin=i==j ? a : std::max(a+1,j);
        const unsigned end=i==j ? a+1 : (j<s?j+1:m);
        for(unsigned b=begin;b<end;++b) {
            const Mask targets=mask & ~(bit(a)|bit(b));
            if(remove) forbidden[a][b]&=~targets;
            else forbidden[a][b]|=targets;
        }
    }
}

bool holds(const Matrix &x, Eq e, unsigned d) {
    for (unsigned i=0; i<d; ++i)
        if (x[e.i][i]+x[e.j][i]!=x[e.t][i]) return false;
    return true;
}

// Find the largest free subset of active indices, stopping at size k.
// The remaining indices are untouched, independent variables.
struct FreeSet {
    Mask pair[cap]{}, triple[cap][cap]{}, best=0;
    unsigned target=k;
    Mask banned(Mask used,unsigned a) const {
        Mask mask=pair[a];
        for(Mask t=used;t;t&=t-1) mask |= triple[first(t)][a];
        return mask;
    }
    void record(unsigned i,unsigned j,unsigned t) {
        const Mask support=bit(i)|bit(j)|bit(t);
        const unsigned a=first(support);
        const Mask rest=support^bit(a);
        if(i==j) pair[a] |= rest;
        else {
            const unsigned b=first(rest);
            triple[a][b] |= rest^bit(b);
        }
    }
    void visit(Mask avail, Mask used) {
        if (count(used)>count(best)) best=used;
        while (count(best)<target && count(used)+count(avail)>count(best)) {
            const unsigned a=first(avail);
            avail ^= bit(a);
            visit(avail & ~banned(used,a),used|bit(a));
        }
    }
    Mask choose(const Matrix &x, unsigned s, unsigned d, bool ready) {
        if(!ready) {
            for(unsigned i=0;i<s;++i) for(unsigned j=i;j<s;++j)
                for(unsigned t=0;t<s;++t)
                    if(t!=i && t!=j && holds(x,{i,j,t},d)) record(i,j,t);
        }
        visit(bit(s)-1,0);
        for(unsigned i=s;i<m && count(best)<target;++i) best|=bit(i);
        return best;
    }
};

// Substitute small integers for the remaining variables. At coordinate j
// avoid all zeroes/collisions whose last differing coordinate is j.
void witness(const Matrix &x,unsigned d) {
    Row y{};
    for(unsigned j=0;j<d;++j) {
        Int v=0;
        for(;;++v) {
            bool ok=true;
            for(unsigned i=0;i<m && ok;++i) for(unsigned h=0;h<=i;++h) {
                const Int a=x[i][j]-(h==i?0:x[h][j]);
                if(a && y[i]+v*a==(h==i?0:y[h])) { ok=false; break; }
            }
            if(ok) break;
            if(v>=465) throw std::logic_error("specialization");
        }
        for(unsigned i=0;i<m;++i) y[i]+=v*x[i][j];
    }
    scheduler.found(y);
}

// Invertible rescalings of the free coordinates and permutations of the
// labels do not affect existence. Equal keys suffice; no hash-only pruning.
// Earlier siblings cover excluded cases. Cache entries are reused only
// later in the same task, never across independent tasks.
using Key=std::vector<int>;
struct Hash {
    std::size_t operator()(const Key &v) const {
        std::uint64_t h=0;
        for (int z:v)
            h=(h*1000003U+static_cast<std::uint32_t>(z)) & 0xffffffffU;
        return static_cast<std::size_t>(h);
    }
};
thread_local std::unordered_set<Key,Hash> dead;
Key key_for(const Matrix &x,unsigned s,unsigned d) {
    const unsigned r=d-(m-s);
    Key key{static_cast<int>(s),static_cast<int>(r)};
    // Pivot swaps can move the active coordinates anywhere. Ignore columns
    // supported only on unused labels. Reorder by their sorted projections.
    using Col=std::pair<std::vector<int>,unsigned>;
    std::vector<Col> cols;
    Row scale{};
    for(unsigned j=0;j<d;++j) {
        Int g=0;
        for(unsigned i=0;i<s;++i) g=std::gcd(g,x[i][j]);
        if(!g) continue;
        std::vector<int> v;
        for(unsigned i=0;i<s;++i) v.push_back(static_cast<int>(x[i][j]/g));
        std::sort(v.begin(),v.end());
        std::vector<int> neg;
        for(auto it=v.rbegin();it!=v.rend();++it) neg.push_back(-*it);
        if(neg<v) { v.swap(neg); g=-g; }
        scale[j]=g;
        cols.emplace_back(std::move(v),j);
    }
    if(cols.size()!=r) throw std::logic_error("inactive columns");
    std::sort(cols.begin(),cols.end());
    std::array<unsigned,cap> order{};
    std::iota(order.begin(),order.end(),0U);
    std::sort(order.begin(),order.begin()+s,[&](unsigned a,unsigned b) {
        for(const auto &col:cols) {
            const auto j=col.second;
            if(x[a][j]!=x[b][j]) return scale[j]>0 ? x[a][j]<x[b][j] : x[a][j]>x[b][j];
        }
        return false;
    });
    for(unsigned i=0;i<s;++i) for(const auto &col:cols)
        key.push_back(static_cast<int>(x[order[i]][col.second]/scale[col.second]));
    return key;
}

// Once the active labels have fixed ratios and contain a free (k-1)-set,
// every remaining element must destroy that set. All its possible values
// are sums, differences, or halves, including sums with repeated addends.
// Multiplying the active coordinates by two makes all candidates integral.
struct Completion {
    Row values{};
    std::vector<Int> pool;

    // Since the unused labels are interchangeable, z may be assigned s.
    bool blocked(Int z, unsigned s) const {
        if (!z) return true;
        for (unsigned i=0;i<s;++i) {
            if (values[i]==z) return true;
            if (values[i]==2*z && (forbidden[s][s]&bit(i))) return true;
            for (unsigned j=0;j<s;++j) {
                if (values[i]+z==values[j] && (forbidden[i][s]&bit(j))) return true;
                if (i<=j && values[i]+values[j]==z && (forbidden[i][j]&bit(s))) return true;
            }
        }
        return false;
    }

    // Test whether a free k-set would appear after appending z. Until
    // now no such set existed, so it must use z. Reduce each triple
    // involving z to a forbidden pair among the previous indices.
    bool creates_free_set(const FreeSet &edges,unsigned s,Int z) const {
        FreeSet check=edges;
        check.best=0;
        Mask avail=bit(s)-1;
        for (unsigned i=0;i<s;++i) {
            if (values[i]==2*z || 2*values[i]==z) avail &= ~bit(i);
            for (unsigned j=i+1;j<s;++j)
                if (values[i]+values[j]==z || values[i]+z==values[j] ||
                    values[j]+z==values[i]) check.pair[i]|=bit(j);
        }
        check.visit(avail,bit(s));
        return count(check.best)>=k;
    }

    bool extend(const FreeSet &edges,unsigned s,std::size_t at) {
        if (s==m) {
            scheduler.found(values);
            return true;
        }
        for (;pool.size()-at>=m-s;++at) {
            count_node();
            const Int z=pool[at];
            if (blocked(z,s) || creates_free_set(edges,s,z)) continue;
            values[s]=z;
            FreeSet next=edges;
            for (unsigned i=0;i<s;++i) {
                if (values[i]==2*z || 2*values[i]==z) next.pair[i]|=bit(s);
                for (unsigned j=i+1;j<s;++j)
                    if (values[i]+values[j]==z || values[i]+z==values[j] ||
                        values[j]+z==values[i]) next.triple[i][j]|=bit(s);
            }
            if (extend(next,s+1,at+1)) return true;
        }
        return false;
    }

    // Intersect the candidates from all free (k-1)-sets before branching.
    bool intersect(Mask used,unsigned s) {
        if (pool.empty()) {
            for (Mask a=used;a;a&=a-1) {
                const Int u=values[first(a)];
                pool.push_back(u/2);
                for (Mask b=used;b;b&=b-1) {
                    const Int v=values[first(b)];
                    pool.push_back(u+v);
                    if (u!=v) pool.push_back(u-v);
                }
            }
            std::sort(pool.begin(),pool.end());
            pool.erase(std::unique(pool.begin(),pool.end()),pool.end());
            pool.erase(std::remove_if(pool.begin(),pool.end(),
                       [&](Int z){return blocked(z,s);}),pool.end());
        } else {
            auto misses=[&](Int z) {
                for (Mask a=used;a;a&=a-1) {
                    const Int u=values[first(a)];
                    if (u==2*z) return false;
                    for (Mask b=used;b;b&=b-1) {
                        const Int v=values[first(b)];
                        if (u+v==z || u-v==z) return false;
                    }
                }
                return true;
            };
            pool.erase(std::remove_if(pool.begin(),pool.end(),misses),pool.end());
        }
        return pool.size()>=m-s;
    }

    bool scan(const FreeSet &edges,Mask avail,Mask used,unsigned need,unsigned s) {
        // Any available later index extends used to a free k-set.
        // An empty pool terminates this scan immediately since s<m.
        if (!need) return !avail && intersect(used,s);
        while (count(avail)>=need) {
            const unsigned j=first(avail);
            avail^=bit(j);
            if (!scan(edges,avail & ~edges.banned(used,j),used|bit(j),need-1,s))
                return false;
        }
        return true;
    }
};

bool search(const Matrix &x,unsigned d,Int scale,unsigned s) {
    count_node();
    for(unsigned i=0;i<s;++i) for(unsigned j=i;j<s;++j)
        for(Mask targets=forbidden[i][j] & (bit(s)-1);targets;targets&=targets-1)
            if(holds(x,{i,j,first(targets)},d)) return false;
    FreeSet f;
    const unsigned rank=d-(m-s);
    // Exactly m-s independent columns are private to unused labels.
    // With one remaining active column, ratios cannot change further.
    const bool fixed=rank==1 && s>=k-1 && s<m;
    if (fixed) {
        Completion state;
        unsigned j=0;
        while(j<d && !x[0][j]) ++j;
        if(j==d) throw std::logic_error("zero row");
        for(unsigned i=0;i<s;++i) state.values[i]=2*x[i][j];
        for(unsigned i=0;i<s;++i) for(unsigned h=i;h<s;++h)
            for(unsigned t=0;t<s;++t)
                if(state.values[i]+state.values[h]==state.values[t]) f.record(i,h,t);
        if (!state.scan(f,bit(s)-1,0,k-1,s)) return false;
        if (!state.pool.empty()) return state.extend(f,s,0);
    }
    Key key;
    if(s && rank<=5) {
        key=key_for(x,s,d);
        if(dead.find(key)!=dead.end()) return false;
    }
    Mask chosen=f.choose(x,s,d,fixed);
    if(count(chosen)<k) { witness(x,d); return true; }
    if(d==1) return false;
    const auto saved=bans.size();
    // For the k selected indices some equation must hold. Untouched
    // labels in that equation can be renamed s,s+1,... in encounter order.
    for(Mask a=chosen;a;a&=a-1) for(Mask b=a;b;b&=b-1)
        for(Mask c=chosen & ~(bit(first(a))|bit(first(b)));c;c&=c-1) {
            const Eq e{first(a),first(b),first(c)};
            unsigned next=s;
            bool canonical=true;
            for(unsigned z:{e.i,e.j,e.t}) {
                if(z>next) canonical=false;
                if(z==next) ++next;
            }
            if(!canonical || (forbidden[e.i][e.j]&bit(e.t))) continue;
            Row r{};
            unsigned p=d;
            for(unsigned j=0;j<d;++j) {
                r[j]=x[e.i][j]+x[e.j][j]-x[e.t][j];
                if(r[j]) p=j;
            }
            if(p==d) throw std::logic_error("subset not free");
            // Fraction-free elimination. Entries are signed minors
            // of order m-d+1, bounded by 2^(m-d+1) (see header).
            Matrix &y=scratch[d-1];
            bool valid=true;
            for(unsigned i=0;i<m && valid;++i) {
                bool nonzero=false;
                for(unsigned j=0;j<d-1;++j) {
                    const unsigned q=(j==p?d-1:j);
                    const Int num=r[p]*x[i][q]-x[i][p]*r[q];
                    if(num%scale) throw std::logic_error("inexact division");
                    y[i][j]=num/scale;
                    nonzero |= y[i][j]!=0;
                }
                valid=nonzero;
                for(unsigned h=0;h<i && valid;++h)
                    valid=!std::equal(y[i].begin(),y[i].begin()+(d-1),y[h].begin());
            }
            if(!valid) continue;
            // Copy the child before banning its orbit in later siblings.
            if (!scheduler.split(y,d-1,r[p],next) && search(y,d-1,r[p],next))
                return true;
            bans.push_back({e,s});
            update_orbit(bans.back(),false);
        }
    while(bans.size()>saved) {
        update_orbit(bans.back(),true);
        bans.pop_back();
    }
    if(!key.empty() && dead.size()<150000/scheduler.threads) dead.insert(std::move(key));
    return false;
}

// Each task starts with its own inherited exclusions and an empty cache.
// Within a task a delegated child precedes all later siblings in logical
// DFS order, irrespective of the wall-clock order in which workers finish.
void worker() {
    try {
        pending=0;
        scratch.resize(m);
        Task task{};
        while (scheduler.take(task)) {
            forbidden=task.exclusions;
            bans.clear();
            dead.clear();
            if (search(task.x,task.dimension,task.scale,task.active)) break;
            scheduler.finish();
        }
    } catch (const Cancelled &) {
        // Include this worker's last partial batch in the node total.
    } catch (...) {
        scheduler.fail(std::current_exception());
        return;
    }
    try {
        scheduler.report(pending);
    } catch (...) {
        scheduler.fail(std::current_exception());
    }
}

enum class Decision { witness, exhausted, unknown };

bool has_free_values(const Int *values,unsigned size,unsigned target);

Decision run_search(unsigned threads,Clock::time_point deadline) {
    scheduler.reset(threads,deadline);
    Task root{{},m,1,0,{}};
    for(unsigned i=0;i<m;++i) root.x[i][i]=1;
    scheduler.queue.push_back(std::move(root));
    std::vector<std::thread> workers;
    workers.reserve(scheduler.threads-1);
    try {
        for (unsigned i=1;i<scheduler.threads;++i) workers.emplace_back(worker);
        worker();
    } catch (...) {
        scheduler.fail(std::current_exception());
    }
    for (auto &thread:workers) thread.join();
    if (scheduler.error) std::rethrow_exception(scheduler.error);
    std::fprintf(stderr,"n=%u k=%u elapsed=%.2fs nodes=%llu\n",m+1,k,
                 std::chrono::duration<double>(Clock::now()-scheduler.begin).count(),
                 static_cast<unsigned long long>(scheduler.nodes));
    if (scheduler.result) {
        if (has_free_values(scheduler.result->data(),m,k))
            throw std::logic_error("invalid upper-bound witness");
        std::fprintf(stderr,"n=%u verified upper-bound set: {0",m+1);
        for (unsigned i=0;i<m;++i)
            std::fprintf(stderr,", %lld",static_cast<long long>((*scheduler.result)[i]));
        std::fputs("}\n",stderr);
        return Decision::witness;
    }
    if (scheduler.timed_out) {
        std::fprintf(stderr,"n=%u search budget reached\n",m+1);
        return Decision::unknown;
    }
    if (scheduler.active || !scheduler.queue.empty())
        throw std::logic_error("incomplete search");
    return Decision::exhausted;
}

unsigned parse_number(std::string_view input,unsigned min,unsigned max) {
    unsigned value=0;
    const auto parsed=std::from_chars(input.data(),input.data()+input.size(),value);
    if (parsed.ec!=std::errc{} || parsed.ptr!=input.data()+input.size() ||
        value<min || value>max)
        throw std::invalid_argument("integer argument out of range or malformed");
    return value;
}

bool has_free_values(const Int *values,unsigned size,unsigned target) {
    FreeSet subsets;
    subsets.target=target;
    for (unsigned i=0;i<size;++i) {
        if (!values[i]) throw std::logic_error("zero in nonzero set");
        for (unsigned j=i+1;j<size;++j)
            if (values[j]==values[i]) throw std::logic_error("duplicate in set");
        for (unsigned j=i;j<size;++j)
            for (unsigned t=0;t<size;++t)
                if (values[i]+values[j]==values[t]) subsets.record(i,j,t);
    }
    subsets.visit(bit(size)-1,0);
    return count(subsets.best)>=target;
}

unsigned block_capacity(const std::vector<Int> &values) {
    const auto size=static_cast<unsigned>(values.size());
    unsigned lo=0,hi=size+1;
    while (hi-lo>1) {
        const unsigned mid=(lo+hi)/2;
        if (has_free_values(values.data(),size,mid)) lo=mid;
        else hi=mid;
    }
    return lo;
}

struct Interval { unsigned lo,hi; };
std::vector<Interval> proven_bounds(unsigned last) {
    const std::array<std::vector<Int>,5> blocks{{
        {1}, {1,2}, {2,3,4,5,6,8,10}, {1,2,3,4,5,6,8,9,10,18},
        {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,22,24,25,26,27,30,34,50,54}
    }};
    std::vector<std::pair<unsigned,unsigned>> choices;
    for (const auto &block:blocks) {
        const auto size=static_cast<unsigned>(block.size());
        if (size<=std::max(10U,last)) choices.emplace_back(size,block_capacity(block));
    }
    std::vector<Interval> bounds(last+1,{0,0});
    for (unsigned n=2;n<=last;++n) {
        const unsigned nonzero=n-1;
        const unsigned baseline=nonzero<3 ? 1 : (nonzero+4)/3;
        auto &b=bounds[n];
        // Apply the 13-element lemma by restricting to 13 nonzero elements.
        b.lo=std::max(baseline,nonzero>=13 ? 6U : 0U);
        b.hi=nonzero;
        for (const auto &[size,cost]:choices) {
            const unsigned before=nonzero-std::min(size,nonzero);
            b.hi=std::min(b.hi,bounds[before+1].hi+cost);
        }
        if (b.lo>b.hi) throw std::logic_error("inconsistent proven bounds");
    }
    return bounds;
}

struct Options {
    unsigned last=21;
    unsigned first=1;
    unsigned threads=8;
    unsigned seconds=30;
    bool bounds_only=false;
};
Options parse_options(int argc,char **argv) {
    Options o;
    int pos=1;
    if (pos<argc && std::string_view(argv[pos]).substr(0,2)!="--")
        o.last=parse_number(argv[pos++],1,1000000);
    while (pos<argc) {
        const std::string_view arg=argv[pos++];
        if (arg=="--bounds-only") o.bounds_only=true;
        else {
            if (pos==argc) throw std::invalid_argument("missing option value");
            if (arg=="--start") o.first=parse_number(argv[pos++],1,o.last);
            else if (arg=="--threads") o.threads=parse_number(argv[pos++],1,64);
            else if (arg=="--seconds") o.seconds=parse_number(argv[pos++],0,604800);
            else throw std::invalid_argument("unknown option");
        }
    }
    if (o.first>o.last) throw std::invalid_argument("start exceeds end");
    return o;
}

int run(const Options &o) {
    const auto bounds=proven_bounds(o.last);
    Interval previous{0,0};
    bool unresolved=false;
    for (unsigned n=1;n<=o.last;++n) {
        auto [lo,hi]=bounds[n];
        lo=std::max(lo,previous.lo);
        hi=std::min(hi,previous.hi+1);
        if (lo>hi) throw std::logic_error("inconsistent propagated bounds");
        if (n>=o.first && lo<hi && n<=cap+1 && !o.bounds_only) {
            const auto begin=Clock::now();
            const auto deadline=o.seconds ? begin+std::chrono::seconds(o.seconds)
                                          : Clock::time_point::max();
            while (lo<hi) {
                if (Clock::now()>=deadline) break;
                m=n-1;
                k=(lo+hi+1)/2;
                std::fprintf(stderr,"n=%u searching whether a(n)<%u with %u threads",
                             n,k,o.threads);
                if (o.seconds) std::fprintf(stderr,", %us budget for this term",o.seconds);
                std::fputs("; full-search ETA unknown\n",stderr);
                const Decision decision=run_search(o.threads,deadline);
                if (decision==Decision::unknown) break;
                if (decision==Decision::witness) hi=k-1;
                else lo=k;
            }
        }
        previous={lo,hi};
        if (n<o.first) continue;
        if (lo==hi) std::printf("%u %u\n",n,lo);
        else {
            std::printf("%u <= a(%u) <= %u\n",lo,n,hi);
            unresolved=true;
        }
        if (std::fflush(stdout)!=0 || std::ferror(stdout)) throw std::runtime_error("write failed");
    }
    return unresolved ? 3 : 0;
}
}

int main(int argc,char **argv) {
    try {
        return run(parse_options(argc,argv));
    } catch (const std::exception &error) {
        std::fprintf(stderr,"%s\n"
                     "Usage: 403580_01 [N] [--start N0] [--threads T] "
                     "[--seconds S] [--bounds-only]\n",error.what());
        return 2;
    }
}
