// A404076: Number of 3-dimensional plasma partitions of 2*n+7.
// c++ -O3 -std=c++17 -pthread -Wall -Wextra -Wpedantic 404076_02.cpp -o 404076_02
// POSIX, C++17 with 128-bit integers. For N >= 100 the default is four
// workers; --single selects one. Newly saved b-file rows go to stdout.
// ./404076_02 [--single] [N]              Extend ./b404076_02.txt through N (default 100).
// ./404076_02 --no-bfile [--single] [N]   Print 0..N without accessing the b-file.

#include <algorithm>
#include <atomic>
#include <array>
#include <cerrno>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <future>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>
#include <fcntl.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

namespace {
// Range proof for 0 <= N <= 250. Increasing maxN requires new bounds.
// p(m) counts partitions, p2 and p3 count ordered pairs and triples by
// total area. All are nondecreasing. The following finite bounds can be
// reproduced by starting with f[0]=1 and other entries zero. For each
// color, for r=1..125, add f[k-r] to f[k] for k=r..125 in ascending order.
//
//  * Rectangles: p(125)=3163127352. In the face tables, an actual area m
//    needs 2m+4|p|+3(w+h)+1+i+j <= N (or more if increments i,j are
//    not both attained). If m >= 116 the enclosing sides must sum to
//    w+h+i+j >= 22, an impossibility. Thus even the factor of two
//    in each direction fits: 4*p(115)=4256577804 < 2^32.
//  * Each convolution of two faces with fixed extensions has total area
//    <=125. The degree fixes that area, since each winning increment
//    has been factored out. Even including 84 possible u values, weights
//    and the factor 3, 84*4*3*p2(125) = 84*12*101657649931466 < 2^64.
//    aggregate() checks its total multiplicity before multiplying by
//    32-bit entries, so the weighted sums there also fit in 64 bits.
//  * For the final counts, relax nesting of the interior layers and
//    the containment conditions on the three faces. The resulting upper
//    bound is sum U[v]*p3(k)*binomial(N-4v-2k+2,2) over 4v+2k<=N,
//    U[0]=1, U[v]=sum_{r=1..v} p(r)*U[v-r]. It is < 2^102 at N=250.
//    Even before division by 4, all nonnegative partial sums fit in
//    128 bits. No modular arithmetic or floating point is used.
//
// Rectangle indices use triangular numbers up to (K+1)*(K+2)/2,
// and polynomial degrees never exceed N. The face table has at most
// 3*K*(1+maxN/3)*(2+maxN/3)/2 entries per shape. Interior extents sum
// to at most floor((N+14)/9), and each is at least 1.
using Shape = std::vector<int>;  // nonincreasing positive row lengths
using Small = uint32_t;
using Word = uint64_t;
using Wide = __uint128_t;
using Poly = std::vector<Wide>;
constexpr int maxN = 250;
constexpr int K = maxN/2 + 1;
constexpr int side = (maxN+14)/9;
using Row = std::array<Small,K>;

std::string decimal(Wide n) {
    std::string s;
    do {
        s.push_back(static_cast<char>('0'+n%10));
        n /= 10;
    } while (n);
    return std::string(s.rbegin(),s.rend());
}

// Remove the six tips. A point with k positive coordinates in the closed
// octant costs 2^(k-1) in n, except the origin (free). The three positive
// coordinate planes have cost 2 per cell. Use q=t^2 for their polynomials.
//
// A nonempty interior projects onto three mandatory Ferrers diagrams.
// For one such diagram p, tabulate face extensions of exact additional
// width i and height j. D counts them by area beyond |p|+i+j. H requires
// exact width, weighting a height below its cap twice and equality once.
// B applies this rule in both directions. For each unassigned direction
// the actual increment in that direction is included in the q-degree.
struct Face {
    Shape p;
    int extra = 0, limit = 0;
    Face* trans = nullptr;
    std::vector<size_t> offsets;
    std::vector<Small> data;
    int length(int s) const { return (limit-3*s)/2+1; }
    Small* at(int i,int j,int type) {
        return data.data()+offsets[i+j]+(3*i+type)*length(i+j);
    }
    void allocate() {
        size_t size = 0;
        for (int s=0; 3*s<=limit; ++s) {
            offsets.push_back(size);
            size += 3*(s+1)*length(s);
        }
        data.resize(size);
    }
};

class Counter {
    const int N;
    Poly answer, weighted;
    std::map<Shape,Face> faces;
    std::vector<std::vector<std::vector<Face*>>> boxes;
    std::vector<Row> rectangles;
    const Small* rect(int w,int h) const {
        if (w<h) std::swap(w,h);
        return rectangles[w*(w+1)/2+h].data();
    }

    // Ordinary diagrams in a rectangle. Split on having a full first column.
    // Used directly for the empty interior and for one-row/column projections.
    void make_rectangles() {
        // Bounds can be capped at N/2 since a diagram of area m
        // has both extents <= m.
        const int size = N/2+1;
        rectangles.resize(size*(size+1)/2);
        for (int w=0; w<size; ++w) for (int h=0; h<=w; ++h) {
            Row& r = rectangles[w*(w+1)/2+h];
            if (!h) { r[0]=1; continue; }
            const Small* a = rect(w,h-1);
            const Small* b = rect(w-1,h);
            for (int i=0; i<=N/2; ++i)
                r[i] = a[i]+(i<h ? 0 : b[i-h]);
        }
    }

    void empty_interior() {
        // Here the three arbitrary face diagrams must fit the chosen axis
        // lengths. Permuting axes bijects counts for permuted length triples.
        for (int z=0; 3*z<=N; ++z)
            for (int y=z; 2*y+z<=N; ++y)
                for (int x=y; x+y+z<=N; ++x) {
                    int m=x+y+z, d=(N-m)/2;
                    const int w=std::min(x,N/2);
                    const Small *a=rect(y,z), *b=rect(w,z), *c=rect(w,y);
                    const int mult=x==z?1:(x==y || y==z?3:6);
                    Word pair[K]{};
                    for(int i=0;i<=std::min(d,y*z);++i)
                        for(int j=0;j<=std::min(d-i,x*z);++j)
                            pair[i+j]+=Word(a[i])*b[j];
                    for(int i=0;i<=std::min(d,(x+y)*z);++i)
                        for(int j=0;j<=std::min(d-i,x*y);++j)
                            answer[m+2*(i+j)]+=Wide(pair[i]*mult)*c[j];
                }
    }

    // After removing the first row and column of the extended face, its
    // remaining rectangle must contain p with its own first row/column
    // removed. Split by whether the longest remaining row fills the width.
    void fill(Face& f) {
        const int w=f.p.front(), h=static_cast<int>(f.p.size());
        Face *shorter=nullptr, *tail=nullptr;
        if(w>1 && h>1) {
            Shape s=f.p;
            s.erase(s.begin()+1);
            tail=&faces.at(s);
            if(w>f.p[1]) {
                s=f.p;
                --s[0];
                shorter=&faces.at(s);
            }
        }
        f.allocate();
        for(int s=0;3*s<=f.limit;++s) for(int i=0;i<=s;++i) {
            int j=s-i, len=f.length(s);
            Small *d=f.at(i,j,0), *horiz=f.at(i,j,1), *both=f.at(i,j,2);
            if(!tail) std::copy_n(rect(w-1+i,h-1+j),len,d);
            else {
                int shift=w+i-f.p[1];
                if(shift) std::copy_n(i?f.at(i-1,j,0):shorter->at(0,j,0),len,d);
                const Small* sub=tail->at(i,j,0);
                for(int k=shift;k<len;++k) d[k]+=sub[k-shift];
            }
            auto prefix=[len](Small* dst, const Small* cur, int inc,
                              const Small* prev, const Small* prevSum) {
                if (!inc) { std::copy_n(cur,len,dst); return; }
                std::copy_n(prevSum,len,dst);
                for(int k=inc-1;k<len;++k) dst[k]+=prev[k-inc+1];
                for(int k=inc;k<len;++k) dst[k]+=cur[k-inc];
            };
            prefix(horiz,d,j,j?f.at(i,j-1,0):nullptr,j?f.at(i,j-1,1):nullptr);
            prefix(both,horiz,i,i?f.at(i-1,j,1):nullptr,i?f.at(i-1,j,2):nullptr);
        }
    }

    // The cheapest interior with projection p is p at depth 1. Its
    // minimum cost including projections and axes is 6|p|+3(w+h)+1.
    // Each unit of extra extent requires an axis cell and a face cell.
    void add_shapes(Shape& p,int area) {
        for (int r=1; r<=(p.empty()?N:p.back()); ++r) {
            int w=p.empty()?r:p.front(), h=static_cast<int>(p.size())+1;
            int limit=N-6*(area+r)-3*(w+h)-1;
            if(limit<0) break;
            p.push_back(r);
            Face& f=faces[p];
            f.p=p;
            f.limit=limit;
            f.extra=area+r-w-h+1;
            boxes[w][h].push_back(&f);
            add_shapes(p,area+r);
            p.pop_back();
        }
    }
    void make_faces() {
        Shape p;
        add_shapes(p,0);
        // Both dependencies in fill() precede p lexicographically.
        // Shrinking p reduces its minimum cost; decreasing i or j saves
        // three units. Thus every source row has enough coefficients.
        for (auto& kv:faces) {
            Face& f=kv.second;
            Shape t(f.p.front());
            for(int r:f.p) for(int j=0;j<r;++j) ++t[j];
            f.trans=&faces.at(t);
            fill(f);
        }
        for(auto& row:boxes) for(auto& group:row)
            std::sort(group.begin(),group.end(),
                      [](Face* a,Face* b){return a->extra<b->extra;});
    }

    // After the three projections at x=1,y=1,z=1 are fixed, the optional
    // interior consists of nested diagrams at x>=2 with y,z>=2. Append
    // rows in order. Each partial stack (including the empty one) is one
    // completion; the row, previous layer and projections give all bounds.
    struct Inside {
        const Shape &a,&b,&c;
        int budget;
        Word count[K]{};
        int row[side][side];
        void visit(int x,int z,int n) {
            if (x>=static_cast<int>(a.size()) || z>=c[x] ||
                z>=static_cast<int>(b.size())) return;
            int width=std::min({a[x]-1,b[z]-1,budget-n});
            if (x>1) width=std::min(width,row[x-1][z]);
            if (z>1) width=std::min(width,row[x][z-1]);
            for(int w=1;w<=width;++w) {
                row[x][z]=w;
                if(++count[n+w]>UINT32_MAX) throw std::overflow_error("interior count");
                visit(x,z+1,n+w);
                visit(x+1,1,n+w);
                row[x][z]=0;
            }
        }
    };

    // Let x,y,z be the interior extents, all positive. Each projection
    // has area width+height-1+extra. For fixed A,C, first sum over all
    // choices of B and optional interior cells. In the degree of t the
    // baseline is 9*(x+y+z)-14+6*(A.extra+C.extra); each B.extra costs 6
    // and each optional cell costs 4, hence q-shift 3*B.extra+2*j.
    // A=(y,x), B=(y,z), C=(z,x), with x,y,z here denoting interior
    // extents. Their union on the first three layers has volume
    // |A|+|B|+|C|-x-y-z+1. All further interior cells cost 4.
    using PairRow=std::array<Word,2*K>;

    static int index(int v,int w) {return (v+w)*(v+w+1)/2+v;}
    void aggregate(Face& A,Face& C,int L, std::vector<PairRow>& sums) const {
        int y=A.p.front(),z=C.p.front();
        int top=L/3;
        for(int i=0;i<=index(top,0);++i) {
            std::fill_n(sums[i].data(),2*(L/2+1),Word(0));
        }
        // For fixed A,C, remove the first row and column of each of the
        // x slices. The remaining diagrams determine B and the interior.
        // Dropping nesting gives two upper bounds on total multiplicity:
        // 1. The first diagram fits a (y-1) by (z-1) rectangle. The other
        //    rectangles have combined width plus height e=A.extra+C.extra.
        //    Concatenating their boundary paths gives at most
        //    binom(y+z-2,y-1)*binom(e,floor(e/2)) choices in all.
        // 2. Total remaining area is B.extra+j, with 6*B.extra+4*j <= L.
        //    Thus total <= sum_{k=0..floor(L/4)} p_x(k), where p_x counts
        //    ordered x-tuples of partitions (see the color recurrence above).
        // Maximizing the smaller bound over positive x,y,z and e >= 0 with
        // L=264-9*(x+y+z)-6*e >= 0 (N=250) gives 1352078, below 2^32.
        Word total=0;
        for(Face* B:boxes[y][z]) {
            const int offset=3*B->extra;
            if(2*offset>L) break;
            Inside in{A.p,B->p,C.p,(L-2*offset)/4,{},{}};
            in.count[0]=1;
            if(in.budget) in.visit(1,1,0);
            for(int j=0;j<=in.budget;++j) if(Word m=in.count[j]) {
                // Keep the runtime check before accumulating 32-bit entries.
                total+=m;
                if(total>UINT32_MAX) throw std::overflow_error("projection count");
                int shift=offset+2*j;
                for(int s=0;3*s+2*shift<=L;++s) {
                    int len=(L-3*s)/2-shift+1;
                    for(int v=0;v<=s;++v) {
                        Word* dst=sums[index(v,s-v)].data()+2*shift;
                        const Small *h=B->at(v,s-v,1), *d=B->at(v,s-v,2);
                        for(int k=0;k<len;++k) {
                            dst[2*k]+=m*h[k];
                            dst[2*k+1]+=m*d[k];
                        }
                    }
                }
            }
        }
    }

    // Each of x,y,z attains its extra extent on one of two incident
    // faces. Give a strict winner weight 2, a tied winner weight 1.
    // Each axis contributes total weight 2, so each configuration has
    // weight 8 across all assignments. Permuting the axes identifies the
    // totals for the 2 cyclic assignments and likewise for the 6 forks
    // only after summing over all labeled interiors. For a fixed interior
    // the totals can differ. With one representative sum of each type,
    // the count is (2*cycle + 6*fork)/8 = (cycle + 3*fork)/4.
    // For both representatives z is won by C. The cyclic case has x won
    // by A and y by B; the other has x and y both won by A.
    // The increments u,v,w of the three maxima each cost 3 per unit
    // (1 on the axis and 2 on its winning face). No face is charged for
    // the same cell twice. New columns require cells in the first row,
    // and new rows require cells in the first column. These are disjoint.
    void contract(Face& A,Face& C,int L, std::vector<PairRow>& sums, Poly& partial) const {
        aggregate(A,C,L,sums);
        for(int s=0;3*s<=L;++s) for(int v=0;v<=s;++v) {
            int w=s-v, rest=L-3*s;
            const Word* sum=sums[index(v,w)].data();
            // Fold all extensions u of x before multiplying by B. Split
            // by parity because u costs 3 and each q-degree costs 2.
            for(int parity=0;3*parity<=rest && parity<2;++parity) {
                int degree=(rest-3*parity)/2;
                Word cycle[K], fork[K];
                std::fill_n(cycle,degree+1,Word(0));
                std::fill_n(fork,degree+1,Word(0));
                for(int u=parity;3*u<=rest;u+=2) {
                    int shift=3*(u-parity)/2, len=degree-shift+1;
                    const Small *a=A.trans->at(u,v,1), *d=A.at(v,u,0), *c=C.at(w,u,1);
                    for(int i=0;i<len;++i) {
                        Word k=c[i];
                        for(int j=0;j<len-i;++j) {
                            cycle[shift+i+j]+=k*a[j];
                            fork[shift+i+j]+=k*d[j];
                        }
                    }
                }
                int start=N-L+3*(s+parity);
                for(int i=0;i<=degree;++i) {
                    Word f=3*fork[i], g=cycle[i];
                    for(int j=0;j<=degree-i;++j)
                        partial[start+2*(i+j)]+=Wide(g)*sum[2*j]+Wide(f)*sum[2*j+1];
                }
            }
        }
    }

public:
    explicit Counter(int n):N(n),answer(n+1),weighted(n+1),
        boxes(n/9+2,std::vector<std::vector<Face*>>(n/9+2)) {}
    Poly run(bool single) {
        make_rectangles();
        empty_interior();
        make_faces();
        // Workers read the same immutable face tables. Each box goes to
        // exactly one worker; its buffers and accumulators are private.
        std::vector<std::array<int,3>> jobs;
        const int maxSum=(N+14)/9;
        for(int x=1;x+2<=maxSum;++x)
            for(int y=1;x+y+1<=maxSum;++y)
                for(int z=1;x+y+z<=maxSum;++z)
                    jobs.push_back({x,y,z});
        std::atomic<size_t> next{0};
        auto work = [&]() {
            Poly partial(N+1);
            std::vector<PairRow> sums(index(N/3,0)+1);
            for (;;) {
                const size_t id=next.fetch_add(1,std::memory_order_relaxed);
                if (id>=jobs.size()) break;
                const auto [x,y,z]=jobs[id];
                const int base=9*(x+y+z)-14;
                for(Face* A:boxes[y][x]) {
                    if(base+6*A->extra>N) break;
                    for(Face* C:boxes[z][x]) {
                        int L=N-base-6*(A->extra+C->extra);
                        if(L<0) break;
                        contract(*A,*C,L,sums,partial);
                    }
                }
            }
            return partial;
        };
        std::vector<std::future<Poly>> workers;
        if(!single && N>=100)
            for(int i=1;i<4;++i) workers.emplace_back(std::async(std::launch::async,work));
        weighted=work();
        for(auto& worker:workers) {
            const Poly partial=worker.get();
            for(int i=0;i<=N;++i) weighted[i]+=partial[i];
        }
        // Lengths beyond the last off-axis cell are independent.
        for (int k=0;k<3;++k) for(int i=1;i<=N;++i) weighted[i]+=weighted[i-1];
        for(int i=0;i<=N;++i) {
            if(weighted[i]%4) throw std::logic_error("nonintegral symmetry sum");
            answer[i]+=weighted[i]/4;
        }
        return std::move(answer);
    }
};

constexpr char path[] = "b404076_02.txt";
constexpr char usage[] = "Usage: ./404076_02 [--no-bfile] [--single] [N]  (0 <= N <= 250, default 100)";

[[noreturn]] void fail(const char* operation) {
    throw std::system_error(errno, std::generic_category(), operation);
}

struct File {
    int fd;
    explicit File(int descriptor) : fd(descriptor) {}
    File(const File&) = delete;
    File& operator=(const File&) = delete;
    ~File() { if (fd >= 0) close(fd); }
};

struct Prefix {
    size_t rows = 0;
    mode_t permissions = 0;
};

// Check format, consecutive indices and final newline throughout the file.
// Compare numerical values only through N, the last recomputed index.
Prefix read_prefix(const Poly& values) {
    struct stat info{};
    if (lstat(path, &info) != 0) {
        if (errno == ENOENT) return {};
        fail("lstat b-file");
    }
    if (!S_ISREG(info.st_mode) || info.st_nlink != 1)
        throw std::runtime_error("expected a regular b-file with one link");
    std::ifstream input(path);
    if (!input) throw std::runtime_error("cannot read b-file");
    size_t n = 0;
    std::string line;
    while (std::getline(input, line)) {
        const std::string key = std::to_string(n) + " ";
        const size_t pos = key.size();
        if (input.eof() || line.compare(0, pos, key) != 0 || line.size() <= pos ||
            line[pos] == '0' || line.find_first_not_of("0123456789", pos) != std::string::npos)
            throw std::runtime_error("invalid b-file row at n=" + std::to_string(n));
        if (n < values.size() && line.substr(pos) != decimal(values[n]))
            throw std::runtime_error("b-file value mismatch at n=" + std::to_string(n));
        ++n;
    }
    if (input.bad() || !input.eof() || !n)
        throw std::runtime_error("empty or unreadable b-file");
    return {n, static_cast<mode_t>(info.st_mode & 0777)};
}

void replace_file(const std::string& text, const Prefix& prefix) {
    char name[] = "b404076_02.txt.tmp.XXXXXX";
    File tmp(mkstemp(name));
    if (tmp.fd < 0) fail("create temporary b-file");
    try {
        size_t offset = 0;
        while (offset < text.size()) {
            const ssize_t written = write(tmp.fd, text.data()+offset, text.size()-offset);
            if (written < 0 && errno == EINTR) continue;
            if (written < 0) fail("write b-file");
            if (!written) throw std::runtime_error("short write to b-file");
            offset += static_cast<size_t>(written);
        }
        // Keep mkstemp's private mode until writing is complete. Restore
        // the previous rwx bits only when extending an existing file.
        if (prefix.rows != 0 && fchmod(tmp.fd, prefix.permissions) != 0)
            fail("restore b-file permissions");
        if (fsync(tmp.fd) != 0) fail("sync b-file");
        if (close(std::exchange(tmp.fd, -1)) != 0) fail("close b-file");
        if (rename(name, path) != 0) fail("replace b-file");
    } catch (...) {
        unlink(name);
        throw;
    }
}
} // namespace

int main(int argc, char** argv) try {
    int N = 100;
    bool save = true, have_n = false, single = false;
    for (int i = 1; i < argc; ++i) {
        const std::string_view arg(argv[i]);
        if (arg == "--help") {
            std::cout << usage << '\n';
            return 0;
        }
        if (arg == "--single" && !single) {
            single = true;
            continue;
        }
        if (arg == "--no-bfile" && save) {
            save = false;
            continue;
        }
        const char* end = arg.data()+arg.size();
        const auto parsed = std::from_chars(arg.data(), end, N);
        if (have_n || parsed.ec != std::errc{} || parsed.ptr != end ||
            N < 0 || N > maxN)
            throw std::invalid_argument(usage);
        have_n = true;
    }

    // Keep a stable lock inode across atomic replacements.
    File lock(-1);
    if (save) {
        lock.fd = open("b404076_02.txt.lock", O_CREAT | O_RDWR | O_NOFOLLOW | O_NONBLOCK, 0600);
        if (lock.fd < 0) fail("open b-file lock");
        struct stat st{};
        if (fstat(lock.fd, &st) != 0) fail("stat b-file lock");
        if (!S_ISREG(st.st_mode) || st.st_nlink != 1)
            throw std::runtime_error("invalid b-file lock");
        if (flock(lock.fd, LOCK_EX | LOCK_NB) != 0) fail("lock b-file");
    }
    const Poly values = Counter(N).run(single);
    const Prefix prefix = save ? read_prefix(values) : Prefix{};
    const size_t first = prefix.rows;
    if (first >= values.size()) {
        std::cerr << path << " already contains 0.." << first-1 << "; unchanged\n";
        return 0;
    }
    std::string text;
    size_t start = 0;
    for (size_t n = 0; n < values.size(); ++n) {
        if (n == first) start = text.size();
        text += std::to_string(n) + " " + decimal(values[n]) + "\n";
    }
    if (save) replace_file(text, prefix);
    std::cout << std::string_view(text).substr(start) << std::flush;
    if (!std::cout) throw std::runtime_error("cannot write stdout");
    return 0;
} catch (const std::exception& e) {
    std::cerr << "404076_02: " << e.what() << '\n';
    return 1;
}
