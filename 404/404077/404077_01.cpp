// A404077: Number of 4-dimensional plasma partitions of 2*n+9.
// Build in this directory:
//   c++ -O3 -std=c++17 -Wall -Wextra -Wpedantic -Werror 404077_01.cpp -o 404077_01
//   ./404077_01 [N]              Extend b404077_01.txt through N (default 70).
//   ./404077_01 --no-bfile [N]   Print 0..N without touching the b-file.
// In file mode, recompute through the larger of N and the last saved
// index. Verify every saved row, reject indices above 100, never shorten
// the file, and print only new rows.
//
// The axes are labeled. Remove the eight tips, then restrict the remaining
// set to the nonnegative orthant. This gives a nonempty finite order ideal
// under coordinatewise comparison. Conversely, reflect any such ideal
// across the four coordinate hyperplanes and extend each axis by one
// cell at each end. These operations are inverse to each other.
// The origin and the eight tips account for 9 cells. Each remaining
// point of the ideal with k positive coordinates represents 2^k cells
// and contributes 2^(k-1) to n.
//
// Integer bounds for N <= 100:
// Let p(m) count ordinary partitions of m. A cached face has mandatory
// area <= N/2 and excess <= N/2, even for unused coefficients. Thus its
// coefficients are <= p(100)=190569292 and fit uint32_t. In complete(),
// the budget limits the total area, including mandatory cells, to 50.
// Each coefficient before multiplicity counts at most p_6(50)=140276509484724
// ordered sextuples of partitions (pad unused faces with empty partitions
// and increase the total to 50 by adding ones to the first partition).
// Even times 24 this fits uint64_t. To bound the entire answer, drop the projection requirements
// between supports. Put P(t)=prod_{j>=1}(1-t^j)^(-1), R(t)=1/(2-P(t))
// and S(t)=1/(2-R(t)). A 3D ideal is bounded by a sequence of nonempty
// partitions (ignore nesting), and likewise for a 4D ideal with 3D layers.
// The coefficient of t^100 in (1-t)^(-4) P(t^2)^6 R(t^4)^4 S(t^8) is
// 16629502974023181132 < 2^64. This upper bound is nondecreasing due to
// the free axes. Reproduce R by R[0]=1, R[n]=sum_{i=1..n} p(i) R[n-i],
// and similarly S from R. All contributions are nonnegative.

#include <algorithm>
#include <array>
#include <cerrno>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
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
using Count = uint64_t;
using Poly = std::vector<Count>;
using Point = std::array<int,4>;
constexpr int maxN = 100;
constexpr int maxDegree = maxN/2;
constexpr int maxCoord = ((2*maxN+1)/9-1)/2;
constexpr int plane[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
using Shape = std::array<uint8_t,maxCoord>; // lengths of mandatory rows

struct Diagram {
    int degree;
    std::array<uint32_t,maxDegree+1> coeff{};
};

// For a fixed required shape, cache by the enclosing rectangle (w,h).
// Only w>=h is requested initially. Subproblems can have w<h.
struct Table {
    int rows = 0;
    Table* cut = nullptr;
    std::vector<std::unique_ptr<Diagram>> entries;
};

struct Site {
    Point p;
    int weight;
    int size = 0;
    std::array<int,4> parents{};
};

struct Core {
    Point axes{};
    std::array<Shape,6> required{};
    int cost = 0; // minimum index, including required faces and axes
};

class Counter {
    const int N;
    Poly answer;
    std::map<Shape,Table> tables;
    std::vector<Site> sites;
    std::vector<bool> present;

    Table& table(const Shape& p) {
        auto [it,fresh] = tables.try_emplace(p);
        Table& t = it->second;
        if (!fresh) return t;
        t.entries.resize((N+1)*(N/2+1));
        Shape smaller{};
        for (int i=0; i<maxCoord && p[i]; ++i) {
            ++t.rows;
            smaller[i]=p[i]-1;
        }
        // Removing the first column leaves a smaller required diagram.
        t.cut = t.rows ? &table(smaller) : &t;
        return t;
    }

    // Count all diagrams containing p by area in excess of |p|.
    // Either the bottom row is empty (allowed only when h>rows), or
    // the first column is full, with h-rows cells beyond the requirement.
    // The latter case reduces the width and removes that column from p.
    const Diagram& face(Table& t,int w,int h) {
        auto& slot = t.entries[h*(N+1)+w];
        if (slot) return *slot;
        slot = std::make_unique<Diagram>();
        Diagram& f = *slot;
        f.degree=0;
        if (!w || !h) {
            f.coeff[0]=1;
            return f;
        }
        // Even ignoring other axes and faces, w+h+2*degree <= N
        // is necessary. Decreasing a side never reduces this degree cap.
        const int cap=(N-w-h)/2;
        const int shift=h-t.rows;
        if (shift>0) {
            const Diagram& a=face(t,w,h-1);
            f.degree=std::min(cap,a.degree);
            std::copy_n(a.coeff.begin(),f.degree+1,f.coeff.begin());
        }
        if (shift<=cap) {
            const Diagram& b=face(*t.cut,w-1,h);
            const int last=std::min(cap-shift,b.degree);
            for (int j=0; j<=last; ++j) f.coeff[j+shift]+=b.coeff[j];
            f.degree=std::max(f.degree,last+shift);
        }
        return f;
    }

    // Sum over all legal lengths for the four axes (tips already removed).
    // Sorting is valid for the sum over ALL cores: permuting coordinates
    // bijects completions for any two permutations of the same lengths.
    // Keep the four individual lower bounds, including asymmetric ones.
    void complete(const Core& s) {
        const auto [a,b,c,d]=s.axes;
        const int base=s.cost-a-b-c-d;
        const int budget=N-base;
        if (std::max({a,b,c,d})+std::max({b,c,d})+std::max(c,d)+d>budget) return;
        Table* t[6];
        for(int i=0;i<6;++i) t[i]=&table(s.required[i]);
        for(int z=d;4*z<=budget;++z)
        for(int y=std::max(z,c);3*y+z<=budget;++y) {
            const Diagram& yz=face(*t[5],y,z);
            for(int x=std::max(y,b);2*x+y+z<=budget;++x) {
                const Diagram& xy=face(*t[3],x,y);
                const Diagram& xz=face(*t[4],x,z);
                for(int w=std::max(x,a);w+x+y+z<=budget;++w) {
                    const int start=base+w+x+y+z;
                    const int limit=(N-start)/2;
                    // 4! divided by factorials of the equal-length runs.
                    int mult=24,run=1;
                    for(bool tie : {w==x,x==y,y==z}) {
                        run=tie?run+1:1;
                        mult/=run;
                    }
                    const Diagram* factors[]={&yz,&xz,&xy,&face(*t[2],w,z),
                                               &face(*t[1],w,y),&face(*t[0],w,x)};
                    Count p[maxDegree+1];
                    p[0]=mult;
                    int last=0;
                    // Each diagram has a unique minimum (coefficient 1).
                    // Multiply in descending degree to avoid reusing a term.
                    for(const Diagram* f:factors) {
                        if(!f->degree) continue;
                        int end=std::min(limit,last+f->degree);
                        std::fill(p+last+1,p+end+1,Count(0));
                        for(int i=last;i>=0;--i) {
                            const int top=std::min(f->degree,limit-i);
                            const Count v=p[i];
                            for(int j=1;j<=top;++j) p[i+j]+=v*f->coeff[j];
                        }
                        last=end;
                    }
                    for(int i=0;i<=last;++i) answer[start+2*i]+=p[i];
                }
            }
        }
    }

    // Core = all points with at least 3 positive coordinates. For a point
    // p, its reflected box has prod(2*p_i+1) cells. At least two other
    // coordinates are positive, so 9*(2*p_i+1) <= 2*N+1 for every i.
    // Thus coordinates <=10 suffice. Products fit int (at most 21^4).
    void build_sites() {
        std::map<Point,int> ids;
        const int m=((2*N+1)/9-1)/2;
        for(int a=0;a<=m;++a) for(int b=0;b<=m;++b)
        for(int c=0;c<=m;++c) for(int d=0;d<=m;++d) {
            Point p{a,b,c,d};
            int zeros=std::count(p.begin(),p.end(),0);
            if(zeros>1 || (2*a+1)*(2*b+1)*(2*c+1)*(2*d+1)>2*N+1) continue;
            Site s{p,zeros?4:8};
            for(int i=0;i<4;++i) if(p[i]>0) {
                Point q=p;
                --q[i];
                if(std::count(q.begin(),q.end(),0)<=1)
                    s.parents[s.size++]=ids.at(q);
            }
            ids.emplace(p,static_cast<int>(sites.size()));
            sites.push_back(s);
        }
        present.resize(sites.size());
    }

    // Lexicographic order puts every required predecessor first.
    // Omitting a site forbids all its successors. Each selection has
    // one increasing list of sites, with a unique prefix at every depth.
    void visit(int first,const Core& s) {
        complete(s);
        if(s.cost+4>N) return;
        for(int k=first;k<static_cast<int>(sites.size());++k) {
            const Site& u=sites[k];
            int r=0;
            while(r<u.size && present[u.parents[r]]) ++r;
            if(r!=u.size) continue;
            Core next=s;
            next.cost+=u.weight;
            for(int i=0;i<4;++i) {
                int inc=std::max(0,u.p[i]-next.axes[i]);
                next.axes[i]+=inc;
                next.cost+=inc;
            }
            // Projections are down-sets. Their union on each plane is
            // exactly what is forced by the chosen core. Update one row.
            for(int i=0;i<6;++i) {
                int w=u.p[plane[i][0]],h=u.p[plane[i][1]];
                if(!w || !h) continue;
                uint8_t& row=next.required[i][h-1];
                if(w>row) {
                    next.cost+=2*(w-row);
                    row=static_cast<uint8_t>(w);
                }
            }
            // Extensions cannot decrease the minimum cost. Each added
            // site costs at least 4, so depth is at most floor(N/4).
            if(next.cost>N) continue;
            present[k]=true;
            visit(k+1,next);
            present[k]=false;
        }
    }

public:
    explicit Counter(int n):N(n),answer(n+1) {}
    Poly run() {
        build_sites();
        visit(0,Core{});
        return std::move(answer);
    }
};

constexpr char path[] = "b404077_01.txt";
constexpr char usage[] = "Usage: ./404077_01 [--no-bfile] [N]  (0 <= N <= 100, default 70)";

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
    Poly values;
    mode_t permissions = 0;
};

// Validate the entire saved range before choosing the computation limit.
Prefix read_prefix() {
    struct stat info{};
    if (lstat(path, &info) != 0) {
        if (errno == ENOENT) return {};
        fail("lstat b-file");
    }
    if (!S_ISREG(info.st_mode) || info.st_nlink != 1)
        throw std::runtime_error("expected a regular b-file with one link");
    // At most 101 rows, each with <= 3 index digits, a space,
    // <= 20 decimal digits for uint64_t and a newline.
    if (info.st_size > (maxN+1)*25)
        throw std::runtime_error("b-file exceeds the maximum supported size");
    std::ifstream input(path);
    if (!input) throw std::runtime_error("cannot read b-file");
    Poly saved;
    std::string line;
    while (std::getline(input, line)) {
        const size_t n = saved.size();
        if (n > maxN)
            throw std::runtime_error("b-file index exceeds " + std::to_string(maxN));
        const std::string key = std::to_string(n) + " ";
        const size_t pos = key.size();
        if (input.eof() || line.compare(0, pos, key) != 0 || line.size() <= pos ||
            line[pos] == '0')
            throw std::runtime_error("invalid b-file row at n=" + std::to_string(n));
        Count value = 0;
        const char* end = line.data()+line.size();
        const auto parsed = std::from_chars(line.data()+pos, end, value);
        if (parsed.ec != std::errc{} || parsed.ptr != end)
            throw std::runtime_error("invalid b-file value at n=" + std::to_string(n));
        saved.push_back(value);
    }
    if (input.bad() || !input.eof() || saved.empty())
        throw std::runtime_error("empty or unreadable b-file");
    return {std::move(saved), static_cast<mode_t>(info.st_mode & 0777)};
}

void replace_file(const std::string& text, const Prefix& prefix) {
    char name[] = "b404077_01.txt.tmp.XXXXXX";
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
        if (!prefix.values.empty() && fchmod(tmp.fd, prefix.permissions) != 0)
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
    int N = 70;
    bool save = true, have_n = false;
    for (int i = 1; i < argc; ++i) {
        const std::string_view arg(argv[i]);
        if (arg == "--help") {
            std::cout << usage << '\n';
            return 0;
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
        lock.fd = open("b404077_01.txt.lock", O_CREAT | O_RDWR | O_NOFOLLOW | O_NONBLOCK, 0600);
        if (lock.fd < 0) fail("open b-file lock");
        struct stat st{};
        if (fstat(lock.fd, &st) != 0) fail("stat b-file lock");
        if (!S_ISREG(st.st_mode) || st.st_nlink != 1)
            throw std::runtime_error("invalid b-file lock");
        if (flock(lock.fd, LOCK_EX | LOCK_NB) != 0) fail("lock b-file");
    }
    const Prefix prefix = save ? read_prefix() : Prefix{};
    const size_t first = prefix.values.size();
    // read_prefix guarantees first <= maxN+1, including for a smaller N.
    const int limit = std::max(N, static_cast<int>(first)-1);
    const Poly values = Counter(limit).run();
    for (size_t n = 0; n < first; ++n) {
        if (prefix.values[n] != values[n])
            throw std::runtime_error("b-file value mismatch at n=" + std::to_string(n));
    }
    std::string text;
    size_t start = 0;
    for (size_t n = 0; n < values.size(); ++n) {
        if (n == first) start = text.size();
        text += std::to_string(n) + " " + std::to_string(values[n]) + "\n";
    }
    if (save) {
        // Recheck the saved values even when no extension is needed.
        const Prefix current = read_prefix();
        if (current.values != prefix.values)
            throw std::runtime_error("b-file changed during computation");
        if (first == values.size()) {
            std::cerr << path << " already contains 0.." << first-1 << "; unchanged\n";
            return 0;
        }
        replace_file(text, current);
    }
    std::cout << std::string_view(text).substr(start) << std::flush;
    if (!std::cout) throw std::runtime_error("cannot write stdout");
    return 0;
} catch (const std::exception& e) {
    std::cerr << "404077_01: " << e.what() << '\n';
    return 1;
}
