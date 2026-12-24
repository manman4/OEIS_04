// A404076: Number of 3-dimensional plasma partitions of 2*n+7.
// Build (C++17, GMP, POSIX):
//   c++ -O3 -std=c++17 -Wall -Wextra -Wpedantic 404076_01.cpp -o 404076_01 $(pkg-config --cflags --libs gmpxx)
//   ./404076_01 [N]              Extend ./b404076_01.txt through N (default 100).
//   ./404076_01 --no-bfile [N]   Print 0..N without accessing the b-file.
// All coefficients are computed together. Check the existing prefix before
// atomically replacing the file and print only newly saved rows to stdout.

#include <algorithm>
#include <cerrno>
#include <charconv>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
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
#include <gmpxx.h>

namespace {
using Shape = std::vector<int>;  // row lengths in nonincreasing order
using Poly = std::vector<mpz_class>;

class Counter {
    int N;
    Poly answer;
    std::vector<Shape> layers;
    const Shape empty;
    std::map<Shape, std::map<std::pair<int, int>, Poly>> cache;

    // Count diagrams in a w by h rectangle containing the mandatory shape p,
    // by area in excess of |p|. If the last row is empty, drop it. Otherwise
    // delete the full first column, of which p.size() cells were mandatory.
    const Poly& face(const Shape& p, int w, int h) {
        auto& table = cache[p];
        auto [it, fresh] = table.try_emplace({w, h});
        Poly& result = it->second;
        if (!fresh) return result;
        if (w == 0 || h == 0) {
            result.emplace_back(1);
            return result;
        }
        const int shift = h - static_cast<int>(p.size());
        if (shift > 0) result = face(p, w, h-1);
        // Even with the other faces empty, the arms cost w+h. Each
        // additional face cell costs 2, so larger degrees can never contribute.
        const int limit = (N-w-h)/2;
        if (shift <= limit) {
            Shape rest;
            for (int r : p) if (r > 1) rest.push_back(r-1);
            const Poly& full = face(rest, w-1, h);
            const int count = std::min(limit-shift+1, static_cast<int>(full.size()));
            if (static_cast<int>(result.size()) < shift+count)
                result.resize(shift+count);
            for (int i = 0; i < count; ++i) result[i+shift] += full[i];
        }
        return result;
    }

    // Remove the six tips. The origin costs zero, while a point in the
    // nonnegative octant with k positive coordinates costs 2^(k-1) in n.
    // Fix the interior (all coordinates positive). Its three projections
    // are exactly the required parts of the three independent face diagrams.
    void complete(const Shape& xy, const Shape& xz, const Shape& yz, int base) {
        const int x0 = xy.empty() ? 0 : xy.front();
        const int y0 = static_cast<int>(xy.size());
        const int z0 = static_cast<int>(xz.size());
        const int budget = N-base;
        Poly pair;
        // Axis lengths x,y,z exclude the tips. Across ALL interiors, permuting
        // coordinates bijects the counts for any two permutations of a length
        // triple. Thus we can sort the lengths, but must keep every interior.
        for (int z = z0; 3*z <= budget; ++z) {
            for (int y = std::max(z,y0); 2*y+z <= budget; ++y) {
                const Poly& a = face(yz, y, z);
                for (int x = std::max(y,x0); x+y+z <= budget; ++x) {
                    const int start = base+x+y+z;
                    const int degree = (N-start)/2;
                    const int mult = x == z ? 1 : (x == y || y == z ? 3 : 6);
                    const Poly& b = face(xz, x, z);
                    const Poly& c = face(xy, x, y);
                    const int last = std::min(degree, static_cast<int>(a.size()+b.size())-2);
                    pair.assign(last+1, 0);
                    for (int i = 0; i <= last && i < static_cast<int>(a.size()); ++i)
                        for (int j = 0; j <= last-i && j < static_cast<int>(b.size()); ++j)
                            mpz_addmul(pair[i+j].get_mpz_t(), a[i].get_mpz_t(), b[j].get_mpz_t());
                    for (int i = 0; i <= last; ++i) {
                        pair[i] *= mult;
                        for (int j = 0; j <= degree-i && j < static_cast<int>(c.size()); ++j)
                            mpz_addmul(answer[start+2*(i+j)].get_mpz_t(),
                                       pair[i].get_mpz_t(), c[j].get_mpz_t());
                    }
                }
            }
        }
    }

    // The interior is a stack of nested, nonempty Ferrers diagrams.
    // Its unique construction appends rows in order, starting a new layer
    // only after the preceding one is complete.
    void add_row(int volume) {
        const size_t k = layers.size()-1;
        const size_t row = layers[k].size();
        int width = N/4-volume;
        if (row) width = std::min(width, layers[k].back());
        if (k) {
            if (row >= layers[k-1].size()) return;
            width = std::min(width, layers[k-1][row]);
        }
        for (int w = 1; w <= width; ++w) {
            layers[k].push_back(w);
            const bool fits = visit(volume+w);
            layers[k].pop_back();
            if (!fits) break;
        }
    }

    bool visit(int volume) {
        Shape xz, yz;
        const Shape& xy = layers.empty() ? empty : layers.front();
        int area = 0;
        for (int r : xy) area += r;
        for (const Shape& layer : layers) {
            xz.push_back(layer.front());
            yz.push_back(static_cast<int>(layer.size()));
            area += xz.back()+yz.back();
        }
        const int base = 4*volume + 2*area;
        const int axes = (xy.empty() ? 0 : xy.front()) + static_cast<int>(xy.size()+xz.size());
        // A lower bound for this interior, every extension, and every wider
        // choice of its last row: none can decrease volume, projections or axes.
        if (base+axes > N) return false;
        complete(xy, xz, yz, base);
        if (!layers.empty()) add_row(volume);
        layers.emplace_back();
        add_row(volume);
        layers.pop_back();
        return true;
    }

public:
    explicit Counter(int n) : N(n), answer(n+1) {}
    Poly run() {
        visit(0);
        return std::move(answer);
    }
};

constexpr char path[] = "b404076_01.txt";
constexpr char usage[] = "Usage: ./404076_01 [--no-bfile] [N]  (N >= 0, default 100)";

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

// Validate the entire file, including the indices after N on a shorter run.
// Only a canonical prefix ending with a newline may be extended.
size_t prefix_length(const Poly& values) {
    struct stat info{};
    if (lstat(path, &info) != 0) {
        if (errno == ENOENT) return 0;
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
        if (n < values.size() && line.substr(pos) != values[n].get_str())
            throw std::runtime_error("b-file value mismatch at n=" + std::to_string(n));
        ++n;
    }
    if (input.bad() || !input.eof() || !n)
        throw std::runtime_error("empty or unreadable b-file");
    return n;
}

void replace_file(const std::string& text) {
    char name[] = "b404076_01.txt.tmp.XXXXXX";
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
        // Leave headroom for sums of volumes, areas and axis lengths.
        if (have_n || parsed.ec != std::errc{} || parsed.ptr != end ||
            N < 0 || N > std::numeric_limits<int>::max()/16)
            throw std::invalid_argument(usage);
        have_n = true;
    }

    // Keep a stable lock inode across atomic replacements.
    File lock(-1);
    if (save) {
        lock.fd = open("b404076_01.txt.lock", O_CREAT | O_RDWR | O_NOFOLLOW | O_NONBLOCK, 0600);
        if (lock.fd < 0) fail("open b-file lock");
        struct stat st{};
        if (fstat(lock.fd, &st) != 0) fail("stat b-file lock");
        if (!S_ISREG(st.st_mode) || st.st_nlink != 1)
            throw std::runtime_error("invalid b-file lock");
        if (flock(lock.fd, LOCK_EX | LOCK_NB) != 0) fail("lock b-file");
    }
    const Poly values = Counter(N).run();
    const size_t first = save ? prefix_length(values) : 0;
    if (first >= values.size()) {
        std::cerr << path << " already contains 0.." << first-1 << "; unchanged\n";
        return 0;
    }
    std::string text;
    size_t start = 0;
    for (size_t n = 0; n < values.size(); ++n) {
        if (n == first) start = text.size();
        text += std::to_string(n) + " " + values[n].get_str() + "\n";
    }
    if (save) replace_file(text);
    std::cout << std::string_view(text).substr(start) << std::flush;
    if (!std::cout) throw std::runtime_error("cannot write stdout");
    return 0;
} catch (const std::exception& e) {
    std::cerr << "404076_01: " << e.what() << '\n';
    return 1;
}
