// A404266: Hamiltonian paths between two fixed opposite corners of
// the 3 X 3 X n grid graph. Independently implemented frontier DP.
// Build and run in this directory (C++17 on macOS/Linux, using flock()):
//   c++ -O3 -std=c++17 -Wall -Wextra -Wpedantic -Werror 404266_01.cpp -o 404266_01
//   ./404266_01 [N]              Write b404266.txt, printing new rows.
//   ./404266_01 --no-bfile [N]   Print all requested rows without file I/O.
// Range 1..476, default 476 (last term with at most 1000 decimal digits).
// File mode recomputes and checks every saved row, even for a smaller N.
// Recheck the b-file before replacing it. All writers must use the same
// lock to exclude changes between that check and the atomic rename.
// Run from the directory where the b-file is to be stored.

#include <algorithm>
#include <array>
#include <cerrno>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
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
constexpr int limit = 476;
constexpr char usage[] = "Usage: ./404266_01 [--no-bfile] [N]  (1 <= N <= 476)";
constexpr char path[] = "b404266.txt";

// Each vertex has at most three choices, so even a partial count after
// 9*N vertices is <= 3^(9*N) < 10^(9*476/2) = (10^18)^119.
// Sums are nonnegative and a single limb sum is at most 2*base-1.
struct Count {
    static constexpr std::uint64_t base = 1000000000000000000ULL;
    std::array<std::uint64_t, 119> limb{};
    std::size_t used = 0;

    void add(const Count& other) {
        std::uint64_t carry = 0;
        std::size_t i = 0;
        for (; i < other.used || carry; ++i) {
            if (i == limb.size()) throw std::overflow_error("count capacity");
            std::uint64_t sum = carry;
            if (i < used) sum += limb[i];
            if (i < other.used) sum += other.limb[i];
            carry = (sum >= base);
            limb[i] = sum - carry * base;
        }
        used = std::max(used, i);
    }

    std::string decimal() const {
        if (!used) return "0";
        std::string result = std::to_string(limb[used - 1]);
        for (std::size_t i = used - 1; i > 0; --i) {
            const auto part = std::to_string(limb[i - 1]);
            result.append(18 - part.size(), '0');
            result += part;
        }
        return result;
    }
};

// Attach an external edge at the first vertex. At the last vertex the
// outgoing layer edge serves as the other external edge. All processed
// vertices must have degree two. A cycle can never join the desired path.
// Thus the components are paths, fully described by pairing their ends.
// Ports 0..8 cross layers, 9..11 cross rows, 12 crosses columns, and
// 13 is the permanent external start. An unused port points to itself.
constexpr int source = 13;
using State = std::array<unsigned char, 14>;
void join(State& s, int a, int b) {
    s[a] = static_cast<unsigned char>(b);
    s[b] = static_cast<unsigned char>(a);
}
State single(int p) {
    State s{};
    for (int j = 0; j <= source; ++j) join(s, j, j);
    join(s, source, p);
    return s;
}

// Scan a layer in row-major order. Incoming ports may immediately be
// reused for outgoing edges. The up-to-three choices are distinct local
// edge sets, and each completed path determines a unique sequence of choices.
template<class Emit>
void advance(State s, int cell, Emit emit) {
    const int ports[] = {cell, 9 + cell % 3, 12};
    int in[3]{}, out[3]{};
    int a = 0, b = 0;
    for (int p : ports) {
        if (s[p] != p) in[a++] = p;
    }
    out[b++] = cell;
    if (cell < 6) out[b++] = ports[1];
    if (cell % 3 < 2) out[b++] = ports[2];
    if (a > 2) return;
    if (a == 2) {
        if (s[in[0]] == in[1]) return; // Closes a cycle.
        join(s, s[in[0]], s[in[1]]);
        for (int j = 0; j < 2; ++j) join(s, in[j], in[j]);
        emit(s);
    } else if (a == 1) {
        const int end = s[in[0]];
        join(s, in[0], in[0]);
        for (int i = 0; i < b; ++i) {
            State t = s;
            join(t, end, out[i]);
            emit(t);
        }
    } else {
        for (int i = 0; i < b; ++i) {
            for (int j = i + 1; j < b; ++j) {
                State t = s;
                join(t, out[i], out[j]);
                emit(t);
            }
        }
    }
}

// Each phase has its own numbering. Cache the local transitions once.
// The source has 13 possible partners. The other 12 ports form a
// partial matching, so there are at most 13*140152 states per phase
// (involution numbers I(0)=I(1)=1, I(k)=I(k-1)+(k-1)*I(k-2)).
struct Phase {
    std::map<State, std::size_t> index;
    std::vector<State> states;
    struct Moves {
        std::array<std::size_t, 3> dest{};
        int size = 0;
    };
    std::vector<Moves> moves;

    std::size_t id(const State& s) {
        auto entry = index.emplace(s, states.size());
        if (entry.second) states.push_back(s);
        return entry.first->second;
    }

    void prepare(int cell, Phase& next) {
        while (moves.size() < states.size()) {
            Moves m;
            advance(states[moves.size()], cell, [&](const State& t) {
                m.dest.at(m.size++) = next.id(t);
            });
            moves.push_back(m);
        }
    }
};

std::string compute(int n) {
    std::array<Phase, 9> phases;
    const auto start = phases[0].id(single(0));
    std::vector<Count> v(1), w;
    v[start].used = 1;
    v[start].limb[0] = 1;
    std::string result;
    for (int k = 1; k <= n; ++k) {
        for (int cell = 0; cell < 9; ++cell) {
            auto& here = phases[cell];
            auto& next = phases[(cell + 1) % 9];
            here.prepare(cell, next);
            if (w.size() < next.states.size()) w.resize(next.states.size());
            for (auto& x : w) x.used = 0;
            for (std::size_t i = 0; i < here.states.size(); ++i) {
                if (!v[i].used) continue;
                const auto& m = here.moves[i];
                for (int j = 0; j < m.size; ++j) w[m.dest[j]].add(v[i]);
            }
            v.swap(w);
        }
        // Exactly one path remains, ending at the opposite corner.
        const auto goal = phases[0].index.at(single(8));
        result += std::to_string(k) + " " + v[goal].decimal() + "\n";
    }
    return result;
}

[[noreturn]] void fail(const char* what) {
    throw std::system_error(errno, std::generic_category(), what);
}
struct File {
    int fd;
    explicit File(int f) : fd(f) {}
    File(const File&) = delete;
    File& operator=(const File&) = delete;
    ~File() { if (fd >= 0) close(fd); }

    struct stat check() const {
        struct stat st{};
        if (fstat(fd, &st) < 0) fail("stat");
        if (!S_ISREG(st.st_mode) || st.st_nlink != 1)
            throw std::runtime_error("expected a regular file with a single link");
        return st;
    }
};

struct Snapshot {
    bool exists = false;
    dev_t device{};
    ino_t inode{};
    std::string text;
};

Snapshot saved_rows() {
    File in(open(path, O_RDONLY | O_NOFOLLOW | O_NONBLOCK));
    if (in.fd < 0) {
        if (errno == ENOENT) return {};
        fail("open b-file");
    }
    const auto st = in.check();
    std::string text;
    char buf[8192];
    for (;;) {
        const auto n = read(in.fd, buf, sizeof buf);
        if (n < 0) fail("read b-file");
        if (!n) break;
        text.append(buf, static_cast<std::size_t>(n));
        if (text.size() > 2147U * limit)
            throw std::runtime_error("oversized b-file");
    }
    if (!text.empty() && text.back() != '\n')
        throw std::runtime_error("incomplete last row");
    // A concurrent rename can leave the open descriptor on the old file.
    struct stat current{};
    if (lstat(path, &current) < 0) fail("recheck b-file");
    if (current.st_dev != st.st_dev || current.st_ino != st.st_ino ||
        current.st_nlink != 1 || current.st_size != static_cast<off_t>(text.size()))
        throw std::runtime_error("b-file changed while reading");
    return {true, st.st_dev, st.st_ino, std::move(text)};
}

void require_unchanged(const Snapshot& before) {
    const auto now = saved_rows();
    if (now.exists != before.exists || now.device != before.device ||
        now.inode != before.inode || now.text != before.text)
        throw std::runtime_error("b-file changed during computation; no data written");
}

// The temporary file and destination are in the same directory.
void save(const std::string& text, const Snapshot& before) {
    char tmp[] = "b404266.txt.tmp.XXXXXX";
    File f(mkstemp(tmp));
    if (f.fd < 0) fail("create temporary file");
    try {
        std::size_t offset = 0;
        while (offset < text.size()) {
            const auto n = write(f.fd, text.data() + offset, text.size() - offset);
            if (n < 0) fail("write");
            if (!n) throw std::runtime_error("short write");
            offset += static_cast<std::size_t>(n);
        }
        if (fsync(f.fd) < 0) fail("fsync");
        if (close(std::exchange(f.fd, -1)) < 0) fail("close");
        require_unchanged(before);
        if (rename(tmp, path) < 0) fail("rename");
    } catch (...) {
        unlink(tmp);
        throw;
    }
}
} // namespace

int main(int argc, char** argv) try {
    int n = limit;
    bool have_n = false, save_file = true;
    for (int j = 1; j < argc; ++j) {
        const std::string_view arg(argv[j]);
        if (arg == "--no-bfile" && save_file) {
            save_file = false;
            continue;
        }
        if (have_n || arg.empty()) throw std::invalid_argument(usage);
        const auto end = arg.data() + arg.size();
        const auto r = std::from_chars(arg.data(), end, n);
        if (r.ec != std::errc{} || r.ptr != end || n < 1 || n > limit)
            throw std::invalid_argument(usage);
        have_n = true;
    }
    if (save_file) {
        // Lock a stable inode across atomic replacements of the b-file.
        File lock(open("b404266.txt.lock", O_CREAT | O_RDWR | O_NOFOLLOW | O_NONBLOCK, 0600));
        if (lock.fd < 0) fail("open lock");
        lock.check();
        if (flock(lock.fd, LOCK_EX | LOCK_NB) < 0) fail("lock");
        const auto before = saved_rows();
        const auto& old = before.text;
        const auto rows = std::count(old.begin(), old.end(), '\n');
        if (rows > limit) throw std::runtime_error("too many saved rows");
        const auto text = compute(std::max(n, static_cast<int>(rows)));
        if (text.compare(0, old.size(), old) != 0)
            throw std::runtime_error("existing b-file differs; left unchanged");
        if (text.size() != old.size()) {
            save(text, before);
            std::cout << text.substr(old.size());
        } else {
            require_unchanged(before);
        }
    } else {
        std::cout << compute(n);
    }
    if (!std::cout.flush()) throw std::runtime_error("stdout write failed");
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}

