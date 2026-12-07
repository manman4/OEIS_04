#!/usr/bin/env python3
"""Regression tests for 400627_01.cpp (Python 3, Clang, nauty).

Run (macOS):
  CXX="xcrun --sdk macosx clang++" python3 -B test_400627_cpp.py ./400627_01_cpp "$(brew --prefix nauty)"
CXX can select another Clang command, e.g. CXX='xcrun --sdk macosx clang++'.
Builds failure-injection copies in an automatically removed temporary directory.
Never modifies repository sources or result files; no network access.
"""
from pathlib import Path
import os
import shlex
import subprocess
import sys
import tempfile


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def execute(exe, args, expected=0):
    result = subprocess.run([str(exe), *map(str, args)], capture_output=True,
                            text=True, timeout=20)
    require(result.returncode == expected,
            'unexpected exit (%s): %s' % (result.returncode, result.stderr[-1200:]))
    return result


def replace_once(text, old, new):
    require(text.count(old) == 1, 'test injection point changed')
    return text.replace(old, new, 1)


def main():
    if len(sys.argv) != 3:
        raise SystemExit('Usage: test_400627_cpp.py EXE NAUTY_PREFIX')
    exe = Path(sys.argv[1]).resolve()
    prefix = Path(sys.argv[2]).resolve()
    source = Path(__file__).with_name('400627_01.cpp').read_text()
    known = [0, 0, 0, 0, 3, 7, 11, 15, 22, 29, 37, 45, 54, 63, 76, 88]
    for jobs in (1, 2, 8):
        result = execute(exe, ['-j', jobs, 16])
        values = list(map(int, result.stdout.strip().split(', ')))
        require(values == known, 'sequence/thread-count disagreement')
    verbose = execute(exe, ['-v', '-j', 2, 12])
    require([list(map(int, row.split())) for row in verbose.stdout.splitlines()]
            == [[i + 1, value] for i, value in enumerate(known[:12])],
            'verbose mode disagreement')
    execute(exe, [1])
    execute(exe, ['--help'])
    for args in ([0], [-1], [41], ['9' * 100], ['-j', 0], ['-j', 257], ['-j'], ['bad']):
        execute(exe, args, expected=1)
    print('Values through 16, 1/2/8 threads, verbose mode and invalid inputs passed.', flush=True)

    compiler = shlex.split(os.environ.get('CXX', ''))
    if not compiler:
        compiler = ['xcrun', '--sdk', 'macosx', 'clang++'] if sys.platform == 'darwin' else ['clang++']
    flags = ['-O1', '-std=c++17', '-Wall', '-Wextra', '-Wpedantic', '-Wconversion',
             '-Wshadow', '-Werror', '-pthread', '-isystem', str(prefix / 'include')]
    libraries = ['-L' + str(prefix / 'lib'), '-lnauty']
    with tempfile.TemporaryDirectory(prefix='a400627-cpp-test-') as work:
        root = Path(work)

        def build(name, text, sanitizer=False):
            cpp, binary = root / (name + '.cpp'), root / name
            cpp.write_text(text)
            extra = ['-fsanitize=undefined,integer', '-fno-sanitize-recover=all'] if sanitizer else []
            result = subprocess.run(compiler + flags + extra + [str(cpp)] + libraries
                                    + ['-o', str(binary)], capture_output=True, text=True, timeout=30)
            require(result.returncode == 0, 'test build failed: ' + result.stderr[-2000:])
            return binary

        sanitized = build('sanitized', source, sanitizer=True)
        execute(sanitized, ['-j', 4, 16])
        print('Undefined-behavior/integer sanitizers passed.', flush=True)

        launch = '            th.emplace_back([&ws, &errors, w]() {'
        for name, thrown, expected_message in (
                ('launch_failure', 'std::runtime_error("injected launch failure")', 'injected launch failure'),
                ('nonstandard_failure', '17', 'unknown exception')):
            changed = replace_once(source, launch,
                                   '            if (w == 1) throw ' + thrown + ';\n' + launch)
            failed = execute(build(name, changed), ['-j', 2, 3], expected=2)
            require(expected_message in failed.stderr, 'launch failure not propagated')
            values = list(map(int, failed.stdout.strip().split(', '))) if failed.stdout.strip() else []
            require(values == known[:len(values)] and len(values) < 3,
                    'unfinished term printed after launch failure')
        worker_call = '                    ws[static_cast<size_t>(w)].level(1, a0);'
        # Keep the worker call reachable to avoid unused-variable diagnostics.
        changed = replace_once(source, worker_call,
                               '                    if (w == 0) throw std::runtime_error("injected worker failure");\n'
                               + worker_call)
        failed = execute(build('worker_failure', changed), ['-j', 2, 3], expected=2)
        require('injected worker failure' in failed.stderr, 'worker error not propagated')
        print('Launch, non-standard and worker exceptions: joined and reported as errors.', flush=True)

        # Exercise the non-TLS guard without calling the TLS library with a
        # mismatched ABI. The guard must reject before nauty_check is reached.
        changed = replace_once(source, '#include <nauty/nauty.h>',
                               '#include <nauty/nauty.h>\n#undef HAVE_TLS\n#define HAVE_TLS 0')
        rejected = execute(build('non_tls', changed), ['-j', 2, 3], expected=2)
        require('TLS-enabled nauty' in rejected.stderr and not rejected.stdout,
                'non-TLS parallel mode was not rejected before computation')
        print('Non-TLS parallel guard passed.', flush=True)

        included = root / 'included.cpp'
        included.write_text(source)
        harness = r'''#define main sequence_program_main
#include "included.cpp"
#undef main
int main() {
    nauty_check(WORDSIZE, SETWORDSNEEDED(MAXV), MAXV, NAUTYVERSIONID);
    Rows a; a.n = MMAX; a.r.fill(UINT64_MAX);
    Rows b = a;
    const size_t h = RowsHash{}(a);
    if (!(a == b) || h != RowsHash{}(b)) return 1;
    b.r[0] ^= 1;
    if (a == b || pc(B1(MMAX)-1) != MMAX) return 1;
    nthreads = 1;
    if (exists(MMAX, MMAX*(MMAX-1)/2)) return 1;
    return 0;
}
'''
        execute(build('boundaries', harness, sanitizer=True), [])
        print('40-vertex mask, hash, equality and dense-target rejection passed.', flush=True)

        # Count releases on normal completion and both failure paths. On
        # macOS, also repeat the previously leaking query with heap counters.
        lifetime_prefix = r'''#include <nauty/nauty.h>
#include <atomic>
#if defined(__APPLE__)
#include <malloc/malloc.h>
#endif
std::atomic<unsigned> released_nauty{0}, released_util{0}, released_graph{0};
bool fail_worker = false, fail_launch = false;
void counted_nauty_free() { ++released_nauty; nauty_freedyn(); }
void counted_util_free() { ++released_util; nautil_freedyn(); }
void counted_graph_free() { ++released_graph; naugraph_freedyn(); }
#define nauty_freedyn counted_nauty_free
#define nautil_freedyn counted_util_free
#define naugraph_freedyn counted_graph_free
#define main sequence_program_main
'''
        changed = replace_once(source, launch,
                               '            if (fail_launch && w == 1) throw std::runtime_error("lifetime launch failure");\n'
                               + launch)
        changed = replace_once(changed, worker_call, r'''                    if (fail_worker && w == 0) {
                        const u64 triangle[3] = {6, 5, 3};
                        Rows canonical;
                        (void)accept(3, triangle, canonical);
                        throw std::runtime_error("lifetime worker failure");
                    }
''' + worker_call)
        lifetime_main = r'''
#undef main
bool release_count(unsigned expected) {
    return released_nauty.load() == expected && released_util.load() == expected
        && released_graph.load() == expected;
}
int main() {
    nauty_check(WORDSIZE, SETWORDSNEEDED(MAXV), MAXV, NAUTYVERSIONID);
    nthreads = 1;
    for (int i = 0; i < 10; ++i) if (!exists(8, 13)) return 1;
#if defined(__APPLE__)
    malloc_statistics_t before{}, after{};
    malloc_zone_statistics(nullptr, &before);
#endif
    for (int i = 0; i < 200; ++i) if (!exists(8, 13)) return 1;
    if (!release_count(210)) return 1;
#if defined(__APPLE__)
    malloc_zone_statistics(nullptr, &after);
    const auto growth = after.size_in_use > before.size_in_use
        ? after.size_in_use - before.size_in_use : 0;
    std::printf("Repeated-query live-heap growth: %llu bytes\n", static_cast<unsigned long long>(growth));
    // Allow allocator caching noise; the old leak was about 1.74 MB.
    if (growth > 65536) return 1;
#endif
    nthreads = 2;
    fail_worker = true;
    try { (void)exists(8, 13); return 1; }
    catch (const std::runtime_error &error) {
        if (std::string(error.what()) != "lifetime worker failure") return 1;
    }
    if (!release_count(212)) return 1;
    fail_worker = false;
    fail_launch = true;
    try { (void)exists(8, 13); return 1; }
    catch (const std::runtime_error &error) {
        if (std::string(error.what()) != "lifetime launch failure") return 1;
    }
    return release_count(213) ? 0 : 1;
}
'''
        lifetime = execute(build('workspace_lifetime', lifetime_prefix + changed + lifetime_main,
                                 sanitizer=True), [])
        print(lifetime.stdout.strip(), flush=True)
        print('All three nauty workspaces released on normal and exceptional worker exits.', flush=True)

    print('All C++ regression checks passed.')


if __name__ == '__main__':
    main()
