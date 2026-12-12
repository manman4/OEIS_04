#define _POSIX_C_SOURCE 200809L
/*
 * A401005 / Erdos problem 963.
 * Largest k guaranteed in every n-element real set such that all subset
 * sums of some k-element subset are distinct (including the empty sum).
 * Independently written implementation; GMP is used through its public API.
 *
 * Build (GMP is required):
 *   cc -O3 -std=c11 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
 *      -isystem "$(pkg-config --variable=includedir gmp)" 401005_01.c \
 *      $(pkg-config --libs gmp) -o 401005_01
 * Run:
 *   ./401005_01 27             # no time limit
 *   ./401005_01 47 60          # overall 60-second limit; partial exact prefix
 *   ./401005_01 --decide 14 4 60
 *                             # can 14 positive reals avoid a dissociated 5-set?
 *
 * Mathematics:
 * (1) Let d(A) be the largest dissociated subset size. Changing individual
 *     signs translates the multiset of subset sums and preserves distinctness.
 *     A dissociated set contains neither 0 nor an opposite pair. Thus
 *     f(n)=min d(C), over positive sets C of size floor(n/2). Both directions
 *     follow by taking distinct absolute values and then C union (-C), with
 *     0 added when n is odd. No sequence table is used as an input.
 * (2) Order C as 0<x[0]<...<x[m-1], and write x[i]=y[0]+...+y[i], y[j]>0.
 *     A non-dissociated s-set satisfies a nonzero {-1,0,1} relation supported
 *     on that set. Opposite relations are equivalent. The search branches
 *     over every such relation on a currently dissociated (k+1)-set.
 * (3) At each node, feasibility of all chosen relations with y>0 is tested
 *     exactly: homogeneity permits y>=1, so put y=1+z, z>=0. A rational
 *     phase-I simplex with Bland's rule decides the resulting linear system.
 *     Every feasible point and every infeasible dual (Farkas) certificate is
 *     checked directly against the original gap equations before use.
 *     All arithmetic is GMP integer/rational arithmetic, with no numerical
 *     tolerance, probabilistic decision, SAT solver, or bounded integer domain.
 * (4) A feasible point without a dissociated (k+1)-set is a counterexample
 *     and proves an upper bound. Exhausting all branches proves the lower
 *     bound. Each new equation fails at the current point, hence is independent
 *     of existing equations. Depth is at most m; a full-rank homogeneous system
 *     cannot have positive gaps. No feasible counterexample is pruned.
 * (5) Intervals {1,...,m} and subsets/extensions of the explicit candidate
 *     {1,2,3,4,5,6,7,8,9,10,12,13,15} give upper bounds. Their dissociated
 *     subset sizes are recomputed; no stored numerical value is trusted.
 *     If a maximal dissociated positive set has k elements, every other element
 *     lies in its signed span. At most (3^k-1)/2 distinct positive numbers lie
 *     there, giving the initial lower bound. Monotonicity reuses proved bounds.
 *
 * Supported n: 1..129; m: 0..64. This is a representation limit, NOT a runtime
 * promise. General-real lower bounds can be extremely expensive, already for
 * 14 positive numbers. No unproved g_+(5)=13 shortcut is assumed. A deadline,
 * SIGINT, SIGTERM, or node limit leaves an UNKNOWN result, never a proof.
 * The time limit is soft: checked between operations, not inside a GMP call.
 * --nodes LIMIT optionally bounds feasibility calls (0 means unlimited).
 * --self-test checks 729 small LP systems against an independent rank test,
 * and 729 signed sets against a direct subset-sum oracle.
 *
 * Output: progress/bounds on stderr; a newline-terminated exact comma-separated
 * prefix on stdout, emitted at the end only. Exit 0 means complete, 2 UNKNOWN,
 * 1 invalid input/internal error. --decide instead prints EXISTS, IMPOSSIBLE,
 * or UNKNOWN. No b-file/checkpoint is read or overwritten. To run just a hard
 * decision, use --decide M K [SECONDS]; this starts that decision from scratch.
 *
 * Arithmetic bounds: m<=64, k<=11, relation support<=12. Relation coefficients
 * and their gap suffix sums have absolute value<=12; RHS magnitude<=64*12.
 * 3^12=531441, 2^12=4096. Indices and allocation products are checked/bounded
 * by these constants; all mathematical values and simplex pivots use GMP.
 * Candidate integers are at most 66 and their total is at most 2186.
 * In the signed-span lower bound, power is at most 3^5=243 (m<=64).
 * Node counts saturate at UINT64_MAX, without affecting mathematical decisions.
 * Allocations are fixed-size/bounded except for GMP's arbitrary precision limbs;
 * GMP's default allocation failure terminates the process (no value is adopted).
 */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <gmp.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_M 64
#define MAX_N (2 * MAX_M + 1)
#define MAX_K 11
#define MAX_S (MAX_K + 1)
#define SUM_CAP ((size_t)1 << MAX_S)
#define LP_COLS (2 * MAX_M + 1)

typedef enum { UNKNOWN = -1, IMPOSSIBLE = 0, EXISTS = 1 } Decision;
static volatile sig_atomic_t interrupted = 0;
static uint64_t nodes = 0, node_limit = 0;
static double started, seconds_limit = 0;
static int equations[MAX_M][MAX_M];
static mpq_t point[MAX_M], saved_point[MAX_M];
static mpz_t integers[MAX_M];
static mpz_t *sum_layers;
static int chosen[MAX_S];
static int best_choice[MAX_S];
static mpq_t *tab;
static int basic[MAX_M];
static bool have_saved_point;

static void die(const char *s) { fprintf(stderr, "error: %s\n", s); exit(1); }
static double now(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) die("clock_gettime failed");
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}
static void on_signal(int sig) { (void)sig; interrupted = 1; }
static bool stopped(void) {
    return interrupted != 0 || (node_limit != 0 && nodes >= node_limit)
        || (seconds_limit > 0 && now() - started >= seconds_limit);
}
static void tick(void) { if (nodes != UINT64_MAX) ++nodes; }
static uint64_t natural(const char *s, uint64_t hi) {
    if (*s == '\0') die("empty argument");
    for (const char *p = s; *p; ++p) if (*p < '0' || *p > '9') die("expected nonnegative integer");
    errno = 0;
    char *end = NULL;
    unsigned long long x = strtoull(s, &end, 10);
    if (errno != 0 || end == NULL || *end != '\0' || x > hi) die("integer out of range");
    return (uint64_t)x;
}
static mpq_ptr cell(int r, int c) { return tab[(size_t)r * LP_COLS + (size_t)c]; }
static mpz_ptr sums(int level, size_t j) { return sum_layers[(size_t)level * SUM_CAP + j]; }

/* Full exact phase-I simplex. rows==0 gives unit gaps. */
static void verify_feasible(int m,int rows) {
    mpq_t gap[MAX_M],sum,term;
    mpq_inits(sum,term,NULL);
    for(int j=0;j<m;++j) {
        mpq_init(gap[j]);
        mpq_set(gap[j],point[j]);
        if(j) mpq_sub(gap[j],gap[j],point[j-1]);
        if(mpq_sgn(gap[j])<=0) die("invalid LP point: nonpositive gap");
    }
    for(int i=0;i<rows;++i) {
        mpq_set_ui(sum,0,1);
        for(int j=0;j<m;++j) {
            mpq_set_si(term,(long)equations[i][j],1);
            mpq_mul(term,term,gap[j]); mpq_add(sum,sum,term);
        }
        if(mpq_sgn(sum)!=0) die("invalid LP point: equation failed");
    }
    for(int j=0;j<m;++j) mpq_clear(gap[j]);
    mpq_clears(sum,term,NULL);
}
/* Independently check a Farkas certificate extracted from the final tableau. */
static void verify_infeasible(int m,int rows) {
    mpq_t dual[MAX_M],sum,term;
    mpq_inits(sum,term,NULL);
    for(int i=0;i<rows;++i) {
        mpq_init(dual[i]); mpq_set_si(dual[i],-1,1);
        mpq_sub(dual[i],dual[i],cell(rows,m+i));
        int b=0; for(int j=0;j<m;++j) b-=equations[i][j];
        if(b<0) mpq_neg(dual[i],dual[i]);
    }
    for(int j=0;j<m;++j) {
        mpq_set_ui(sum,0,1);
        for(int i=0;i<rows;++i) {
            mpq_set_si(term,(long)equations[i][j],1);
            mpq_mul(term,term,dual[i]); mpq_add(sum,sum,term);
        }
        if(mpq_sgn(sum)<0) die("invalid infeasibility certificate: coefficient");
    }
    mpq_set_ui(sum,0,1);
    for(int i=0;i<rows;++i) {
        int b=0; for(int j=0;j<m;++j) b-=equations[i][j];
        mpq_set_si(term,(long)b,1);
        mpq_mul(term,term,dual[i]); mpq_add(sum,sum,term);
    }
    if(mpq_sgn(sum)>=0) die("invalid infeasibility certificate: RHS");
    for(int i=0;i<rows;++i) mpq_clear(dual[i]);
    mpq_clears(sum,term,NULL);
}
static Decision feasible(int m, int rows, bool obey_limits) {
    if (obey_limits && stopped()) return UNKNOWN;
    if (obey_limits) tick();
    int cols = m + rows, rhs = cols;
    for (int i = 0; i <= rows; ++i)
        for (int j = 0; j <= cols; ++j) mpq_set_ui(cell(i,j),0,1);
    for (int i = 0; i < rows; ++i) {
        int b = 0;
        for (int j = 0; j < m; ++j) b -= equations[i][j];
        int sign = b < 0 ? -1 : 1;
        for (int j = 0; j < m; ++j) mpq_set_si(cell(i,j),(long)(sign * equations[i][j]),1);
        mpq_set_ui(cell(i,m+i),1,1);
        mpq_set_si(cell(i,rhs),(long)(sign*b),1);
        basic[i] = m+i;
    }
    for (int j = m; j < cols; ++j) mpq_set_si(cell(rows,j),-1,1);
    for (int i = 0; i < rows; ++i) {
        for (int j = 0; j < cols; ++j) mpq_add(cell(rows,j),cell(rows,j),cell(i,j));
        mpq_sub(cell(rows,rhs),cell(rows,rhs),cell(i,rhs));
    }
    mpq_t factor, ratio, best_ratio, temp;
    mpq_inits(factor,ratio,best_ratio,temp,NULL);
    Decision answer = IMPOSSIBLE;
    for (;;) {
        if (obey_limits && stopped()) { answer=UNKNOWN; break; }
        int enter=-1;
        for (int j=0;j<cols;++j) if(mpq_sgn(cell(rows,j))>0) { enter=j; break; }
        if (enter<0) {
            if (mpq_sgn(cell(rows,rhs))==0) {
                for (int j=0;j<m;++j) mpq_set_ui(point[j],0,1);
                for (int i=0;i<rows;++i) if(basic[i]<m) mpq_set(point[basic[i]],cell(i,rhs));
                mpq_set_ui(temp,1,1);
                for (int j=0;j<m;++j) mpq_add(point[j],point[j],temp);
                for (int j=1;j<m;++j) mpq_add(point[j],point[j],point[j-1]);
                answer=EXISTS;
            }
            break;
        }
        int leave=-1;
        for(int i=0;i<rows;++i) if(mpq_sgn(cell(i,enter))>0) {
            mpq_div(ratio,cell(i,rhs),cell(i,enter));
            int cmp=leave<0 ? -1 : mpq_cmp(ratio,best_ratio);
            if(leave<0 || cmp<0 || (cmp==0 && basic[i]<basic[leave])) {
                leave=i; mpq_set(best_ratio,ratio);
            }
        }
        if(leave<0) die("phase-I objective unexpectedly unbounded");
        mpq_set(factor,cell(leave,enter));
        for(int j=0;j<=cols;++j) mpq_div(cell(leave,j),cell(leave,j),factor);
        for(int i=0;i<rows;++i) if(i!=leave) {
            mpq_set(factor,cell(i,enter));
            if(mpq_sgn(factor)==0) continue;
            for(int j=0;j<=cols;++j) {
                mpq_mul(temp,factor,cell(leave,j));
                mpq_sub(cell(i,j),cell(i,j),temp);
            }
        }
        mpq_set(factor,cell(rows,enter));
        for(int j=0;j<cols;++j) {
            mpq_mul(temp,factor,cell(leave,j));
            mpq_sub(cell(rows,j),cell(rows,j),temp);
        }
        mpq_mul(temp,factor,cell(leave,rhs));
        mpq_add(cell(rows,rhs),cell(rows,rhs),temp);
        basic[leave]=enter;
    }
    mpq_clears(factor,ratio,best_ratio,temp,NULL);
    if(answer==EXISTS) verify_feasible(m,rows);
    else if(answer==IMPOSSIBLE) verify_infeasible(m,rows);
    return answer;
}

static void integerize(int m) {
    mpz_t lcm, q;
    mpz_inits(lcm,q,NULL); mpz_set_ui(lcm,1);
    for(int i=0;i<m;++i) mpz_lcm(lcm,lcm,mpq_denref(point[i]));
    for(int i=0;i<m;++i) {
        mpz_divexact(q,lcm,mpq_denref(point[i]));
        mpz_mul(integers[i],q,mpq_numref(point[i]));
    }
    mpz_clears(lcm,q,NULL);
}

/* Old sums and old sums+x must be disjoint; merge them exactly. */
static bool extend_sums(int depth, int vertex) {
    size_t len=(size_t)1 << depth, i=0,j=0,out=0;
    mpz_t shifted; mpz_init(shifted);
    while(i<len || j<len) {
        if(j==len) { mpz_set(sums(depth+1,out++),sums(depth,i++)); continue; }
        mpz_add(shifted,sums(depth,j),integers[vertex]);
        if(i==len) { mpz_set(sums(depth+1,out++),shifted); ++j; continue; }
        int cmp=mpz_cmp(sums(depth,i),shifted);
        if(cmp==0) { mpz_clear(shifted); return false; }
        if(cmp<0) mpz_set(sums(depth+1,out++),sums(depth,i++));
        else { mpz_set(sums(depth+1,out++),shifted); ++j; }
    }
    mpz_clear(shifted); return true;
}
static Decision find_subset(int m,int want,int depth,int begin,bool obey_limits) {
    if(obey_limits && stopped()) return UNKNOWN;
    if(depth==want) { memcpy(best_choice,chosen,(size_t)want*sizeof(*chosen)); return EXISTS; }
    for(int v=begin;v<=m-(want-depth);++v) {
        if(!extend_sums(depth,v)) continue;
        chosen[depth]=v;
        Decision d=find_subset(m,want,depth+1,v+1,obey_limits);
        if(d!=IMPOSSIBLE) return d;
    }
    return IMPOSSIBLE;
}

/* Searches positive sets of size m with d(C)<=k, over ALL positive reals. */
static Decision search(int m,int k,int depth) {
    static double last_report=0;
    double elapsed=now()-started;
    if(elapsed-last_report>=10) {
        fprintf(stderr,"  m=%d k=%d depth=%d nodes=%" PRIu64 ", %.1fs\n",m,k,depth,nodes,elapsed);
        last_report=elapsed;
    }
    Decision lp=feasible(m,depth,true);
    if(lp!=EXISTS) return lp;
    integerize(m);
    Decision sub=find_subset(m,k+1,0,0,true);
    if(sub==UNKNOWN) return UNKNOWN;
    if(sub==IMPOSSIBLE) {
        for(int i=0;i<m;++i) mpq_set(saved_point[i],point[i]);
        have_saved_point=true;
        return EXISTS;
    }
    if(depth>=m) die("independence/depth invariant failed");
    int selected[MAX_S]; memcpy(selected,best_choice,(size_t)(k+1)*sizeof(*selected));
    uint64_t total=1;
    for(int i=0;i<k+1;++i) total*=3;
    for(uint64_t code=1;code<total;++code) {
        if(stopped()) return UNKNOWN;
        uint64_t v=code;
        int coeff[MAX_M]={0};
        bool seen=false,positive=false,negative=false,orientation=true;
        for(int i=0;i<k+1;++i) {
            int digit=(int)(v%3); v/=3;
            int a=digit==2 ? -1 : digit;
            if(a!=0 && !seen) { seen=true; if(a<0) orientation=false; }
            if(a>0) positive=true;
            if(a<0) negative=true;
            coeff[selected[i]]=a;
        }
        if(!orientation || !positive || !negative) continue;
        int suffix=0; bool pos=false,neg=false;
        for(int j=m-1;j>=0;--j) {
            suffix+=coeff[j]; equations[depth][j]=suffix;
            if(suffix>0) pos=true;
            if(suffix<0) neg=true;
        }
        /* A same-sign nonzero gap combination cannot vanish for positive gaps. */
        if(!pos || !neg) continue;
        Decision d=search(m,k,depth+1);
        if(d!=IMPOSSIBLE) return d;
    }
    return IMPOSSIBLE;
}

static void show_point(int m) {
    if(!have_saved_point) die("missing counterexample");
    fputs("  positive witness: {",stderr);
    for(int i=0;i<m;++i) {
        if(i) fputc(',',stderr);
        if(gmp_fprintf(stderr,"%Qd",saved_point[i])<0) die("stderr write failed");
    }
    fputs("}\n",stderr);
}
static int candidate_size(int m) {
    unsigned long count=1;
    for(int i=0;i<m;++i) {
        if(!mpz_fits_ulong_p(integers[i])) die("candidate outside small-integer bound");
        unsigned long x=mpz_get_ui(integers[i]);
        if(x>ULONG_MAX-count) die("candidate sum overflow");
        count+=x;
    }
    int upper=0;
    for(;count>=2;count/=2) ++upper;
    if(upper>m) upper=m;
    if(upper>MAX_K) die("upper bound outside subset workspace");
    for(int k=upper;k>0;--k) {
        Decision d=find_subset(m,k,0,0,true);
        if(d==UNKNOWN) return -1;
        if(d==EXISTS) return k;
    }
    return 0;
}
static int interval_upper(int m) {
    for(int i=0;i<m;++i) mpz_set_ui(integers[i],(unsigned long)(i+1));
    int a=candidate_size(m);
    if(a<0) return -1;
    static const unsigned long seed[13]={1,2,3,4,5,6,7,8,9,10,12,13,15};
    for(int i=0;i<m;++i) mpz_set_ui(integers[i],i<13 ? seed[i] : (unsigned long)(i+3));
    int b=candidate_size(m);
    if(b<0) return -1;
    return a<b ? a : b;
}
/* A failed candidate is not a proof of nonexistence; return IMPOSSIBLE only
 * to mean this heuristic did not supply a witness. The caller then searches. */
static Decision try_candidate(int m,int k) {
    static const unsigned long seed[13]={1,2,3,4,5,6,7,8,9,10,12,13,15};
    unsigned long total=1;
    for(int i=0;i<m;++i) {
        unsigned long x=i<13 ? seed[i] : (unsigned long)(i+3);
        mpz_set_ui(integers[i],x); total+=x;
    }
    Decision found=IMPOSSIBLE;
    if(((unsigned long)1<<(unsigned)(k+1))<=total)
        found=find_subset(m,k+1,0,0,true);
    if(found==UNKNOWN) return UNKNOWN;
    if(found==EXISTS) return IMPOSSIBLE;
    for(int i=0;i<m;++i) {
        mpq_set_z(saved_point[i],integers[i]);
    }
    have_saved_point=true;
    return EXISTS;
}
static int universal_lower(int m) {
    int k=0; unsigned long capacity=0,power=1;
    while(capacity<(unsigned long)m) {
        ++k; power*=3; capacity=(power-1)/2;
    }
    return k;
}
static void initialize(void) {
    sum_layers=calloc((MAX_S+1)*SUM_CAP,sizeof(*sum_layers));
    tab=calloc((MAX_M+1)*LP_COLS,sizeof(*tab));
    if(!sum_layers || !tab) die("workspace allocation failed");
    for(size_t i=0;i<(MAX_S+1)*SUM_CAP;++i) mpz_init(sum_layers[i]);
    for(size_t i=0;i<(MAX_M+1)*LP_COLS;++i) mpq_init(tab[i]);
    for(int i=0;i<MAX_M;++i) { mpq_init(point[i]); mpq_init(saved_point[i]); mpz_init(integers[i]); }
}
static void cleanup(void) {
    for(size_t i=0;i<(MAX_S+1)*SUM_CAP;++i) mpz_clear(sum_layers[i]);
    for(size_t i=0;i<(MAX_M+1)*LP_COLS;++i) mpq_clear(tab[i]);
    for(int i=0;i<MAX_M;++i) { mpq_clear(point[i]); mpq_clear(saved_point[i]); mpz_clear(integers[i]); }
    free(sum_layers); free(tab);
}
/* Independent direct oracle on at most six signed integers, absolute sum<=21. */
static int oracle_max(const int *a,int m) {
    int best=0;
    unsigned total=1U<<(unsigned)m;
    for(unsigned mask=0;mask<total;++mask) {
        int count=0;
        for(int j=0;j<m;++j) if(mask & (1U<<(unsigned)j)) { ++count; }
        if(count<=best) continue;
        bool seen[43]={false},ok=true;
        unsigned sub=mask;
        for(;;) {
            /* Compute each signed subset sum directly. */
            int sum=0;
            for(int j=0;j<m;++j) if(sub & (1U<<(unsigned)j)) sum+=a[j];
            if(sum < -21 || sum>21) die("oracle index bound");
            if(seen[sum+21]) { ok=false; break; }
            seen[sum+21]=true;
            if(sub==0) break;
            sub=(sub-1U)&mask;
        }
        if(ok) best=count;
    }
    return best;
}
static void self_test(void) {
    for(int code=0;code<729;++code) {
        int v=code,a[3],b[3],cross[3];
        for(int j=0;j<3;++j) { a[j]=v%3-1; v/=3; }
        for(int j=0;j<3;++j) { b[j]=v%3-1; v/=3; }
        cross[0]=a[1]*b[2]-a[2]*b[1];
        cross[1]=a[2]*b[0]-a[0]*b[2];
        cross[2]=a[0]*b[1]-a[1]*b[0];
        bool rank2=false;
        for(int j=0;j<3;++j) if(cross[j]) rank2=true;
        bool expected;
        if(rank2) expected=(cross[0]>0 && cross[1]>0 && cross[2]>0)
                            || (cross[0]<0 && cross[1]<0 && cross[2]<0);
        else {
            bool azero=a[0]==0 && a[1]==0 && a[2]==0;
            int *r=azero ? b : a;
            bool pos=false,neg=false,nonzero=false;
            for(int j=0;j<3;++j) { if(r[j]>0) pos=true; if(r[j]<0) neg=true; if(r[j]) nonzero=true; }
            expected=!nonzero || (pos && neg);
        }
        for(int j=0;j<3;++j) { equations[0][j]=a[j]; equations[1][j]=b[j]; }
        Decision d=feasible(3,2,false);
        if((d==EXISTS)!=expected) die("LP rank-oracle mismatch");
    }
    for(int code=0;code<729;++code) {
        int v=code,a[6],positive[6],m=0;
        for(int j=1;j<=6;++j) {
            int digit=v%3; v/=3;
            if(digit) { a[m]=digit==1 ? j : -j; positive[m]=j; ++m; }
        }
        int expected=oracle_max(a,m);
        if(oracle_max(positive,m)!=expected) die("sign invariance mismatch");
        for(int j=0;j<m;++j) mpz_set_ui(integers[j],(unsigned long)positive[j]);
        for(int want=1;want<=m;++want) {
            Decision d=find_subset(m,want,0,0,false);
            if((d==EXISTS)!=(want<=expected)) die("subset-oracle mismatch");
        }
    }
    if(feasible(MAX_M,0,false)!=EXISTS) die("maximum-size LP test");
    for(int i=0;i<MAX_M;++i) equations[0][i]=1;
    if(feasible(MAX_M,1,false)!=IMPOSSIBLE) die("maximum-size infeasibility test");
    for(int i=0;i<MAX_M;++i) for(int j=0;j<MAX_M;++j) equations[i][j]=i==j ? 1 : 0;
    if(feasible(MAX_M,MAX_M,false)!=IMPOSSIBLE) die("maximum-size full-rank test");
    for(int j=0;j<MAX_S;++j) {
        mpz_set_ui(integers[j],1); mpz_mul_2exp(integers[j],integers[j],(mp_bitcnt_t)j);
    }
    if(find_subset(MAX_S,MAX_S,0,0,false)!=EXISTS) die("maximum subset workspace test");
    fputs("self-test passed: 729 exact LP systems, 729 signed sets, workspace boundaries\n",stderr);
}
static void usage(const char *name) {
    fprintf(stderr,"Usage: %s NMAX [SECONDS] [--nodes LIMIT]\n"
            "       %s --decide M K [SECONDS] [--nodes LIMIT]\n"
            "       %s --self-test\nNMAX:1..%d; M:1..%d; K:0..min(M,%d). SECONDS:0..31536000 (0 unlimited).\n",
            name,name,name,MAX_N,MAX_M,MAX_K);
}
int main(int argc,char **argv) {
    bool decide=false,test=false;
    int nmax=0,m=0,k=0,pos=1;
    if(argc<2) { usage(argv[0]); return 1; }
    if(strcmp(argv[pos],"--self-test")==0) { test=true; ++pos; }
    else if(strcmp(argv[pos],"--decide")==0) {
        decide=true; ++pos;
        if(argc-pos<2) { usage(argv[0]); return 1; }
        m=(int)natural(argv[pos++],MAX_M); k=(int)natural(argv[pos++],MAX_K);
        if(m==0 || k>m) die("invalid M,K");
    } else { nmax=(int)natural(argv[pos++],MAX_N); if(nmax==0) die("NMAX must be positive"); }
    if(pos<argc && strcmp(argv[pos],"--nodes")!=0 && !test)
        seconds_limit=(double)natural(argv[pos++],31536000);
    if(pos<argc && strcmp(argv[pos],"--nodes")==0 && !test) {
        ++pos; if(pos>=argc) die("--nodes needs a value");
        node_limit=natural(argv[pos++],UINT64_MAX);
    }
    if(pos!=argc) { usage(argv[0]); return 1; }
    if(signal(SIGINT,on_signal)==SIG_ERR || signal(SIGTERM,on_signal)==SIG_ERR) die("signal setup failed");
    initialize(); started=now(); int result=0;
    if(test) self_test();
    else if(decide) {
        Decision d;
        if(k>=m) {
            for(int i=0;i<m;++i) mpq_set_ui(saved_point[i],(unsigned long)(i+1),1);
            have_saved_point=true; d=EXISTS;
        } else if(k<universal_lower(m)) d=IMPOSSIBLE;
        else {
            d=try_candidate(m,k);
            if(d==IMPOSSIBLE) d=search(m,k,0);
        }
        if(d==EXISTS) { puts("EXISTS"); show_point(m); }
        else if(d==IMPOSSIBLE) puts("IMPOSSIBLE");
        else { puts("UNKNOWN"); result=2; }
        fprintf(stderr,"nodes=%" PRIu64 ", %.3fs\n",nodes,now()-started);
    } else {
        int values[MAX_N+1]={0},done=1,last=0;
        for(m=1;m<=nmax/2;++m) {
            int lower=universal_lower(m); if(lower<last) lower=last;
            fprintf(stderr,"m=%d (n=%d,%d): checking constructive upper bounds\n",m,2*m,2*m+1);
            int upper=interval_upper(m);
            if(upper<0) { result=2; break; }
            if(lower>upper) die("bound invariant failed");
            fprintf(stderr,"  bounds %d..%d\n",lower,upper);
            while(lower<upper) {
                fprintf(stderr,"  decide d(C)<=%d\n",lower);
                Decision d=search(m,lower,0);
                if(d==UNKNOWN) break;
                if(d==EXISTS) { upper=lower; show_point(m); }
                else ++lower;
            }
            if(lower!=upper) {
                fprintf(stderr,"  UNKNOWN: f(%d)=f(%d) in %d..%d\n",2*m,2*m+1,lower,upper);
                result=2; break;
            }
            last=lower; values[2*m]=lower; done=2*m;
            if(2*m+1<=nmax) { values[2*m+1]=lower; done=2*m+1; }
            fprintf(stderr,"  f(%d)=f(%d)=%d, nodes=%" PRIu64 ", %.3fs\n",2*m,2*m+1,lower,nodes,now()-started);
        }
        for(int n=1;n<=done;++n) printf("%s%d",n==1 ? "" : ", ",values[n]);
        putchar('\n');
        if(result==2) fprintf(stderr,"Stopped; exact prefix n=1..%d only.\n",done);
    }
    if(ferror(stdout) || fflush(stdout)!=0 || ferror(stderr) || fflush(stderr)!=0) result=1;
    cleanup(); return result;
}
