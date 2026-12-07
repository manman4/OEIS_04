/*
 * A400627: minimum number of edges in a simple n-vertex graph in which
 * every induced subgraph on five vertices has maximum degree at least 3.
 * This is f(n,3) in Erdos Problem 614.
 *
 * The complement H has no five vertices inducing minimum degree >=2.
 * Compute its exact maximum M(n), then output n*(n-1)/2-M(n). No stored
 * sequence values, external extremal tables or probabilistic tests are used.
 *
 * The independently written canonical-generation/IPC engine is adapted from
 * this repository's A403075 C program. New neighbourhood restrictions and
 * direct five-subset verification are independently implemented here.
 * Only nauty's public API is used; no nauty/geng source is incorporated.
 *
 * Build in this directory (Homebrew, 64-bit nauty):
 *   nauty_prefix=$(brew --prefix nauty)
 *   cc -O3 -std=c11 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
 *     -isystem "$nauty_prefix/include" 400627_01.c \
 *     -L"$nauty_prefix/lib" -lnauty -o 400627_01
 * Run: ./400627_01 [NMAX [PROCS]], e.g. ./400627_01 25 8
 * Defaults: NMAX=12, PROCS=min(online CPUs,8). Supported: NMAX=1..40,
 * PROCS=1..64. These are representation limits, not runtime promises.
 * Timings/progress go to stderr; the exact completed prefix is output as a
 * comma-separated line on stdout at completion or interruption. No b-file,
 * checkpoint or temporary output file is written. SIGINT/SIGTERM and worker
 * failure never certify the unfinished term. POSIX/macOS/Linux only.
 * Auxiliary modes: --filter (graph6 -> 1 if H has a forbidden five-set),
 * --classes N (admissible canonical classes by edge count, N<=8),
 * --all-classes N (all canonical classes, N<=8), --self-test.
 *
 * Correctness:
 * - Inside a five-set, complementary degrees add to 4; max degree >=3
 *   in G is equivalent to some H-degree <=1. Absence of a forbidden
 *   five-set is hereditary under vertex/edge deletion. For n<=4 it is
 *   vacuous, so the complete complement gives answer 0.
 * - The exact root-neighbour restrictions and their proof are given below.
 *   A pair-clique cover only supplies a cardinality upper bound; it never
 *   substitutes a heuristic answer. Every final witness is also checked
 *   by direct enumeration of all five-subsets.
 * - Every isomorphism class has a minimum-degree deletion. Canonical
 *   deletion chooses an automorphism orbit using degree, invariant
 *   neighbour-degree/triangle counts and nauty labelling. Parent orbits
 *   select neighbourhood representatives; bounded orbit storage falls
 *   back to full canonical child graphs and exact equality, never to an
 *   approximate hash comparison. Thus every admissible class is covered.
 * - Adding a minimum-degree vertex of degree d to a k-vertex/e-edge parent
 *   requires d<=delta(parent)+1 and d*(k-1)<=2e. Every degree d-1 parent
 *   vertex must be a neighbour, and smaller parent degrees are impossible.
 *   Deleting a minimum-degree vertex from j vertices/E edges leaves at
 *   least E-floor(2E/j); this is nondecreasing in E. Repeated deletion gives
 *   necessary edge counts. The future DP maximizes over a relaxation of
 *   all such transitions using only smaller exact M values from THIS run.
 * - A final T-edge graph has minimum degree >=T-M(n-1). With n-k future
 *   vertices, current degrees must be >=T-M(n-1)-(n-k). Averaging vertex
 *   deletion gives (n-2)*E<=n*M(n-1). Exact witnessed extensions/gluings
 *   supply lower bounds; exhaustive failure at L+1 proves M(n)=L.
 * - Parallel workers partition the same deterministic DFS prefix modulo
 *   the process count. NO requires every worker to finish normally; YES
 *   requires a completed independently checked witness. IPC handles short
 *   transfers/EINTR, and failures are not interpreted as nonexistence.
 *
 * Bounds for n<=40: uint64_t masks use shifts <=40; edge counts <=780,
 * degree sums <=1521, incident triangles <=741 and combined invariants
 * <2^26. n*M(n-1)<=29640; future values -1..780 fit int16_t. Graph6 uses
 * <=131 characters, in a 144-byte buffer. Recursion depth <=40. Graph
 * hashes are bucket selectors only; products are <2^57 and exact rows
 * resolve collisions. Allocation multiplication/doubling is checked.
 * Canonical-orbit counters are bounded; class counts are checked for
 * overflow (enumeration modes support n<=8). Floating point is timing only.
 */
#if defined(__APPLE__)
#define _DARWIN_C_SOURCE
#endif
#define _POSIX_C_SOURCE 200809L
#include <nauty/nauty.h>
#include <errno.h>
#include <limits.h>
#include <signal.h>
#include <poll.h>
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

enum { MAXV=40, MAXE=780, MAXPROCS=64, GENCAP=128, ORBITCAP=4096 };
static int target_n, target_e, needed[MAXV+1], exact[MAXV+1], best;
struct witness { int n,e; uint64_t a[MAXV]; };
static struct witness proved[MAXV+1];
static uint64_t found_graph[MAXV];
static int16_t future[MAXV+1][MAXE+1][MAXV+1];
static int split_depth, workers=1, worker_id, residue;
static volatile sig_atomic_t interrupted;
static void on_signal(int sig) { interrupted=sig; }
static void die(const char *s) { fprintf(stderr,"Error: %s\n",s); exit(2); }
static int pc(uint64_t x) { return __builtin_popcountll((unsigned long long)x); }
static int first(uint64_t x) { return __builtin_ctzll((unsigned long long)x); } /* only nonzero x */
static uint64_t vb(int v) { return UINT64_C(1) << (unsigned)v; }
static uint64_t all_vertices(int n) { return vb(n)-UINT64_C(1); }
static int min_int(int a,int b) { return a<b?a:b; }
static int max_int(int a,int b) { return a>b?a:b; }
static double seconds(void) {
    struct timespec t;
    if(clock_gettime(CLOCK_MONOTONIC,&t)!=0) die("clock_gettime failed");
    return (double)t.tv_sec+(double)t.tv_nsec/1e9;
}

/* Direct definition: independent of the neighbourhood restrictions. */
static int contains_bad5(int n,const uint64_t *a) {
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++)
    for(int k=j+1;k<n;k++) for(int l=k+1;l<n;l++)
    for(int m=l+1;m<n;m++) {
        const uint64_t s=vb(i)|vb(j)|vb(k)|vb(l)|vb(m);
        if(pc(a[i]&s)>=2 && pc(a[j]&s)>=2 && pc(a[k]&s)>=2 &&
           pc(a[l]&s)>=2 && pc(a[m]&s)>=2) return 1;
    }
    return 0;
}
struct restrictions { int n; const uint64_t *a; uint64_t pair[MAXV]; };
static int enumeration_mode, unrestricted_mode;
static uint64_t class_counts[MAXE+1];
/* A forbidden root set with exactly two root neighbours u,v has two other
 * old vertices a,b. If ab is absent they are two common neighbours of u,v.
 * If ab is present, either u-a-b-v is a 3-edge path (up to reversal), or
 * a,b form a triangle with one endpoint and uv is an edge. These conditions
 * are also sufficient. Extra root edges cannot repair a forbidden set. */
static void make_restrictions(int n,const uint64_t *a,struct restrictions *r) {
    r->n=n;r->a=a;memset(r->pair,0,sizeof r->pair);
    if(unrestricted_mode) return;
    int triangles[MAXV]={0};
    for(int u=0;u<n;u++) {
        int twice=0;
        for(uint64_t t=a[u];t;) {int v=first(t);t&=t-1u;twice+=pc(a[u]&a[v]);}
        triangles[u]=twice/2;
    }
    for(int u=0;u<n;u++) for(int v=u+1;v<n;v++) {
        const int common=pc(a[u]&a[v]);int bad=common>=2;
        if(!bad && (a[u]&vb(v)) && (triangles[u]>common || triangles[v]>common)) bad=1;
        if(!bad) {
            const uint64_t right=a[v]&~vb(u);
            for(uint64_t t=a[u]&~vb(v);t && !bad;) {
                const int w=first(t);t&=t-1u;
                if(a[w]&right) bad=1;
            }
        }
        if(bad) {r->pair[u]|=vb(v);r->pair[v]|=vb(u);}
    }
}
/* Remaining minimal forbidden neighbour sets have size three or four.
 * Three neighbours sharing an old neighbour give K_{2,3}; four neighbours
 * containing two disjoint old edges give two triangles sharing the root.
 * For completeness, in any forbidden root+Q (|Q|=4), each old Q-degree is
 * >=1. Let R be Q's degree-one vertices: |R|<=2 is a forbidden pair above;
 * |R|=3 is a star and a forbidden triple; |R|=4 is a matching and a
 * forbidden quadruple. Thus the restrictions are exact, not heuristics. */
static int neighbourhood_valid(uint64_t s,const struct restrictions *r) {
    if(unrestricted_mode) return 1;
    for(uint64_t t=s;t;) {
        const int u=first(t);t&=t-1u;
        if(r->pair[u]&s) return 0;
    }
    for(int v=0;v<r->n;v++) if(pc(r->a[v]&s)>=3) return 0;
    for(uint64_t t=s;t;) {
        const int u=first(t);t&=t-1u;
        for(uint64_t q=r->a[u]&t;q;) {
            const int v=first(q);q&=q-1u;
            const uint64_t rest=s&~(vb(u)|vb(v));
            for(uint64_t z=rest;z;) {
                const int w=first(z);z&=z-1u;
                if(r->a[w]&rest) return 0;
            }
        }
    }
    return 1;
}
/* Assuming S is valid, return all additional vertices making it invalid.
 * Bounds only grow as S grows, so removing these candidates loses no set. */
static uint64_t forbidden_next(uint64_t s,const struct restrictions *r) {
    if(unrestricted_mode) return 0;
    uint64_t ban=0;int twice_edges=0;
    for(uint64_t t=s;t;) {
        const int u=first(t);t&=t-1u;
        ban|=r->pair[u];twice_edges+=pc(r->a[u]&s);
    }
    for(int v=0;v<r->n;v++) if(pc(r->a[v]&s)>=2) ban|=r->a[v];
    const int edges=twice_edges/2;
    for(uint64_t t=s;t;) {
        const int u=first(t);t&=t-1u;
        if(edges>pc(r->a[u]&s)) ban|=r->a[u];
    }
    return ban&~s;
}
/* A greedy partition into cliques of the forbidden-pair graph gives an
 * upper bound on the size of any allowed neighbourhood. Stop as soon as
 * the bound reaches 'need': then it cannot reject this branch. */
static int pair_cover(uint64_t cand,const struct restrictions *r,int need) {
    int groups=0;
    while(cand && groups<need) {
        ++groups;uint64_t possible=cand;
        while(possible) {
            const int u=first(possible);cand&=~vb(u);
            possible&=cand&r->pair[u];
        }
    }
    return groups;
}
/* Small, bounded invariants, with no hashing or modular arithmetic. */
static int invariant(const uint64_t *a,int x) {
    int sum=0, twice_tri=0;
    for(uint64_t s=a[x];s;) {
        const int y=first(s);s^=vb(y);
        sum+=pc(a[y]);twice_tri+=pc(a[x]&a[y]);
    }
    return sum*1024+twice_tri/2; /* <=1558245 for n<=40 */
}
static void to_nauty(int n,const uint64_t *a,graph *g,int *lab,int *ptn) {
    int key[MAXV];
    EMPTYGRAPH(g,1,n);
    for(int x=0;x<n;x++) {
        key[x]=pc(a[x])*1048576+invariant(a,x); /* < 2^26 */
        lab[x]=x;
        for(int y=x+1;y<n;y++) if(a[x]&vb(y)) ADDONEEDGE(g,x,y,1);
    }
    for(int i=1;i<n;i++) {
        const int v=lab[i];int j=i;
        while(j>0 && key[lab[j-1]]>key[v]) {lab[j]=lab[j-1];--j;}
        lab[j]=v;
    }
    for(int i=0;i<n;i++) ptn[i]=(i+1<n && key[lab[i]]==key[lab[i+1]])?1:0;
}
static int quick_canonical(int n,const uint64_t *a) {
    const int v=n-1,d=pc(a[v]),key=invariant(a,v);
    int tied=0;
    for(int x=0;x<v;x++) if(pc(a[x])==d) {
        const int z=invariant(a,x);
        if(z>key) return 0;
        if(z==key) tied=1;
    }
    return tied?2:1;
}
static int canonical(int n,const uint64_t *a,graph *canon) {
    graph g[MAXV];int lab[MAXV],ptn[MAXV],orbits[MAXV];statsblk stats;
    DEFAULTOPTIONS_GRAPH(options);
    options.getcanon=TRUE;options.defaultptn=FALSE;
    to_nauty(n,a,g,lab,ptn);
    densenauty(g,lab,ptn,orbits,&options,&stats,1,n,canon);
    if(stats.errstatus) die("nauty canonical labelling failed");
    const int v=n-1,d=pc(a[v]),key=invariant(a,v);
    for(int i=n-1;i>=0;i--) {
        const int x=lab[i];
        if(pc(a[x])==d && invariant(a,x)==key) return orbits[x]==orbits[v];
    }
    die("missing canonical deletion vertex");return 0;
}

/* Exact per-parent child set; full canonical graphs, not hash fingerprints. */
struct entry { int used; graph g[MAXV]; };
struct seen { struct entry *p;size_t cap,len;int n; };
/* Hashes only select buckets: full canonical rows are still compared.
 * h<2^32, the fold<2^32, and the product below is <2^57. */
static size_t graph_hash(const graph *g,int n) {
    uint64_t h=UINT64_C(2166136261);
    for(int i=0;i<n;i++) {
        const uint64_t v=(uint64_t)g[i];
        uint64_t fold=(v&UINT64_C(4294967295))^(v>>32);
        fold^=fold>>16;fold^=fold>>8;
        h=((h^fold)*UINT64_C(16777619))&UINT64_C(4294967295);
    }
    return (size_t)h;
}
static void grow_seen(struct seen *s) {
    if(s->cap>SIZE_MAX/2) die("canonical set capacity overflow");
    const size_t cap=s->cap?2*s->cap:64;
    if(cap>SIZE_MAX/sizeof(struct entry)) die("canonical set size overflow");
    struct entry *p=calloc(cap,sizeof *p);
    if(!p) die("cannot allocate canonical set");
    for(size_t i=0;i<s->cap;i++) if(s->p[i].used) {
        size_t h=graph_hash(s->p[i].g,s->n)&(cap-1);
        while(p[h].used) h=(h+1)&(cap-1);
        p[h]=s->p[i];
    }
    free(s->p);s->p=p;s->cap=cap;
}
static int insert_seen(struct seen *s,const graph *g) {
    if(!s->cap || s->len>=s->cap/2) grow_seen(s);
    size_t h=graph_hash(g,s->n)&(s->cap-1);
    while(s->p[h].used) {
        if(memcmp(s->p[h].g,g,(size_t)s->n*sizeof *g)==0) return 0;
        h=(h+1)&(s->cap-1);
    }
    s->p[h].used=1;memcpy(s->p[h].g,g,(size_t)s->n*sizeof *g);++s->len;
    return 1;
}

/* Parent automorphism generators: bounded storage, exact orbit traversal.
 * If a bound is exceeded, FALL BACK to full canonical children, never prune.
 */
struct group { int n,ng,overflow,ready,cap;int (*perm)[MAXV]; };
static struct group *collecting;
static void collect(int count,int *p,int *orb,int norb,int stab,int n) {
    (void)count;(void)orb;(void)norb;(void)stab;
    if(!collecting) return;
    if(collecting->ng==GENCAP) {collecting->overflow=1;return;}
    if(n!=collecting->n) die("inconsistent automorphism size");
    if(collecting->ng==collecting->cap) {
        const int cap=collecting->cap?2*collecting->cap:4; /* at most GENCAP */
        int (*perm)[MAXV]=realloc(collecting->perm,(size_t)cap*sizeof *perm);
        if(!perm) die("cannot allocate automorphism generators");
        collecting->perm=perm;collecting->cap=cap;
    }
    memcpy(collecting->perm[collecting->ng],p,(size_t)n*sizeof *p);++collecting->ng;
}
static void parent_group(int k,const uint64_t *a,struct group *gp) {
    graph g[MAXV];int lab[MAXV],ptn[MAXV],orb[MAXV];statsblk stats;
    DEFAULTOPTIONS_GRAPH(options);
    options.defaultptn=FALSE;options.userautomproc=collect;
    gp->n=k;gp->ng=0;gp->overflow=0;
    to_nauty(k,a,g,lab,ptn);collecting=gp;
    densenauty(g,lab,ptn,orb,&options,&stats,1,k,NULL);collecting=NULL;
    if(stats.errstatus) die("nauty automorphism calculation failed");
    gp->ready=1;
}
/* Return 0 if not minimal, 1 if minimal, 2 if traversal storage is exhausted. */
static int orbit_min(uint64_t s,const struct group *gp) {
    if(gp->overflow) return 2;
    if(gp->ng==0) return 1;
    uint64_t list[ORBITCAP],keys[2*ORBITCAP];
    unsigned char used[2*ORBITCAP]={0};
    int len=1;list[0]=s;
    size_t h=((size_t)s^(size_t)(s>>16))&(2*ORBITCAP-1);
    used[h]=1;keys[h]=s;
    for(int i=0;i<len;i++) for(int j=0;j<gp->ng;j++) {
        uint64_t image=0;
        for(uint64_t t=list[i];t;) {const int x=first(t);t^=vb(x);image|=vb(gp->perm[j][x]);}
        if(image<s) return 0;
        h=((size_t)image^(size_t)(image>>16))&(2*ORBITCAP-1);
        while(used[h] && keys[h]!=image) h=(h+1)&(2*ORBITCAP-1);
        if(!used[h]) {
            if(len==ORBITCAP) return 2;
            used[h]=1;keys[h]=image;list[len++]=image;
        }
    }
    return 1;
}

static int degree_floor(int k) {
    if(enumeration_mode) return 0;
    return max_int(0,target_e-exact[target_n-1]-(target_n-k));
}
static void build_bounds(int goal) {
    target_e=goal;needed[target_n]=target_e;
    for(int j=target_n;j>1;j--) needed[j-1]=needed[j]-2*needed[j]/j;
    memset(future,0xff,sizeof future);
    for(int e=0;e<=MAXE;e++) for(int d=0;d<=MAXV;d++) future[target_n][e][d]=(int16_t)e;
    for(int k=target_n-1;k>=1;k--) for(int e=0;e<=k*(k-1)/2;e++)
        for(int delta=0;delta<k;delta++) {
            int hi=min_int(k,delta+1);
            if(k>=2) hi=min_int(hi,2*e/(k-1));
            if(k+1<target_n) hi=min_int(hi,exact[k+1]-e);
            int out=-1;
            for(int d=0;d<=hi;d++) out=max_int(out,future[k+1][e+d][d]);
            future[k][e][delta]=(int16_t)out;
        }
}
static void generate(int k,const uint64_t *a,int e);
struct context {
    int k,e,d,found;
    const uint64_t *a;
    const struct restrictions *r;
    struct seen *seen;
    struct group *gp;
};
static void pick(struct context *cx,uint64_t s,uint64_t cand,int left) {
    if(interrupted || cx->found || best>=target_e) return;
    if(pc(cand)<left || (left>=2 && pair_cover(cand,cx->r,left)<left)) return;
    if(left==0) {
        if(cx->k+1==target_n && !enumeration_mode) {
            memset(found_graph,0,sizeof found_graph);
            for(int x=0;x<cx->k;x++) found_graph[x]=cx->a[x]|((s&vb(x))?vb(cx->k):0);
            found_graph[cx->k]=s;
            cx->found=1;return;
        }
        uint64_t child[MAXV];
        for(int x=0;x<cx->k;x++) child[x]=cx->a[x]|((s&vb(x))?vb(cx->k):0);
        child[cx->k]=s;
        const int q=quick_canonical(cx->k+1,child);
        if(!q) return;
        if(q==1) {
            if(!cx->gp->ready) parent_group(cx->k,cx->a,cx->gp);
            const int om=orbit_min(s,cx->gp);
            if(om==0) return;
            if(om==1) {generate(cx->k+1,child,cx->e+cx->d);return;}
        }
        graph cg[MAXV];
        if(canonical(cx->k+1,child,cg) && insert_seen(cx->seen,cg)) generate(cx->k+1,child,cx->e+cx->d);
        return;
    }
    while(cand && !cx->found && !interrupted && best<target_e) {
        if(pc(cand)<left || (left>=2 && pair_cover(cand,cx->r,left)<left)) return;
        const int x=first(cand);cand^=vb(x);
        const uint64_t next=s|vb(x);
        pick(cx,next,cand&~forbidden_next(next,cx->r),left-1);
    }
}
static void generate(int k,const uint64_t *a,int e) {
    if(interrupted || best>=target_e) return;
    if(k==split_depth) {
        const int owner=residue;residue=(residue+1)%workers;
        if(owner!=worker_id) return;
    }
    if(enumeration_mode && k==target_n) {
        if(class_counts[e]==UINT64_MAX) die("class counter overflow");
        ++class_counts[e];return;
    }
    int degree[MAXV],delta=k;
    for(int x=0;x<k;x++) {degree[x]=pc(a[x]);delta=min_int(delta,degree[x]);}
    if(future[k][e][delta]<target_e || delta<degree_floor(k)) return;
    const int lo=max_int(degree_floor(k+1),max_int(0,needed[k+1]-e));
    int hi=min_int(k,delta+1);
    if(k>=2) hi=min_int(hi,2*e/(k-1));
    if(k+1<target_n) hi=min_int(hi,exact[k+1]-e);
    if(lo>hi) return;
    struct restrictions r;make_restrictions(k,a,&r);
    struct seen seen={NULL,0,0,k+1};
    struct group gp;
    gp.n=0;gp.ng=0;gp.overflow=0;gp.ready=0;gp.cap=0;gp.perm=NULL;
    /* perm[j][x] is written by collect before ng advances past j;
     * orbit_min reads only j<ng and x<gp.n. No bulk initialization needed. */
    for(int step=0;step<=hi-lo && !interrupted && best<target_e;step++) {
        const int d=(k+1==target_n)?hi-step:lo+step;
        if(k+1==target_n && e+d<=best) break;
        if(future[k+1][e+d][d]<target_e) continue;
        uint64_t forced=0;int ok=1;
        for(int x=0;x<k;x++) {
            if(degree[x]<d-1) ok=0;
            if(degree[x]==d-1) forced|=vb(x);
        }
        const int left=d-pc(forced);
        if(!ok || left<0) continue;
        if(!neighbourhood_valid(forced,&r)) continue;
        const uint64_t ban=forbidden_next(forced,&r);
        struct context cx={k,e,d,0,a,&r,&seen,&gp};
        pick(&cx,forced,all_vertices(k)&~forced&~ban,left);
        if(cx.found) {best=e+d;break;}
    }
    free(gp.perm);free(seen.p);
}

typedef struct { int n; uint64_t adj[MAXV]; } Graph;
#define LINECAP 144
/* Strict single-byte-order graph6, including verification of zero padding. */
static bool decode(const char *line, Graph *g)
{
    const size_t len = strlen(line);
    if (len == 0U) return false;
    const int n = (int)(unsigned char)line[0] - 63;
    if (n < 1 || n > MAXV) return false;
    const int bits = n * (n - 1) / 2;
    const size_t chunks = (size_t)((bits + 5) / 6);
    if (len != 1U + chunks) return false;
    for (size_t i = 1; i < len; ++i) {
        if ((unsigned char)line[i] < 63U ||
            (unsigned char)line[i] > 126U) return false;
    }
    if (chunks != 0U && bits % 6 != 0) {
        const unsigned int padding = (unsigned int)(6 - bits % 6);
        const unsigned int last = (unsigned int)(unsigned char)line[len - 1U] - 63U;
        if ((last & ((1U << padding) - 1U)) != 0U) return false;
    }
    memset(g, 0, sizeof *g);
    g->n = n;
    int pos = 0;
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i, ++pos) {
            const unsigned int c =
                (unsigned int)(unsigned char)line[1U + (size_t)(pos / 6)] - 63U;
            if (((c >> (unsigned int)(5 - pos % 6)) & 1U) != 0U) {
                g->adj[i] |= vb(j);
                g->adj[j] |= vb(i);
            }
        }
    }
    return true;
}


/* Independent direct five-subset witness validation. */
static int edge_count(int n,const uint64_t *a) {
    int twice=0;
    for(int x=0;x<n;x++) twice+=pc(a[x]);
    return twice/2;
}
static int valid_witness(const struct witness *w) {
    if(w->n<1 || w->n>MAXV || w->e<0 || w->e>w->n*(w->n-1)/2) return 0;
    const uint64_t allowed=all_vertices(w->n);
    for(int x=0;x<w->n;x++) {
        if(w->a[x]&(~allowed|vb(x))) return 0;
        for(int y=0;y<w->n;y++) if(((w->a[x]>>y)&1u)!=((w->a[y]>>x)&1u)) return 0;
    }
    if(edge_count(w->n,w->a)!=w->e) return 0;
    Graph g;g.n=w->n;memcpy(g.adj,w->a,sizeof g.adj);
    return !contains_bad5(g.n,g.adj);
}
static void finish_witness(struct witness *w) {
    w->e=edge_count(w->n,w->a);
    if(!valid_witness(w)) die("invalid lower-bound witness");
}
/* Exact best-neighbour extension. The count bound and the pair-clique cover
 * are upper bounds; triples and quadruples are handled by forbidden_next. */
static void best_neighbours(uint64_t chosen,uint64_t cand,const struct restrictions *r,uint64_t *out) {
    if(interrupted || pc(chosen)+pc(cand)<=pc(*out)) return;
    if(pc(chosen)>pc(*out)) *out=chosen;
    const int need=pc(*out)-pc(chosen)+1;
    if(need>=2 && pair_cover(cand,r,need)<need) return;
    while(cand && !interrupted) {
        if(pc(chosen)+pc(cand)<=pc(*out)) return;
        const int x=first(cand);cand&=cand-1u;
        const uint64_t next=chosen|vb(x);
        best_neighbours(next,cand&~forbidden_next(next,r),r,out);
    }
}
static struct witness extend(const struct witness *w) {
    if(w->n<1 || w->n>=MAXV) die("invalid size for vertex extension");
    struct witness out=*w;struct restrictions r;uint64_t s=0;
    make_restrictions(w->n,w->a,&r);
    best_neighbours(0,all_vertices(w->n),&r,&s);
    for(int x=0;x<w->n;x++) if(s&vb(x)) out.a[x]|=vb(w->n);
    out.a[w->n]=s;out.n=w->n+1;finish_witness(&out);return out;
}
/* Bridge gluing preserves the property: a minimum-degree-two subgraph
 * spanning a bridge needs >=3 vertices on each side, hence >=6 in total.
 * Vertex gluing can only make a forbidden 5-set when both sides supply a
 * triangle through the identified vertex. Require a triangle-free join
 * vertex on at least one side. All candidates are checked directly. */
static int in_triangle(const struct witness *w,int v) {
    for(uint64_t t=w->a[v];t;) {
        int u=first(t);t&=t-1u;
        if(w->a[u]&w->a[v]) return 1;
    }
    return 0;
}
static struct witness lower_witness(int n) {
    struct witness out=extend(&proved[n-1]);
    for(int p=1;p<n;p++) {
        const struct witness *a=&proved[p],*b=&proved[n-p];
        if(a->e+b->e+1>out.e) {
            struct witness w;memset(&w,0,sizeof w);w.n=n;
            for(int i=0;i<a->n;i++) w.a[i]=a->a[i];
            for(int i=0;i<b->n;i++) w.a[p+i]=b->a[i]<<(unsigned)p;
            w.a[0]|=vb(p);w.a[p]|=vb(0);finish_witness(&w);out=w;
        }
    }
    for(int p=2;p<n;p++) {
        const struct witness *a=&proved[p],*b=&proved[n+1-p];
        if(a->e+b->e<=out.e) continue;
        int av=-1,bv=0;
        for(int i=0;i<a->n;i++) if(!in_triangle(a,i)) {av=i;break;}
        if(av<0) {
            for(int i=0;i<b->n;i++) if(!in_triangle(b,i)) {bv=i;break;}
            if(in_triangle(b,bv)) continue;
            av=0;
        }
        struct witness w;memset(&w,0,sizeof w);w.n=n;
        for(int i=0;i<a->n;i++) w.a[i]=a->a[i];
        int map[MAXV],next=p;
        for(int i=0;i<b->n;i++) map[i]=(i==bv)?av:next++;
        for(int i=0;i<b->n;i++) for(int j=i+1;j<b->n;j++) if(b->a[i]&vb(j)) {
            w.a[map[i]]|=vb(map[j]);w.a[map[j]]|=vb(map[i]);
        }
        finish_witness(&w);out=w;
    }
    return out;
}
struct result { int value,complete; uint64_t a[MAXV]; };
static int transfer(int fd,void *p,size_t n,int writing) {
    unsigned char *s=p;
    while(n && !interrupted) {
        ssize_t got=writing?write(fd,s,n):read(fd,s,n);
        if(got<0 && errno==EINTR) continue;
        if(got<=0) return 0;
        s+=(size_t)got;n-=(size_t)got;
    }
    return n==0;
}
static pid_t wait_one(pid_t pid,int *status) {
    pid_t r;
    do {r=waitpid(pid,status,0);} while(r<0 && errno==EINTR);
    return r;
}
static int reap_owned(pid_t *pid,int *status) {
    const pid_t owned=*pid;
    const pid_t got=wait_one(owned,status);
    if(got==owned) {*pid=0;return 1;}
    if(got<0 && errno==ECHILD) *pid=0;
    return 0;
}
/* Check ownership before stopping a child. With default SIGCHLD and no
 * other reaper, a live or zombie child PID cannot be reused until our wait. */
static int stop_owned(pid_t *pid) {
    int status=0;pid_t got;
    do {got=waitpid(*pid,&status,WNOHANG);} while(got<0 && errno==EINTR);
    if(got==*pid) {*pid=0;return 1;}
    if(got<0) {*pid=0;return 0;} /* Especially ECHILD: never signal that PID. */
    if(kill(*pid,SIGKILL)<0 && errno!=ESRCH) return 0;
    return 1;
}
static int search(int procs,int *out) {
    const uint64_t root[MAXV]={0};best=-1;residue=0;
    if(procs==1 || target_n<10) {
        split_depth=-1;workers=1;worker_id=0;generate(1,root,0);
        *out=best;return !interrupted;
    }
    pid_t pids[MAXPROCS];int fds[MAXPROCS],started=0,failed=0;
    split_depth=min_int(8,target_n-2);
    if(fflush(NULL)!=0) return 0;
    for(int w=0;w<procs && !interrupted;w++) {
        int fd[2];
        if(pipe(fd)!=0) {perror("pipe");failed=1;break;}
        const pid_t pid=fork();
        if(pid<0) {perror("fork");close(fd[0]);close(fd[1]);failed=1;break;}
        if(pid==0) {
            (void)signal(SIGTERM,SIG_DFL);
            close(fd[0]);for(int j=0;j<started;j++) close(fds[j]);
            workers=procs;worker_id=w;residue=0;generate(1,root,0);
            struct result r;memset(&r,0,sizeof r);
            r.value=best;r.complete=!interrupted;
            if(best>=target_e) memcpy(r.a,found_graph,sizeof r.a);
            const int sent=transfer(fd[1],&r,sizeof r,1);close(fd[1]);_exit(sent?0:2);
        }
        close(fd[1]);pids[started]=pid;fds[started]=fd[0];++started;
    }
    if(started!=procs || interrupted) failed=1;
    struct pollfd ready[MAXPROCS];
    for(int w=0;w<started;w++) {ready[w].fd=fds[w];ready[w].events=POLLIN;ready[w].revents=0;}
    int remaining=started,found=0;
    while(remaining>0 && !failed && !found && !interrupted) {
        const int rc=poll(ready,(nfds_t)started,100);
        if(rc<0 && errno==EINTR) continue;
        if(rc==0) continue;
        if(rc<0) {failed=1;break;}
        for(int w=0;w<started && !failed && !found;w++) {
            if(ready[w].fd<0 || !ready[w].revents) continue;
            if(ready[w].revents&POLLNVAL) {failed=1;break;}
            struct result r;int status=0;
            const int received=transfer(fds[w],&r,sizeof r,0);
            close(fds[w]);fds[w]=-1;ready[w].fd=-1;--remaining;
            if(!received || interrupted) {failed=1;break;}
            if(!reap_owned(&pids[w],&status)) {failed=1;break;}
            if(!WIFEXITED(status) || WEXITSTATUS(status)!=0 || !r.complete || (r.value!=-1 && (r.value<target_e || r.value>target_n*(target_n-1)/2))) {failed=1;break;}
            if(r.value>=target_e) {
                struct witness checked;memset(&checked,0,sizeof checked);checked.n=target_n;checked.e=r.value;memcpy(checked.a,r.a,sizeof checked.a);
                if(!valid_witness(&checked)) {failed=1;break;}
                best=r.value;memcpy(found_graph,r.a,sizeof found_graph);found=1;
            }
        }
    }
    if(interrupted) failed=1;
    /* A witness certifies YES. NO requires normal completion of every worker.
     * Once YES is certified, stopping other workers does not affect the answer.
     */
    if(failed || found) for(int w=0;w<started;w++) if(pids[w]>0 && !stop_owned(&pids[w])) failed=1;
    for(int w=0;w<started;w++) {
        if(fds[w]>=0) close(fds[w]);
        if(pids[w]>0) {int status=0;if(!reap_owned(&pids[w],&status)) failed=1;}
    }
    *out=best;return !failed && !interrupted;
}

static int parse(const char *s,int hi,int *out) {
    if(!s[0]) return 0;
    unsigned v=0;
    for(const unsigned char *p=(const unsigned char *)s;*p;p++) {
        if(*p<'0' || *p>'9') return 0;
        const unsigned digit=(unsigned)(*p-'0');
        if(digit>(unsigned)hi || v>((unsigned)hi-digit)/10u) return 0;
        v=v*10u+digit;if(v>(unsigned)hi) return 0;
    }
    if(v<1) return 0;
    *out=(int)v;return 1;
}
static int print_prefix(int completed) {
    for(int n=1;n<=completed;n++) if(printf(n==1?"%d":", %d",n*(n-1)/2-exact[n])<0) return 0;
    return putchar('\n')!=EOF && fflush(stdout)==0;
}
static int filter_stdin(void)
{
    char line[LINECAP];
    while (!interrupted && fgets(line, (int)sizeof line, stdin) != NULL) {
        const size_t len = strlen(line);
        if (len == 0U || line[len - 1U] != '\n') {
            fputs("Invalid or unterminated graph6 line.\n", stderr);
            return 2;
        }
        line[len - 1U] = '\0';
        Graph g;
        if (!decode(line, &g)) {
            fputs("Invalid graph6 (supported orders: 1..40).\n", stderr);
            return 2;
        }
        const bool bad = contains_bad5(g.n,g.adj);
        if (interrupted) return 128+(int)interrupted;
        if (printf("%d\n", bad ? 1 : 0) < 0) return 2;
    }
    if (interrupted) return 128+(int)interrupted;
    return ferror(stdin) != 0 || fflush(stdout) != 0 ? 2 : 0;
}

static int direct_root_bad(int k,const uint64_t *a,uint64_t neighbours) {
    for(int i=0;i<k;i++) for(int j=i+1;j<k;j++)
    for(int l=j+1;l<k;l++) for(int m=l+1;m<k;m++) {
        const uint64_t q=vb(i)|vb(j)|vb(l)|vb(m);
        if(pc(q&neighbours)<2) continue;
        int bad=1;
        for(uint64_t t=q;t;) {
            const int u=first(t);t&=t-1u;
            if(pc(a[u]&q)+((neighbours&vb(u))?1:0)<2) {bad=0;break;}
        }
        if(bad) return 1;
    }
    return 0;
}
static int self_test(void) {
    uint64_t tested=0;
    for(int k=1;k<=6 && !interrupted;k++) {
        const int bits=k*(k-1)/2;
        for(uint64_t code=0;code<(UINT64_C(1)<<(unsigned)bits) && !interrupted;code++) {
            uint64_t a[MAXV]={0};int edge_bit=0;
            for(int j=1;j<k;j++) for(int i=0;i<j;i++,edge_bit++) if(code&vb(edge_bit)) {
                a[i]|=vb(j);a[j]|=vb(i);
            }
            if(contains_bad5(k,a)) continue;
            struct restrictions r;make_restrictions(k,a,&r);
            for(uint64_t s=0;s<=all_vertices(k);s++) {
                const int valid=!direct_root_bad(k,a,s);
                if(neighbourhood_valid(s,&r)!=valid) die("neighbourhood restriction self-test failed");
                if(valid) {
                    const uint64_t banned=forbidden_next(s,&r);
                    for(int x=0;x<k;x++) if(!(s&vb(x))) {
                        if(((banned&vb(x))!=0)!=direct_root_bad(k,a,s|vb(x))) die("candidate restriction self-test failed");
                    }
                    const int bound=pair_cover(s,&r,k+1);
                    if(bound<pc(s)) die("pair-cover self-test failed");
                }
                ++tested; /* < 7*2^15*2^6 < 2^24 */
            }
        }
    }
    if(interrupted) return 128+(int)interrupted;
    uint64_t empty[MAXV]={0},complete[MAXV];
    for(int i=0;i<MAXV;i++) complete[i]=all_vertices(MAXV)&~vb(i);
    if(pc(all_vertices(MAXV))!=MAXV || contains_bad5(MAXV,empty) || !contains_bad5(MAXV,complete)) die("mask boundary self-test failed");
    target_n=MAXV;for(int k=0;k<=MAXV;k++) exact[k]=k*(k-1)/2;
    build_bounds(MAXE);
    if(future[1][0][0]!=MAXE) die("DP boundary self-test failed");
    fprintf(stderr,"self-test: %llu neighbourhoods and 40-vertex representation/DP boundaries passed\n",(unsigned long long)tested);
    return interrupted?128+(int)interrupted:0;
}
static int class_mode(int n,int all) {
    enumeration_mode=1;unrestricted_mode=all;target_n=n;
    for(int k=0;k<=MAXV;k++) exact[k]=k*(k-1)/2;
    split_depth=-1;workers=1;worker_id=0;residue=0;best=-1;
    memset(class_counts,0,sizeof class_counts);build_bounds(0);
    const uint64_t root[MAXV]={0};generate(1,root,0);
    if(interrupted) return 128+(int)interrupted;
    for(int e=0;e<=n*(n-1)/2;e++) {
        if(printf("%d %llu\n",e,(unsigned long long)class_counts[e])<0) return 2;
    }
    return fflush(stdout)==0?0:2;
}

int main(int argc,char **argv) {
    int nmax=12,procs=8,class_n=0;
    const long cpus=sysconf(_SC_NPROCESSORS_ONLN);
    if(cpus>0 && cpus<8) procs=(int)cpus;
    if(argc==2 && (!strcmp(argv[1],"--help") || !strcmp(argv[1],"-h"))) {
        printf("Usage: %s [NMAX [PROCS]]; NMAX=1..40 (default 12), PROCS=1..64 (default min(CPUs,8)).\n",argv[0]);
        puts("Modes: --filter; --self-test; --classes N; --all-classes N (N=1..8).");return 0;
    }
    const int filtering=argc==2 && !strcmp(argv[1],"--filter");
    const int testing=argc==2 && !strcmp(argv[1],"--self-test");
    const int classes=argc==3 && (!strcmp(argv[1],"--classes") || !strcmp(argv[1],"--all-classes"));
    if(classes) {
        if(!parse(argv[2],8,&class_n)) {fputs("Class enumeration requires N=1..8.\n",stderr);return 1;}
    } else if(!filtering && !testing && (argc>3 ||
               (argc>=2 && !parse(argv[1],MAXV,&nmax)) ||
               (argc>=3 && !parse(argv[2],MAXPROCS,&procs)))) {
        fprintf(stderr,"Usage: %s [NMAX [PROCS]]; NMAX=1..40, PROCS=1..64.\n",argv[0]);return 1;
    }
    if(SETWORDSNEEDED(MAXV)!=1) die("nauty must support at least 40 bits per setword");
    nauty_check(WORDSIZE,1,MAXV,NAUTYVERSIONID);
    struct sigaction act;memset(&act,0,sizeof act);act.sa_handler=on_signal;
    if(sigemptyset(&act.sa_mask)!=0 || sigaction(SIGINT,&act,NULL)!=0 || sigaction(SIGTERM,&act,NULL)!=0) die("cannot install signal handler");
    struct sigaction child_action;memset(&child_action,0,sizeof child_action);child_action.sa_handler=SIG_DFL;
    if(sigemptyset(&child_action.sa_mask)!=0 || sigaction(SIGCHLD,&child_action,NULL)!=0) die("cannot configure child reaping");
    if(signal(SIGPIPE,SIG_IGN)==SIG_ERR) die("cannot ignore SIGPIPE");
    if(filtering) return filter_stdin();
    if(testing) return self_test();
    if(classes) return class_mode(class_n,!strcmp(argv[1],"--all-classes"));
    int completed=0;
    for(target_n=1;target_n<=nmax && !interrupted;target_n++) {
        const double start=seconds();
        fprintf(stderr,"n=%d: computing (%d process%s)\n",target_n,target_n<10?1:procs,(target_n<10 || procs==1)?"":"es");
        struct witness w;memset(&w,0,sizeof w);w.n=target_n;
        if(target_n<=4) {
            const uint64_t all=all_vertices(target_n);
            for(int x=0;x<target_n;x++) w.a[x]=all&~vb(x);
            finish_witness(&w);
        } else {
            w=lower_witness(target_n);
            if(interrupted) break;
            const int ub=min_int(target_n*(target_n-1)/2,target_n*exact[target_n-1]/(target_n-2));
            if(ub<w.e) die("inconsistent proved edge bounds");
            fprintf(stderr,"n=%d: complement bounds %d..%d edges\n",target_n,w.e,ub);
            while(w.e<ub && !interrupted) {
                const double decision_start=seconds();const int goal=w.e+1;
                fprintf(stderr,"n=%d: testing at least %d complement edges\n",target_n,goal);
                build_bounds(goal);int improved=-1;
                if(!search(procs,&improved)) {
                    fprintf(stderr,"n=%d: unfinished; only the completed prefix is output.\n",target_n);
                    if(!print_prefix(completed)) return 2;
                    return interrupted?128+(int)interrupted:2;
                }
                fprintf(stderr,"n=%d: at least %d complement edges %s (%.3fs)\n",target_n,goal,improved>=goal?"found":"excluded",seconds()-decision_start);
                if(improved<goal) break;
                struct witness next;memset(&next,0,sizeof next);next.n=target_n;next.e=improved;
                memcpy(next.a,found_graph,sizeof next.a);
                if(improved>ub || !valid_witness(&next)) die("invalid search witness");
                w=next;
            }
        }
        if(interrupted) break;
        exact[target_n]=w.e;proved[target_n]=w;completed=target_n;
        fprintf(stderr,"n=%d: a(n)=%d, complement=%d (%.3fs)\n",target_n,target_n*(target_n-1)/2-w.e,w.e,seconds()-start);
    }
    if(!print_prefix(completed)) {perror("stdout");return 2;}
    return interrupted?128+(int)interrupted:0;
}
