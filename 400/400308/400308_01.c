/*
 * A400308 / Erdos problem 714, r=3.
 * Maximum number of edges in an n-vertex simple graph containing no K_{3,3}
 * as a subgraph. The host graph need not be bipartite; extra edges in a copy
 * are allowed. This is the edge maximum, not Brown's g(n)=edge maximum+1.
 *
 * Adapted from this repository's independently written A402951 C engine.
 * The K3,3 predicate, lower-bound witnesses and decision loop are implemented
 * here for this problem. Only nauty's public API is used; no geng/nauty source
 * code is embedded. No precomputed terms or numerical tables are used.
 *
 * Build (macOS/Homebrew nauty; in this file's directory):
 *   nauty_prefix=$(brew --prefix nauty)
 *   cc -O3 -std=c11 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
 *     -I"$nauty_prefix/include" 400308_01.c \
 *     -L"$nauty_prefix/lib" -lnauty -o 400308_01
 * Run: ./400308_01 [NMAX [PROCS]], e.g. ./400308_01 19 8
 * Defaults: NMAX=12, PROCS=min(online CPUs,8). Ranges: NMAX=1..32,
 * PROCS=1..256. POSIX fork/pipe/poll is used, not OpenMP.
 * Progress and per-term times go to stderr. At completion stdout contains
 * just the comma-separated exact prefix. No b-file or other file is written.
 * SIGINT/SIGTERM print only previously completed terms and exit nonzero.
 * A timeout, failed child, failed allocation or interrupted search never
 * certifies an unfinished value. The n limit is not a time/memory guarantee.
 *
 * Correctness of reductions:
 * 1. K3,3-free is hereditary under vertex/edge deletion. Canonical deletion
 *    chooses an orbit of minimum-degree vertices using isomorphism-invariant
 *    degree sums/triangle counts and a nauty canonical labelling. Only adding
 *    a vertex in that orbit is accepted. Exact canonical forms, or exact
 *    parent-automorphism orbits, remove sibling duplicates. Bounded orbit
 *    storage falls back to full canonical forms; it never discards a branch.
 * 2. In a K3,3-free parent, a newly formed copy uses the added vertex v.
 *    K3,3 is vertex-transitive. Its three neighbours x,y,z must have two
 *    other common neighbours in the parent. Conversely such choices give
 *    the six distinct vertices and all nine cross-edges. Thus a neighbour
 *    set is admissible exactly when it contains no such forbidden triple.
 *    The implementation enumerates pairs u,v and marks all triples in their
 *    common neighbourhood together. Thus the forbidden masks are unchanged.
 * 3. If the new vertex has minimum degree d, the parent minimum degree is
 *    at least d-1; all parent degree-(d-1) vertices must be neighbours.
 *    Also d<=k and d*(k-1)<=2e for a k-vertex/e-edge parent.
 * 4. Deleting a minimum-degree vertex from j vertices and E edges leaves
 *    at least E-floor(2E/j) edges, nondecreasing in E. Reverse propagation
 *    gives necessary edge counts. The future DP maximizes over all possible
 *    (edges,minimum-degree) transitions satisfying rule 3 and smaller exact
 *    maxima proved earlier in THIS run. It is a relaxation, never greedy.
 * 5. For a target T, every final vertex degree is >=T-a(n-1), since removing
 *    it leaves at most a(n-1) edges. Removing n-k vertices reduces remaining
 *    degrees by at most n-k. This gives the intermediate degree floor.
 * 6. Lower bounds are actual graphs, built by exact best-neighbour extension
 *    and by gluing at one vertex or one edge. K3,3 remains connected after
 *    removing <=2 vertices, so a copy cannot cross such a separator.
 *    Every lower-bound and returned witness is checked directly for symmetry,
 *    edge count and three vertices with >=3 common neighbours.
 * 7. For n>=3, summing edges(G-v) gives (n-2)E<=n*a(n-1). Start with a
 *    witnessed LB; decide existence of >=LB+1 edges. A witness raises LB;
 *    exhaustive NO proves LB exact. Graphs of order <=5 are complete.
 * 8. Workers split the same deterministic DFS prefix by a counter MODULO
 *    PROCS. NO needs every worker to finish normally. YES needs one complete
 *    witness, checked by the parent; other workers are stopped and reaped.
 *    Communication handles short read/write and EINTR. Errors do not mean NO.
 *    SIGCHLD is reset to its default disposition (clearing SA_NOCLDWAIT).
 *    A reaped/non-child PID is removed before cleanup; ownership is checked
 *    again before stopping remaining children. Cleanup waits are checked.
 *
 * Arithmetic bounds for n<=32: vertex masks use uint32_t, shifts 0..31;
 * 2*edges<=992, degree sums<=961, incident triangles<=465; the combined
 * invariant is <2^26. n*a(n-1)<=14880. DP values -1..496 fit int16_t.
 * Node totals are not accumulated; the splitting counter stays <256.
 * Hash state and folded rows are <2^32; the multiplication is <2^56.
 * Full graph equality, not hash equality, decides duplicate canonical graphs.
 * Generator storage grows 4,8,...,128 records, at most 128*32 ints. Each
 * read record was initialized by collect; unused records are never read.
 * Canonical-set allocation/doubling is checked against SIZE_MAX. Tables
 * occupy about 1.1 MiB per process, with dynamically allocated sibling sets.
 * Only adjacency and graph counts for already completed orders are retained.
 *
 * Validation: matches the previously checked first 12 terms; canonical
 * generation counts agree with geng plus an independent filter through n=8.
 * The incremental predicate agrees with direct 3+3-partition enumeration
 * on every six-vertex graph (32768 graphs); larger predicate/extension
 * cases and 32-vertex mask/gluing/DP boundaries were also tested.
 * UBSan and integer sanitizer passed; Clang static analysis had no diagnostics.
 * ASan failed during runtime initialization in the validation environment.
 * These tests support the explicit completeness and arithmetic arguments above;
 * they are not a claim of formal verification or completion through n=32.
 *
 * nauty setword bit order is converted explicitly, never confused with the
 * uint32_t adjacency bit order. This is deterministic exhaustive computation,
 * with no probabilistic primality or floating-point pruning. Floating point
 * is used only for elapsed-time diagnostics.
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
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

enum { MAXV=32, MAXE=496, MAXPROCS=256, GENCAP=128, ORBITCAP=4096 };
static int target_n, target_e, needed[MAXV+1], exact[MAXV+1], best;
struct witness { int n,e; uint32_t a[MAXV]; };
static struct witness proved[MAXV+1];
static uint32_t found_graph[MAXV];
static int16_t future[MAXV+1][MAXE+1][MAXV+1];
static int split_depth, workers=1, worker_id, residue;
static volatile sig_atomic_t interrupted;
static void on_signal(int sig) { interrupted=sig; }
static void die(const char *s) { fprintf(stderr,"Error: %s\n",s); exit(2); }
static int pc(uint32_t x) { return __builtin_popcount(x); }
static int first(uint32_t x) { return __builtin_ctz(x); } /* only nonzero x */
static uint32_t vb(int v) { return UINT32_C(1) << (unsigned)v; }
static uint32_t all_vertices(int n) { return n==32 ? UINT32_MAX : vb(n)-UINT32_C(1); }
static int min_int(int a,int b) { return a<b?a:b; }
static int max_int(int a,int b) { return a>b?a:b; }
static double seconds(void) {
    struct timespec t;
    if(clock_gettime(CLOCK_MONOTONIC,&t)!=0) die("clock_gettime failed");
    return (double)t.tv_sec+(double)t.tv_nsec/1e9;
}

/* {x,y,z} is forbidden iff two parent vertices u,v are adjacent to all
 * three. Enumerate u,v, then mark every triple in N(u)&N(v) together:
 * for each x,y in that common neighbourhood, every remaining bit is a z.
 * This produces EXACTLY the same bad[x][y] masks as testing every triple.
 * With no loops, u,v cannot themselves be in the common neighbourhood. */
static void make_triples(int k,const uint32_t *a,uint32_t bad[MAXV][MAXV]) {
    memset(bad,0,sizeof(uint32_t)*MAXV*MAXV);
    if(k<5) return;
    for(int u=0;u<k;u++) for(int v=u+1;v<k;v++) {
        const uint32_t common=a[u]&a[v];
        if(pc(common)<3) continue;
        for(uint32_t left=common;left;) {
            const int x=first(left);left^=vb(x);
            for(uint32_t right=left;right;) {
                const int y=first(right);right^=vb(y);
                const uint32_t rest=common&~(vb(x)|vb(y));
                bad[x][y]|=rest;bad[y][x]|=rest;
            }
        }
    }
}
/* All vertices forbidden by pairs already in S. */
static uint32_t blocked(uint32_t s,uint32_t bad[MAXV][MAXV]) {
    uint32_t out=0;
    while(s) {
        const int x=first(s); s^=vb(x);
        for(uint32_t t=s;t;) { const int y=first(t);t^=vb(y);out|=bad[x][y]; }
    }
    return out;
}
static uint32_t newly_blocked(uint32_t s,int x,uint32_t bad[MAXV][MAXV]) {
    uint32_t out=0;
    while(s) { const int y=first(s);s^=vb(y);out|=bad[x][y]; }
    return out;
}

/* Small, bounded invariants, with no hashing or modular arithmetic. */
static int invariant(const uint32_t *a,int x) {
    int sum=0, twice_tri=0;
    for(uint32_t s=a[x];s;) {
        const int y=first(s);s^=vb(y);
        sum+=pc(a[y]);twice_tri+=pc(a[x]&a[y]);
    }
    return sum*1024+twice_tri/2; /* <=984529 */
}
static void to_nauty(int n,const uint32_t *a,graph *g,int *lab,int *ptn) {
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
static int quick_canonical(int n,const uint32_t *a) {
    const int v=n-1,d=pc(a[v]),key=invariant(a,v);
    int tied=0;
    for(int x=0;x<v;x++) if(pc(a[x])==d) {
        const int z=invariant(a,x);
        if(z>key) return 0;
        if(z==key) tied=1;
    }
    return tied?2:1;
}
static int canonical(int n,const uint32_t *a,graph *canon) {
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
 * h<2^32, the fold<2^32, and the product below is <2^56. */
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
static void parent_group(int k,const uint32_t *a,struct group *gp) {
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
static int orbit_min(uint32_t s,const struct group *gp) {
    if(gp->overflow) return 2;
    if(gp->ng==0) return 1;
    uint32_t list[ORBITCAP],keys[2*ORBITCAP];
    unsigned char used[2*ORBITCAP]={0};
    int len=1;list[0]=s;
    size_t h=((size_t)s^(size_t)(s>>16))&(2*ORBITCAP-1);
    used[h]=1;keys[h]=s;
    for(int i=0;i<len;i++) for(int j=0;j<gp->ng;j++) {
        uint32_t image=0;
        for(uint32_t t=list[i];t;) {const int x=first(t);t^=vb(x);image|=vb(gp->perm[j][x]);}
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
static void generate(int k,const uint32_t *a,int e);
struct context {
    int k,e,d,found;
    const uint32_t *a;
    uint32_t (*bad)[MAXV];
    struct seen *seen;
    struct group *gp;
};
static void pick(struct context *cx,uint32_t s,uint32_t cand,int left) {
    if(interrupted || cx->found || best>=target_e) return;
    if(pc(cand)<left) return;
    if(left==0) {
        if(cx->k+1==target_n) {
            memset(found_graph,0,sizeof found_graph);
            for(int x=0;x<cx->k;x++) found_graph[x]=cx->a[x]|((s&vb(x))?vb(cx->k):0);
            found_graph[cx->k]=s;cx->found=1;return;
        }
        uint32_t child[MAXV];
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
        if(pc(cand)<left) return;
        const int x=first(cand);cand^=vb(x);
        pick(cx,s|vb(x),cand&~newly_blocked(s,x,cx->bad),left-1);
    }
}
static void generate(int k,const uint32_t *a,int e) {
    if(interrupted || best>=target_e) return;
    if(k==split_depth) {
        const int owner=residue;residue=(residue+1)%workers;
        if(owner!=worker_id) return;
    }
    int degree[MAXV],delta=k;
    for(int x=0;x<k;x++) {degree[x]=pc(a[x]);delta=min_int(delta,degree[x]);}
    if(future[k][e][delta]<target_e || delta<degree_floor(k)) return;
    const int lo=max_int(degree_floor(k+1),max_int(0,needed[k+1]-e));
    int hi=min_int(k,delta+1);
    if(k>=2) hi=min_int(hi,2*e/(k-1));
    if(k+1<target_n) hi=min_int(hi,exact[k+1]-e);
    if(lo>hi) return;
    uint32_t bad[MAXV][MAXV];make_triples(k,a,bad);
    struct seen seen={NULL,0,0,k+1};
    struct group gp;
    gp.n=0;gp.ng=0;gp.overflow=0;gp.ready=0;gp.cap=0;gp.perm=NULL;
    /* perm[j][x] is written by collect before ng advances past j;
     * orbit_min reads only j<ng and x<gp.n. No bulk initialization needed. */
    for(int step=0;step<=hi-lo && !interrupted && best<target_e;step++) {
        const int d=(k+1==target_n)?hi-step:lo+step;
        if(k+1==target_n && e+d<=best) break;
        if(future[k+1][e+d][d]<target_e) continue;
        uint32_t forced=0;int ok=1;
        for(int x=0;x<k;x++) {
            if(degree[x]<d-1) ok=0;
            if(degree[x]==d-1) forced|=vb(x);
        }
        const int left=d-pc(forced);
        if(!ok || left<0) continue;
        const uint32_t ban=blocked(forced,bad);
        if(ban&forced) continue;
        struct context cx={k,e,d,0,a,bad,&seen,&gp};
        pick(&cx,forced,all_vertices(k)&~forced&~ban,left);
        if(cx.found) {best=e+d;break;}
    }
    free(gp.perm);free(seen.p);
}

/* Direct validation uses all triples in the completed graph, without the
 * incremental threshold-2 hypergraph or canonical deletion. */
static int edge_count(int n,const uint32_t *a) {
    int twice=0;
    for(int x=0;x<n;x++) twice+=pc(a[x]);
    return twice/2;
}
static int valid_witness(const struct witness *w) {
    if(w->n<1 || w->n>MAXV || w->e<0 || w->e>w->n*(w->n-1)/2) return 0;
    const uint32_t allowed=all_vertices(w->n);
    for(int x=0;x<w->n;x++) {
        if(w->a[x]&(~allowed|vb(x))) return 0;
        for(int y=0;y<w->n;y++) if(((w->a[x]>>y)&1u)!=((w->a[y]>>x)&1u)) return 0;
    }
    if(edge_count(w->n,w->a)!=w->e) return 0;
    for(int x=0;x<w->n;x++) for(int y=x+1;y<w->n;y++)
        for(int z=y+1;z<w->n;z++) if(pc(w->a[x]&w->a[y]&w->a[z])>=3) return 0;
    return 1;
}
static void finish_witness(struct witness *w) {
    w->e=edge_count(w->n,w->a);
    if(!valid_witness(w)) die("invalid lower-bound witness");
}
/* Maximum neighbourhood with no forbidden triple. Each remaining subset is
 * explored once. |chosen|+|candidates| is a cardinality upper bound. */
static void best_neighbours(uint32_t chosen,uint32_t cand,uint32_t bad[MAXV][MAXV],uint32_t *out) {
    if(interrupted || pc(chosen)+pc(cand)<=pc(*out)) return;
    if(pc(chosen)>pc(*out)) *out=chosen;
    while(cand && !interrupted) {
        if(pc(chosen)+pc(cand)<=pc(*out)) return;
        const int x=first(cand);cand^=vb(x);
        best_neighbours(chosen|vb(x),cand&~newly_blocked(chosen,x,bad),bad,out);
    }
}
static struct witness extend(const struct witness *w) {
    if(w->n<1 || w->n>=MAXV) die("invalid size for vertex extension");
    struct witness out=*w;uint32_t bad[MAXV][MAXV],s=0;
    make_triples(w->n,w->a,bad);
    best_neighbours(0,all_vertices(w->n),bad,&s);
    for(int x=0;x<w->n;x++) if(s&vb(x)) out.a[x]|=vb(w->n);
    out.a[w->n]=s;out.n=w->n+1;finish_witness(&out);return out;
}
/* Glue at vertex 0, or at one existing edge. K3,3 is 3-vertex-connected,
 * hence any forbidden copy would have to lie entirely in one side. */
static int glue(const struct witness *a,const struct witness *b,int along_edge,struct witness *out) {
    int ax=0,ay=-1,bx=0,by=-1;
    if(along_edge) {
        ax=bx=-1;
        for(int x=0;x<a->n && ax<0;x++) if(a->a[x]) {ax=x;ay=first(a->a[x]);}
        for(int x=0;x<b->n && bx<0;x++) if(b->a[x]) {bx=x;by=first(b->a[x]);}
        if(ax<0 || bx<0) return 0;
    }
    const int shared=along_edge?2:1;
    if(a->n<1 || b->n<1 || a->n+b->n-shared>MAXV) die("invalid gluing size");
    memset(out,0,sizeof *out);out->n=a->n+b->n-shared;
    for(int x=0;x<a->n;x++) out->a[x]=a->a[x];
    int map[MAXV],next=a->n;
    for(int x=0;x<b->n;x++) {
        if(x==bx) map[x]=ax;
        else if(along_edge && x==by) map[x]=ay;
        else map[x]=next++;
    }
    if(next!=out->n) die("inconsistent gluing map");
    for(int x=0;x<b->n;x++) for(uint32_t mask=b->a[x];mask;) {
        const int y=first(mask);mask^=vb(y);out->a[map[x]]|=vb(map[y]);
    }
    finish_witness(out);return 1;
}
static void consider(struct witness *out,const struct witness *w) {
    if(w->n!=out->n) die("mismatched lower-bound size");
    if(w->e>out->e) *out=*w;
}
static struct witness lower_witness(int n) {
    struct witness out=extend(&proved[n-1]),temp,next;
    for(int i=2;i<n && !interrupted;i++) {
        if(glue(&proved[i],&proved[n-i+1],0,&temp)) consider(&out,&temp);
    }
    for(int i=3;i<n && !interrupted;i++) {
        if(glue(&proved[i],&proved[n-i+2],1,&temp)) consider(&out,&temp);
    }
    for(int i=2;i<n-1 && !interrupted;i++) {
        if(glue(&proved[i],&proved[n-i],0,&temp)) {next=extend(&temp);consider(&out,&next);}
    }
    for(int i=3;i<n-1 && !interrupted;i++) {
        if(glue(&proved[i],&proved[n-i+1],1,&temp)) {next=extend(&temp);consider(&out,&next);}
    }
    return out;
}
struct result { int value,complete; uint32_t a[MAXV]; };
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
    const uint32_t root[MAXV]={0};best=-1;residue=0;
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
        const int rc=poll(ready,(nfds_t)started,-1);
        if(rc<0 && errno==EINTR) continue;
        if(rc<=0) {failed=1;break;}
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
        if(v>((unsigned)hi-digit)/10u || digit>(unsigned)hi) return 0;
        v=v*10u+digit;if(v>(unsigned)hi) return 0;
    }
    if(v<1) return 0;
    *out=(int)v;return 1;
}
static int print_prefix(int completed) {
    for(int n=1;n<=completed;n++) if(printf(n==1?"%d":", %d",exact[n])<0) return 0;
    return putchar('\n')!=EOF && fflush(stdout)==0;
}
int main(int argc,char **argv) {
    int nmax=12,procs=8;const long cpus=sysconf(_SC_NPROCESSORS_ONLN);
    if(cpus>0 && cpus<8) procs=(int)cpus;
    if(argc==2 && (!strcmp(argv[1],"--help") || !strcmp(argv[1],"-h"))) {
        printf("Usage: %s [NMAX [PROCS]]; NMAX=1..32 (default 12), PROCS=1..256 (default min(CPUs,8)).\n",argv[0]);return 0;
    }
    if(argc>3 || (argc>=2 && !parse(argv[1],MAXV,&nmax)) || (argc>=3 && !parse(argv[2],MAXPROCS,&procs))) {
        fprintf(stderr,"Usage: %s [NMAX [PROCS]]; NMAX=1..32, PROCS=1..256.\n",argv[0]);return 1;
    }
    if(SETWORDSNEEDED(MAXV)!=1) die("nauty must support at least 32 bits per setword");
    nauty_check(WORDSIZE,1,MAXV,NAUTYVERSIONID);
    struct sigaction act;memset(&act,0,sizeof act);act.sa_handler=on_signal;
    if(sigemptyset(&act.sa_mask)!=0 || sigaction(SIGINT,&act,NULL)!=0 || sigaction(SIGTERM,&act,NULL)!=0) die("cannot install signal handler");
    struct sigaction child_action;memset(&child_action,0,sizeof child_action);
    child_action.sa_handler=SIG_DFL;
    if(sigemptyset(&child_action.sa_mask)!=0 || sigaction(SIGCHLD,&child_action,NULL)!=0) die("cannot configure child reaping");
    int completed=0;
    for(target_n=1;target_n<=nmax && !interrupted;target_n++) {
        const double start=seconds();
        fprintf(stderr,"n=%d: computing (%d process%s)\n",target_n,target_n<10?1:procs,(target_n<10 || procs==1)?"":"es");
        struct witness w;memset(&w,0,sizeof w);w.n=target_n;
        if(target_n<=5) {
            const uint32_t all=all_vertices(target_n);
            for(int x=0;x<target_n;x++) w.a[x]=all&~vb(x);
            finish_witness(&w);
        } else {
            w=lower_witness(target_n);
            if(interrupted) break;
            const int ub=min_int(target_n*(target_n-1)/2,target_n*exact[target_n-1]/(target_n-2));
            if(ub<w.e) die("inconsistent proved edge bounds");
            fprintf(stderr,"n=%d: proved bounds %d..%d edges\n",target_n,w.e,ub);
            while(w.e<ub && !interrupted) {
                const double decision_start=seconds();
                const int goal=w.e+1;
                fprintf(stderr,"n=%d: testing at least %d edges\n",target_n,goal);
                build_bounds(goal);int improved=-1;
                if(!search(procs,&improved)) {
                    fprintf(stderr,"n=%d: unfinished; only the completed prefix is output.\n",target_n);
                    if(!print_prefix(completed)) return 2;
                    return interrupted?128+(int)interrupted:2;
                }
                fprintf(stderr,"n=%d: at least %d edges %s (%.3fs)\n",target_n,goal,improved>=goal?"found":"excluded",seconds()-decision_start);
                if(improved<goal) break;
                struct witness next;memset(&next,0,sizeof next);next.n=target_n;next.e=improved;
                memcpy(next.a,found_graph,sizeof next.a);
                if(improved>ub || !valid_witness(&next)) die("invalid search witness");
                w=next;
            }
        }
        const int value=w.e;
        if(interrupted) break;
        exact[target_n]=value;proved[target_n]=w;completed=target_n;
        fprintf(stderr,"n=%d: a(n)=%d (%.3fs)\n",target_n,value,seconds()-start);
    }
    if(!print_prefix(completed)) {perror("stdout");return 2;}
    return interrupted?128+(int)interrupted:0;
}
