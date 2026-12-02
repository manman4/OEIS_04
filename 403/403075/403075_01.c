/*
 * A403075: maximum number of edges in a simple n-vertex graph containing
 * no nonempty 3-regular subgraph. The subgraph need not be induced.
 * This is the case k = 3 of Erdos Problem 182.
 *
 * Canonical generation is adapted from this repository's independently
 * written A400308 C engine. The cubic-subgraph predicates are implemented
 * independently here. Only nauty's public API is used; no nauty/geng source
 * is incorporated. There are no precomputed sequence values.
 *
 * Build (macOS/Homebrew nauty; in this file's directory):
 *   nauty_prefix=$(brew --prefix nauty)
 *   cc -O3 -std=c11 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
 *     -isystem "$nauty_prefix/include" 403075_01.c \
 *     -L"$nauty_prefix/lib" -lnauty -o 403075_01
 * Run: ./403075_01 [NMAX [PROCS]], for example ./403075_01 15 8
 * Defaults: NMAX=12, PROCS=min(online CPUs,8).
 * Supported ranges: NMAX=1..32, PROCS=1..64. These are representation
 * limits, not promises of practical runtimes. POSIX processes are used.
 * Progress goes to stderr. At completion stdout contains the comma-separated
 * exact prefix. No b-file, checkpoint or temporary file is written.
 * SIGINT/SIGTERM output only completed terms and exit nonzero. A failed or
 * interrupted decision never certifies the unfinished term.
 * Optional: ./403075_01 --filter < graphs.g6
 * This reads newline-terminated graph6 of orders 1..32 and prints 1 when a
 * graph contains a cubic subgraph, else 0, using the independent predicate.
 *
 * Correctness arguments:
 * 1. Cubic-subgraph-free is hereditary under vertex and edge deletion.
 *    Canonical deletion selects an orbit of minimum-degree vertices by
 *    invariant degree sums/incident triangle counts and a nauty canonical
 *    labelling. A new vertex must lie in that orbit. Parent-automorphism
 *    orbits, or exact canonical child graphs, remove sibling duplicates.
 *    Bounded orbit storage falls back to exact canonical child graphs.
 *    Every isomorphism class, including disconnected graphs, is covered.
 * 2. If an admissible parent gains a new cubic subgraph, that subgraph
 *    has a cubic connected component containing the added vertex. The
 *    rooted degree search below assigns its incident edges exhaustively.
 *    Unused vertices are optional, so this does not require spanning or
 *    induced cubic subgraphs. Optional vertices of remaining degree < 3
 *    can be deleted; a mandatory vertex with too few choices is impossible.
 *    Each recursive call processes at least one vertex. Thus it terminates
 *    and finds exactly the cubic components containing the specified root.
 * 3. During generation only triangles in the new neighbourhood are excluded
 *    cheaply: they would form K4, which is itself cubic. The full rooted
 *    predicate runs AFTER canonical rejection but BEFORE recursion or
 *    acceptance of a final witness. Delaying the test loses no admissible
 *    graph. In lower-bound extension, all forbidden neighbour triples are
 *    precomputed: a cubic component uses exactly three incident root edges,
 *    and extra graph edges may be ignored. This characterizes the allowed
 *    neighbourhoods exactly, even when they have more than three vertices.
 * 4. A minimum-degree new vertex of degree d needs d<=delta(parent)+1,
 *    d<=k, and d*(k-1)<=2e in a k-vertex/e-edge parent. Every parent vertex
 *    of degree d-1 must be a neighbour, and smaller degrees are impossible.
 *    Deleting a minimum-degree vertex from j vertices and E edges leaves
 *    at least E-floor(2E/j) edges, a nondecreasing function of E. Reversing
 *    this bound gives necessary edge counts at all depths. The future DP
 *    maximizes over all relaxed (edge count,minimum degree) transitions;
 *    only exact smaller maxima established earlier in THIS run are used.
 * 5. A final T-edge graph has every degree >=T-a(n-1). With n-k future
 *    vertices, the current degrees must be at least T-a(n-1)-(n-k).
 *    For n>=3, summing edges(G-v) gives (n-2)*E<=n*a(n-1), an upper bound.
 *    A witnessed lower bound is obtained by exact best-neighbour extension
 *    of an already proved graph. Adding a degree-2 vertex is always safe.
 *    No vertex/edge gluing rule for K3,3 is transferred to this problem:
 *    cubic graphs can have cut vertices. For n<=3 the complete graph works.
 *    Starting from the witnessed lower bound L, decide existence of at
 *    least L+1 edges. A witness improves L; exhaustive failure makes L exact.
 * 6. Parallel workers number the same deterministic DFS prefix modulo the
 *    process count. NO requires all workers to finish normally. YES requires
 *    one completed witness, checked by the parent using a different search:
 *    enumerate even vertex subsets and solve spanning 3-factors on each.
 *    All lower-bound witnesses use that independent validation too.
 *    IPC handles short transfers and EINTR. Failed workers and allocation
 *    errors are not NO. Owned children are stopped and reaped on cleanup.
 *    Poll has a bounded timeout so interruption cannot be missed before a
 *    blocking wait. SIGCHLD uses the default disposition without NOCLDWAIT.
 *
 * Arithmetic/storage for n<=32: uint32_t vertex masks, shifts 0..31, edge
 * counts <=496, 2*edges<=992, neighbour-degree sums<=961 and incident
 * triangle counts<=465. The combined invariant is <2^26. n*a(n-1)<=14880.
 * DP values -1..496 fit int16_t. Rooted and independent factor searches
 * have depth <=32, need in 0..3, and neighbour-choice scores <=C(31,3)=4495.
 * Graph6 uses <=84 characters; its buffer has 96. Split counters stay <64;
 * node totals are not accumulated. Canonical hashes only select buckets:
 * exact graph rows decide equality. Hash products are <2^56, and allocation
 * size/doubling is checked. Stored generators number <=128 and orbit lists
 * <=4096. All nauty setword bits are converted explicitly, independently
 * of the uint32_t adjacency bit order. Floating point is used only for time.
 *
 * Validation included all 1,252 unlabelled graphs of orders 1..7 for the
 * rooted predicate against direct edge-subset enumeration, all neighbour
 * sets of admissible parents through order 7, and exact canonical class
 * counts by edge count through order 8 against geng plus another predicate.
 * Process counts 1,4,8 agree through n=12. Values through n=15 were computed;
 * n=16 was stopped without certifying its value. The 32-vertex mask/DP/orbit
 * boundaries, invalid input, interruption and worker failures were checked.
 * UBSan/integer sanitizer and Clang static analysis passed. ASan failed
 * during runtime initialization in the test environment. These checks do
 * not constitute formal verification or a completion claim through n=32.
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

enum { MAXV=32, MAXE=496, MAXPROCS=64, GENCAP=128, ORBITCAP=4096 };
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

/* In an admissible parent, any new cubic subgraph uses the new vertex.
 * Its three incident edges use one of the triples in its neighbourhood.
 * The following exact search finds a cubic component containing a root.
 * need[v] counts unassigned incident edges; mandatory vertices already have
 * a selected incident edge (or are the root). Optional vertices have need 3.
 * An optional vertex with fewer than three remaining neighbours cannot occur
 * in a completion and is removed. For a mandatory vertex, choose EVERY set
 * of need[v] neighbours, assign those edges and remove satisfied vertices.
 * The chosen neighbours become mandatory. If no mandatory vertex remains,
 * the selected nonempty component is complete; other vertices are unused.
 * This avoids enumerating all vertex subsets without losing completions.
 */
static int rooted_factor(int n,const uint32_t *a,const unsigned char *need,
                         uint32_t live,uint32_t mandatory);
static int rooted_assign(int n,const uint32_t *a,const unsigned char *need,
                         uint32_t live,uint32_t mandatory,int v,uint32_t selected) {
    unsigned char next[MAXV];memcpy(next,need,sizeof next);
    next[v]=0;live&=~vb(v);mandatory&=~vb(v);
    while(selected) {
        const int u=first(selected);selected&=selected-1u;
        next[u]=(unsigned char)(next[u]-1u);
        if(!next[u]) {live&=~vb(u);mandatory&=~vb(u);}
        else mandatory|=vb(u);
    }
    return rooted_factor(n,a,next,live,mandatory);
}
static int rooted_factor(int n,const uint32_t *a,const unsigned char *need,
                         uint32_t live,uint32_t mandatory) {
    (void)n;
    if(interrupted) return 0;
    if(!mandatory) return 1;
    int changed;
    do {
        changed=0;
        for(uint32_t s=live;s;) {
            const int v=first(s);s&=s-1u;
            const int d=pc(a[v]&live);
            if(mandatory&vb(v)) {if(d<(int)need[v]) return 0;}
            else if(d<3) {live&=~vb(v);changed=1;}
        }
    } while(changed);
    int v=first(mandatory);unsigned int score=UINT_MAX;
    for(uint32_t s=mandatory;s;) {
        const int u=first(s);s&=s-1u;
        const int d=pc(a[u]&live),r=(int)need[u];
        const unsigned int dd=(unsigned int)d;
        const unsigned int ways=r==1?dd:r==2?dd*(dd-1u)/2u:dd*(dd-1u)*(dd-2u)/6u;
        if(ways<score) {score=ways;v=u;}
    }
    int neighbours[MAXV],count=0;
    for(uint32_t s=a[v]&live;s;) {const int u=first(s);s&=s-1u;neighbours[count++]=u;}
    const int r=(int)need[v];
    for(int i=0;i<count;i++) {
        const uint32_t one=vb(neighbours[i]);
        if(r==1) {if(rooted_assign(n,a,need,live,mandatory,v,one)) return 1;continue;}
        for(int j=i+1;j<count;j++) {
            const uint32_t two=one|vb(neighbours[j]);
            if(r==2) {if(rooted_assign(n,a,need,live,mandatory,v,two)) return 1;continue;}
            for(int z=j+1;z<count;z++)
                if(rooted_assign(n,a,need,live,mandatory,v,two|vb(neighbours[z]))) return 1;
        }
    }
    return 0;
}
static int rooted_cubic(int n,const uint32_t *a,int root) {
    unsigned char need[MAXV];memset(need,3,sizeof need);
    return rooted_factor(n,a,need,all_vertices(n),vb(root));
}
static void make_triples(int k,const uint32_t *a,uint32_t bad[MAXV][MAXV]) {
    memset(bad,0,sizeof(uint32_t)*MAXV*MAXV);
    if(k<3) return;
    uint32_t b[MAXV]={0};memcpy(b,a,(size_t)k*sizeof *a);
    for(int x=0;x<k && !interrupted;x++)
        for(int y=x+1;y<k && !interrupted;y++)
            for(int z=y+1;z<k && !interrupted;z++) {
                const uint32_t s=vb(x)|vb(y)|vb(z);
                b[k]=s;b[x]|=vb(k);b[y]|=vb(k);b[z]|=vb(k);
                const int forbidden=rooted_cubic(k+1,b,k);
                b[k]=0;b[x]&=~vb(k);b[y]&=~vb(k);b[z]&=~vb(k);
                if(forbidden) {
                    bad[x][y]|=vb(z);bad[y][x]|=vb(z);
                    bad[x][z]|=vb(y);bad[z][x]|=vb(y);
                    bad[y][z]|=vb(x);bad[z][y]|=vb(x);
                }
            }
}

/* Cheap necessary test used during generation; the full rooted search is
 * delayed until AFTER canonical rejection. Triangles in a neighbourhood
 * form K4 with the new vertex, hence may be excluded immediately. */
static void make_clique_triples(int k,const uint32_t *a,uint32_t bad[MAXV][MAXV]) {
    memset(bad,0,sizeof(uint32_t)*MAXV*MAXV);
    for(int x=0;x<k;x++) for(int y=x+1;y<k;y++) if(a[x]&vb(y))
        for(int z=y+1;z<k;z++) if((a[x]&a[y])&vb(z)) {
            bad[x][y]|=vb(z);bad[y][x]|=vb(z);
            bad[x][z]|=vb(y);bad[z][x]|=vb(y);
            bad[y][z]|=vb(x);bad[z][y]|=vb(x);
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
            found_graph[cx->k]=s;
            if(rooted_cubic(cx->k+1,found_graph,cx->k)) return;
            cx->found=1;return;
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
            if(om==1) {if(!rooted_cubic(cx->k+1,child,cx->k)) generate(cx->k+1,child,cx->e+cx->d);return;}
        }
        graph cg[MAXV];
        if(canonical(cx->k+1,child,cg) && insert_seen(cx->seen,cg) && !rooted_cubic(cx->k+1,child,cx->k)) generate(cx->k+1,child,cx->e+cx->d);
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
    uint32_t bad[MAXV][MAXV];make_clique_triples(k,a,bad);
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

typedef struct { int n; uint32_t adj[MAXV]; } Graph;
#define LINECAP 96
static unsigned int combinations(int d, int r)
{
    const unsigned int u = (unsigned int)d;
    if (r == 1) return u;
    if (r == 2) return u * (u - 1U) / 2U;
    return u * (u - 1U) * (u - 2U) / 6U;
}

static bool factor(const Graph *g, const unsigned char need[MAXV],
                   uint32_t active);

static bool assign_edges(const Graph *g, const unsigned char need[MAXV],
                         uint32_t active, int v, uint32_t selected)
{
    unsigned char next[MAXV];
    memcpy(next, need, sizeof next);
    next[v] = 0;
    active &= ~vb(v);
    while (selected != 0U) {
        const int u = first(selected);
        selected &= selected - 1U;
        /* Selected neighbours belong to active, so next[u] >= 1. */
        next[u] = (unsigned char)(next[u] - 1U);
        if (next[u] == 0) active &= ~vb(u);
    }
    return factor(g, next, active);
}

static bool factor(const Graph *g, const unsigned char need[MAXV],
                   uint32_t active)
{
    if (interrupted) return false;
    if (active == 0U) return true;
    int v = first(active);
    unsigned int branch_score = UINT_MAX;
    uint32_t scan = active;
    while (scan != 0U) {
        const int u = first(scan);
        scan &= scan - 1U;
        const int d = pc(g->adj[u] & active);
        if (d < (int)need[u]) return false;
        const unsigned int score = combinations(d, (int)need[u]);
        if (score < branch_score) {
            branch_score = score;
            v = u;
        }
    }
    int neighbours[MAXV];
    int count = 0;
    scan = g->adj[v] & active;
    while (scan != 0U) {
        const int u = first(scan);
        scan &= scan - 1U;
        neighbours[count++] = u;
    }
    const int r = (int)need[v];
    for (int i = 0; i < count; ++i) {
        const uint32_t a = vb(neighbours[i]);
        if (r == 1) {
            if (assign_edges(g, need, active, v, a)) return true;
            continue;
        }
        for (int j = i + 1; j < count; ++j) {
            const uint32_t ab = a | vb(neighbours[j]);
            if (r == 2) {
                if (assign_edges(g, need, active, v, ab)) return true;
                continue;
            }
            for (int k = j + 1; k < count; ++k) {
                if (assign_edges(g, need, active, v,
                                 ab | vb(neighbours[k]))) return true;
            }
        }
    }
    return false;
}

static bool has_cubic(const Graph *g)
{
    uint32_t core = all_vertices(g->n);
    bool changed;
    do {
        changed = false;
        uint32_t scan = core;
        while (scan != 0U) {
            const int v = first(scan);
            scan &= scan - 1U;
            if (pc(g->adj[v] & core) < 3) {
                core &= ~vb(v);
                changed = true;
            }
        }
    } while (changed);
    for (uint32_t s = core; s != 0U; s = (s - 1U) & core) {
        if (interrupted) return false;
        const int size = pc(s);
        if (size < 4 || size % 2 != 0) continue;
        unsigned char need[MAXV] = {0};
        bool possible = true;
        uint32_t scan = s;
        while (scan != 0U) {
            const int v = first(scan);
            scan &= scan - 1U;
            if (pc(g->adj[v] & s) < 3) {
                possible = false;
                break;
            }
            need[v] = 3;
        }
        if (possible && factor(g, need, s)) return true;
    }
    return false;
}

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


/* Independent witness validation enumerates even vertex subsets and then
 * spanning 3-factors, without the rooted search or canonical generation. */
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
    Graph g;g.n=w->n;memcpy(g.adj,w->a,sizeof g.adj);
    return !has_cubic(&g);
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
/* Only genuine vertex extensions are used as lower bounds. Cubic graphs
 * may have cut vertices, so the gluing rule for K3,3 is NOT used here. */
static struct witness lower_witness(int n) {return extend(&proved[n-1]);}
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
    for(int n=1;n<=completed;n++) if(printf(n==1?"%d":", %d",exact[n])<0) return 0;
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
            fputs("Invalid graph6 (supported orders: 1..32).\n", stderr);
            return 2;
        }
        const bool cubic = has_cubic(&g);
        if (interrupted) return 128+(int)interrupted;
        if (printf("%d\n", cubic ? 1 : 0) < 0) return 2;
    }
    if (interrupted) return 128+(int)interrupted;
    return ferror(stdin) != 0 || fflush(stdout) != 0 ? 2 : 0;
}

int main(int argc,char **argv) {
    int nmax=12,procs=8;const long cpus=sysconf(_SC_NPROCESSORS_ONLN);
    if(cpus>0 && cpus<8) procs=(int)cpus;
    if(argc==2 && (!strcmp(argv[1],"--help") || !strcmp(argv[1],"-h"))) {
        printf("Usage: %s [NMAX [PROCS]]; NMAX=1..32 (default 12), PROCS=1..64 (default min(CPUs,8)).\n",argv[0]);return 0;
    }
    if(argc>3 || (argc>=2 && !(argc==2 && !strcmp(argv[1],"--filter")) && !parse(argv[1],MAXV,&nmax)) || (argc>=3 && !parse(argv[2],MAXPROCS,&procs))) {
        fprintf(stderr,"Usage: %s [NMAX [PROCS]]; NMAX=1..32, PROCS=1..64.\n",argv[0]);return 1;
    }
    if(SETWORDSNEEDED(MAXV)!=1) die("nauty must support at least 32 bits per setword");
    nauty_check(WORDSIZE,1,MAXV,NAUTYVERSIONID);
    struct sigaction act;memset(&act,0,sizeof act);act.sa_handler=on_signal;
    if(sigemptyset(&act.sa_mask)!=0 || sigaction(SIGINT,&act,NULL)!=0 || sigaction(SIGTERM,&act,NULL)!=0) die("cannot install signal handler");
    struct sigaction child_action;memset(&child_action,0,sizeof child_action);
    child_action.sa_handler=SIG_DFL;
    if(sigemptyset(&child_action.sa_mask)!=0 || sigaction(SIGCHLD,&child_action,NULL)!=0) die("cannot configure child reaping");
    if(signal(SIGPIPE,SIG_IGN)==SIG_ERR) die("cannot ignore SIGPIPE");
    if(argc==2 && !strcmp(argv[1],"--filter")) return filter_stdin();
    int completed=0;
    for(target_n=1;target_n<=nmax && !interrupted;target_n++) {
        const double start=seconds();
        fprintf(stderr,"n=%d: computing (%d process%s)\n",target_n,target_n<10?1:procs,(target_n<10 || procs==1)?"":"es");
        struct witness w;memset(&w,0,sizeof w);w.n=target_n;
        if(target_n<=3) {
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
