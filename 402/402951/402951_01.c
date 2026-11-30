/*
 * A402951: maximum number of edges of an n-vertex simple graph containing
 * no cube Q_3 as a (not necessarily induced) subgraph.  Starts at n=1.
 * Independently written C implementation; uses nauty as a linked library.
 * No precomputed sequence values, random decisions, or floating-point bounds.
 *
 * Build (macOS with Homebrew nauty):
 *   nauty_prefix=$(brew --prefix nauty)
 *   cc -O3 -std=c11 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
 *     -I"$nauty_prefix/include" 402951_01.c \
 *     -L"$nauty_prefix/lib" -lnauty -o 402951_01
 * Run: ./402951_01 [NMAX [PROCS]]     e.g. ./402951_01 19 8
 * Defaults: NMAX=12, PROCS=min(online CPUs,8). Limits: n<=32, PROCS<=256.
 * POSIX processes (fork/pipe), not OpenMP. Progress goes to stderr; the final
 * comma-separated sequence goes to stdout. No output files are created.
 * On SIGINT/SIGTERM only the previously completed prefix is printed, and the
 * exit status is nonzero. An unfinished search never supplies an exact term.
 *
 * Mathematical reasons for pruning:
 * 1. Q_3-free is hereditary. Every graph has a canonical deletion orbit:
 *    among minimum-degree vertices maximize (sum of neighbour degrees,
 *    number of incident triangles), then use the last such vertex in a
 *    nauty canonical labelling. Accept a new vertex iff it lies in that orbit.
 *    Equal canonical children of a single parent are compared exactly.
 *    This generates every isomorphism class, including disconnected graphs.
 * 2. If the parent has k vertices and e edges, a minimum-degree new vertex
 *    of degree d requires d<=delta(parent)+1, d<=k, and d*(k-1)<=2e.
 *    Every parent vertex of degree d-1 is forced into its neighbourhood;
 *    any vertex of smaller degree makes that d impossible.
 * 3. Deleting a minimum-degree vertex from j vertices and E edges leaves
 *    at least E-floor(2E/j) edges, a nondecreasing function of E for j>=2.
 *    Backward application from the fixed target T gives necessary edge
 *    counts at all depths. A separate integer DP bounds all possible future
 *    (edges,minimum-degree) transitions using rule 2 and a(j) already proved
 *    earlier in THIS run. No greedy replacement of this DP is used.
 * 4. A new cube must use the new vertex v. Write its neighbours a,b,c and
 *    the vertex opposite v as t. The remaining three vertices must be
 *    distinct representatives of N(a)&N(b)&N(t), N(a)&N(c)&N(t), and
 *    N(b)&N(c)&N(t), excluding a,b,c,t. Conversely these choices give all
 *    twelve cube edges. For three sets, Hall's condition is exactly: every
 *    set is nonempty, every pair union has size>=2, and total union size>=3.
 *    Thus each forbidden triple {a,b,c} can be precomputed in the parent.
 *    A neighbourhood is valid iff it contains no forbidden triple.
 * 5. Lower bounds come from actual smaller extremal graphs already proved
 *    in this run: add an isolated vertex; add a degree-2 vertex (cannot be
 *    in Q_3); glue two graphs at one vertex or along an edge. Q_3 remains
 *    within one side of either gluing, because deleting any <=2 vertices
 *    of Q_3 leaves it connected. This last fact can also be checked directly
 *    on its eight binary vertices. Both graphs used in edge gluing have an
 *    edge. Graphs on <=7 vertices are complete, since Q_3 has eight vertices.
 * 6. For n>=8, (n-2)*E = sum_v edges(G-v) <= n*a(n-1), so
 *    a(n)<=floor(n*a(n-1)/(n-2)), also bounded by n*(n-1)/2.
 *    For each edge count E from this upper bound down to the constructive
 *    lower bound plus one, decide whether an E-edge Q_3-free graph exists.
 *    At the last depth, the new degree is exactly E-e. Stop a worker after
 *    its first witness. The first successful edge count is the exact maximum;
 *    if all decisions fail, the constructive lower bound is exact.
 * 7. Parallel workers number depth min(8,n-2) nodes in the same deterministic
 *    DFS order, using a counter MODULO PROCS (never an overflowing total).
 *    For a negative decision, no worker finds a witness, so numbering is
 *    identical and all residues must be exhausted. For a positive decision,
 *    one completed worker's witness suffices; poll receives the first result
 *    ready, and the parent stops/reaps the other workers after a witness.
 *    No interrupted or failed search is treated as a negative decision.
 *
 * Bounds: all vertex masks use uint32_t and indices 0..31; all shifts are
 * guarded below 32. n*(n-1)/2<=496; degree sums<=961, triangles<=465;
 * n*a(n-1)<=14880; integer DP entries are -1..496 and fit int16_t. Counts of search nodes
 * are not accumulated. Hashes only select buckets, with full graph equality;
 * collisions cannot change the result. Allocation sizes are checked.
 * Nauty uses its own setword representation: bit positions are converted
 * explicitly, never mixed with the uint32_t vertex masks.
 *
 * Verification covers the exact cube predicate, canonical deletion, integer
 * bounds, and failure paths. The original exhaustive maximization algorithm
 * and this descending edge-count decision algorithm agree through n=16;
 * process counts 1, 2 and 8 are also compared on practical inputs.
 * ASan could not initialize in the test environment. Its absence is not
 * replaced by the sanitizer/static checks or the numerical comparisons.
 *
 * The supported n bound is an arithmetic bound, NOT a running-time promise.
 * Exhaustive search can take a very long time. Eight workers do not guarantee
 * completion at n=19. Interrupting never certifies a bound as an exact value.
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

/* Exact Hall test on three sets. */
static int representatives(uint32_t x,uint32_t y,uint32_t z) {
    return x && y && z && pc(x|y)>=2 && pc(x|z)>=2 && pc(y|z)>=2 && pc(x|y|z)>=3;
}
static int forbidden(int k,const uint32_t *a,int x,int y,int z) {
    const uint32_t used=vb(x)|vb(y)|vb(z);
    const uint32_t xy=a[x]&a[y]&~used, xz=a[x]&a[z]&~used, yz=a[y]&a[z]&~used;
    if(!representatives(xy,xz,yz)) return 0;
    for(int t=0;t<k;t++) {
        if(used&vb(t)) continue;
        const uint32_t nt=a[t]&~vb(t);
        if(representatives(xy&nt,xz&nt,yz&nt)) return 1;
    }
    return 0;
}
static void make_triples(int k,const uint32_t *a,uint32_t bad[MAXV][MAXV]) {
    memset(bad,0,sizeof(uint32_t)*MAXV*MAXV);
    if(k<7) return;
    for(int x=0;x<k;x++) for(int y=x+1;y<k;y++) for(int z=y+1;z<k;z++)
        if(forbidden(k,a,x,y,z)) {
            bad[x][y]|=vb(z); bad[y][x]|=vb(z);
            bad[x][z]|=vb(y); bad[z][x]|=vb(y);
            bad[y][z]|=vb(x); bad[z][y]|=vb(x);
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
static size_t graph_hash(const graph *g,int n) {
    uint64_t h=0;
    for(int i=0;i<n;i++) {
        setword v=g[i];
        for(size_t b=0;b<sizeof v;b++) {
            h=(h*33+(uint64_t)(v&255u))%UINT64_C(4294967291);
            v>>=8;
        }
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
struct group { int n,ng,overflow,ready;int perm[GENCAP][MAXV]; };
static struct group *collecting;
static void collect(int count,int *p,int *orb,int norb,int stab,int n) {
    (void)count;(void)orb;(void)norb;(void)stab;
    if(!collecting) return;
    if(collecting->ng==GENCAP) {collecting->overflow=1;return;}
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
    uint32_t list[ORBITCAP],keys[2*ORBITCAP];
    unsigned char used[2*ORBITCAP]={0};
    if(gp->overflow) return 2;
    if(gp->ng==0) return 1;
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

static void build_bounds(int lower) {
    target_e=lower+1;needed[target_n]=target_e;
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
        if(cx->k+1==target_n) {cx->found=1;return;}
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
    if(future[k][e][delta]<target_e) return;
    const int lo=max_int(0,needed[k+1]-e);
    int hi=min_int(k,delta+1);
    if(k>=2) hi=min_int(hi,2*e/(k-1));
    if(k+1<target_n) hi=min_int(hi,exact[k+1]-e);
    if(k+1==target_n) hi=min_int(hi,target_e-e);
    if(lo>hi) return;
    uint32_t bad[MAXV][MAXV];make_triples(k,a,bad);
    struct seen seen={NULL,0,0,k+1};
    struct group gp;memset(&gp,0,sizeof gp);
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
    free(seen.p);
}

static int lower_bound(int n) {
    int b=exact[n-1]+2;
    for(int i=2;i<n;i++) b=max_int(b,exact[i]+exact[n-i+1]);
    for(int i=3;i<n;i++) b=max_int(b,exact[i]+exact[n-i+2]-1);
    return b;
}
struct result { int value,complete; };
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
            struct result r={best,!interrupted};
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
            if(wait_one(pids[w],&status)!=pids[w]) {failed=1;break;}
            pids[w]=0;
            if(!WIFEXITED(status) || WEXITSTATUS(status)!=0 || !r.complete || (r.value!=-1 && r.value!=target_e)) {failed=1;break;}
            if(r.value==target_e) {best=target_e;found=1;}
        }
    }
    if(interrupted) failed=1;
    /* A witness certifies YES. NO requires normal completion of every worker.
     * Once YES is certified, stopping other workers does not affect the answer.
     */
    if(failed || found) for(int w=0;w<started;w++) if(pids[w]>0) (void)kill(pids[w],SIGTERM);
    for(int w=0;w<started;w++) {
        if(fds[w]>=0) close(fds[w]);
        if(pids[w]>0) {int status=0;(void)wait_one(pids[w],&status);}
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
    int completed=0;
    for(target_n=1;target_n<=nmax && !interrupted;target_n++) {
        const double start=seconds();
        fprintf(stderr,"n=%d: computing (%d process%s)\n",target_n,target_n<10?1:procs,(target_n<10 || procs==1)?"":"es");
        int value=target_n*(target_n-1)/2;
        if(target_n>=8) {
            const int lb=lower_bound(target_n);
            const int ub=min_int(target_n*(target_n-1)/2,target_n*exact[target_n-1]/(target_n-2));
            if(ub<lb) die("inconsistent proved edge bounds");
            value=lb;
            fprintf(stderr,"n=%d: proven bounds %d..%d edges\n",target_n,lb,ub);
            for(int goal=ub;goal>lb;--goal) {
                const double decision_start=seconds();
                fprintf(stderr,"n=%d: testing %d edges\n",target_n,goal);
                build_bounds(goal-1);int improved=-1;
                if(!search(procs,&improved)) {
                    fprintf(stderr,"n=%d: unfinished; only the completed prefix is output.\n",target_n);
                    if(!print_prefix(completed)) return 2;
                    return interrupted?128+(int)interrupted:2;
                }
                fprintf(stderr,"n=%d: %d edges %s (%.3fs)\n",target_n,goal,improved>=goal?"found":"excluded",seconds()-decision_start);
                if(improved>=goal) {
                    if(improved!=goal) die("inconsistent exact-edge search");
                    value=goal;break;
                }
            }
        }
        if(interrupted) break;
        exact[target_n]=value;completed=target_n;
        fprintf(stderr,"n=%d: a(n)=%d (%.3fs)\n",target_n,value,seconds()-start);
    }
    if(!print_prefix(completed)) {perror("stdout");return 2;}
    return interrupted?128+(int)interrupted:0;
}
