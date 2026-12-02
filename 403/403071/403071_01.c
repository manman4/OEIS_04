/*
 * A403071: Erdos--Rogers function f_{3,4}(n).
 * Minimum, over K4-free simple graphs on n vertices, of the largest size
 * of a triangle-free induced subgraph.
 * Independently written C implementation. External tools are separate
 * executables; no third-party implementation is incorporated here.
 *
 * Build: cc -O3 -std=c11 -Wall -Wextra -Wpedantic -Wconversion -Wshadow \
 *          -Werror 403071_01.c -o 403071_01
 * Run:   ./403071_01 NMAX [PROCS [SECONDS]]
 *        1 <= NMAX <= 20; 1 <= PROCS <= 64 (default 8).
 *        SECONDS is the solver limit per case (default 0: no time limit).
 * Tools: geng (nauty), cadical (LRAT output), cake_lpr (verified checker).
 * Set GENG, CADICAL, CAKE_LPR to override their executable names/paths.
 * The default checker is $HOME/.local/bin/cake_lpr.
 * A403071_PROOF_MIB sets the per-file limit (default 512, range 1..16384).
 *
 * stderr also includes a graph6 witness for every completed term, so that
 * redirecting stderr retains directly checkable existence certificates.
 * stdout: one final comma-separated sequence, including only completed
 * terms. stderr: progress/diagnostics. No b-file or known-value table.
 * On timeout, solver/checker failure, resource limit, or interruption,
 * exit nonzero without inferring any uncompleted term. Temporary files
 * are retained on failure for diagnosis; successful runs remove them.
 *
 * Correctness:
 * (1) f(n-1) <= f(n) <= f(n-1)+1: delete a vertex for the lower bound;
 *     add an isolated vertex to a previous witness for the upper bound.
 * (2) With k=f(n-1), decide whether a K4-free graph on n vertices has a
 *     triangle in every (k+1)-set. A SAT witness is checked directly in C.
 *     Only LRAT proofs accepted by cake_lpr are counted as UNSAT.
 * (3) Such a graph has a triangle-free k-set (by (1)). Label it 0..k-1.
 *     geng -t k supplies every possible induced graph up to isomorphism.
 *     All cases must be certified UNSAT before inferring f(n)=k+1.
 * (4) Every neighborhood in a K4-free graph is triangle-free, so degree
 *     <=k is necessary. Forward prefix counters encode these upper bounds.
 *     Assigning actual prefix counts always satisfies the counter clauses.
 * (5) Permute the remaining vertices to put their neighborhoods in the
 *     fixed k-set in lexicographic descending order. Prefix-equality
 *     variables encode this order; this relabeling loses no graph.
 * (6) Deterministic residue graphs are tried only as witness candidates;
 *     no theorem about them or probabilistic primality test is used.
 *
 * Range argument: n<=20, all vertex masks use bits 0..19. Edge/triangle
 * IDs and auxiliary IDs are <10000; subset counts are <=2^20. The largest
 * binomial calculation has intermediate product <=20*2^20. CNF counts
 * and file-limit arithmetic use uint64_t and stay below 2^40. All graph
 * arrays have fixed n<=20 bounds; patterns are capped at 100000 (<13 MiB).
 * At most 64 worker groups exist. Inputs outside these bounds are rejected.
 * This range is an implementation limit, not a promise of quick completion.
 *
 * Audit helper (does not solve):
 *   ./403071_01 --emit-cnf N K CASE NEW_FILE
 * CASE is zero-based in the sorted triangle-free pattern list; 1<=K<N.
 * The output file must not exist. This supports independent CNF comparison.
 */
#define _DARWIN_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <limits.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define MAXN 20
#define MAXPROCS 64
#define MAXPATTERNS 100000u
#define PATHLEN 4096
#define LINECAP 4096

typedef struct { uint32_t adj[MAXN]; } Graph;
typedef struct { Graph g; unsigned edges; size_t order; unsigned score; } Pattern;
typedef struct { pid_t pid; size_t index; } Job;
_Static_assert(sizeof(Pattern)<=128u,"Pattern memory bound");
_Static_assert(MAXN<32,"32-bit vertex masks require MAXN<32");
static volatile sig_atomic_t stopped;
static unsigned values[MAXN],completed;
static Job jobs[MAXPROCS];
static bool worker;
static char workdir[PATHLEN];
static const char *geng_tool, *sat_tool, *checker_tool;
static char default_checker[PATHLEN];
static uint64_t proof_bytes;
static unsigned seconds_limit;

static void on_signal(int sig) { (void)sig; stopped=1; }
static double now(void)
{
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC,&ts)!=0) return 0.0;
    return (double)ts.tv_sec+(double)ts.tv_nsec/1e9;
}
static void cancel_jobs(void)
{
    for (unsigned i=0;i<MAXPROCS;i++) if (jobs[i].pid>0)
        (void)kill(-jobs[i].pid,SIGTERM);
    for (unsigned i=0;i<MAXPROCS;i++) if (jobs[i].pid>0) {
        int status;
        while (waitpid(jobs[i].pid,&status,0)<0 && errno==EINTR) {}
        jobs[i].pid=0;
    }
}
static _Noreturn void die(const char *msg)
{
    fprintf(stderr,"%s\n",msg);
    if (!worker) {
        cancel_jobs();
        if (completed) {
            for (unsigned i=0;i<completed;i++) (void)printf("%s%u",i?", ":"",values[i]);
            (void)putchar('\n');(void)fflush(stdout);
        }
        if (*workdir) fprintf(stderr,"Work files: %s\n",workdir);
    }
    exit(EXIT_FAILURE);
}
static unsigned parse_uint(const char *s,unsigned lo,unsigned hi)
{
    if (!s || !*s) die("Missing integer argument.");
    for (const unsigned char *p=(const unsigned char *)s;*p;p++)
        if (*p<'0' || *p>'9') die("Arguments must be nonnegative decimal integers.");
    errno=0; char *end=NULL; unsigned long x=strtoul(s,&end,10);
    if (errno || !end || *end || x<lo || x>hi) die("Argument outside supported range.");
    return (unsigned)x;
}
static unsigned pop(uint32_t x) { return (unsigned)__builtin_popcount(x); }
static unsigned first(uint32_t x) { return (unsigned)__builtin_ctz(x); } /* x!=0 */
static bool has_edge(const Graph *g,uint32_t set)
{
    uint32_t scan=set;
    while (scan) { unsigned v=first(scan); scan&=scan-1u;
        if (g->adj[v]&set) return true;
    }
    return false;
}
static bool has_triangle(const Graph *g,uint32_t set)
{
    while (set) { unsigned v=first(set); set&=set-1u;
        if (has_edge(g,g->adj[v]&set)) return true;
    }
    return false;
}
static bool k4_free(const Graph *g,unsigned n)
{
    for (unsigned u=0;u<n;u++) for (unsigned v=u+1;v<n;v++)
        if ((g->adj[u]&(UINT32_C(1)<<v)) &&
            has_edge(g,g->adj[u]&g->adj[v])) return false;
    return true;
}
static bool tf_search(const Graph *g,uint32_t chosen,uint32_t available,unsigned need)
{
    if (!need) return true;
    while (pop(available)>=need) {
        unsigned v=first(available); available&=available-1u;
        if (!has_edge(g,g->adj[v]&chosen) &&
            tf_search(g,chosen|(UINT32_C(1)<<v),available,need-1u)) return true;
    }
    return false;
}
static bool witness_ok(const Graph *g,unsigned n,unsigned k)
{
    const uint32_t all=(UINT32_C(1)<<n)-1u;
    for (unsigned u=0;u<n;u++) {
        if ((g->adj[u]&~all) || (g->adj[u]&(UINT32_C(1)<<u))) return false;
        for (unsigned v=0;v<n;v++)
            if (((g->adj[u]>>v)&1u)!=((g->adj[v]>>u)&1u)) return false;
    }
    return k4_free(g,n) && !tf_search(g,0,all,k+1u);
}
static void path_for(char *out,size_t id,const char *suffix)
{
    int z=snprintf(out,PATHLEN,"%s/case%zu.%s",workdir,id,suffix);
    if (z<0 || (size_t)z>=PATHLEN) die("Temporary path too long.");
}
static void init_workdir(void)
{
    const char *tmp=getenv("TMPDIR"); if (!tmp || !*tmp) tmp="/tmp";
    int z=snprintf(workdir,sizeof workdir,"%s/a403071.XXXXXX",tmp);
    if (z<0 || (size_t)z>=sizeof workdir || !mkdtemp(workdir)) die("Cannot create work directory.");
}
static void clean_workdir(void)
{
    DIR *d=opendir(workdir); if (!d) return;
    struct dirent *e;
    while ((e=readdir(d))) {
        if (!strcmp(e->d_name,".") || !strcmp(e->d_name,"..")) continue;
        char p[PATHLEN]; int z=snprintf(p,sizeof p,"%s/%s",workdir,e->d_name);
        if (z>=0 && (size_t)z<sizeof p) (void)unlink(p);
    }
    (void)closedir(d); (void)rmdir(workdir);
}
/* No shell. Tool output is bounded by RLIMIT_FSIZE, inherited by the child. */
static int run_tool(char *const args[],const char *output,unsigned wall_limit)
{
    int fd=open(output,O_WRONLY|O_CREAT|O_TRUNC,0600);
    if (fd<0) return -1;
    pid_t pid=fork();
    if (pid<0) { (void)close(fd); return -1; }
    if (!pid) {
        if (!worker && setpgid(0,0)<0) _exit(126);
        struct rlimit lim;
        lim.rlim_cur=(rlim_t)proof_bytes; lim.rlim_max=(rlim_t)proof_bytes;
        if (setrlimit(RLIMIT_FSIZE,&lim)<0 || dup2(fd,STDOUT_FILENO)<0 ||
            dup2(fd,STDERR_FILENO)<0) _exit(126);
        (void)close(fd); execvp(args[0],args); _exit(127);
    }
    (void)close(fd);
    if (!worker) (void)setpgid(pid,pid);
    double start=now(); int status=0;
    for (;;) {
        pid_t got=waitpid(pid,&status,WNOHANG);
        if (got==pid) break;
        if (got<0 && errno!=EINTR) return -1;
        if (stopped || (wall_limit && now()-start>(double)wall_limit)) {
            (void)kill(worker?pid:-pid,SIGKILL);
            while (waitpid(pid,&status,0)<0 && errno==EINTR) {}
            return -1;
        }
        struct timespec delay={0,10000000};
        (void)nanosleep(&delay,NULL);
    }
    return WIFEXITED(status)?WEXITSTATUS(status):-1;
}
static bool decode_pattern(const char *s,unsigned k,Graph *g)
{
    size_t bits=(size_t)k*(k-1u)/2u, chars=(bits+5u)/6u;
    if (strlen(s)!=chars+1u || (unsigned char)s[0]!=k+63u) return false;
    for (size_t i=1;i<=chars;i++)
        if ((unsigned char)s[i]<63u || (unsigned char)s[i]>126u) return false;
    memset(g,0,sizeof *g); size_t pos=0;
    for (unsigned v=1;v<k;v++) for (unsigned u=0;u<v;u++,pos++) {
        unsigned value=(unsigned char)s[1u+pos/6u]-63u;
        if ((value>>(5u-(unsigned)(pos%6u)))&1u) {
            g->adj[u]|=UINT32_C(1)<<v; g->adj[v]|=UINT32_C(1)<<u;
        }
    }
    if (bits%6u && (((unsigned char)s[chars]-63u)&((1u<<(6u-(unsigned)(bits%6u)))-1u))) return false;
    return !has_triangle(g,(UINT32_C(1)<<k)-1u);
}
static int pattern_cmp(const void *pa,const void *pb)
{
    const Pattern *a=pa,*b=pb;
    if (a->score!=b->score) return a->score<b->score?-1:1;
    return a->order<b->order?-1:(a->order>b->order?1:0);
}
static Pattern *load_patterns(unsigned k,size_t *count)
{
    char file[PATHLEN],log[PATHLEN],ks[16];
    path_for(file,0,"patterns"); path_for(log,0,"geng-log");
    (void)snprintf(ks,sizeof ks,"%u",k);
    /* geng writes data to its explicit output file; diagnostics go to log. */
    char *args[]={(char *)geng_tool,"-q","-t",ks,file,NULL};
    if (run_tool(args,log,0)!=0) die("geng failed; no nonexistence inferred.");
    FILE *f=fopen(file,"r"); if (!f) die("Cannot read geng output.");
    size_t used=0,cap=128; Pattern *p=malloc(cap*sizeof *p);
    if (!p) die("Out of memory.");
    char line[LINECAP];
    while (fgets(line,sizeof line,f)) {
        size_t len=strcspn(line,"\r\n");
        if (line[len] && line[len]!='\r' && line[len]!='\n') die("Malformed graph6 record.");
        if (len>=sizeof line-1u) die("Oversized graph6 record.");
        line[len]='\0';
        if (!len || used>=MAXPATTERNS) die("Empty graph6 record or pattern resource limit.");
        if (used==cap) {
            size_t next=cap*2u; if (next>MAXPATTERNS) next=MAXPATTERNS;
            Pattern *q=realloc(p,next*sizeof *p); if (!q) die("Out of memory.");
            p=q; cap=next;
        }
        if (!decode_pattern(line,k,&p[used].g)) die("Invalid triangle-free pattern from geng.");
        unsigned edges=0;
        for (unsigned u=0;u<k;u++) edges+=pop(p[used].g.adj[u]);
        edges/=2u; unsigned target=k*k/6u;
        p[used].edges=edges; p[used].score=edges>target?edges-target:target-edges;
        p[used].order=used; used++;
    }
    bool bad=ferror(f)!=0; if (fclose(f)!=0) bad=true;
    if (bad || !used) die("Incomplete or empty geng output.");
    qsort(p,used,sizeof *p,pattern_cmp); *count=used; return p;
}
static uint64_t choose(unsigned n,unsigned r)
{
    if (r>n) return 0;
    if (r>n-r) r=n-r;
    uint64_t v=1;
    for (unsigned i=1;i<=r;i++) v=v*(n-r+i)/i;
    return v;
}
typedef struct { FILE *f; uint64_t clauses; bool bad; } Writer;
static void literal(Writer *w,int x) { if (!w->bad && fprintf(w->f,"%d ",x)<0) w->bad=true; }
static void end_clause(Writer *w) { if (!w->bad && fputs("0\n",w->f)==EOF) w->bad=true; w->clauses++; }
static void c1(Writer *w,int x) { literal(w,x); end_clause(w); }
static void c2(Writer *w,int x,int y) { literal(w,x);literal(w,y);end_clause(w); }
static void c3(Writer *w,int x,int y,int z) { literal(w,x);literal(w,y);literal(w,z);end_clause(w); }
static void c4(Writer *w,int x,int y,int z,int t) { literal(w,x);literal(w,y);literal(w,z);literal(w,t);end_clause(w); }
static bool emit_cnf(const char *path,unsigned n,unsigned k,const Graph *pattern)
{
    int e[MAXN][MAXN]={{0}},t[MAXN][MAXN][MAXN]={{{0}}}; int id=0;
    for (unsigned u=0;u<n;u++) for (unsigned v=u+1;v<n;v++) e[u][v]=e[v][u]=++id;
    for (unsigned u=0;u<n;u++) for (unsigned v=u+1;v<n;v++) for (unsigned z=v+1;z<n;z++) t[u][v][z]=++id;
    uint64_t vars=(uint64_t)id,clauses=3u*choose(n,3)+choose(n,4)+choose(n,k+1u)+choose(k,2);
    uint64_t dc=0,dv=0;
    for (unsigned i=1;i<n;i++) {
        unsigned m=i<k?i:k; dv+=m; dc++; /* x_i -> prefix(i,1) */
        if (i>1u) dc+=(i-1u<k?i-1u:k);
        if (m>1u) dc+=m-1u;
        if (i>k) dc++;
    }
    vars+=(uint64_t)n*dv; clauses+=(uint64_t)n*dc;
    unsigned order_pairs=n-k-1u;
    vars+=(uint64_t)order_pairs*(k+1u); clauses+=(uint64_t)order_pairs*(1u+3u*k);
    if (vars>=10000u) return false;
    int fd=open(path,O_WRONLY|O_CREAT|O_EXCL,0600); if (fd<0) return false;
    FILE *f=fdopen(fd,"w"); if (!f) { (void)close(fd); return false; }
    Writer w={f,0,false};
    if (fprintf(f,"p cnf %" PRIu64 " %" PRIu64 "\n",vars,clauses)<0) w.bad=true;
    for (unsigned u=0;u<n;u++) for (unsigned v=u+1;v<n;v++) for (unsigned z=v+1;z<n;z++) {
        c2(&w,-t[u][v][z],e[u][v]); c2(&w,-t[u][v][z],e[u][z]); c2(&w,-t[u][v][z],e[v][z]);
    }
    for (unsigned a=0;a<n;a++) for (unsigned b=a+1;b<n;b++) for (unsigned c=b+1;c<n;c++) for (unsigned d=c+1;d<n;d++) {
        literal(&w,-e[a][b]);literal(&w,-e[a][c]);literal(&w,-e[a][d]);
        literal(&w,-e[b][c]);literal(&w,-e[b][d]);literal(&w,-e[c][d]);end_clause(&w);
    }
    unsigned subset[MAXN],sz=k+1u;
    for (unsigned i=0;i<sz;i++) subset[i]=i;
    for (;;) {
        for (unsigned a=0;a<sz;a++) for (unsigned b=a+1;b<sz;b++) for (unsigned c=b+1;c<sz;c++)
            literal(&w,t[subset[a]][subset[b]][subset[c]]);
        end_clause(&w);
        unsigned pos=sz;
        while (pos && subset[pos-1u]==n-sz+pos-1u) pos--;
        if (!pos) break;
        subset[pos-1u]++;
        for (unsigned i=pos;i<sz;i++) subset[i]=subset[i-1u]+1u;
    }
    for (unsigned v=0;v<n;v++) {
        int prev[MAXN+1]={0}; unsigned prev_count=0;
        for (unsigned i=1;i<n;i++) {
            int curr[MAXN+1]={0};unsigned m=i<k?i:k;
            for (unsigned j=1;j<=m;j++) curr[j]=++id;
            unsigned u=i-1u; if (u>=v) u++;
            int x=e[u][v]; c2(&w,-x,curr[1]);
            for (unsigned j=1;j<=prev_count;j++) c2(&w,-prev[j],curr[j]);
            for (unsigned j=2;j<=m;j++) c3(&w,-x,-prev[j-1u],curr[j]);
            if (prev_count==k) c2(&w,-x,-prev[k]);
            memcpy(prev,curr,sizeof prev);prev_count=m;
        }
    }
    for (unsigned u=0;u<k;u++) for (unsigned v=u+1;v<k;v++)
        c1(&w,(pattern->adj[u]&(UINT32_C(1)<<v))?e[u][v]:-e[u][v]);
    for (unsigned v=k;v+1u<n;v++) {
        int prev=++id;c1(&w,prev);
        for (unsigned u=0;u<k;u++) {
            int x=e[u][v],y=e[u][v+1u],q=++id;
            c3(&w,-prev,x,-y);c4(&w,-prev,-x,-y,q);c4(&w,-prev,x,y,q);prev=q;
        }
    }
    bool ok=!w.bad && !ferror(f) && w.clauses==clauses && (uint64_t)id==vars;
    if (fclose(f)!=0) ok=false;
    return ok;
}
/* Strict bounded parser for CaDiCaL v-lines. Only edge variables are used;
 * all defining graph conditions are checked independently afterwards. */
static bool read_model(const char *path,unsigned n,Graph *g)
{
    FILE *f=fopen(path,"r"); if (!f) return false;
    unsigned ne=n*(n-1u)/2u;bool yes[MAXN*MAXN]={false},no[MAXN*MAXN]={false};
    char line[LINECAP];bool model=false,ok=true;
    while (fgets(line,sizeof line,f)) {
        size_t len=strlen(line);
        if (len==sizeof line-1u && line[len-1u]!='\n') { ok=false;break; }
        if (line[0]!='v' || (line[1]!=' ' && line[1]!='\t')) continue;
        model=true;char *p=line+1;
        while (*p) {
            while (*p==' ' || *p=='\t' || *p=='\r' || *p=='\n') p++;
            if (!*p) break;
            char *end=NULL;errno=0;long v=strtol(p,&end,10);
            if (errno || end==p || v< -10000L || v>10000L) { ok=false;break; }
            if (*end && *end!=' ' && *end!='\t' && *end!='\r' && *end!='\n') { ok=false;break; }
            if (v>0 && (unsigned long)v<=ne) yes[(unsigned)v]=true;
            if (v<0 && (unsigned long)(-v)<=ne) no[(unsigned)(-v)]=true;
            p=end;
        }
        if (!ok) break;
    }
    if (ferror(f)) ok=false;
    if (fclose(f)!=0) ok=false;
    if (!ok || !model) return false;
    memset(g,0,sizeof *g);unsigned id=0;
    for (unsigned u=0;u<n;u++) for (unsigned v=u+1;v<n;v++) {
        id++;if (yes[id] && no[id]) return false;
        if (yes[id]) { g->adj[u]|=UINT32_C(1)<<v;g->adj[v]|=UINT32_C(1)<<u; }
    }
    return true;
}
static bool checker_accepted(const char *path)
{
    FILE *f=fopen(path,"r");if (!f) return false;
    char line[LINECAP];bool found=false,bad=false;
    while (fgets(line,sizeof line,f)) {
        if (!strcmp(line,"s VERIFIED UNSAT\n") || !strcmp(line,"s VERIFIED UNSAT\r\n")) found=true;
        if (strlen(line)==sizeof line-1u && line[sizeof line-2u]!='\n') bad=true;
    }
    if (ferror(f)) bad=true;
    if (fclose(f)!=0) bad=true;
    return found && !bad;
}
static void remove_case(size_t id,bool result)
{
    const char *suffixes[]={"cnf","lrat","solver","checker","result"};
    for (unsigned j=0;j<(result?5u:4u);j++) { char path[PATHLEN];path_for(path,id,suffixes[j]);(void)unlink(path); }
}
static void solve_case(unsigned n,unsigned k,const Pattern *p,size_t id)
{
    char cnf[PATHLEN],proof[PATHLEN],log[PATHLEN],check[PATHLEN],result[PATHLEN],sec[16];
    path_for(cnf,id,"cnf");path_for(proof,id,"lrat");path_for(log,id,"solver");
    path_for(check,id,"checker");path_for(result,id,"result");
    if (!emit_cnf(cnf,n,k,&p->g)) die("Cannot write CNF (I/O or internal count error).");
    (void)snprintf(sec,sizeof sec,"%u",seconds_limit);
    char *unlimited[]={(char *)sat_tool,"-q","--lrat","--binary=false",cnf,proof,NULL};
    char *limited[]={(char *)sat_tool,"-q","--lrat","--binary=false","-t",sec,cnf,proof,NULL};
    int code=run_tool(seconds_limit?limited:unlimited,log,seconds_limit?seconds_limit+5u:0);
    if (code==10) {
        Graph g;
        if (!read_model(log,n,&g) || !witness_ok(&g,n,k)) die("SAT witness rejected by direct graph check.");
        FILE *f=fopen(result,"wb");if (!f) die("Cannot save witness.");
        bool ok=fwrite(&g,sizeof g,1,f)==1;
        if (fclose(f)!=0) ok=false;
        if (!ok) die("Cannot save witness.");
        remove_case(id,false);_exit(10);
    }
    if (code!=20) die("Solver interrupted, failed, timed out, or hit a file limit; term unresolved.");
    char *args[]={(char *)checker_tool,cnf,proof,NULL};
    if (run_tool(args,check,0)!=0 || !checker_accepted(check)) die("LRAT proof was not accepted by cake_lpr; term unresolved.");
    remove_case(id,true);_exit(20);
}
static bool residue_witness(unsigned n,unsigned k,Graph *out)
{
    /* All candidates are finite graphs, checked from the definition. */
    for (unsigned mod=n;mod<=n+3u;mod++) {
        bool squares[24]={false};
        for (unsigned x=1;x<mod;x++) squares[(x*x)%mod]=true;
        Graph g={{0}};
        for (unsigned u=0;u<n;u++) for (unsigned v=u+1;v<n;v++)
            if (squares[v-u] && squares[mod-(v-u)]) {
                g.adj[u]|=UINT32_C(1)<<v;g.adj[v]|=UINT32_C(1)<<u;
            }
        if (witness_ok(&g,n,k)) { *out=g;return true; }
    }
    return false;
}
static int decide(unsigned n,unsigned k,unsigned procs,const Pattern *patterns,size_t count,Graph *out)
{
    size_t next=0,done=0;unsigned active=0;
    memset(jobs,0,sizeof jobs);
    while (done<count) {
        if (stopped) { cancel_jobs();return -1; }
        while (active<procs && next<count && !stopped) {
            unsigned slot=0;while (slot<MAXPROCS && jobs[slot].pid) slot++;
            if (slot==MAXPROCS) { cancel_jobs();return -1; }
            pid_t pid=fork();
            if (pid<0) { cancel_jobs();return -1; }
            if (!pid) {
                worker=true;
                (void)signal(SIGINT,SIG_DFL);(void)signal(SIGTERM,SIG_DFL);
                if (setpgid(0,0)<0) _exit(1);
                solve_case(n,k,&patterns[next],next);_exit(1);
            }
            (void)setpgid(pid,pid);
            jobs[slot].pid=pid;jobs[slot].index=next;next++;active++;
        }
        if (stopped) { cancel_jobs();return -1; }
        /* Nonblocking wait avoids losing a signal delivered just before
         * waitpid. Even then, the next stop check is at most one poll away. */
        int status=0;pid_t pid=waitpid(-1,&status,WNOHANG);
        if (!pid) {
            struct timespec delay={0,10000000};
            (void)nanosleep(&delay,NULL);
            continue;
        }
        if (pid<0) { if (errno==EINTR) continue;cancel_jobs();return -1; }
        unsigned slot=0;while (slot<MAXPROCS && jobs[slot].pid!=pid) slot++;
        if (slot==MAXPROCS) { cancel_jobs();return -1; }
        size_t id=jobs[slot].index;jobs[slot].pid=0;active--;done++;
        if (!WIFEXITED(status)) { cancel_jobs();return -1; }
        int code=WEXITSTATUS(status);
        if (code==10) {
            char path[PATHLEN];path_for(path,id,"result");FILE *f=fopen(path,"rb");
            bool ok=f && fread(out,sizeof *out,1,f)==1;
            if (f && fclose(f)!=0) ok=false;
            cancel_jobs();
            if (!ok || !witness_ok(out,n,k)) return -1;
            /* Canceled jobs may leave partial files; all files are private to this run. */
            return 1;
        }
        if (code!=20) { cancel_jobs();return -1; }
        if (done%25u==0 || done==count)
            fprintf(stderr,"n=%u k=%u: verified UNSAT %zu/%zu\n",n,k,done,count);
    }
    return 0;
}
static void log_witness(const Graph *g,unsigned n)
{
    char text[40];unsigned pos=0,bits=0,acc=0;
    text[pos++]=(char)(n+63u);
    for (unsigned v=1;v<n;v++) for (unsigned u=0;u<v;u++) {
        acc=2u*acc+((g->adj[u]>>v)&1u);bits++;
        if (bits==6u) { text[pos++]=(char)(acc+63u);bits=0;acc=0; }
    }
    if (bits) text[pos++]=(char)((acc<<(6u-bits))+63u);
    text[pos]='\0';
    fprintf(stderr,"n=%u: witness graph6 %s\n",n,text);
}
static void configure(void)
{
    const char *s=getenv("GENG");geng_tool=s&&*s?s:"geng";
    s=getenv("CADICAL");sat_tool=s&&*s?s:"cadical";
    s=getenv("CAKE_LPR");
    if (s && *s) checker_tool=s;
    else {
        const char *home=getenv("HOME");if (!home || !*home) die("Set CAKE_LPR to a verified checker executable.");
        int z=snprintf(default_checker,sizeof default_checker,"%s/.local/bin/cake_lpr",home);
        if (z<0 || (size_t)z>=sizeof default_checker) die("Checker path too long.");
        checker_tool=default_checker;
    }
    s=getenv("A403071_PROOF_MIB");unsigned mib=s?parse_uint(s,1,16384):512;
    proof_bytes=(uint64_t)mib*UINT64_C(1048576);
    if ((uint64_t)(rlim_t)proof_bytes!=proof_bytes) die("File limit not representable on this platform.");
    struct sigaction sa;memset(&sa,0,sizeof sa);sa.sa_handler=on_signal;
    if (sigemptyset(&sa.sa_mask)<0 || sigaction(SIGINT,&sa,NULL)<0 || sigaction(SIGTERM,&sa,NULL)<0)
        die("Cannot install signal handlers.");
}
int main(int argc,char **argv)
{
    bool emit=argc>1 && !strcmp(argv[1],"--emit-cnf");
    if ((!emit && (argc<2 || argc>4)) || (emit && argc!=6)) {
        fprintf(stderr,"Usage: %s NMAX [PROCS [SECONDS]]; NMAX 1..20, PROCS 1..64.\n",argv[0]);
        fprintf(stderr,"       %s --emit-cnf N K CASE NEW_FILE\n",argv[0]);return EXIT_FAILURE;
    }
    unsigned nmax=parse_uint(argv[emit?2:1],1,MAXN);
    unsigned procs=8,karg=0,casearg=0;
    if (emit) {
        if (nmax<2) die("CNF mode requires N>=2.");
        karg=parse_uint(argv[3],1,nmax-1u);casearg=parse_uint(argv[4],0,MAXPATTERNS-1u);
    } else {
        if (argc>2) procs=parse_uint(argv[2],1,MAXPROCS);
        if (argc>3) seconds_limit=parse_uint(argv[3],0,86400);
    }
    configure();init_workdir();
    if (emit) {
        size_t count=0;Pattern *p=load_patterns(karg,&count);
        if (casearg>=count) die("CASE outside the pattern list.");
        bool ok=emit_cnf(argv[5],nmax,karg,&p[casearg].g);
        free(p);clean_workdir();
        if (!ok) die("Cannot create new CNF output (existing file, I/O, or count error).");
        return EXIT_SUCCESS;
    }
    Graph witness={{0}};Pattern *patterns=NULL;size_t count=0;unsigned cached_k=0,a=0;
    bool ok=true;
    for (unsigned n=1;n<=nmax;n++) {
        if (stopped) { ok=false;break; }
        double start=now();
        if (n<=3u) {
            /* For n<=2 all vertices are triangle-free; K3 gives f(3)=2. */
            a=n<3u?n:2u;memset(&witness,0,sizeof witness);
            if (n==3u) for (unsigned u=0;u<3u;u++) witness.adj[u]=7u^(1u<<u);
        } else if (!residue_witness(n,a,&witness)) {
            if (cached_k!=a) {
                free(patterns);patterns=load_patterns(a,&count);cached_k=a;
            }
            fprintf(stderr,"n=%u: testing k=%u, %zu patterns, %u workers\n",n,a,count,procs);
            Graph candidate;int answer=decide(n,a,procs,patterns,count,&candidate);
            if (answer<0) { ok=false;break; }
            if (answer) witness=candidate;
            else {
                /* Previous witness plus an isolated vertex proves the upper bound. */
                witness.adj[n-1u]=0;a++;
            }
            /* Remove canceled-job leftovers before reusing the case numbers. */
            for (size_t i=0;i<count;i++) remove_case(i,true);
        }
        if (!witness_ok(&witness,n,a)) { fprintf(stderr,"Internal witness verification failed.\n");ok=false;break; }
        values[completed++]=a;
        log_witness(&witness,n);
        fprintf(stderr,"n=%u: a(n)=%u (%.3fs)\n",n,a,now()-start);
    }
    free(patterns);
    for (unsigned i=0;i<completed;i++) {
        if (printf("%s%u",i?", ":"",values[i])<0) ok=false;
    }
    if (putchar('\n')==EOF || fflush(stdout)==EOF) ok=false;
    if (ok) clean_workdir();
    else fprintf(stderr,"Stopped after %u completed terms. Work files: %s\n",completed,workdir);
    return ok?EXIT_SUCCESS:EXIT_FAILURE;
}
