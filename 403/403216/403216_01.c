/*
 * A403216. Maximum number of minimal vertex cuts in a simple graph on n vertices.
 * Independently written C11/POSIX implementation. nauty's geng is an external
 * executable: no generator source is copied into this file.
 *
 * A cut S is counted exactly when G-S has at least two components and no proper
 * subset of S disconnects G. Empty and singleton graphs count as connected.
 * Thus a disconnected input graph has exactly one minimal cut: the empty set.
 * This is NOT the number of minimal separators of individual vertex pairs.
 *
 * For connected G, a disconnecting S is minimal iff every component C of G-S
 * has N(C)=S. Necessity: restoring any v in S must join all components, so v
 * touches each. Sufficiency: restoring ANY nonempty subset of S then connects
 * every component and every restored vertex. This proves minimality against
 * all proper subsets, not merely against deleting one vertex from S.
 *
 * Every graph6 record from unfiltered `geng -q n i/p` is examined. Relabelling
 * preserves this count, so one representative per isomorphism class suffices.
 * Workers use geng's disjoint residue classes, not hand-selected graph orders.
 * Burnside's lemma independently checks the TOTAL number of unlabelled graphs:
 * a permutation with vertex-cycle lengths l_i has sum floor(l_i/2) plus
 * sum_{i<j} gcd(l_i,l_j) orbits on unordered vertex pairs. For each integer
 * partition lambda, n!/z_lambda permutations contribute 2^(pair orbits).
 * A matching count is a consistency check; generator correctness/completeness
 * remains a dependency on nauty geng. Known sequence values are never inputs.
 *
 * Usage: ./403216_01 [NMAX [PROCS]]
 * NMAX: 1..12 (default 10). PROCS: 1..64 (default min(online CPUs,8)).
 * Orders <=6 use one worker. Larger supported orders can take a very long time;
 * the input limit is an arithmetic/memory limit, not a runtime promise.
 * Set GENG to an executable path/name if geng is not on PATH. Without GENG,
 * try geng and then nauty-geng. GENG is never interpreted by a shell.
 * Stdout: one comma-separated line, only after every requested order completes.
 * Stderr: each completed term, graph count, witness graph6, timings, errors.
 * No b-file, checkpoint, network request or probabilistic test is used.
 * Failed/interrupted enumeration is never reported as an exact term.
 *
 * Bounds: n<=12, masks<2^12, vertex shifts<=11, array indices<=4095.
 * At most 2^12 vertex subsets can be cuts. Arrays have exactly 4096 entries.
 * A graph6 record has <=12 characters, before CR/LF; buffer capacity is 64.
 * Counters use unsigned 128-bit integers. There are at most 2^66 labelled
 * graphs at n=12. The Burnside numerator is <=12!*2^66<2^95. The denominator
 * z_lambda and all partial factorial products are <=12!=479001600.
 * Integer-partition recursion has depth<=12. There are <=64 worker groups.
 * Cancellation kills only process groups created for this invocation.
 * Requires Clang/GCC with __uint128_t and POSIX process/poll interfaces.
 * Validation: strict warnings and Clang static analysis passed. UBSan and
 * integer sanitizer passed, including all 33867 labelled graphs at orders 1..6
 * against an independent direct-definition oracle, plus boundary families at
 * orders 1..12. Normal enumeration was checked through order 10; serial/parallel
 * agreement through order 8, invalid arguments/generators and interruption
 * were checked. ASan failed during runtime initialization and is NOT counted
 * as passing. Exhaustive enumeration at orders 11..12 was not run here.
 *
 * Build: cc -O3 -std=c11 -Wall -Wextra -Wpedantic -Wconversion -Wshadow \
 *          -Werror 403216_01.c -o 403216_01
 * Run:   ./403216_01 10 8
 */
#define _POSIX_C_SOURCE 200809L
#if defined(__APPLE__)
#define _DARWIN_C_SOURCE 1
#endif
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#ifndef __SIZEOF_INT128__
#error "This program requires compiler support for unsigned 128-bit integers."
#endif
typedef __uint128_t Wide;
typedef uint32_t Mask;
enum { LIMIT=12, MAXPROCS=64, STATES=1<<LIMIT, LINECAP=64 };
_Static_assert(CHAR_BIT==8 && UINT_MAX>=UINT32_MAX,
               "Requires 8-bit bytes and unsigned int of at least 32 bits.");
static volatile sig_atomic_t interrupted=0;

static void on_signal(int sig) { interrupted=sig; }
static Mask bit(unsigned v) { return UINT32_C(1)<<v; }
static unsigned first(Mask s) { return (unsigned)__builtin_ctz(s); } /* s!=0 */
static unsigned gcd_u(unsigned a,unsigned b)
{
    while(b) { unsigned t=a%b; a=b; b=t; }
    return a;
}
static void wide_text(Wide x,char out[40])
{
    char reverse[40]; unsigned k=0;
    do { reverse[k++]=(char)('0'+(unsigned)(x%10)); x/=10; } while(x);
    for(unsigned j=0;j<k;++j) out[j]=reverse[k-1-j];
    out[k]='\0';
}
static void polya_partition(unsigned left,unsigned least,unsigned len,
                            unsigned cycles[LIMIT],uint64_t fact,Wide *sum)
{
    if(left) {
        for(unsigned k=least;k<=left;++k) {
            cycles[len]=k;
            polya_partition(left-k,k,len+1,cycles,fact,sum);
        }
        return;
    }
    uint64_t z=1;
    unsigned orbits=0;
    for(unsigned i=0;i<len;++i) {
        unsigned multiplicity=1;
        for(unsigned j=0;j<i;++j) if(cycles[j]==cycles[i]) ++multiplicity;
        z*=cycles[i]; z*=multiplicity;
        orbits+=cycles[i]/2;
        for(unsigned j=0;j<i;++j) orbits+=gcd_u(cycles[i],cycles[j]);
    }
    *sum+=(Wide)(fact/z)*((Wide)1<<orbits);
}
static Wide expected_graphs(unsigned n)
{
    unsigned cycles[LIMIT]={0}; uint64_t fact=1; Wide sum=0;
    for(unsigned k=2;k<=n;++k) fact*=k;
    polya_partition(n,1,0,cycles,fact,&sum);
    return sum/fact;
}

/* Union-neighbourhood table makes each flood step a constant-time lookup. */
static Mask component(Mask keep,const Mask neighbours[STATES])
{
    Mask seen=bit(first(keep));
    for(;;) {
        Mask more=seen|(neighbours[seen]&keep);
        if(more==seen) return seen;
        seen=more;
    }
}
static unsigned cut_count(unsigned n,const Mask adj[LIMIT],Mask neighbours[STATES])
{
    const Mask end=bit(n),full=end-1;
    neighbours[0]=0;
    for(Mask s=1;s<end;++s) neighbours[s]=neighbours[s&(s-1)]|adj[first(s)];
    if(component(full,neighbours)!=full) return 1;
    unsigned count=0;
    for(Mask keep=1;keep<full;++keep) {
        if((keep&(keep-1))==0) continue;
        Mask c=component(keep,neighbours);
        if(c==keep) continue;
        Mask removed=full^keep;
        if((neighbours[c]&~c)!=removed) continue;
        Mask rest=keep^c;
        int valid=1;
        while(rest) {
            c=component(rest,neighbours);
            if((neighbours[c]&~c)!=removed) { valid=0; break; }
            rest^=c;
        }
        if(valid) ++count;
    }
    return count;
}
static int parse_graph6(const char *line,unsigned n,Mask adj[LIMIT])
{
    unsigned edges=n*(n-1)/2,chars=(edges+5)/6;
    if(strlen(line)!=(size_t)(1+chars) || (unsigned char)line[0]!=63+n) return 0;
    for(unsigned j=1;j<=chars;++j)
        if((unsigned char)line[j]<63 || (unsigned char)line[j]>126) return 0;
    if(edges%6 && (((unsigned char)line[chars]-63u)&((1u<<(6-edges%6))-1u))) return 0;
    memset(adj,0,LIMIT*sizeof(*adj));
    unsigned k=0;
    for(unsigned j=1;j<n;++j) for(unsigned i=0;i<j;++i,++k)
        if((((unsigned char)line[1+k/6]-63u)>>(5-k%6))&1u) {
            adj[i]|=bit(j); adj[j]|=bit(i);
        }
    return 1;
}
struct Result {
    Wide graphs;
    unsigned ok,n,job,best;
    char witness[LINECAP];
};
static void diagnostic(unsigned n,unsigned job,unsigned jobs,const char *message)
{
    if(jobs) (void)fprintf(stderr,"n=%u worker=%u/%u: %s\n",n,job+1,jobs,message);
    else (void)fprintf(stderr,"n=%u: %s\n",n,message);
}
static void system_error(unsigned n,unsigned job,unsigned jobs,const char *operation,int error)
{
    char message[256];
    (void)snprintf(message,sizeof message,"%s: %s (errno=%d)",operation,strerror(error),error);
    diagnostic(n,job,jobs,message);
}
static int child_ok(unsigned n,unsigned job,unsigned jobs,const char *child,int status)
{
    if(WIFEXITED(status) && WEXITSTATUS(status)==0) return 1;
    char message[128];
    if(WIFEXITED(status))
        (void)snprintf(message,sizeof message,"%s exited with status %d",child,WEXITSTATUS(status));
    else if(WIFSIGNALED(status))
        (void)snprintf(message,sizeof message,"%s terminated by signal %d",child,WTERMSIG(status));
    else (void)snprintf(message,sizeof message,"%s returned an unexpected wait status",child);
    diagnostic(n,job,jobs,message);
    return 0;
}
static int transfer(int fd,void *buffer,size_t size,int writing,unsigned n,unsigned job,unsigned jobs)
{
    unsigned char *p=buffer;
    while(size) {
        ssize_t got=writing?write(fd,p,size):read(fd,p,size);
        if(got<0 && errno==EINTR && !interrupted) continue;
        if(got<0) {
            system_error(n,job,jobs,writing?"write worker result":"read worker result",errno);
            return 0;
        }
        if(got==0) {
            diagnostic(n,job,jobs,writing?"write worker result made no progress":
                       "unexpected EOF while reading worker result");
            return 0;
        }
        p+=(size_t)got; size-=(size_t)got;
    }
    return 1;
}
static pid_t wait_one(pid_t pid,int *status)
{
    pid_t got;
    do { got=waitpid(pid,status,0); } while(got<0 && errno==EINTR && !interrupted);
    return got;
}
static void generator(unsigned n,unsigned job,unsigned jobs,int output)
{
    char order[16],part[32];
    if(dup2(output,STDOUT_FILENO)<0) {
        system_error(n,job,jobs,"redirect geng stdout (dup2)",errno); _exit(126);
    }
    if(output!=STDOUT_FILENO) (void)close(output);
    (void)snprintf(order,sizeof order,"%u",n);
    (void)snprintf(part,sizeof part,"%u/%u",job,jobs);
    const char *custom=getenv("GENG");
    if(custom && custom[0]) execlp(custom,custom,"-q",order,part,(char *)NULL);
    else {
        execlp("geng","geng","-q",order,part,(char *)NULL);
        if(errno==ENOENT) execlp("nauty-geng","nauty-geng","-q",order,part,(char *)NULL);
    }
    system_error(n,job,jobs,"execute geng; install nauty or set GENG",errno);
    _exit(127);
}
static struct Result worker(unsigned n,unsigned job,unsigned jobs,Wide expected,int result_fd)
{
    struct Result r={0}; r.n=n; r.job=job;
    int pipefd[2];
    if(pipe(pipefd)<0) { system_error(n,job,jobs,"create geng pipe",errno); return r; }
    pid_t gen=fork();
    if(gen<0) {
        system_error(n,job,jobs,"fork geng",errno);
        (void)close(pipefd[0]); (void)close(pipefd[1]); return r;
    }
    if(gen==0) {
        (void)close(result_fd); (void)close(pipefd[0]);
        generator(n,job,jobs,pipefd[1]);
    }
    (void)close(pipefd[1]);
    FILE *input=fdopen(pipefd[0],"r");
    int valid=input!=NULL;
    if(!input) system_error(n,job,jobs,"open geng stream (fdopen)",errno);
    if(input) {
        char line[LINECAP]; Mask adj[LIMIT],neighbours[STATES];
        for(;;) {
            memset(line,127,sizeof line);
            if(!fgets(line,sizeof line,input)) {
                if(ferror(input)) {
                    system_error(n,job,jobs,"read geng stream",errno); valid=0;
                }
                break;
            }
            size_t length=strlen(line);
            if(memchr(line+length+1,0,sizeof line-length-1)) {
                diagnostic(n,job,jobs,"embedded NUL in graph6 record"); valid=0; break;
            }
            if(length && line[length-1]=='\n') line[--length]='\0';
            else if(!feof(input)) {
                diagnostic(n,job,jobs,"overlong or incomplete graph6 record"); valid=0; break;
            }
            if(length && line[length-1]=='\r') line[--length]='\0';
            if(strcmp(line,">>graph6<<")==0) continue;
            if(!parse_graph6(line,n,adj)) {
                diagnostic(n,job,jobs,"invalid graph6 record or wrong graph order"); valid=0; break;
            }
            if(r.graphs>=expected) {
                diagnostic(n,job,jobs,"geng emitted more graphs than the expected total"); valid=0; break;
            }
            unsigned value=cut_count(n,adj,neighbours);
            if(r.graphs==0 || value>r.best) {
                r.best=value;
                memcpy(r.witness,line,length+1);
            }
            ++r.graphs;
        }
        if(fclose(input)!=0) {
            system_error(n,job,jobs,"close geng stream",errno); valid=0;
        }
    } else (void)close(pipefd[0]);
    if(!valid) (void)kill(gen,SIGTERM);
    int status=0;
    if(wait_one(gen,&status)!=gen) {
        system_error(n,job,jobs,"wait for geng",errno); valid=0;
    } else if(!child_ok(n,job,jobs,"geng",status)) valid=0;
    r.ok=(unsigned)valid;
    return r;
}
static int compute(unsigned n,unsigned jobs,unsigned *answer,char witness[LINECAP])
{
    int pipes[MAXPROCS][2]; pid_t pids[MAXPROCS]={0}; struct pollfd fds[MAXPROCS];
    Wide expected=expected_graphs(n),total=0;
    unsigned best=0; int success=0;
    for(unsigned i=0;i<jobs;++i) { pipes[i][0]=-1; pipes[i][1]=-1; fds[i].fd=-1; }
    for(unsigned i=0;i<jobs;++i) if(pipe(pipes[i])<0) {
        system_error(n,i,jobs,"create worker result pipe",errno); goto cleanup;
    }
    for(unsigned i=0;i<jobs;++i) {
        if(interrupted) goto cleanup;
        pid_t pid=fork();
        if(pid<0) { system_error(n,i,jobs,"fork worker",errno); goto cleanup; }
        if(pid==0) {
            if(setpgid(0,0)<0) {
                system_error(n,i,jobs,"create worker process group",errno); _exit(125);
            }
            (void)signal(SIGINT,SIG_DFL); (void)signal(SIGTERM,SIG_DFL);
            (void)signal(SIGHUP,SIG_DFL);
            for(unsigned j=0;j<jobs;++j) {
                (void)close(pipes[j][0]);
                if(j!=i) (void)close(pipes[j][1]);
            }
            struct Result result=worker(n,i,jobs,expected,pipes[i][1]);
            int sent=transfer(pipes[i][1],&result,sizeof result,1,n,i,jobs);
            (void)close(pipes[i][1]);
            _exit(sent && result.ok?0:1);
        }
        pids[i]=pid;
        if(setpgid(pid,pid)<0 && errno!=ESRCH) {
            system_error(n,i,jobs,"set worker process group",errno); goto cleanup;
        }
    }
    for(unsigned i=0;i<jobs;++i) {
        (void)close(pipes[i][1]); pipes[i][1]=-1;
        fds[i].fd=pipes[i][0]; fds[i].events=POLLIN; fds[i].revents=0;
    }
    for(unsigned remaining=jobs;remaining;) {
        if(interrupted) goto cleanup;
        int ready=poll(fds,(nfds_t)jobs,-1);
        if(ready<0 && errno==EINTR) continue;
        if(ready<0) { system_error(n,0,0,"poll worker result pipes",errno); goto cleanup; }
        for(unsigned i=0;i<jobs;++i) if(fds[i].fd>=0 && fds[i].revents) {
            struct Result r;
            if(!transfer(fds[i].fd,&r,sizeof r,0,n,i,jobs)) goto cleanup;
            if(!r.ok) {
                diagnostic(n,i,jobs,"worker reported enumeration failure"); goto cleanup;
            }
            if(r.n!=n || r.job!=i || r.graphs>expected-total || r.best>bit(n)) {
                diagnostic(n,i,jobs,"invalid worker result or graph-count overflow"); goto cleanup;
            }
            (void)close(pipes[i][0]); pipes[i][0]=-1; fds[i].fd=-1;
            int status=0;
            pid_t waited=wait_one(pids[i],&status);
            if(waited==pids[i]) pids[i]=0;
            if(waited<0) { system_error(n,i,jobs,"wait for worker",errno); goto cleanup; }
            if(!child_ok(n,i,jobs,"worker",status)) goto cleanup;
            if(r.graphs && (total==0 || r.best>best)) {
                best=r.best; memcpy(witness,r.witness,LINECAP);
            }
            total+=r.graphs; --remaining;
        }
    }
    if(total!=expected || total==0) {
        char received[40],wanted[40];
        wide_text(total,received); wide_text(expected,wanted);
        (void)fprintf(stderr,"n=%u: graph-count mismatch: received %s, expected %s; "
                      "term is not certified.\n",n,received,wanted);
        goto cleanup;
    }
    *answer=best; success=1;
cleanup:
    if(!success) for(unsigned i=0;i<jobs;++i) if(pids[i]>0) {
        (void)kill(-pids[i],SIGTERM); (void)kill(-pids[i],SIGKILL);
    }
    for(unsigned i=0;i<jobs;++i) {
        if(pipes[i][0]>=0) (void)close(pipes[i][0]);
        if(pipes[i][1]>=0) (void)close(pipes[i][1]);
        if(pids[i]>0) {
            int status;
            while(waitpid(pids[i],&status,0)<0 && errno==EINTR) { }
        }
    }
    return success;
}
static int parse_positive(const char *s,unsigned limit,unsigned *value)
{
    if(!s[0]) return 0;
    unsigned v=0;
    for(;*s;++s) {
        if(*s<'0' || *s>'9') return 0;
        unsigned d=(unsigned)(*s-'0');
        if(v>limit/10 || (v==limit/10 && d>limit%10)) return 0;
        v=v*10+d;
    }
    if(!v) return 0;
    *value=v; return 1;
}
static double elapsed(const struct timespec *start,const struct timespec *end)
{
    return (double)end->tv_sec-(double)start->tv_sec+
           ((double)end->tv_nsec-(double)start->tv_nsec)/1e9;
}
int main(int argc,char **argv)
{
    unsigned nmax=10,procs=1,values[LIMIT]={0};
    long online=sysconf(_SC_NPROCESSORS_ONLN);
    if(online>0) procs=online>8?8u:(unsigned)online;
    if(argc==2 && (!strcmp(argv[1],"--help") || !strcmp(argv[1],"-h"))) {
        (void)printf("Usage: %s [NMAX [PROCS]]\nNMAX 1..12 (default 10); PROCS 1..64 (default <=8).\nRequires geng (nauty); use GENG for an executable path.\n",argv[0]);
        return 0;
    }
    if(argc>3 || (argc>1 && !parse_positive(argv[1],LIMIT,&nmax)) ||
       (argc>2 && !parse_positive(argv[2],MAXPROCS,&procs))) {
        (void)fprintf(stderr,"Usage: %s [NMAX [PROCS]]; NMAX 1..12, PROCS 1..64.\n",argv[0]);
        return 2;
    }
    struct sigaction action; memset(&action,0,sizeof action); action.sa_handler=on_signal;
    (void)sigemptyset(&action.sa_mask);
    if(sigaction(SIGINT,&action,NULL)<0 || sigaction(SIGTERM,&action,NULL)<0 ||
       sigaction(SIGHUP,&action,NULL)<0) {
        system_error(0,0,0,"install signal handlers",errno); return 1;
    }
    for(unsigned n=1;n<=nmax;++n) {
        unsigned jobs=n<=6?1:procs; char witness[LINECAP]={0},count[40];
        struct timespec start,end;
        if(clock_gettime(CLOCK_MONOTONIC,&start)!=0) {
            system_error(n,0,0,"read start time",errno); return 1;
        }
        (void)fprintf(stderr,"n=%u: computing (%u process%s)\n",n,jobs,jobs==1?"":"es");
        if(!compute(n,jobs,&values[n-1],witness)) {
            (void)fprintf(stderr,"n=%u: %s; no final sequence written.\n",n,
                          interrupted?"interrupted":"enumeration failed");
            return interrupted?128+(int)interrupted:1;
        }
        if(clock_gettime(CLOCK_MONOTONIC,&end)!=0) {
            system_error(n,0,0,"read end time",errno); return 1;
        }
        wide_text(expected_graphs(n),count);
        (void)fprintf(stderr,"n=%u: a(n)=%u; graphs=%s; witness=%s (%.3fs)\n",
                      n,values[n-1],count,witness,elapsed(&start,&end));
    }
    if(interrupted) return 128+(int)interrupted;
    for(unsigned n=0;n<nmax;++n)
        if(printf("%s%u",n?", ":"",values[n])<0) {
            system_error(n+1,0,0,"write final sequence",errno); return 1;
        }
    if(putchar('\n')==EOF || fflush(stdout)==EOF) {
        system_error(nmax,0,0,"flush final sequence",errno); return 1;
    }
    return 0;
}
