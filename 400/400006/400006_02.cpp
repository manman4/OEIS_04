// Number of Hamiltonian paths between two fixed opposite corners of the
// a x b x c grid graph. A single vertex gives one path of length zero.
// Build: c++ -O3 -std=c++17 400006_02.cpp -o 400006_02
// Usage: ./400006_02 a b c [order] [dfs]
//   Positive dimensions with a*b*c <= 127.
//   order=0 uses lexicographic (x,y,z) order.
//   order=1 (default) sorts by x+y+z, then lexicographically.
//   order=2 sorts by x+y+z, then decreasing |x-y|, then lexicographically.
//   dfs=0 (default) uses frontier DP. Each slot uses 5 bits of a 128-bit
//   key, so the chosen order must have at most 25 frontier vertices.
//   dfs=1 uses plain backtracking, practical only for small grids.
// Path counts use unsigned 128-bit integers with checked addition.
//
// For N > 1 the DP adds a distinguished edge s-t, parallel to the grid
// edge when N = 2. Removing it from a spanning cycle recovers exactly
// one s-t path. A cycle can close only when it spans all vertices.
// State: for each unprocessed frontier vertex,
//   0 = degree 0, 1 = degree 2 (done), 2+j = degree 1, other end is slot j.
#include <cstdio>
#include <cstdlib>
#include <cerrno>
#include <vector>
#include <array>
#include <string>
#include <algorithm>
#include <new>
using namespace std;
typedef unsigned __int128 u128;
typedef array<signed char,128> Arr;   // N <= 127
struct H { size_t operator()(u128 k) const {
  unsigned long long x=(unsigned long long)k*0x9E3779B97F4A7C15ULL ^ (unsigned long long)(k>>64)*0xC2B2AE3D27D4EB4FULL;
  x^=x>>31; x*=0xBF58476D1CE4E5B9ULL; x^=x>>29; return x; } };
static void addc(u128&x,u128 c){ x+=c; if(x<c){ fprintf(stderr,"overflow (count exceeds 128 bits)\n"); exit(1); } }
// open-addressing hash table; count 0 marks an empty cell
struct M {
  struct E { u128 k,c; }; vector<E> t; size_t n=0;
  M():t(1024){}
  void clear(){ vector<E>(1024).swap(t); n=0; }
  E& find(u128 k){ size_t q=t.size()-1,i=H()(k)&q; while(t[i].c && t[i].k!=k) i=(i+1)&q; return t[i]; }
  void add(u128 k,u128 c){
    E&e=find(k);
    if(e.c){ addc(e.c,c); return; }
    e.k=k; e.c=c;
    if(++n*3>t.size()*2){ vector<E> o(t.size()*2); o.swap(t); for(auto&x:o) if(x.c) find(x.k)=x; } }
};
static string str(u128 v){ if(!v) return "0"; string s; while(v){ s+=char('0'+(int)(v%10)); v/=10; } reverse(s.begin(),s.end()); return s; }
static int print_count(u128 value) {
  if (printf("%s\n", str(value).c_str()) < 0 || fflush(stdout) != 0) {
    fprintf(stderr, "failed to write path count to stdout\n");
    return EXIT_FAILURE;
  }
  return EXIT_SUCCESS;
}
int N; vector<vector<int>> adj; vector<char> vis; u128 cntd;
void dfs(int v,int k){ if(k==N){ if(v==N-1) addc(cntd,1); return; } if(v==N-1) return;
  for(int w:adj[v]) if(!vis[w]){ vis[w]=1; dfs(w,k+1); vis[w]=0; } }
int main(int argc,char**argv){
  std::set_new_handler([]{ fprintf(stderr,"out of memory\n"); exit(1); });
  auto arg=[&](int i,long lo,long hi,long def)->int{
    if(i>=argc) return (int)def;
    char*e; errno=0; long x=strtol(argv[i],&e,10);
    if(errno||e==argv[i]||*e||x<lo||x>hi){ fprintf(stderr,"bad argument '%s' (must be an integer in %ld..%ld)\n",argv[i],lo,hi); exit(1); }
    return (int)x; };
  if(argc<4||argc>6){ fprintf(stderr,"usage: a b c [order(0-2)] [dfs(0/1)]\n"); return 1; }
  int a=arg(1,1,127,0),b=arg(2,1,127,0),c=arg(3,1,127,0),ord=arg(4,0,2,1),bf=arg(5,0,1,0);
  N=a*b*c;
  if(N>127){ fprintf(stderr,"too large (a*b*c must be <= 127)\n"); return 1; }
  if(N==1) return print_count(1);
  vector<vector<int>> P;
  for(int x=0;x<a;x++)for(int y=0;y<b;y++)for(int z=0;z<c;z++) P.push_back({ord?x+y+z:0,ord==2?-abs(x-y):0,x,y,z});
  sort(P.begin(),P.end());                    // s = vertex 0, t = vertex N-1
  adj.assign(N,{});
  for(int i=0;i<N;i++)for(int j=0;j<N;j++)
    if(abs(P[i][2]-P[j][2])+abs(P[i][3]-P[j][3])+abs(P[i][4]-P[j][4])==1) adj[i].push_back(j);
  if(bf){ vis.assign(N,0); vis[0]=1; dfs(0,1); return print_count(cntd); }
  // F[v] = frontier before processing v (unprocessed vertices that may have degree > 0, and v)
  vector<vector<int>> F(N+1);
  for(int v=0;v<N;v++) for(int w=v;w<N;w++){
    bool in=(w==v||w==N-1); for(int u:adj[w]) if(u<v) in=true;
    if(in) F[v].push_back(w);
    if(F[v].size()>25){ fprintf(stderr,"frontier too large\n"); return 1; } }
  const int SELF=-1,DONE=-2;
  M cur,nxt; u128 ans=0;
  { // s=0 and t=N-1 joined by the virtual edge
    u128 k=0; int n=F[0].size(); for(int i=0;i<n;i++){ int code = i==0? 2+n-1 : i==n-1? 2 : 0; k|=(u128)code<<(5*i); } cur.add(k,1); }
  size_t mx = cur.n;  // Include the initial state.
  for(int v=0;v<N-1;v++){
    nxt.clear(); vector<int> pos(N,-1); for(size_t i=0;i<F[v+1].size();i++) pos[F[v+1][i]]=i;
    vector<int> fw; for(int w:adj[v]) if(w>v) fw.push_back(w);
    Arr m; m.fill(SELF);
    for(auto&kv:cur.t) if(kv.c){
      u128 cnt=kv.c;
      for(size_t i=0;i<F[v].size();i++){ int q=static_cast<int>((kv.k >> (5*i)) & 31); m[F[v][i]]= q==0?SELF:q==1?DONE:F[v][q-2]; }
      for(int w:fw) if(pos[w]>=0 && find(F[v].begin(),F[v].end(),w)==F[v].end()) m[w]=SELF;
      auto emit=[&](const Arr&g){ u128 k=0; for(size_t i=0;i<F[v+1].size();i++){ int q=g[F[v+1][i]]; int code=q==SELF?0:q==DONE?1:2+pos[q]; k|=(u128)code<<(5*i); }
        nxt.add(k,cnt); };
      if(m[v]==DONE) emit(m);
      else if(m[v]!=SELF){
        int e=m[v];
        for(int w:fw) if(m[w]!=DONE){
          if(w==e){ // closes the cycle: valid only if every other later vertex is done
            bool ok=true; for(int u=v+1;u<N&&ok;u++) if(u!=w){ if(pos[u]<0||m[u]!=DONE) ok=false; }
            if(ok) addc(ans,cnt);
            continue; }
          Arr g=m; int f=m[w];
          if(f==SELF){ g[w]=e; g[e]=w; } else { g[w]=DONE; g[f]=e; g[e]=f; }
          emit(g); }
      } else {
        for(size_t i=0;i<fw.size();i++)for(size_t j=i+1;j<fw.size();j++){
          int w=fw[i],x=fw[j]; if(m[w]==DONE||m[x]==DONE) continue;
          if(m[w]==x){ bool ok=true; for(int u=v+1;u<N&&ok;u++) if(u!=w&&u!=x){ if(pos[u]<0||m[u]!=DONE) ok=false; }
            if(ok) addc(ans,cnt);
            continue; }
          int e=m[w]==SELF?w:m[w], f=m[x]==SELF?x:m[x];
          Arr g=m; if(m[w]!=SELF) g[w]=DONE; if(m[x]!=SELF) g[x]=DONE;
          g[e]=f; g[f]=e; emit(g); }
      }
    }
    swap(cur,nxt); mx=max(mx,cur.n);
  }
  if (print_count(ans) != EXIT_SUCCESS) return EXIT_FAILURE;
  fprintf(stderr,"max states %zu\n",mx);
  return EXIT_SUCCESS;
}
