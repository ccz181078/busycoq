// The evaluator of busycoq's verify/Return436.v (PR 159, wildfire032) in C++, for the halt hunt of
// 1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB and, as a check, of 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF.
// Words are persistent lists: W0, W1 (one cell), X n ((01)^(n+1)), D n ((0111)^(n+1)).  Counts are a shared big
// integer plus a small offset, so moving a run of a huge length costs no big arithmetic.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <ctime>
#include <vector>
#include <string>
#include <functional>
#include <gmp.h>
#include <sys/resource.h>
#include <pthread.h>
typedef int64_t i64;
struct Big{ mpz_t z; long rc; };
struct Num{ Big*b; i64 o;
  Num(i64 v=0):b(nullptr),o(v){}
  Num(const Num&a):b(a.b),o(a.o){ if(b) b->rc++; }
  Num(Num&&a):b(a.b),o(a.o){ a.b=nullptr; }
  Num&operator=(Num a){ std::swap(b,a.b); std::swap(o,a.o); return *this; }
  ~Num(){ if(b && --b->rc==0){ mpz_clear(b->z); delete b; } }
};
static const i64 SM=(i64)1<<61;
static void get(mpz_t r,const Num&a){ if(a.b){ if(a.o>=0) mpz_add_ui(r,a.b->z,a.o); else mpz_sub_ui(r,a.b->z,-a.o);} else mpz_set_si(r,a.o); }
static Num mk(mpz_t z){ // consumes nothing
  if(mpz_sizeinbase(z,2)<=60) return Num(mpz_get_si(z));
  Big*b=new Big; mpz_init_set(b->z,z); b->rc=1; Num r; r.b=b; r.o=0; return r; }
static mpz_t T1,T2,T3;
// a base is always > 2^60; offsets are kept within +-2^50 of it, else normalized
static Num adds(const Num&a,i64 d){
  if(!a.b){ i64 v=a.o+d; if(v<((i64)1<<60)) return Num(v); mpz_set_si(T1,v); return mk(T1); }
  i64 v=a.o+d; if(v<((i64)1<<50)&&v>-((i64)1<<50)&&mpz_size(a.b->z)>1){ Num r(a); r.o=v; return r; }
  get(T1,a); if(d>=0) mpz_add_ui(T1,T1,d); else mpz_sub_ui(T1,T1,-d); return mk(T1); }
static Num add(const Num&a,const Num&b){
  if(!b.b&&b.o<((i64)1<<50)) return adds(a,b.o);
  if(!a.b&&a.o<((i64)1<<50)) return adds(b,a.o);
  get(T1,a); get(T2,b); mpz_add(T1,T1,T2); return mk(T1); }
static Num nsub(const Num&a,const Num&b){ // truncated
  if(!b.b&&!a.b) return Num(a.o>b.o?a.o-b.o:0);
  if(!b.b&&b.o<((i64)1<<50)&&a.b&&mpz_size(a.b->z)>1) return adds(a,-b.o);
  get(T1,a); get(T2,b); mpz_sub(T1,T1,T2); if(mpz_sgn(T1)<=0) return Num(0); return mk(T1); }
static bool isz(const Num&a){ return !a.b&&a.o==0; }
static bool even(const Num&a){ if(!a.b) return !(a.o&1); return !((mpz_odd_p(a.b->z)?1:0)^(a.o&1)); }
static Num muls(const Num&a,i64 k){ if(k==0) return Num(0); if(k==1) return a; if(!a.b&&a.o<((i64)1<<50)) return Num(a.o*k);
  get(T1,a); mpz_mul_si(T1,T1,k); return mk(T1); }
static Num divs(const Num&a,i64 k){ if(!a.b) return Num(a.o/k); get(T1,a); mpz_fdiv_q_ui(T1,T1,k); return mk(T1); }
static int cmp(const Num&a,const Num&b){ if(!a.b&&!b.b) return a.o<b.o?-1:a.o>b.o; get(T1,a); get(T2,b); return mpz_cmp(T1,T2); }
enum{N,W0,W1,X,D};
struct Node; static void drop(Node*);
struct Node{ Num n; Node*t; long rc; int k; int len; };
static std::vector<Node*> pool;
struct W{ Node*p; W():p(nullptr){} W(Node*q):p(q){} W(const W&a):p(a.p){ if(p)p->rc++; } W(W&&a):p(a.p){a.p=nullptr;}
  W&operator=(W a){ std::swap(p,a.p); return *this; } ~W(){ if(p&&--p->rc==0) drop(p); }
  int k()const{ return p?p->k:N; } int len()const{ return p?p->len:0; }
  const Num&n()const{ return p->n; } W t()const{ if(p->t) p->t->rc++; return W(p->t); } };
static void drop(Node*p){ while(p){ Node*q=p->t; p->n=Num(0); p->t=nullptr; pool.push_back(p); if(q&&--q->rc==0) p=q; else break; } }
static W cons(int k,Num n,W t){ Node*q; if(pool.empty()){ Node*b=new Node[4096]; for(int i=0;i<4096;i++) pool.push_back(b+i);} q=pool.back(); pool.pop_back();
  q->k=k; q->n=std::move(n); q->len=1+(t.p?t.p->len:0); q->t=t.p; t.p=nullptr; q->rc=1; return W(q); }
static W w0(W t){ return cons(W0,Num(0),std::move(t)); }
static W w1(W t){ return cons(W1,Num(0),std::move(t)); }
static W xx(Num n,W t){ return cons(X,std::move(n),std::move(t)); }
static W dd(Num n,W t){ return cons(D,std::move(n),std::move(t)); }
static W putk(int k,const Num&n,W w){ if(isz(n)) return w; if(w.k()==k) return cons(k,add(n,w.n()),w.t()); return cons(k,adds(n,-1),std::move(w)); }
static W putx(const Num&n,W w){ return putk(X,n,std::move(w)); }
static W putd(const Num&n,W w){ return putk(D,n,std::move(w)); }
static W push(int c,W w){ if(c) return w1(std::move(w));
  if(w.k()==W1){ W t=w.t(); if(t.k()==W1&&t.p->t&&t.p->t->k==W1) return putd(1,t.t().t()); return putx(1,t);} return w0(std::move(w)); }
static int pop(W&w){ switch(w.k()){ case N: return 0; case W0: w=w.t(); return 0; case W1: w=w.t(); return 1;
  case X: w=w1(putx(w.n(),w.t())); return 0; default: w=w1(w1(w1(putd(w.n(),w.t())))); return 0; } }
static W wa(W w){ return w0(putx(1,std::move(w))); }
static W wxa(Num v,W w){ return xx(0,w0(xx(std::move(v),std::move(w)))); }
static W wma(W w){ return wxa(0,wa(std::move(w))); }
static const char*TM="1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF";
struct P{ bool right; int q; W l,r; };
static long minlen, FUEL=2000000000, used, maxused, nsingle, totmicro; static int turnlen;
static bool micro(P&p){
  if(!p.right){ if(p.l.k()==N) return false;
    if(p.q==5&&p.l.k()==X){ Num m=adds(p.l.n(),1); p.r=putx(m,std::move(p.r)); p.l=p.l.t(); return true; } }
  else if(p.q<=1&&p.r.k()==X){ bool e=even(p.r.n()); Num m=adds(p.r.n(),1); p.l=putx(m,std::move(p.l)); p.r=p.r.t(); if(e) p.q^=1; return true; }
  if(p.right&&p.r.len()<turnlen) turnlen=p.r.len();
  int c=pop(p.right?p.r:p.l); const char*t=TM+7*p.q+3*c; if(t[0]=='-'){ fprintf(stderr,"undefined transition\n"); return false; }
  bool R=t[1]=='R'; 
  // the read cell is gone from its side; write goes behind the head
  if(R) p.l=push(t[0]-'0',std::move(p.l)); else p.r=push(t[0]-'0',std::move(p.r));
  p.right=R; p.q=t[2]-'A'; return true; }
static P start(W w){ P p; p.right=true; p.q=0; p.l=xx(1,w0(W())); p.r=std::move(w); return p; }
static bool peekhalt(const P&p){ return p.right&&p.q==4&&p.r.k()!=W1; }
static bool HALT=false; static W haltword;
static void tick();
static bool single(const W&w,W&out){ if((nsingle&0xffffff)==0) tick(); P p=start(w); used=0; turnlen=1<<30; nsingle++;
  while(used<FUEL){ if(peekhalt(p)){ HALT=true; haltword=w; return false; } if(!micro(p)) break; used++; }
  totmicro+=used; if(used>maxused) maxused=used; 
  if(!p.right&&p.q==0&&p.l.k()==N&&p.r.k()==W1){ W x=p.r.t(); if(x.k()==X){ out=putx(x.n(),x.t()); return true; } }
  return false; }
struct Plan{ int kind=0; Num c,k; W v; std::function<W(W)> f; }; // 0 skip 1 direct 2 nested
struct Cap{ bool inf; Num n; Cap half()const{ return inf?*this:Cap{false,divs(n,2)}; } };
static Num blocks(const Cap&c,i64 d,const Num&n){ Num q=divs(n,d); if(!c.inf&&cmp(c.n,q)<0) return c.n; return q; }
static Plan direct(Num c,W v){ Plan p; p.kind=1; p.c=c; p.v=v; return p; }
template<class F> static Plan drain(const Cap&cap,i64 c,i64 d,i64 early,const Num&j,const Num&k,const W&r,F f){
  Num k1=adds(k,1); Num m=blocks(cap,d,k1); if(isz(m)) return Plan();
  return direct(muls(m,c),f(muls(m,early),add(j,muls(m,2*d+c-early)),putd(nsub(k1,muls(m,d)),r))); }
static Plan after_middle(const Cap&cap,const Num&v,Num j,W t){ std::vector<Num> pre;
  auto wrap=[&](W s){ for(size_t i=pre.size();i-->0;) s=putx(pre[i],wa(s)); return s; };
  for(;;){ if(t.k()==W0&&t.p->t&&t.p->t->k==X){ W u=t.t(); Num k=u.n(); W r=u.t();
      if(even(j)){ pre.push_back(j); j=k; t=r; continue; }
      Num m=blocks(cap,4,j); if(isz(m)) return Plan();
      return direct(muls(m,2),wxa(add(v,muls(m,2)),wa(wrap(putx(nsub(j,muls(m,4)),wa(putd(muls(m,2),putx(k,r)))))))); }
    if(t.k()==D) return drain(cap,2,even(j)?6:2,2,j,t.n(),t.t(),[&](Num i,Num jj,W s){ return wxa(add(v,i),wa(wrap(putx(jj,s)))); });
    return Plan(); } }
static Plan carry(bool b,const Cap&cap,const Num&v,const Num&j,W t){
  Num m=blocks(cap,2,b?j:nsub(j,3)); if(isz(m)) return Plan(); Plan p; p.kind=2; p.c=muls(m,4); p.k=muls(m,2); p.v=t;
  Num v2=add(v,muls(m,2)),j2=nsub(j,muls(m,2)),m1=adds(muls(m,2),1);
  p.f=[=](W r){ return wma(putx(v2,wa(putx(j2,wa(putd(b?2:0,putx(m1,r))))))); }; return p; }
static Plan after_a(const Cap&cap,const Num&v,const Num&j,const W&w){
  if(w.k()==D) return drain(cap,4,8,2,j,w.n(),w.t(),[&](Num i,Num jj,W s){ return wma(putx(add(v,i),wa(putx(jj,s)))); });
  if(w.k()==W0&&w.p->t&&w.p->t->k==X){ W u=w.t(); const Num&k=u.n(); W t=u.t();
    if(even(j)){ if(isz(k)&&t.k()==D&&!t.n().b&&t.n().o==1&&t.p->t&&t.p->t->k==X){ W y=t.t(); return carry(true,cap,v,j,putx(y.n(),y.t())); } return Plan(); }
    if(isz(k)) return Plan(); return carry(false,cap,v,j,putx(adds(k,-1),t)); }
  return Plan(); }
static Plan at_ma(const Cap&cap,const Num&v,const W&w){
  if(w.k()==W0&&w.p->t&&w.p->t->k==X){ W u=w.t(); const Num&j=u.n(); W t=u.t();
    if(even(v)){ if(isz(j)&&t.k()==D){ Num m=blocks(cap,2,nsub(v,2)); if(isz(m)) return Plan();
        return direct(muls(m,4),wma(putx(nsub(v,muls(m,2)),wa(putd(1,putx(muls(m,6),putd(t.n(),t.t()))))))); } return Plan(); }
    return after_a(cap,v,j,t); }
  if(w.k()==D) return drain(cap,4,even(v)?6:10,0,v,w.n(),w.t(),[&](Num,Num jj,W s){ return wma(putx(jj,s)); });
  return Plan(); }
static Plan at_xa(const Cap&cap,const Num&v,const W&w){
  if(w.k()==W0&&w.p->t&&w.p->t->k==X){ W u=w.t(); const Num&j=u.n(); W t=u.t();
    if(isz(v)) return at_ma(cap.half(),j,t);
    if(even(v)){ Num m=blocks(cap,2,v); if(isz(m)) return Plan(); return direct(muls(m,2),wxa(nsub(v,muls(m,2)),wa(putd(muls(m,2),putx(j,t))))); }
    return after_middle(cap,v,j,t); }
  if(w.k()==D) return drain(cap,2,even(v)?2:6,0,v,w.n(),w.t(),[&](Num,Num jj,W s){ return wxa(jj,s); });
  return Plan(); }
static Plan plan_for(const Cap&n,const W&w){
  if(w.k()==X){ const Num&v=w.n(); W t=w.t(); if(isz(v)){ if(t.k()==W0&&t.p->t&&t.p->t->k==X){ W u=t.t(); return at_xa(n.half(),u.n(),u.t()); } return Plan(); }
    Num k=adds(v,1); bool e=even(k); Num kk=e?k:adds(k,-1); Plan p; p.kind=2; if(n.inf){ p.kind=3; } p.c=n.n; p.k=n.n; p.v=e?t:xx(0,t); p.f=[=](W r){ return putx(kk,r); }; return p; }
  if(w.k()==D) return drain(n.half(),2,4,0,Num(0),w.n(),w.t(),[&](Num,Num jj,W s){ return putx(jj,s); });
  return Plan(); }
static int curdepth; static Num topcount; static double nexts=0; static int winmin=1<<30;
static void note(int L);
// Run n returns.  On a halt: j returns were completed.  In a carry the inner word is visited twice, both times in the
// last of each four outer returns (opq.py, Return436.v transfer_step), so j inner returns mean 4*(j/2)+3 outer ones.
static int maxdepth=0;
static bool S(Num n,W w,W&out,Num&j){ Num done(0); curdepth++; if(curdepth>maxdepth) maxdepth=curdepth;
  for(;;){ if(isz(n)){ out=w; curdepth--; return true; }
    Plan p=plan_for(Cap{false,n},w);
    if(p.kind==1&&cmp(p.c,n)<=0){ n=nsub(n,p.c); done=add(done,p.c); w=p.v; continue; }
    if(p.kind==2&&!isz(p.c)&&cmp(p.c,n)<=0){ W t; Num i;
      if(!S(p.k,p.v,t,i)){ curdepth--; j= cmp(p.c,p.k)==0 ? add(done,i) : add(done,adds(muls(divs(i,2),4),3)); return false; }
      n=nsub(n,p.c); done=add(done,p.c); w=p.f(t); continue; }
    W t; if(!single(w,t)){ j=done; curdepth--; return false; } if(turnlen<winmin) winmin=turnlen; n=adds(n,-1); done=adds(done,1); w=t; } }
static size_t digits(const Num&a){ if(!a.b) return snprintf(0,0,"%ld",(long)a.o); return mpz_sizeinbase(a.b->z,10); }
static std::string sh(const W&w0_,int lim){ std::string s; const Node*p=w0_.p; for(int i=0;p&&i<lim;i++,p=p->t){ char b[64]; if(p->k==W0) s+="0 "; else if(p->k==W1) s+="1 "; else { if(p->n.b) snprintf(b,64,"%c(10^%zu) ",p->k==X?'X':'D',digits(p->n)-1); else snprintf(b,64,"%c%ld ",p->k==X?'X':'D',(long)p->n.o+1); s+=b; } } return s; }
static void save(const char*fn,const W&w,mpz_t cnt){ std::string tmp=std::string(fn)+".tmp"; FILE*f=fopen(tmp.c_str(),"wb"); if(!f) return; mpz_t z; mpz_init(z);
  bool ok=mpz_out_raw(f,cnt)>0; mpz_set_si(z,maxused); ok=ok&&mpz_out_raw(f,z)>0;
  for(const Node*p=w.p;p&&ok;p=p->t){ fputc("?01XD"[p->k],f); if(p->k==X||p->k==D){ get(z,p->n); ok=mpz_out_raw(f,z)>0; } }
  mpz_clear(z); fputc('.',f); if(fclose(f)==0&&ok) rename(tmp.c_str(),fn); else fprintf(stderr,"save failed\n"); }
static bool load(const char*fn,W&w,mpz_t cnt){ FILE*f=fopen(fn,"rb"); if(!f) return false; std::vector<W> v; mpz_t z; mpz_init(z); bool ok=false;
  if(!mpz_inp_raw(cnt,f)||!mpz_inp_raw(z,f)) return false; maxused=mpz_get_si(z);
  for(int c;(c=fgetc(f))!=EOF;){ if(c=='.'){ ok=true; break; } if(c=='0') v.push_back(w0(W())); else if(c=='1') v.push_back(w1(W())); else { if(!mpz_inp_raw(z,f)) break; v.push_back(cons(c=='X'?X:D,mk(z),W())); } }
  mpz_clear(z); fclose(f); if(!ok){ fprintf(stderr,"bad checkpoint\n"); exit(3); } W r; for(size_t i=v.size();i-->0;) r=cons(v[i].k(),v[i].p->n,r); w=r; return true; }
static double now(){ return clock()/1e6; }
static int ac; static char**av; static mpz_t cnt; static double t00; static const W*topw;
static void tick(){ printf("  [t %.0f digits %zu tokens %d singles %ld micro %ld maxfuel %ld nearest wall %d]\n",now()-t00,mpz_sizeinbase(cnt,10),topw->len(),nsingle,totmicro,maxused,winmin); fflush(stdout); winmin=1<<30; }
// GOALS (environment): "PATH:k e PATH:k e ..." is given as lines "e path" in a file; the word after exactly 10^e returns goes to path.
struct Goal{ long e; std::string path; };
static std::vector<Goal> goals;
static void readgoals(){ const char*g=getenv("GOALS"); if(!g) return; FILE*f=fopen(g,"r"); if(!f){ perror(g); exit(4); } long e; char b[2000]; while(fscanf(f,"%ld %1999s",&e,b)==2) goals.push_back({e,b}); fclose(f); }
static void*run(void*){ // r436 orig|twin CKPT SECONDS [maxdigits]
  mpz_init(T1); mpz_init(T2); mpz_init(T3); mpz_init(cnt);
  bool orig=!strcmp(av[1],"orig"); const char*ck=av[2]; double secs=atof(av[3]); size_t maxd=ac>4?atol(av[4]):(size_t)-1;
  W one=w1(w1(W())); if(!orig) one=w1(one); 
  W seed=wma(putd(3,xx(0,w1(dd(0,xx(0,w1(xx(0,dd(0,one)))))))));
  W w=seed; if(load(ck,w,cnt)) printf("resumed at %zu digits, %d tokens\n",mpz_sizeinbase(cnt,10),w.len());
  readgoals(); mpz_t gz; mpz_init(gz); size_t gi=0; while(gi<goals.size()){ mpz_ui_pow_ui(gz,10,goals[gi].e); if(mpz_cmp(cnt,gz)<0) break; gi++; }
  topw=&w; double t0=now(),tl=t0,ts=t0; size_t dl=mpz_sizeinbase(cnt,10); t00=t0; long its=0; Cap inf{true,Num(0)};
  for(;;){ its++; 
    if(its%8==0||now()-tl>20){ size_t d=mpz_sizeinbase(cnt,10); if(d>=dl+(d<2000?50:200)||now()-tl>20){ printf("digits %zu tokens %d its %ld singles %ld micro %ld maxfuel %ld turn %d t %.0f\n",d,w.len(),its,nsingle,totmicro,maxused,winmin,now()-t0); fflush(stdout); dl=d; tl=now(); winmin=1<<30; }
      if(now()-ts>600){ save(ck,w,cnt); ts=now(); }
      if(now()-t0>secs||d>=maxd){ save(ck,w,cnt); printf("stopped: digits %zu tokens %d time %.0f\n",d,w.len(),now()-t0); return 0; } }
    Plan p=plan_for(inf,w);
    if(gi<goals.size()){ if(p.kind==0) mpz_set_ui(T3,1); else get(T3,p.c); mpz_add(T3,cnt,T3);
      if(p.kind!=3&&mpz_cmp(T3,gz)>=0){ mpz_sub(T3,gz,cnt); W t; Num j; if(!S(mk(T3),w,t,j)){ printf("halt before a goal\n"); exit(9); }
        w=t; mpz_set(cnt,gz); std::string tmp=goals[gi].path+".part"; save(tmp.c_str(),w,cnt); if(rename(tmp.c_str(),goals[gi].path.c_str())) { perror("goal"); exit(5); }
        printf("goal 10^%ld written, %d tokens, t %.0f\n",goals[gi].e,w.len(),now()-t0); fflush(stdout); save(ck,w,cnt); ts=now(); gi++; if(gi<goals.size()) mpz_ui_pow_ui(gz,10,goals[gi].e); continue; } }
    if(p.kind==1){ get(T3,p.c); mpz_add(cnt,cnt,T3); w=p.v; continue; }
    if(p.kind==3){ printf("X prefix at the top: %s\n",sh(w,20).c_str()); W in=p.v; auto f=p.f; // transparent prefix: go on inside
      w=in; continue; }
    if(p.kind==2){ W t; Num j; if(S(p.k,p.v,t,j)){ get(T3,p.c); mpz_add(cnt,cnt,T3); w=p.f(t); continue; }
      Num r=adds(muls(divs(j,2),4),3); printf("nested run stopped inside (%s), inner returns %zu digits, t %.0f\n",HALT?"halt configuration":"no return",digits(j),now()-t00); fflush(stdout); if(!HALT) exit(6); HALT=false;
      // now make exactly r returns and look at the next one
      if(!S(r,w,t,j)){ printf("count formula wrong\n"); exit(7); } get(T3,r); mpz_add(cnt,cnt,T3); w=t; printf("made the last returns, t %.0f, depth %d\n",now()-t00,maxdepth); fflush(stdout);
      if(single(w,t)){ printf("no halt there\n"); exit(8); } break; }
    W t; if(!single(w,t)) break; if(turnlen<winmin) winmin=turnlen; mpz_add_ui(cnt,cnt,1); w=t; }
  printf("%s\n",HALT?"HALT: state E reads 0":"NO RETURN (fuel or another end)"); printf("returns "); mpz_out_str(stdout,10,cnt); { P q=start(w); long i=0; while(!peekhalt(q)&&micro(q)) i++; printf("\nlast pass: %ld moves, state %c, right %d, next %s, tokens left behind %d, tokens to the wall %d",i,65+q.q,(int)q.right,sh(q.r,30).c_str(),q.l.len(),q.r.len()); }
  printf("\nword %s\n",sh(w,200).c_str()); save((std::string(ck)+".final").c_str(),w,cnt); fflush(stdout); return 0; }
int main(int c,char**v){ ac=c; av=v; pthread_attr_t a; pthread_attr_init(&a); pthread_attr_setstacksize(&a,(size_t)4<<30); pthread_t th; if(pthread_create(&th,&a,run,0)){ perror("thread"); return 1; } pthread_join(th,0); }
