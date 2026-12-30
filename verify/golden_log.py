"""The computed part of the proof that 1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC--- halts (FibStack3Halt3.v).

  golden_log.py write DIR [V]    writes the Coq files that check log_φ 2 to 54 (V-2) bits (without V: 7564875 words of
                                 54 bits, so 408,503,142 bits) and then the run up to the halt.  Needs gmpy2.
  golden_log.py run DIR GB JOBS  compiles them, and the files of this folder they need, with coqc and native_compute:
                                 up to JOBS at a time in GB of memory (13 at least).  Can be stopped and run again.
A small V, such as 20000, tries everything but K.v and H.v in about ten minutes.  At full size, on one core of 2026:
  D*.v           the values (3 hours, 2 GB)
  P{j}{i}.v      the i-th quarter of the j-th series (20 pieces, 10 to 60 minutes, 3 to 7 GB each)
  W{j}.v L{j}.v  the powers for it, the last step (17 to 45 minutes, 9 to 13 GB each)
  R.v            log_φ 2 from the five series (13 minutes, 12 GB)
  E{j}.v F.v     the pieces put together: F.ok bounds log_φ 2 (9 GB)
  K.v H.v        the run up to the halt (51 minutes, 12 GB), and H.halt3 : halts (machine M3) c0
The numbers written here need no trust: Coq checks them."""
import math,os,re,subprocess,sys,time
try: from gmpy2 import mpz,isqrt
except ImportError: pass  # only for write
B=54
def wl(m): return (int(m.bit_length())+B-1)//B
S=[(150,1,676),(391,1,23049601),(419,1,76545001),(87,1,45),(160,5,5329)]
def hc(V,g):
    n=54*V*16/g; H=max(6,int(math.floor(math.log2(n/24)))); c=math.ceil(n/2**H)
    while 54*V>g*((c*2**H)//16): c+=1
    return H,c
def ops(V):
    W,W1=V+3,V+2
    def rnd(m,e):
        L=wl(m)
        return (m>>(B*(L-W)),e+L-W) if L>W else (m,e)
    def nm(f,g): return rnd(f[0]*g[0],f[1]+g[1])
    def na(f,g):
        if not g[1]<=f[1]: f,g=g,f
        d=f[1]-g[1]
        if wl(f[0])>W1: return (f[0]+(g[0]>>(B*d)),f[1])
        return ((f[0]<<(B*d))+g[0],g[1])
    return nm,na
def series(V,j,say=lambda *a:None):
    g,p,q=S[j]; H,c=hc(V,g); nm,na=ops(V)
    def leaf(a,n):  # exact: b, t for terms a..a+n-1, d = b q^n
        b,d,t=mpz(1),mpz(1),mpz(0)
        for k in range(a+n-1,a-1,-1):
            o=2*k+1; t=(d+t*o)*p; d=d*o*q; b=b*o
            # t = p * (d + t*o) as in LogTree.leaf
        return b,t
    def join(P,Q,x,y):
        return nm(x[0],y[0]),na(nm(x[1],nm(y[0],Q)),nm(nm(x[0],P),y[1]))
    PQ=[((mpz(p)**c,0),(mpz(q)**c,0))]
    for h in range(H): PQ.append((nm(PQ[-1][0],PQ[-1][0]),nm(PQ[-1][1],PQ[-1][1])))
    def node(h,a):
        if h==0:
            b,t=leaf(a,c); return (b,0),(t,0)
        o=c*2**(h-1); return join(*PQ[h-1],node(h-1,a),node(h-1,a+o))
    h=H-2; o=c*2**h; X=[]
    for i in range(4): X.append(node(h,i*o)); say('part',j,i)
    y0=join(*PQ[h],X[0],X[1]); y1=join(*PQ[h],X[2],X[3]); r=join(*PQ[h+1],y0,y1)
    D=nm(r[0],PQ[H][1]); e=r[1][1]+V-D[1]; s=(r[1][0]<<(B*e))//D[0]
    return H,c,X,PQ[h],s
def words(m):
    by=int(m).to_bytes((int(m.bit_length())+7)//8+8,'little') if m else b'\0'*8
    L=wl(m); out=[]
    # 27 bytes hold four words
    M=(1<<54)-1
    for k in range(0,L,4):
        v=int.from_bytes(by[k//4*27:k//4*27+27],'little')
        out+= [v&M,(v>>54)&M,(v>>108)&M,v>>162]
    return out[:L]
HV="From BusyCoq Require Import LogCut.\nFrom Coq Require Import Uint63.\nLocal Open Scope uint63_scope.\n"
CUT=17   # 2^17 leaves of 8 words in one file
def st(d,j,name,m):
    """the tree that rst 24 gives, as D{j}{name}.v and files D{j}{name}_{k}.v of up to 2^20 words"""
    w=words(m); pos=0; k=0; deps=[]
    def go(n,f):
        nonlocal pos,k
        if n==CUT and pos<len(w):
            nm=f"D{j}{name}_{k}"; k+=1; deps.append(nm)
            with open(f"{d}/{nm}.v","w") as g:
                g.write(HV+f"Definition {nm} :=\n"); sub(n,g); g.write(".\n")
            f.append(nm); return
        if pos>=len(w): f.append("I0"); return
        f.append("(J "); go(n-1,f); f.append(" "); go(n-1,f); f.append(")")
    def sub(n,f):
        nonlocal pos
        if pos>=len(w): f.write("I0"); return
        if n==0:
            r=w[pos:pos+8]
            if len(r)==8: f.write("(L8 "+" ".join(map(str,r))+")\n"); pos+=8
            else: f.write(f"(I1 {w[pos]} I0)"); pos+=1
            return
        f.write("(J "); sub(n-1,f); f.write(" "); sub(n-1,f); f.write(")")
    t=[]; go(24,t); assert pos==len(w)
    with open(f"{d}/D{j}{name}.v","w") as f:
        f.write(HV+f"From LogRun Require Import {' '.join(deps)}.\nDefinition D{j}{name} := {''.join(t)}.\n")
    return len(w)
def series_files(V,d,js,say):
    for j in js:
        g,p,q=S[j]; H,c,X,(P,Q),s=series(V,j,say); h=H-2
        L={}
        for i in range(4):
            L[f"b{i}"]=st(d,j,f"b{i}",X[i][0][0]); L[f"t{i}"]=st(d,j,f"t{i}",X[i][1][0])
        L["P"]=st(d,j,"P",P[0]); L["Q"]=st(d,j,"Q",Q[0]); L["s"]=st(d,j,"s",s); say('words',L)
        arg=f"{V} {c}%nat (LogTree.cz {p}) (LogTree.cz {q})"
        im=lambda *a:f"From BusyCoq Require Import LogTree LogCut.\nFrom LogRun Require Import {' '.join(f'D{j}{x}' for x in a)}.\nFrom Coq Require Import ZArith.\nLocal Open Scope Z_scope.\n"
        v=lambda n,x:f"(D{j}{n}, {x[1]})"
        for i in range(4):
            with open(f"{d}/P{j}{i}.v","w") as f:
                r=f"(Some {v(f'b{i}',X[i][0])}, Some {v(f't{i}',X[i][1])})"
                f.write(im(f"b{i}",f"t{i}")+f"Lemma ok : part {arg} {h}%nat {i} = {r}.\nProof. native_cast_no_check (eq_refl {r}). Time Qed.\n")
        with open(f"{d}/W{j}.v","w") as f:
            r=f"(Some {v('P',P)}, Some {v('Q',Q)})"
            f.write(im("P","Q")+f"Lemma ok : pwr {arg} {h}%nat = {r}.\nProof. native_cast_no_check (eq_refl {r}). Time Qed.\n")
        with open(f"{d}/L{j}.v","w") as f:
            xs=" ".join(f"({v(f'b{i}',X[i][0])},{v(f't{i}',X[i][1])})" for i in range(4))
            f.write(im("b0","b1","b2","b3","t0","t1","t2","t3","P","Q","s")+f"Lemma ok : last {V} {c}%nat {g} (LogTree.cz {p}) (LogTree.cz {q}) {h}%nat {xs} {v('P',P)} {v('Q',Q)} D{j}s = true.\nProof. native_cast_no_check (eq_refl true). Time Qed.\n")
        say('written',j,'H',H,'c',c)
def rd(d,n):
    w=[]; k=0
    top=open(f'{d}/{n}.v').read().split(':=')[1]
    for m in re.findall(r'D\w+',top):
        for l in open(f'{d}/{m}.v'):
            for a,b in re.findall(r'L8 ([\d ]+)|I1 (\d+)',l): w+=[int(x) for x in (a or b).split()]
    assert re.search(r'L8|I1',top) is None
    # words to a number
    def go(a,b):
        if b-a<=64: return sum(mpz(x)<<(54*i) for i,x in enumerate(w[a:b]))
        c=(a+b)//2; return go(a,c)+(go(c,b)<<(54*(c-a)))
    return go(0,len(w))
def quotient_files(V,d,say):
    s1,s2,s3,s4,s5=[rd(d,f'D{j}s') for j in range(5)]
    U=468*s1+69992*s3-9602*s2; W=45*s4+73*s5; e1,e2=1<<20,1<<10
    r=isqrt(mpz(5)<<(108*V)); l=(r*U)//(W<<108); l1=l<<108
    assert l1*W+l1*e2<=r*(U-e1) and (r+2)*(U+e1)+l1*e2+(e2<<108)<=l1*W+(W<<108)
    say('log',int(l>>(54*(V-2)-40))/2**40)
    st(d,'','r',r); st(d,'','l',l)
    ss=' '.join(f'(un D{j}s)' for j in range(5))
    open(f'{d}/R.v','w').write("From BusyCoq Require Import LogTree LogTwo LogCut.\nFrom LogRun Require Import D0s D1s D2s D3s D4s Dr Dl.\nFrom Coq Require Import ZArith.\n"
     f"Lemma ok : rat {V} {ss} (un Dr) (un Dl) = true.\nProof. native_cast_no_check (eq_refl true). Time Qed.\n")
Y=['1/26','1/4801','1/8749','sqrt 5/15','sqrt 5/73']
def joined_files(d,js):
  for j in js:
    t=open(f'{d}/L{j}.v').read(); V,c,g,p,q,h=re.search(r'last (\d+) (\d+)%nat (\d+) \(LogTree.cz (\d+)\) \(LogTree.cz (\d+)\) (\d+)%nat',t).groups()
    P=' '.join(f'P{j}{i}' for i in range(4))
    open(f'{d}/E{j}.v','w').write(f"""From BusyCoq Require Import LogTree LogTwo LogCut.
From LogRun Require Import D{j}s {P} W{j} L{j}.
From Coq Require Import Reals Lra Lia ZArith.
Lemma ok : Est {V} (un D{j}s) ({Y[j]})%R.
Proof.
  eapply (parts_ok {V} {c}%nat {g} (LogTree.cz {p}) (LogTree.cz {q})) with (x0 := (_,_)) (x1 := (_,_)) (x2 := (_,_)) (x3 := (_,_)); [vm_compute; reflexivity| |exact P{j}0.ok|exact P{j}1.ok|exact P{j}2.ok|
    exact P{j}3.ok|exact W{j}.ok|exact L{j}.ok|{'lra' if j<3 else 'pose proof (sqrt_lt_R0 5 ltac:(lra)); lra'}|].
  - lia.
  - replace (LogTree.cval (LogTree.cz {p})) with {p}%Z by (vm_compute; reflexivity). replace (LogTree.cval (LogTree.cz {q})) with {q}%Z by (vm_compute; reflexivity).
    {'lra' if j<3 else 'pose proof (sqrt_sqrt 5 ltac:(lra)); lra'}.
Qed.
""")
  V=int(V)
  open(f'{d}/F.v','w').write(f"""From BusyCoq Require Import LogTree LogTwo LogCut LogPhi GoldenLog FibStack3Read.
From LogRun Require Import D0s D1s D2s D3s D4s Dr Dl E0 E1 E2 E3 E4 R.
From Coq Require Import ZArith.
Local Open Scope Z_scope.
Lemma ok : Lw {54*(V-2)} #2 (BigUint.toZ (un Dl)) /\\ Uw {54*(V-2)} #2 (BigUint.toZ (un Dl) + 1).
Proof. exact (l2_ok {V} _ _ _ _ _ _ _ E0.ok E1.ok E2.ok E3.ok E4.ok R.ok). Qed.
""")
HK="""From BusyCoq Require Import FibBig BigMul LogCut FibStack3 FibStack3Exact FibStack3Third FibStack3Halt3.
From LogRun Require Import Dl%s.
From BusyCoq Require Import Individual62.
From Coq Require Import ZArith List.
Import ListNotations.
Local Open Scope Z_scope.
"""
LIM="[605;607;272334757;272334759;272334775;272334777;272334779;272335086]"
def halt_files(d,V):
  c=f"check3 fmul (Z.to_nat 100000) {LIM} 27 97 432 200 100 (Z.to_nat 100000) (Z.to_nat 1000000) 100 400 200 100\n  {54*(V-2)} (Bp (un Dl)) = true"
  open(f'{d}/K.v','w').write(HK%''+f"Lemma ok : {c}.\nProof. native_cast_no_check (eq_refl true). Time Qed.\n")
  open(f'{d}/H.v','w').write(HK%' F K'+"Theorem halt3 : halts (machine M3) c0.\nProof. refine (check3_ok' fmul _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fmul_ok _ F.ok K.ok); reflexivity. Qed.\nPrint Assumptions halt3.\n")
def write_files(d,V):
    t0=time.time(); os.makedirs(d,exist_ok=True); say=lambda *a:print(*a,round(time.time()-t0,1),flush=True)
    series_files(V,d,range(5),say); quotient_files(V,d,say); joined_files(d,range(5))
    if V==FULL: halt_files(d,V)
# memory to keep free for a file, in GB, by the first letter of its name (the proof files of verify/: 2)
MEM={'D':2,'P':7,'W':3,'L':13,'R':12,'E':4,'F':10,'K':12,'H':10}
def run_files(d,gb,jobs):
    """compile everything that has no .vo yet; what is compiled is kept if this is stopped"""
    here=os.path.dirname(os.path.abspath(__file__)); d=os.path.abspath(d); lib={}
    full=os.path.exists(f'{d}/H.v')
    def imports(f,pre): return [x for l in re.findall(r'From '+pre+r' Require (?:Import |Export )?([^.]*)\.',open(f).read(10**6)) for x in l.split()]
    def add(n):
        if n in lib: return
        lib[n]=None; lib[n]=[x for x in imports(f'{here}/{n}.v','BusyCoq') if not add(x)]
    for n in ['LogCut','LogPhi','FibStack3Halt3']: add(n)
    todo={('lib',n):[('lib',x) for x in v] for n,v in lib.items()}
    for f in os.listdir(d):
        if f.endswith('.v'): todo['log',f[:-2]]=[('log',x) for x in imports(f'{d}/{f}','LogRun')]+[('lib',x) for x in imports(f'{d}/{f}','BusyCoq')]
    dep=dict(todo); D={'lib':here,'log':d}
    nat=lambda k:f"{D[k[0]]}/.coq-native/N{'BusyCoq' if k[0]=='lib' else 'LogRun'}_{k[1]}.cmxs"
    vo=lambda k:f'{D[k[0]]}/{k[1]}.vo'
    done={k for k in todo if os.path.exists(vo(k)) and os.path.exists(nat(k))}
    for k in done: del todo[k]
    mem=lambda k:min(gb,2 if k[0]=='lib' else MEM[k[1][0]])
    env=dict(os.environ,OCAMLRUNPARAM='s=64M,o=40'); run={}; bad=False
    def start(k):
        c=f'ulimit -s unlimited; exec coqc -native-compiler yes -Q "{here}" BusyCoq -R "{d}" LogRun -w none {k[1]}.v'
        run[k]=(subprocess.Popen(['bash','-c',c],cwd=D[k[0]],env=env,stdout=open(f'{d}/{k[1]}.log','w'),stderr=subprocess.STDOUT),time.time())
    while run or (todo and not bad):
        for k in sorted(todo,key=lambda k:-mem(k)):
            if bad or len(run)>=jobs: break
            if all(x in done for x in dep[k]) and sum(map(mem,run))+mem(k)<=gb: del todo[k]; start(k)
        time.sleep(0.2)
        for k,(p,t) in list(run.items()):
            if p.poll() is None: continue
            del run[k]
            if p.returncode==0: done.add(k)
            else:
                bad=True
                if os.path.exists(vo(k)): os.remove(vo(k))
            print(k[1],'ok' if p.returncode==0 else f'FAILED, see {d}/{k[1]}.log',f'{time.time()-t:.0f} s,',len(todo)+len(run),'left',flush=True)
    if not bad: print('all files accepted;',f'the theorem: {d}/H.v, its axioms: {d}/H.log' if full else 'this size has no K.v and H.v')
    return bad
def main():
    if sys.argv[1]=='write': write_files(sys.argv[2],int(sys.argv[3]) if len(sys.argv)>3 else FULL)
    elif sys.argv[1]=='run': sys.exit(run_files(sys.argv[2],float(sys.argv[3]),int(sys.argv[4])))
FULL=7564875
if __name__=="__main__": main()
