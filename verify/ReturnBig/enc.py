import sys
b=open(sys.argv[1],'rb').read(); name=sys.argv[2]
def rd(p):
    n=int.from_bytes(b[p:p+4],'big'); return int.from_bytes(b[p+4:p+4+n],'big'),p+4+n
_,p=rd(0); _,p=rd(p); toks=[]
while b[p]!=46:
    c=chr(b[p]); p+=1; n=0
    if c in 'XD': n,p=rd(p)
    toks.append((c,n))
def ch(v,k): return bytes(48+((v>>(6*i))&63) for i in range(k))
strs=[];cur=[];size=0;cnt=0
import numpy as np
for c,n in reversed(toks):
    l=[]
    k=(n.bit_length()+53)//54
    if k:
        raw=np.frombuffer(n.to_bytes(((k*54+7)//8+8),'little'),dtype=np.uint8); bits=np.unpackbits(raw,bitorder='little')[:k*54].reshape(-1,6); body=(48+(bits*np.array([1,2,4,8,16,32],dtype=np.uint8)).sum(1).astype(np.uint8)).tobytes()
    else: body=b''
    # limbs highest first so that the decoder builds the list in one pass
    body=b''.join(body[9*i:9*i+9] for i in reversed(range(k)))
    t=ch('01XD'.index(c),1)+ch(k,4)+body
    if size+len(t)>16000000: strs.append((b''.join(cur),cnt)); cur=[];size=0;cnt=0
    cur.append(t); size+=len(t); cnt+=1
strs.append((b''.join(cur),cnt))
with open(name+'.v','wb') as f:
    f.write(b'Require Import ZArith PrimString. From Big Require Import ReturnBig Word. Import TM436Big. Open Scope pstring.\n')
    for i,(s,c) in enumerate(strs): f.write(b'Definition %s_%d := "%s".\n'%(name.encode(),i,s))
    e='bNil'
    for i,(s,c) in enumerate(strs): e='(dec %s_%d %d%%positive %s)'%(name,i,c,e)
    f.write(('Definition %s (_:unit) := %s.\n'%(name,e)).encode())
print(len(toks),len(strs),sum(len(s) for s,_ in strs))
