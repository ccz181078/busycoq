(* PR #60, Lopsided Camper. Computation only, independent of the
   soundness lemmas. The predictor is just a hint, checked on every jump. *)
From Coq Require Import Uint63 PArray NArith Bool.
Local Open Scope uint63_scope.
Local Open Scope array_scope.
Inductive res := Halt | Go (a b c : int).

(** No per-step bound test: X=a+2b+ c grows by at most 6 per step, so one check of X0+6p < 2^61 per job covers a job of p steps. *)
Definition step63 (a b c : int) : res :=
  if (c <? 3*a+3)%uint63 then let k := (c / 3)%uint63 in Go (4*k+2*b+2*(c - 3*k)+1)%uint63 1%uint63 (a-k+1)%uint63
  else if (c <? 3*a+5)%uint63 then Halt else Go (4*a+2*b+4)%uint63 2%uint63 (c-3*a-5)%uint63.

Fixpoint raw (n:nat) (a b c:int) :=
  match n with
  | O => Go a b c
  | S n =>
    match step63 a b c with
    | Halt => Halt
    | Go i j k => raw n i j k
    end
  end.

Definition bits : int := 14.
Definition width := 1 << bits.
(* At each split [l,l+w] is in units of x / 4^7. *)
Fixpoint part (n:nat) (u l w code:int) (rev:bool) :=
  match n with
  | O => (l,w,code,rev)
  | S n =>
    let t := w >> 2 in
    if (if rev then l+t <=? u else u <? l+3*t)
    then part n u (if rev then l+t else l) (3*t) (2*code) (negb rev)
    else part n u (if rev then l else l+3*t) t (2*code+1) rev
  end.

(* x=a+2b+c and v=2c+3b. b=1 or 2 is recoverable from parity. *)
Definition out (x v:int) :=
  let b:=2-(v land 1) in let c:=(v-3*b)>>1 in Go (x-2*b- c) b c.
(* Formal path at x=0, v=i. The added multiple of 3 gives a floor
   quotient even for a negative numerator stored modulo 2^63. *)
Fixpoint corr (n:nat) (wrd x v:int) :=
  match n with
  | O => (x,v)
  | S n =>
    if wrd land 64 =? 0 then
      let k := (2*v+3*(1<<34))/3 - (1<<34) in
      corr n (wrd<<1) (x+4+(2*v-3*k)) (2*x-2*k+5)
    else corr n (wrd<<1) (x+3) (4*v-6*x-4)
  end.
Definition pack u :=
  let '(l,w,code,rev) := part 7 u 0 width 0 false in
  let i := u-l in
  let '(dx,v) := corr 7 code 0 i in
  let g := (if rev then w-i else i) << (bits-1) in
  let j := g / w in
  let r := g - w*j in
  let dv := v-2*j+(if rev then width else 0) in
  (* High to low: biased x coefficient, table offset l, divisor w,
     and sign of the v coefficient. *)
  let h := (((if rev then width+l+w else width-l)<<28) lor (l<<14) lor (w<<2) lor (if rev then 0 else 2)) in
  (h, l+r, (dv<<6) lor dx).
(* The default is a valid seven-R path even if the reciprocal
   underestimates the index range. Every guess is checked below. *)
Definition tables :=
  let '(_,p,t) := N.iter 16384 (fun '(i,p,t) =>
    let '(h,j,v) := pack i in
    (i+1,p.[(i>>2)<-h],t.[j<-v]))
    (0,make 4096 ((1<<28) lor (16383<<14) lor 6),make width 0) in (p,t).
Fixpoint jmp (p t:array int) (n:nat) (sh inv x v:int) :=
  match n with
  | O => out x v
  | S n =>
    let z := v << 13 in
    let h := p.[((v>>sh)*inv)>>48] in
    let l := (h>>14) land 16383 in
    let w := (h >> 2) land 4095 in
    let s := w*x in
    let g := ((h land 2)-1)*z+((h>>28)-16384)*x in
    if (s-(1024<<bits) <=? g-(512<<bits)) then
      let b:=2-(v land 1) in let c:=(v-3*b)>>1 in
      match raw 7 (x-2*b- c) b c with
      | Halt => Halt
      | Go a b c => jmp p t n sh inv (a+2*b+ c) (2*c+3*b)
      end
    else
      let j := PrimInt63.divs g w in
      let f := t.[l+(g-j*w)] in
      (* The packed v correction occupies the high 57 bits; after
         adding the quotient the true v is below 2^50. *)
      jmp p t n sh inv (x+(f land 63)) (((j<<7)+f)>>6)
  end.
Definition batch (p t:array int) (n:nat) (a b c:int) :=
  let x:=a+2*b+ c in
  if (x <? (1<<25)) || ((1<<49)-172032 <=? x) then raw (7*n) a b c else
  let sh:=if 33 <? head0 x then 0 else 33-head0 x in
  let inv:=(1<<60)/((x>>sh)+1) in jmp p t n (sh+1) inv x (2*c+3*b).
Definition prog (n:N) (x:res) :=
  let '(p,t):=tables in
  let mid:=N.iter (n/28672)%N (fun v=>match v with Halt=>Halt|Go a b c=>batch p t 4096 a b c end) x in
  match mid with Halt=>Halt|Go a b c=>
   match batch p t (N.to_nat ((n/7) mod 4096)) a b c with Halt=>Halt|Go i j k=>raw (N.to_nat (n mod 7)) i j k end end.
