From BusyCoq Require Import Individual62 CTL HashTable Helper.
From Coq Require Import List ZArith String PArray PrimInt63.
Require Uint63. Import ListNotations.

Module SpaghettiS16.
Definition tm := Eval compute in (TM_from_str "1LB0LA_1RC0LD_---0RD_1RE1RF_1LA1RB_1LC0RD").
Module DH := DHTMFromTM BB62.
Module LVal. Definition V := list Uint63.int. End LVal.
Module Lists := HashMap Uint63_K LVal.
Module Ints := HashMap Uint63_K Uint63_V.
Module Key := ProdHash Uint63_K Uint63_K.
Module DFA <: CTLCtx Key DH.TMCtx.
Local Open Scope uint63_scope.
Local Notation int := Uint63.int.
Local Infix "+" := Uint63.add : uint63_scope.
Local Infix "-" := Uint63.sub : uint63_scope.
Local Infix "*" := Uint63.mul : uint63_scope.
Local Infix "=?" := Uint63.eqb (at level 70) : uint63_scope.
Local Notation get := PArray.get.
Local Notation put := PArray.set.
Definition row a k := match Lists.hmap_get k a with Some l => l | None => [] end.
Definition arc g x y := let l := row g x in
  if existsb (Uint63.eqb y) l then g else Lists.hmap_set x (y::l) g.
Definition mix x := let y := (Uint63.lxor x (Uint63.lsr x 29))*6364136223846793005 in
  Uint63.lxor y (Uint63.lsr y 31).
Definition vertex tag hist := mix tag + hist.
Definition qb q : int := match q with A=>1|B=>2|C=>3|D=>4|E=>5|F=>6 end.
Definition step q (b:int) := tm (q,if b =? 0 then S0 else S1).
Definition ib b : int := match b with S0=>0 | S1=>1 end.

Fixpoint raw (p:positive) : list int :=
  match p with xH=>[] | xO a=>0::raw a | xI a=>1::raw a end.
Fixpoint digits (p:positive) (t:list int) :=
  match p with xH=>t | xO a=>digits a (1::1::0::0::t) | xI a=>digits a (1::1::1::0::t) end.

(* Read a returned word far end first. Remove exterior blanks, the five-cell
   end marker and its repeated 110s; decode data digits from the other end.
   Retain only enough high bits to distinguish future west-end behaviour.
   The bounds are sampling parameters, not assumptions of the proof. *)
Fixpoint unpad (s:list int) :=
  match s with a::t => if a =? 0 then unpad t else s | []=>[] end.
Fixpoint strip (s:list int) :=
  match s with a::b::c::t => if andb (a =? 1) (andb (b =? 1) (c =? 0))
    then strip t else s | _=>s end.
Fixpoint parse (s:list int) : positive * list int :=
  match s with a::b::c::d::t => if andb (a =? 0) (andb (c =? 1) (d =? 1))
    then let '(p,j) := parse t in (if b =? 0 then xO p else xI p,j)
    else (xH,s) | _ => (xH,s) end.
Definition top n p := Nat.iter (Pos.size_nat p - S n)%nat Pos.div2 p.
Definition normalize a last :=
  let '(_,s) := Nat.iter (S (Z.to_nat (Uint63.to_Z last)))
    (fun '(x,s) => (x-1,get a x::s)) (last,[]) in
  let '(p,j) := parse (rev_append (strip (skipn 5 (unpad s))) []) in
  let width := match List.length j with
  | 0%nat => match top 7 p with 216%positive=>19 | 218%positive=>17 | _=>15 end
  | 1%nat => if Pos.eqb (top 3 p) 10%positive then 17 else 13
  | 20%nat=>10 | 30%nat=>5 | 31%nat=>7 | 34%nat=>12 | 35%nat=>4
  | 39%nat=>5 | 40%nat=>4 | 43%nat|44%nat=>2 | _=>1 end%nat in
  (fold_left (fun q b => if b =? 0 then xO q else xI q) j xH,top width p).
(* Each cut is labelled by its position in the initial tape grammar and
   its past crossings. During training scan west to east (tm is mirrored).
   Whenever a cell exits towards the east, add its current labelled edge. *)
Definition example g j p u :=
  let w := [1;0;1;1;0] ++ List.concat (repeat [1;1;0] 32) ++ raw j ++
           digits p (digits u (raw 23351)) in
  let h := 511+Uint63.of_Z (Z.of_nat (List.length w)) in
  let bulk := h-31 in let cap := h-11 in
  let a0 := PArray.make (h+64) 0 in
  let '(_,a,tags) := fold_left (fun '(x,a,t) b =>
    let tag := if x =? 564 then get t 562 else get t x*65599+2000+b in
    (x+1,put a x b,put t (x+1) tag)) w (512,a0,PArray.make (h+65) 0) in
  let tag x := if Uint63.ltb x bulk then get tags x else
    if Uint63.leb x cap then 1+Uint63.land (x-bulk) 3 else 8+x-cap in
  let learn g x b h0 h1 :=
    let k := 2*vertex (tag x) h0+b in let y := x+1 in
    let g := arc g k (vertex (tag y) h1) in
    if y =? bulk then arc g k (vertex (get tags y) h1) else g in
  let '(_,g) := fold_left (fun '(x,g) b => (x+1,learn g x b 0 0)) (0::w) (511,g) in
  let fix sim fuel g x q a hs := match fuel with
  | O=>(g,None) | S n=>match step q (get a x) with None=>(g,None) | Some (v,d,q') =>
    let b := ib v in let a := put a x b in
    match d with
    | L => let y := x+1 in let z := get hs y*1000003+qb q' in
      sim n (learn g x b (get hs x) z) y q' a (put hs y z)
    | R => if match q' with D => andb (x =? h+4) (andb (get a x =? 0) (get a (x+1) =? 1))
                             | _ => false end then (g,Some (normalize a (h-31))) else
      sim n g (x-1) q' a (put hs x (get hs x*1000003+qb q'))
    end end end in
  sim 100000%nat g h D (put a (h+2) 1) (PArray.make (h+64) 0).
(* A single normalized D return. First try all five-bit words; at later
   returns four test words suffice to exercise the distinct input ports. *)
Definition start := (1,901018)%positive.
Definition same '(j,p) '(k,q) := andb (Pos.eqb j k) (Pos.eqb p q).
Fixpoint explore fuel todo seen g := match fuel,todo with
  | S n,c::todo => if existsb (same c) seen then explore n todo seen g else
    let '(j,p) := c in
    let us := if same c start then map Pos.of_succ_nat (seq 31 32)
              else [32;33;34;49]%positive in
    let '(g,todo) := fold_left (fun '(g,t) u => let '(g,r) := example g j p u in
      (g,match r with Some s=>s::t | None=>t end)) us (g,todo) in
    explore n todo (c::seen) g
  | _,_ => g end.
Definition graph := explore 4096%nat [start] [] (Lists.hmap_make 262147).

(* Keep the exact west prefix during the transient; elsewhere the prefix
   classifier enters a sink. Leading exterior zeros leave the key zero. *)
Definition extend x b := x*1000003+b.
Definition prefixes :=
  let fix loop fuel x q a pre t := match fuel with
  | O => t | S n => match step q (get a x) with None => t | Some (v,d,q') =>
    let b := ib v in let a := put a x b in match d with
    | L => let y := extend (get pre x) b in
      loop n (x+1) q' a (put pre (x+1) y) (Ints.hmap_set y 1 t)
    | R => loop n (x-1) q' a pre t end end end in
  loop 155479%nat 2048 A (PArray.make 4096 0) (PArray.make 4097 0)
       (Ints.hmap_set 0 1 (Ints.hmap_make 32771)).

(* Lazy determinization. Stamps deduplicate each successor set; its key
   is independent of order. Hashes are only generator heuristics: FAR's
   soundness theorem accepts an arbitrary classifier, even with collisions. *)
Definition advance g (s:list int) b mark seen :=
  fold_left (fun acc x => fold_left (fun '(l,h,t) y =>
    if match Ints.hmap_get y t with Some m => m =? mark | None => false end
    then (l,h,t) else (y::l,Uint63.lxor h (mix (y+1997)),Ints.hmap_set y mark t))
    (row g (2*x+b)) acc) s ([],0,seen).
Definition config_t := unit.
Record runtime := env { edges:Lists.hmap_t; init: Ints.hmap_t; base:int;
  sets:Lists.hmap_t; cache:Ints.hmap_t; visited:Ints.hmap_t; stamp:int }.
Definition global_state_t := runtime.
Definition global_state_init (_ : unit) :=
  let g := graph in
  let fix zeros n l h t m := match n with O => (l,h,t,m) | S k =>
    let '(l',h',t') := advance g l 0 m t in
    if h =? h' then (l',h',t',m+1) else zeros k l' h' t' (m+1) end in
  let '(l,h,t,m) := zeros 1024%nat [0] (mix 1997) (Ints.hmap_make 262151) 1 in
  env g prefixes h (Lists.hmap_set 0 l (Lists.hmap_make 65537)) (Ints.hmap_make 65539) t m.
Definition dfa_state_0 : Key.K := (0,0).
Definition dfa_trans (k:Key.K) (v:BB62.Sym) (_:dir) (e:runtime) :=
  let '(x,p) := k in let b := ib v in let z := 2*x+b in
  let p' := if p =? Uint63.max_int then p else let u := extend p b in
    match Ints.hmap_get u (init e) with Some _ => u | None => Uint63.max_int end in
  match Ints.hmap_get z (cache e) with Some y => ((y,p'),e) | None =>
    let '(s,h,t) := advance (edges e) (row (sets e) x) b (stamp e) (visited e) in
    let y := h-base e in
    ((y,p'),env (edges e) (init e) (base e) (Lists.hmap_set y s (sets e))
      (Ints.hmap_set z y (cache e)) t (stamp e+1)) end.
End DFA.
Module Check := FAR Key DH.TMCtx DFA.
Theorem nonhalt: ~halts tm c0.
Proof.
  rewrite halts_halts'. apply DH.map_nonhalt.
  rewrite <- Check.TM.halts_halts'.
  apply (Check.FAR_decide_nonhalt_spec _ tt 524288%N 8000000%N 2000000%N).
  native_check_eq.
Qed.
End SpaghettiS16.
