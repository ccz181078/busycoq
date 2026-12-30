(** * Following FibStack3.v's rounds with blocks known only by approximate size *)
From BusyCoq Require Import FibBig FibStack3 GoldenLog FibStack3Read FibStack3Log.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.
(** ** The reader's functions on machine words *)
Definition vp (i:BZ*BZ) := (val (fst i), val (snd i)).
(* the constants: 2^P with P = 54 w, and 2^(P+1) *)
Record CB := { bu : bool; w : nat; d2 : BZ; bt1 : BZ; bt2 : BZ; bh1 : BZ; bh2 : BZ; bs1 : BZ; bs2 : BZ; bb1 : BZ;
  bb2 : BZ }.
Definition cv c := {| cu := bu c; cP := wz (w c); cD := 2^wz (w c); t1 := val (bt1 c); t2 := val (bt2 c);
  h1 := val (bh1 c); h2 :=
  val (bh2 c); s1 := val (bs1 c); s2 := val (bs2 c); b1 := val (bb1 c); b2 := val (bb2 c) |}.
Ltac vals := cbn [cv cu cP cD t1 t2 h1 h2 s1 s2 b1 b2 fst snd vp] in *; FibBig.vals.
Definition mo {A} (f:A -> Z) (r:option (A*bool)) := match r with Some (m,p) => Some (f m,p) | None => None end.
Definition pvB m := negb (bmod3 m =? 0).
Lemma pvB_ok m : pvB m = pv (val m).
Proof. unfold pvB, pv. now vals. Qed.
Section Ops.
Variable (c : CB).
Notation C := (cv c).
Hypothesis (D2 : val (d2 c) = 2 * 2^wz (w c)).
Definition upsB e m p (i:BZ*BZ) : option (BZ*bool) := let (i1,i2) := i in let M := bshl (w c) m in let j2 :=
  (i2 + e)%B in
  if (j2 <=? M)%B then Some (m,p) else let M2 := (M + d2 c)%B in
  if (if (M + e <=? i1)%B then (j2 <=? M2)%B else false) then Some ((m + $1)%B, negb (xorb p (pvB m))) else
  if (if (M2 + e <=? i1)%B then (j2 <=? M2 + bt1 c)%B else false) then Some ((m + $2)%B, xorb p (pvB (m + $2)%B)) else
  if (if (M2 + bt2 c + e <=? i1)%B then (j2 <=? M2 + d2 c)%B else false) then Some ((m + $3)%B, negb p) else None.
Lemma upsB_ok e m p i : mo val (upsB e m p i) = ups C (val e) (val m) p (vp i).
Proof.
  destruct i as [i1 i2]. unfold upsB, ups. rewrite pvB_ok. vals. rewrite pvB_ok. vals. rewrite D2.
  repeat match goal with |- context[?a <=? ?b] => destruct (a <=? b) end; cbn [mo andb]; vals; rewrite ?pvB_ok; vals;
    reflexivity.
Qed.
Definition fineB e l (i:BZ*BZ) := let (i1,i2) := i in let M := bshl (w c) (l + $1)%B in let j2 := (i2 + e)%B in
  if (j2 <=? M)%B then true else let M2 := (M + d2 c)%B in
  if (if (M + e <=? i1)%B then (j2 <=? M2)%B else false) then true else if bu c then if (M2 + e <=? i1)%B then
    (j2 <=? M2 + bt1 c)%B else false else false.
Lemma fineB_ok e l i : fineB e l i = fine C (val e) (val l) (vp i).
Proof.
  destruct i as [i1 i2]. unfold fineB, fine. vals. rewrite D2. destruct (bu c);
  repeat match goal with |- context[?a <=? ?b] => destruct (a <=? b) end; reflexivity.
Qed.
Fixpoint zerosB n e l p q i := match n with O => None | S n => if eqb p (pvB l) then Some ((l + $1)%B, negb q) else
  if fineB e l i then zerosB n e (l + $1)%B true (negb q) i else None end.
Lemma zerosB_ok e i : forall n l p q, mo val (zerosB n e l p q i) = zeros C (val e) n (val l) p q (vp i).
Proof.
  induction n as [|n IH]; intros l p q; [reflexivity|]. cbn [zerosB zeros]. rewrite pvB_ok, fineB_ok.
  destruct (eqb p _); [cbn [mo]; now vals|]. destruct (fine _ _ _ _); [|reflexivity]. rewrite IH. now vals.
Qed.
Definition rdB e m p i q k := match upsB e m p i with Some (l,p) => zerosB 3 e l p q k | None => None end.
Lemma rdB_ok e m p i q k : mo val (rdB e m p i q k) = rd C (val e) (val m) p (vp i) q (vp k).
Proof. unfold rdB, rd. rewrite <-upsB_ok. destruct (upsB e m p i) as [ [l p1]|]; [apply zerosB_ok|reflexivity]. Qed.

Variables (g : BZ).
Definition cellB := (BZ*BZ*BZ*bool)%type.
Definition vc (x:cellB) : cell := let '(a,b,l,p) := x in (val a, val b, val l, p).
Definition rowB := (BZ*BZ*(unit -> list BZ))%type.
Definition vr (r:rowB) : row := let '(q,d,qs) := r in (val q, val d, fun _ => map val (qs tt)).
(* A >= x + f, where f is the part of A - x above 2^P *)
Definition tstB A B s x := let a := (A - x)%B in let f := bshl (w c) (bshr (w c) a) in if (s <? a - f)%B then
  (s <? f + bshl (w c) $1 - (B - x))%B else false.
Lemma tstB_ok A B s x : tstB A B s x = tst C (val A) (val B) (val s) (val x).
Proof.
  unfold tstB, tst. vals. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by (unfold wz; lia).
  rewrite (Z.mul_comm (2^wz (w c)) 1), Z.mul_1_l, (Z.mul_comm (2^wz (w c))). now destruct (_ <? _).
Qed.
Fixpoint updB A B s (fl:list bool) (qs:list BZ) : list bool := match fl, qs with b::fl, x::qs => (if b then true else
  tstB A B s x) :: updB A B s fl qs | _, _ => [] end.
Lemma updB_ok A B s : forall fl qs, updB A B s fl qs = upd C (val A) (val B) (val s) fl (map val qs).
Proof. induction fl as [|b fl IH]; intros [|x qs]; try reflexivity. cbn [updB upd map]. now rewrite IH, tstB_ok. Qed.
Fixpoint coversB n k y1 y2 (fl:list bool) (rs:list rowB) {struct rs} := if forallb (fun b => b) fl then true else
  match n, rs with
  | S n, (q,d,qs)::rs => if (q <? k)%B then coversB (S n) k y1 y2 fl rs else let A := (q*y1)%B in
    coversB n k y1 y2 (updB A (A + q*(y2-y1))%B (q*g+k*d)%B fl (qs tt)) rs
  | _, _ => false end.
Lemma coversB_ok k y1 y2 : forall rs n fl, coversB n k y1 y2 fl rs = covers C (val g) n (val k) (val y1) (val y2) fl
  (map vr rs).
Proof.
  induction rs as [|[ [q d] qs] rs IH]; intros n fl; [destruct n; reflexivity|]. destruct n as [|n]; [reflexivity|].
  cbn [coversB covers map vr]. vals. rewrite !IH, updB_ok. vals.
  replace (val q * val y1 + val q * (val y2 - val y1)) with (val q * val y2) by ring. reflexivity.
Qed.
Variables (cs : list cellB) (c0 : BZ).
Definition findB v y1 y2 := let z := bdiv6 (bshr (w c) (y1 - c0 - bshl (w c) $(3*v))%B) in let s :=
  bshl (w c) ($6*z+$(3*v))%B in
  let u1 := (y1-s-g)%B in let u2 := (y2-s+g)%B in
  match List.find (fun x:cellB => let '(a,b,_,_) := x in if (a <=? u1)%B then (u2 <=? b)%B else
    false) cs with Some x => Some (z,x) | None => None end.
Lemma leb_ext a b x y : (a <= b <-> x <= y) -> (a <=? b) = (x <=? y).
Proof. intro K. apply eq_true_iff_eq. now rewrite !Z.leb_le. Qed.
Lemma ltb_ext a b x y : (a < b <-> x < y) -> (a <? b) = (x <? y).
Proof. intro K. apply eq_true_iff_eq. now rewrite !Z.ltb_lt. Qed.
Lemma findB_ok v y1 y2 : match findB v y1 y2 with Some (z,x) => Some (val z, vc x) | None => None end =
  FibStack3Read.find C (map vc cs) (val c0) (val g) v (val y1) (val y2).
Proof.
  unfold findB, FibStack3Read.find. cbv zeta. set (z := bdiv6 _).
  assert (Ez : Z.shiftr (val y1 - val c0 - 3*v*cD C) (cP C) / 6 = val z).
  { unfold z. vals. rewrite Z.shiftr_div_pow2 by (unfold wz; lia). do 3 f_equal. ring. }
  rewrite Ez. clearbody z. clear Ez. induction cs as [|x l IH]; [reflexivity|]. cbn [List.find map].
  match goal with |- context[if ?b then Some x else _] => replace b with (fitc (val g) (val y1 - 3*(2*val z+v)*cD C)
    (val y2 - 3*(2*val z+v)*cD C) (vc x)) end; [destruct (fitc _ _ _ _); [reflexivity|exact IH]|].
  destruct x as [ [ [a b] m] p]. unfold fitc. cbn [vc cl ch]. vals. set (K := 2^wz (w c)).
  replace (3*(2*val z+v)*K) with (K * (6*val z + 3*v)) by ring. set (t := K * _). clearbody t.
  rewrite (leb_ext (val a) _ (val a + val g) (val y1 - t)) by lia. now destruct (_ <=? _).
Qed.
Definition onlyB v y1 y2 z (x:cellB) := let s := bshl (w c) ($6*z+$(3*v))%B in let u1 := (y1-s+g)%B in let u2 :=
  (y2-s-g)%B in let '(_,_,l,p) := x in
  forallb (fun x:cellB => let '(a,b,l',p') := x in if (u2 <? a)%B then true else if (b <? u1)%B then true else
    if (l' =? l)%B then eqb p' p else false) cs.
Lemma onlyB_ok v y1 y2 z x : onlyB v y1 y2 z x = only C (map vc cs) (val g) v (val y1) (val y2) (val z) (vc x).
Proof.
  unfold onlyB, only. destruct x as [ [ [a0 b0] l0] p0]. cbn [vc clv cp]. induction cs as [|x l IH]; [reflexivity|].
  cbn [forallb map]. rewrite IH. f_equal. clear IH.
  destruct x as [ [ [a b] m] p]. unfold fit. cbn [vc cl ch clv cp]. vals. set (K := 2^wz (w c)).
  replace (3*(2*val z+v)*K) with (K * (6*val z + 3*v)) by ring. set (t := K * _). clearbody t.
  rewrite (ltb_ext _ (val a) (val y2 - t) (val a + val g)) by lia.
  rewrite (ltb_ext (val b) _ (val b - val g) (val y1 - t)) by lia. destruct (_ <? _); [reflexivity|].
  destruct (_ <? _); [reflexivity|]. now destruct (_ =? _).
Qed.
Definition RSB := (BZ*bool*fac*BZ)%type.
Definition vs (s:RSB) : RS := let '(m,p,f,i) := s in (val m,p,f,val i).
Definition jumpB v (rs:list rowB) (s:RSB) i k y1 y2 z1 z2 : option RSB := let '(m,p,f,i0) := s in
  match findB v y1 y2 with None => None | Some (z,(_,_,l,p')) =>
  if (if facb f then if eqb p p' then if (m =? l + $6*z + $(3*v))%B then (i0 =? i - $1)%B else false else false else
    false) then
  match findB v z1 z2 with None => None | Some (z',x) =>
  if (if onlyB v z1 z2 z' x then coversB 6 k y1 y2 (map (fun _:cellB => false) cs) rs else false) then
    let '(_,_,l',p') := x in Some ((l' + $6*z' + $(3*v))%B, p', F1, (i + $3*k - $1)%B) else None end else None end.
Lemma jumpB_ok v rs s i k y1 y2 z1 z2 : match jumpB v rs s i k y1 y2 z1 z2 with Some s => Some (vs s) | None => None
  end =
  jump C (map vc cs) (val c0) (val g) v (map vr rs) (vs s) (val i) (val k) (val y1) (val y2) (val z1) (val z2).
Proof.
  unfold jumpB, jump. destruct s as [ [ [m p] f] i0]. cbn [vs]. rewrite <-!findB_ok.
  destruct (findB v y1 y2) as [ [z [ [ [a b] l] p'] ]|]; [|reflexivity]. cbn [vc clv cp]. vals.
  replace (val l + 6*val z + 3*v) with (val l + 3*(2*val z+v)) by ring.
  assert (E : forall (A:Type) (u:A) (a1 a2 a3 a4:bool) (r:A), (if (if a1 then if a4:bool then if a3:bool then
    a2:bool else false else false else false) then r else u) = (if a1 && a2 && a3 && a4 then r else
    u)) by (intros A u a1 a2 a3 a4 r; destruct a1, a2, a3, a4; reflexivity).
  rewrite E. destruct (_ && _ && _ && _); [|reflexivity]. destruct (findB v z1 z2) as [ [z' x]|]; [|reflexivity].
  rewrite onlyB_ok, coversB_ok, !map_map.
  assert (E' : forall (A:Type) (u:A) (a1 a2:bool) (r:A), (if (if a1:bool then a2:bool else false) then r else
    u) = (if a1 && a2 then r else u)) by (intros A u a1 a2 r; destruct a1, a2; reflexivity). rewrite E'.
  destruct (_ && _); [|reflexivity]. destruct x as [ [ [a' b'] l'] q']. cbn [vs vc clv cp]. vals. do 2 f_equal.
  f_equal. f_equal. ring.
Qed.
End Ops.
(** ** Reading the whole queue: single blocks, and climbs of k pairs *)
Inductive seg := One (f:fac) (i:Z) (q:bool) | Clm (i k:Z) (q:bool).
Fixpoint Bs lo hi (g:list seg) l := match g with [] => l = []
  | One f i q::g => exists b l', l = b::l' /\ Bl lo hi f i b /\ Z.odd b = q /\ Bs lo hi g l'
  | Clm i k q::g => exists l1 l2, l = l1++l2 /\ Cl lo hi q i (Z.to_nat k) l1 /\ Bs lo hi g l2 end.
Lemma some_inj {A} (a b:A) : Some a = Some b -> a = b. Proof. congruence. Qed.
Ltac inj2 H := apply some_inj in H; apply pair_equal_spec in H as [<- <-].
Section Run.
Context {Rr : Reader}.
Variables (c : CB) (lo hi E : Z) (e : BZ) (G0 : Z) (cs : list cellB) (c0 g : BZ) (rs : list rowB) (jf : BZ ->
  BZ -> BZ -> Z -> BZ).
Notation C := (cv c).
Hypothesis (D2 : val (d2 c) = 2 * 2^wz (w c)).
Hypothesis (H : Ok C lo hi) (HE : 0 <= E <= cP C) (He : val e = 2^(cP C - E)) (HG : 2*E + 40 <= G0).
Hypothesis (B12 : b1 C <= b2 C) (T12 : t1 C <= t2 C) (H12 : h1 C <= h2 C) (H22 : h2 C <= 2 * t2 C).
(* what a jump by the table shows; with an empty table there is none *)
Hypothesis (HJ : forall v s i k y z s', 1 <= i -> 0 <= k -> good G0 s -> y = iv C F1 i -> z = iv C F1 (i+3*k) ->
  jump C (map vc cs) (val c0) (val g) v (map vr rs) s i k (fst y) (snd y) (fst z) (snd z) = Some s' ->
  Go lo hi G0 s (Cl lo hi false i (Z.to_nat k)) s').
Notation D := (cD C).
Notation Go' := (Go lo hi G0).
Notation Cl' := (Cl lo hi).
Definition mv (y:BZ*BZ) d := let a := (d * bt1 c)%B in ((fst y + a)%B, (snd y + a + d * (bt2 c - bt1 c))%B).
Definition ad f (y:BZ*BZ) := match f with F1 => y | F3 => ((fst y + bh1 c)%B, (snd y + bh2 c)%B) | F7 => ((fst y + bs1
  c)%B, (snd y + bs2 c)%B) end.
Lemma mv_iv y i d : vp y = iv C F1 i -> vp (mv y d) = iv C F1 (i + val d).
Proof. destruct y as [y1 y2]. unfold mv, iv, vp. cbn [fst snd]. intro K. apply pair_equal_spec in K as [K1 K2]. vals.
  rewrite K1, K2. f_equal; ring. Qed.
Lemma ad_iv y f i : vp y = iv C F1 i -> vp (ad f y) = iv C f i.
Proof. destruct y as [y1 y2]. intro K. destruct f; [exact K|..]; unfold ad, iv, vp in *; cbn [fst snd] in *;
  apply pair_equal_spec in K as [K1 K2]; vals; rewrite K1, K2; reflexivity. Qed.
(* state, size of the last block, next exponent and the size there *)
Definition rst := (RSB * (BZ*BZ) * BZ * (BZ*BZ))%type.
Definition fine_st (r:rst) := let '(s,U0,i,y) := r in good G0 (vs s) /\
  vp U0 = iv C (snd (fst (vs s))) (snd (vs s)) /\ 1 <= val i /\ vp y = iv C F1 (val i).
(* J times six pairs far below the level; J comes from the function jf, which needs no proof *)
Definition farj (r:rst) k q : option (rst*BZ) := let '((m,p,f0,i0),U0,i,y) := r in let r0 := bmod3 m in
  let '(m1,p1) := farN 12 r0 p q in let g := m1 - r0 in
  if eqb p1 p && (g mod 3 =? 0) && facb f0 && (i0 =? i - (bz 1))%B then
    let M := bshl (w c) m in let ye := (snd y + e)%B in let J := jf (M - ye)%B k m g in
    if ((bz 1) <=? J)%B && (snd (mv y (bz 18)) + e <=? M)%B && ((bz 6)*J <=? k)%B then let y' := mv y ((bz 18)*J)%B in
      if (snd y' + e <=? M + bshl (w c) ((bz g) * (J - (bz 1))))%B then
        Some (((m + (bz g)*J)%B,p,F1,(i + (bz 18)*J - (bz 1))%B), mv y' (bz (-1)), (i + (bz 18)*J)%B, y', (k - (bz
        6)*J)%B) else None
    else None else None.
Definition pairj (r:rst) q : option rst := let '((m,p,_,_),U0,i,y) := r in let y3 := ad F3 y in
  match rdB c e m p U0 q y3 with None => None | Some (m,p) =>
  let y2 := mv y (bz 2) in match rdB c e m p y3 q y2 with None => None | Some (m,p) => Some ((m,p,F1,(i + (bz
    2))%B),y2,(i + (bz 3))%B,mv y (bz 3)) end end.
Fixpoint climb n (r:rst) k q z : option rst := if (k =? (bz 0))%B then Some r else match n with O => None | S n =>
  let '(s,U0,i,y) := r in let '(m,_,_,_) := s in
  match (if negb q then if ((bz 100) <=? k)%B then if (bshl (w c) (m - (bz 12)) <=? snd y)%B then
      match jumpB c g cs c0 0 rs s i k (fst y) (snd y) (fst z) (snd z) with Some s => Some s | None => jumpB c g cs c0
        1 rs s i k (fst y) (snd y) (fst z) (snd z) end else None else None else None) with
  | Some s => Some (s, mv z (bz (-1)), (i + (bz 3)*k)%B, z)
  | None => match (if ((bz 12) <=? k)%B then farj r k q else None) with
    | Some (r,k) => climb n r k q z
    | None => match pairj r q with Some r => climb n r (k - (bz 1))%B q z | None => None end end end end.
Definition fatal m p U0 (J:BZ*BZ) := match upsB c e m p U0 with Some (l,p) => if eqb p (pvB l) then false else
  (bshl (w c) (l + (bz 3)) + bt2 c + e <=? fst J)%B | None => false end.
(* the segments on machine words *)
Inductive segB := OneB (f:fac) (i:BZ) (q:bool) | ClmB (i k:BZ) (q:bool).
Definition vg (x:segB) := match x with OneB f i q => One f (val i) q | ClmB i k q => Clm (val i) (val k) q end.
Fixpoint run n (r:rst) (g:list segB) := let '(s,U0,i,y) := r in let '(m,p,_,_) := s in match g with [] => false
  | OneB f i1 q :: g => let y := mv y (i1 - i)%B in let J := ad f y in (bz 1 <=? i1)%B && (fatal m p U0 J ||
      match rdB c e m p U0 q J with Some (m,p) => run n ((m,p,f,i1),J,i1,y) g | None => false end)
  | ClmB i1 k q :: g => let y := mv y (i1 - i)%B in (bz 1 <=? i1)%B && (bz 0 <=? k)%B && match climb n (s,U0,i1,y) k q
    (mv y (bz 3*k)%B) with Some r => run n r g | None => false end end.

Lemma farj_ok r k q r' k' : fine_st r -> 0 <= val k -> farj r k q = Some (r',k') -> let '(s,_,i,_) := r in
  let '(s',_,i',_) := r' in
  fine_st r' /\ exists j, 0 <= j /\ val k = j + val k' /\ 0 <= val k' /\ val i' = val i + 3*j /\
    Go' (vs s) (Cl' q (val i) (Z.to_nat j)) (vs s').
Proof.
  destruct r as [ [ [ [ [ [m p] f0] i0] U0] i] y]. intros (G & HI & Hi & Hy) Hk F. cbn [vs fst snd] in *.
  unfold farj in F. rewrite bmod3_ok in F. pose proof (farN_ge C E HE 12 q (val m mod 3) p) as M.
  destruct (farN 12 (val m mod 3) p q) as [m1 p1] eqn:N. cbn [fst] in M. set (g' := m1 - val m mod 3) in *.
  destruct (eqb p1 p && _ && _ && _) eqn:K; [|discriminate]. rewrite !andb_true_iff in K.
  destruct K as [ [ [K1 K2] K3] K4]. apply eqb_prop in K1. subst p1. destruct f0; try discriminate. clear K3.
  vals. apply Z.eqb_eq in K2, K4. rewrite K4 in *.
  cbv zeta in F. set (J := jf _ _ _ _) in F. clearbody J. destruct (_ && _ && _) eqn:K; [|discriminate].
  pose proof (mv_iv y (val i) (bz 18) Hy) as Y18. pose proof (mv_iv y (val i) (bz 18 * J)%B Hy) as YJ.
  rewrite !andb_true_iff in K. destruct K as [ [J1 K] J2]. set (y' := mv y (bz 18 * J)%B) in *.
  set (y8 := mv y (bz 18)) in *. clearbody y' y8.
  match type of F with (if ?b then _ else _) = _ => destruct b eqn:K'; [|discriminate] end. inj2 F.
  pose proof (mv_iv y' _ (bz (-1)) YJ) as Y1. apply (f_equal snd) in Y18 as S18. apply (f_equal snd) in YJ as SJ.
  vals. rewrite !Z.leb_le in *. rewrite S18 in K. rewrite SJ in K'. clear S18 SJ Y18.
  assert (R : Go' (val m,p,F1,val i-1) (Cl' q (val i) (6*Z.to_nat (val J))) (val m + g' * Z.of_nat (Z.to_nat (val J)),
    p, F1, val i + 18 * Z.of_nat (Z.to_nat (val J)) - 1)).
  { apply (far_jump C lo hi E (val e) G0 H HE He HG H22) with (g:=g'); try assumption; try lia; [rewrite N; f_equal;
    lia|apply G|cbn [iv snd cv cD]; rewrite ?Z2Nat.id by lia; cbn [iv snd cv cD] in K'; lia]. }
  rewrite Z2Nat.id in R by lia. unfold fine_st. cbn [vs fst snd]. vals. split.
  - split; [apply R|]. split; [rewrite Y1; f_equal; lia|]. split; [lia|exact YJ].
  - exists (6*val J). do 4 (split; [lia|]). replace (Z.to_nat (6*val J)) with (6*Z.to_nat (val J))%nat by lia. exact R.
Qed.
Lemma rd_some e1 m p i q k m' p' : rdB c e1 m p i q k = Some (m',p') ->
  rd C (val e1) (val m) p (vp i) q (vp k) = Some (val m',p').
Proof. intro K. now rewrite <-(rdB_ok c D2), K. Qed.
Lemma pairj_ok r q r' : fine_st r -> pairj r q = Some r' -> let '(s,_,i,_) := r in let '(s',_,i',_) := r' in
  fine_st r' /\ val i' = val i + 3 /\ Go' (vs s) (Cl' q (val i) 1) (vs s').
Proof.
  destruct r as [ [ [ [ [ [m p] f0] i0] U0] i] y]. intros (G & HI & Hi & Hy) F. unfold pairj in F.
  cbn [vs fst snd] in *.
  destruct (rdB c e m p _ q _) as [ [m1 p1]|] eqn:R1; [|discriminate].
  destruct (rdB c e m1 p1 _ q _) as [ [m2 p2]|] eqn:R2; [|discriminate]. apply some_inj in F. subst r'.
  apply rd_some in R1. apply rd_some in R2. pose proof (mv_iv y (val i) (bz 2) Hy) as Y2.
  pose proof (mv_iv y (val i) (bz 3) Hy) as Y3. rewrite HI, (ad_iv y F3 _ Hy) in R1.
  rewrite Y2, (ad_iv y F3 _ Hy) in R2. rewrite bz_ok in *.
  assert (R : Go' (val m,p,f0,val i0) (Cl' q (val i) 1) (val m2,p2,F1,val i+2)).
  { eapply (pair_Go C lo hi H E (val e) HE He G0 HG); [exact G|lia|]. unfold rdPair, rdOne. now rewrite R1, R2. }
  unfold fine_st. cbn [vs fst snd]. rewrite !badd_ok, !bz_ok. split; [|split; [reflexivity|exact R] ].
  split; [apply R|]. split; [exact Y2|]. split; [lia|exact Y3].
Qed.
Lemma climb_ok q z : forall n r k r', fine_st r -> 0 <= val k -> vp z = iv C F1 (val (snd (fst r)) + 3*val k) ->
  climb n r k q z = Some r' ->
  let '(s,_,i,_) := r in let '(s',_,_,_) := r' in fine_st r' /\ Go' (vs s) (Cl' q (val i) (Z.to_nat (val k))) (vs s').
Proof.
  induction n as [|n IH]; intros r k r' F Hk Hz K; cbn [climb] in K; (destruct (k =? bz 0)%B eqn:K0;
    rewrite beqb_ok, bz_ok in K0; [apply some_inj in K; subst r'; apply Z.eqb_eq in K0; rewrite K0;
    destruct r as [ [ [s U0] i] y]; split; [exact F|apply Go_refl, F]|]); [discriminate|].
  destruct r as [ [ [ [ [ [m p] f0] i0] U0] i] y]. cbn [fst snd] in Hz.
  match type of K with match ?X with _ => _ end = _ => destruct X as [s'|] eqn:J end.
  - apply some_inj in K. subst r'. destruct q; [discriminate|]. cbn [negb] in J.
    do 2 match type of J with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
    destruct F as (G & HI & Hi & Hy). set (s := (m,p,f0,i0)) in *.
    assert (R : Go' (vs s) (Cl' false (val i) (Z.to_nat (val k))) (vs s') /\
      vs s' = (fst (fst (fst (vs s'))), snd (fst (fst (vs s'))), F1, val i+3*val k-1)).
    { assert (S : forall v, jumpB c g cs c0 v rs s i k (fst y) (snd y) (fst z) (snd z) = Some s' ->
      Go' (vs s) (Cl' false (val i) (Z.to_nat (val k))) (vs s') /\ vs s' = (fst (fst (fst (vs s'))), snd (fst (fst (vs
      s'))), F1, val i+3*val k-1)).
      { intros v X. pose proof (jumpB_ok c g cs c0 v rs s i k (fst y) (snd y) (fst z) (snd z)) as X'. rewrite X in X'.
        symmetry in X'.
        split; [eapply HJ with (y:=vp y) (z:=vp z); eassumption|].
        clear -X'. unfold jump in X'. destruct (vs s) as [ [ [m1 p1] f1] i1].
        repeat match type of X' with match ?b with _ => _ end = _ => destruct b as [ [? ?]|];
          [|discriminate] | (if ?b then _ else _) = _ => destruct b; [|discriminate] end. apply some_inj in X'.
        rewrite <-X'. reflexivity. }
      destruct (jumpB c g cs c0 0 rs _ _ _ _ _ _ _) as [s1|] eqn:J0; [apply some_inj in J; subst s1;
        now apply (S 0)|now apply (S 1)]. }
    destruct R as [R Es]. split; [|exact R]. split; [apply R|]. rewrite Es. cbn [fst snd]. rewrite (mv_iv z _ _ Hz).
    vals. split; [f_equal; lia|]. split; [lia|exact Hz].
  - clear J. destruct (if (bz 12 <=? k)%B then farj _ k q else None) as [ [r1 k1]|] eqn:J.
    + destruct (bz 12 <=? k)%B; [|discriminate]. apply farj_ok in J; [|exact F|exact Hk].
      destruct r1 as [ [ [s1 I1] i1] y1]. destruct J as (F1' & j & J1 & J2 & J3 & J4 & J5).
      specialize (IH _ _ _ F1' J3 ltac:(cbn [fst snd]; rewrite Hz; f_equal; lia) K). cbn beta iota in IH.
      destruct r' as [ [ [s' U0'] i'] y']. destruct IH as [IH1 IH2]. split; [exact IH1|].
      replace (Z.to_nat (val k)) with (Z.to_nat j + Z.to_nat (val k1))%nat by lia.
      eapply (Go_Cl C lo hi E); [exact J5|]. rewrite Z2Nat.id by exact J1. rewrite <-J4. exact IH2.
    + clear J. destruct (pairj _ q) as [r1|] eqn:J; [|discriminate]. apply pairj_ok in J; [|exact F].
      destruct r1 as [ [ [s1 I1] i1] y1]. destruct J as (F1' & J4 & J5). apply Z.eqb_neq in K0.
      specialize (IH _ (k-bz 1)%B _ F1' ltac:(vals; lia) ltac:(cbn [fst snd]; vals; rewrite Hz; f_equal; lia) K).
      cbn beta iota in IH. destruct r' as [ [ [s' U0'] i'] y']. destruct IH as [IH1 IH2]. split; [exact IH1|].
      vals. replace (Z.to_nat (val k)) with (1 + Z.to_nat (val k-1))%nat by lia.
      eapply (Go_Cl C lo hi E); [exact J5|]. replace (val i + 3 * Z.of_nat 1) with (val i1) by lia. exact IH2.
Qed.
Lemma Cl_pz q : forall k i l, 0 <= i -> Cl' q i k l -> pz l.
Proof.
  induction k as [|k IH]; intros i l Hi K; [cbn in K; subst l; constructor|].
  destruct K as (a & b & l' & -> & A & B & _ & _ & K).
  pose proof (proj1 (iv_Sz C lo hi H _ _ _ Hi A)). pose proof (proj1 (iv_Sz C lo hi H _ (i+2) _ ltac:(lia) B)).
  constructor; [lia|]. constructor; [lia|]. apply (IH (i+3)); [lia|exact K].
Qed.
Fixpoint segs_ok (g:list seg) := match g with [] => true | One _ i _::g => (0 <=? i) && segs_ok g | Clm i _ _::g => (0
  <=? i) && segs_ok g end.
Lemma Bs_pz : forall gs l, segs_ok gs = true -> Bs lo hi gs l -> pz l.
Proof.
  induction gs as [|[f i q|i k q] t IH]; intros l S K; cbn [Bs segs_ok] in *; [subst l; constructor|..];
    apply andb_true_iff in S as [S1 S]; apply Z.leb_le in S1.
  - destruct K as (b & l' & -> & B & _ & K). pose proof (proj1 (iv_Sz C lo hi H _ _ _ S1 B)).
    constructor; [lia|now apply IH].
  - destruct K as (l1 & l2 & -> & B & K). apply Forall_app. split; [now apply (Cl_pz q (Z.to_nat k) i)|now apply IH].
Qed.
Lemma fatal_ok {Ff:Fatals Rr} m p f0 i0 f i l b U0 J : good G0 (val m,p,f0,i0) -> 0 <= i -> Bl lo hi f i b -> pz l ->
  vp U0 = iv C f0 i0 -> vp J = iv C f i -> fatal m p U0 J = true -> Rdy lo hi (val m,p,f0,i0) (b::l).
Proof.
  intros [G1 G2] Hi B Hl EU EJ F a x0 Hc Hp Ha. unfold fatal in F. pose proof (upsB_ok c D2 e m p U0) as U.
  destruct (upsB _ _ _ _ _) as [ [l1' p1]|]; [|discriminate]. cbn [mo] in U. rewrite EU in U. symmetry in U.
  rewrite pvB_ok in F. destruct (eqb p1 _) eqn:F1'; [discriminate|]. apply (f_equal fst) in EJ. vals. rewrite EJ in F.
  apply Z.leb_le in F. set (l1 := val l1') in *.
  pose proof (iv_Sz C lo hi H _ _ _ Hi B) as Sb. pose proof (iv_Sz C lo hi H _ _ _ G2 Ha) as Sa.
  assert (Hp' : pz (b::l)) by (pose proof (proj1 Sb); constructor; [lia|exact Hl]).
  destruct (ups_sound C (val e) E HE He (oD _ _ _ H) (ot1 _ _ _ H) (ot2 _ _ _ H) (oL1 _ _ _ H) (oL2 _ _ _ H) (val m) p
    _ a x0 l1 p1 Sa ltac:(lia) ltac:(lia) Hp U) as (x & X1 & X2 & X3 & X4).
  apply X4; [exact Hp'|]. apply (r_climb' C E HE); [lia|exact Hp'|exact X1|]. rewrite X2, F1'.
  pose proof (c_gt2 C (val e) E HE He (oD _ _ _ H) (ot2 _ _ _ H) (oL2 _ _ _ H) _ _ (l1+3) Sb ltac:(lia) F).
  pose proof (proj1 Sb). replace l1 with (l1-1+1) by lia. apply (r_fatal (l1-1)); try assumption; try lia.
  replace (l1-1+4) with (l1+3) by lia. lia.
Qed.
Lemma run_ok {Ff:Fatals Rr} n : forall gs r, segs_ok (map vg gs) = true -> fine_st r -> run n r gs = true ->
  forall l, Bs lo hi (map vg gs) l -> Rdy lo hi (vs (fst (fst (fst r)))) l.
Proof.
  induction gs as [|sg t IH]; intros r S F K l B; destruct r as [ [ [ [ [ [m p] f0] i0] U0] i] y]; [discriminate|].
  cbn [run] in K. pose proof F as (G & HI & Hi & Hy). cbn [vs fst snd] in *.
  destruct sg as [f i' q|i' k q]; cbn [map vg Bs segs_ok] in *; apply andb_true_iff in S as [_ S];
    pose proof (mv_iv y _ (i' - i)%B Hy) as Y; cbv zeta in K; set (y' := mv y (i' - i)%B) in *; clearbody y';
    rewrite bmin_ok in Y; replace (val i + (val i' - val i)) with (val i') in Y by lia.
  - destruct B as (b & l' & -> & B1 & B2 & B). apply andb_true_iff in K as [Hi' K]. rewrite bleb_ok, bz_ok in Hi'.
    apply Z.leb_le in Hi'. pose proof (ad_iv y' f _ Y) as YJ.
    pose proof (Bs_pz _ _ S B) as Hl. apply orb_true_iff in K as [K|K];
      [apply (fatal_ok _ _ _ _ f (val i') _ _ U0 (ad f y')); try assumption; lia|].
    destruct (rdB _ _ _ _ _ _ _) as [ [m1 p1]|] eqn:R; [|discriminate]. apply rd_some in R. rewrite HI, YJ in R.
    destruct (one_Go C lo hi H E (val e) HE He G0 HG (val m,p,f0,val i0) f (val i') q (val m1,p1,f,val i') G
      ltac:(lia) ltac:(unfold rdOne; now rewrite R)) as [Q _].
    apply (proj2 Q [b] l'); [exists b; auto|exact Hl|]. assert (F' : fine_st ((m1,p1,f,i'),ad f y',i',y')).
    { unfold fine_st. cbn [vs fst snd]. split; [apply Q|]. split; [exact YJ|]. split; [lia|exact Y]. }
    exact (IH _ S F' K _ B).
  - destruct B as (l1 & l2 & -> & B1 & B). rewrite !andb_true_iff, !bleb_ok, !bz_ok, !Z.leb_le in K.
    destruct K as [ [Hi' Hk] K].
    destruct (climb _ _ _ _ _) as [r'|] eqn:R; [|discriminate].
    apply climb_ok in R; [|unfold fine_st; cbn [vs fst snd]; split; [exact G|]; split; [exact HI|]; split;
      [lia|exact Y]|exact Hk|cbn [fst snd]; rewrite (mv_iv y' _ _ Y); vals; f_equal; lia].
    destruct r' as [ [ [s' U0'] i1] y1']. destruct R as [F' Q]. apply (proj2 Q l1 l2 B1 (Bs_pz _ _ S B)).
    exact (IH _ S F' K _ B).
Qed.
End Run.

Section Rounds.
Context {Gl : Goal}.
(** ** Several rounds at once, for states with N + 1 = sum + j *)
Definition DT m j r := DM m j r (sm r + j - 1).
Lemma DM_eq m j r N m' j' r' N' : DM m' j' r' N' -> m = m' -> j = j' -> r = r' -> N = N' -> DM m j r N.
Proof. now intros H -> -> -> ->. Qed.
Lemma cons_eq (a b:Z) l l' : a = b -> l = l' -> a::l = b::l'. Proof. congruence. Qed.
Ltac fin G := refine (DM_eq _ _ _ _ _ _ _ _ G _ _ _ _); cbn [List.app]; rewrite <-?app_assoc; cbn [List.app];
  repeat first [reflexivity | apply cons_eq | apply (f_equal (List.app _))]; rewrite ?sm_app; cbn [fold_right];
  rewrite ?sm_app; cbn [fold_right]; try lia.
Ltac rule R := apply R; try lia; try (pzs; fail); rewrite ?sm_app; cbn [fold_right]; rewrite ?sm_app;
  cbn [fold_right]; try lia.
Section Tie.
Variables (m : Z) (r : list Z).
Hypothesis (Hm : 0 <= m) (Hr : pz r).
Lemma sm_pz l : pz l -> 0 <= sm l. Proof. intro H. apply (sm_nat l H). Qed.
Ltac vs := pose proof (V_ge m); pose proof (V_ge (m+1)); pose proof (V_ge (m+2)); pose proof (V_rec m Hm);
  pose proof (V_rec1 m Hm); pose proof (V_pos m Hm); pose proof (sm_pz r Hr).
Lemma t_up j : V m + 2 <= j -> DT (m+1) (j - V m - 1) (r ++ [sm r + j]) -> DT m j r.
Proof. intros H G. unfold DT in *. vs. rule z_up. fin G. Qed.
Lemma t_climb j : 1 <= j < V (m+2) -> let b := 3 * sm r + j + V (m+2) - 2 in let c :=
  4 * sm r + 2 * j + V (m+2) + V (m+1) + 1 in
  DT (m+2) (j+2) (r ++ [b; c]) -> DT (m+2) j r.
Proof.
  intros H b c G. unfold DT in *. vs. destruct (Z.eq_dec (V (m+2)) (j+1)) as [E|E].
  - rule z_below. rule z_up. fin G.
  - rule z_down. rule z_up. rule z_up. fin G.
Qed.
Lemma t_eat a : 0 <= a -> let b := a + sm r + V (m+1) + V (m+2) + 2 in let c := sm r + b + a + V (m+1) + 2 in
  DT (m+2) (a+1) (r ++ [b; c]) -> DT (m+1) (V (m+1)) (a::r).
Proof. intros H b c G. unfold DT in *. vs. cbn [fold_right]. rule z_eat. rule z_up. rule z_up. fin G. Qed.
Lemma t_bump a : 0 <= a -> a + 2 <= V (m+2) -> let s := a + sm r in let b := s + V (m+1) + 1 in let c :=
  3 * (s + V (m+1)) + 3 * sm r + a + V (m+2) + 1 in
  let d := s + 1 + b + c + V (m+1) + 2 in DT (m+2) 1 (a+1 :: r ++ [b; c; d]) -> DT (m+1) (V (m+1) + 1) (a::r).
Proof. intros H H' s b c d G. unfold DT in *. vs. cbn [fold_right]. rule z_bump. rule z_up. rule z_up. fin G. Qed.
Lemma t_mid a : V (m+1) + 2 <= a -> a + 3 <= V (m+3) -> let s := a + sm r in let b := s + V m + 1 in let c :=
  2 * s + V m + 1 in
  let d := 6 * (s + V m) + 6 * sm r + 4 * a + V m + 5 in DT (m+1) 1 (a+1 :: r ++ [b; c; d]) -> DT m (V m + 1) (a::r).
Proof. intros H H' s b c d G. unfold DT in *. vs. cbn [fold_right]. rule z_mid. rule z_up. fin G. Qed.
End Tie.
Lemma t_upper m r a : 0 <= m -> pz r -> V (m+4) + 1 <= a -> a + 2 <= 2 * V (m+4) -> 3 <= V (m+2) -> let s :=
  a + sm r in let w := V (m+1) in let b := s + w + 1 in let c := 2 * s + w + 1 in
  let d := 4 * s + 2 * w + 1 - V (m+2) in
  let N := 24 * s - 2 * a + 12 * w + 6 - 3 * V (m+2) in
  let t := s + 1 + b + c + d in
  let y := 2 * N + t + V (m+2) - 1 in let z := 2 * N + 2 * t + V (m+2) + w + 3 in
  DT (m+2) 3 (a+1 :: r ++ [b; c; d; y; z]) -> DT (m+1) (V (m+1) + 1) (a::r).
Proof.
  intros Hm Hr H H' H3 s w b c d N t y z G. unfold DT in *.
  pose proof (V_ge m); pose proof (V_ge (m+1)); pose proof (V_ge (m+2)); pose proof (V_rec m Hm);
    pose proof (V_rec1 m Hm); pose proof (sm_pz r Hr).
  cbn [fold_right]. pose proof (V_rec1 (m+1) ltac:(lia)) as R1. replace (m+1+3) with (m+4) in R1 by lia.
  replace (m+1+2) with (m+3) in R1 by lia. replace (m+1+1) with (m+2) in R1 by lia.
  rule z_upper; replace (m+1+3) with (m+4) by lia; replace (m+1+1) with (m+2) by lia; try lia. rule z_down. rule z_up.
  rule z_up. fin G.
Qed.
(** ** The first rounds, on exact numbers *)
(* level m, V m, V (m+1), j, the blocks and their sum *)
Definition xst := (Z*BZ*BZ*BZ*list BZ*BZ)%type.
Definition XI (t:xst) := let '(m,v0,v1,j,r,T0) := t in
  val v0 = V m /\ val v1 = V (m+1) /\ 0 <= m /\ 1 <= val j /\ val T0 = sm (map val r) /\ pz (map val r).
Definition XD (t:xst) := let '(m,_,_,j,r,_) := t in DT m (val j) (map val r).
Definition xstep (t:xst) : option xst := let '(m,v0,v1,j,r,T0) := t in let w1 := (v0+v1+$2)%B in let v3 :=
  (v1+w1+$2)%B in
  if (v0+$2 <=? j)%B then Some (m+1,v1,w1,(j-v0-$1)%B,r++[(T0+j)%B],($2*T0+j)%B) else
  if (j <? v0)%B then if 2 <=? m then let b := ($3*T0+j+v0-$2)%B in let c := ($4*T0+$2*j+v1-$1)%B in
    Some (m,v0,v1,(j+$2)%B,r++[b;c],(T0+b+ c)%B) else None else
  match r with [] => None | a::r => let R := (T0 - a)%B in
  if (j =? v0)%B then if 1 <=? m then let b := (T0+v0+v1+$2)%B in let c := (R+b+a+v0+$2)%B in
    Some (m+1,v1,w1,(a+$1)%B,r++[b;c],(R+b+ c)%B) else None else
  let b := (T0+v0+$1)%B in
  if (1 <=? m) && (a+$2 <=? v1)%B then let c := ($3*(T0+v0)+$3*R+a+v1+$1)%B in let d := (T0+$1+b+ c+v0+$2)%B in
    Some (m+1,v1,w1,($1)%B,(a+$1)%B::r++[b;c;d],(T0+$1+b+ c+d)%B) else
  let c := ($2*T0+v0+$1)%B in
  if (v1+$2 <=? a)%B && (a+$3 <=? v3)%B then let d := ($6*(T0+v0)+$6*R+$4*a+v0+$5)%B in
    Some (m+1,v1,w1,($1)%B,(a+$1)%B::r++[b;c;d],(T0+$1+b+ c+d)%B) else
  if (1 <=? m) && (v3+$1 <=? a)%B && (a+$2 <=? $2*v3)%B && ($3 <=? v1)%B then let d := ($4*T0+$2*v0+$1-v1)%B in
    let N := ($24*T0-$2*a+$12*v0+$6-$3*v1)%B in let t := (T0+$1+b+ c+d)%B in
    let y := ($2*N+t+v1-$1)%B in let z := ($2*N+$2*t+v1+v0+$3)%B in
      Some (m+1,v1,w1,($3)%B,(a+$1)%B::r++[b;c;d;y;z],(t+y+z)%B) else None end.
Ltac view := repeat (progress (cbn [map]; rewrite ?map_app)); vals.
Lemma list_eq2 (a b a' b':Z) l : a = a' -> b = b' -> l ++ [a;b] = l ++ [a';b']. Proof. now intros -> ->. Qed.
Lemma xstep_ok t t' : XI t -> xstep t = Some t' -> XI t' /\ (XD t' -> XD t).
Proof.
  destruct t as [ [ [ [ [m v0] v1] j] r] T0]. unfold XI, XD. intros (E0 & E1 & Hm & Hj & ES & Hr) K.
  unfold xstep in K. cbv zeta in K.
  pose proof (V_ge m) as W0. pose proof (V_ge (m+1)) as W1. pose proof (V_rec m Hm) as W2.
  pose proof (V_rec1 m Hm) as W3. pose proof (V_S m Hm) as W4. pose proof (sm_pz _ Hr) as Sr. rewrite <-E0, <-E1 in *.
  assert (W2' : (val v0) + (val v1) + 2 = V (m+1+1)) by (replace (m+1+1) with (m+2) by lia; lia).
  destruct (v0+$2 <=? j)%B eqn:Q1; [|destruct (j <? v0)%B eqn:Q2; [|destruct r as [|a R];
    [discriminate|destruct (j =? v0)%B eqn:Q3] ] ]; vals;
    rewrite ?Z.leb_le, ?Z.leb_gt, ?Z.ltb_lt, ?Z.ltb_ge, ?Z.eqb_eq, ?Z.eqb_neq in *.
  - apply some_inj in K. subst t'; view. split; [|rewrite ES, E0; apply t_up; try assumption; lia]. rewrite sm_app.
    cbn [fold_right]. repeat (split; [lia|]). pzs.
  - destruct (2 <=? m) eqn:M; [|discriminate]. apply Z.leb_le in M. apply some_inj in K. subst t'; view.
    pose proof (t_climb (m-2) (map val r) ltac:(lia) Hr (val j)) as T. replace (m-2+2) with m in T by lia.
    replace (m-2+1) with (m-1) in T by lia.
    pose proof (V_rec1 (m-2) ltac:(lia)) as R1. replace (m-2+3) with (m+1) in R1 by lia.
    replace (m-2+2) with m in R1 by lia. replace (m-2+1) with (m-1) in R1 by lia. pose proof (V_ge (m-1)).
    rewrite <-?E0, <-?E1 in *.
    specialize (T ltac:(lia)). cbv zeta in T. split; [rewrite sm_app; cbn [fold_right]; repeat (split; [lia|]); pzs;
      lia|].
    intro G. apply T. refine (eq_ind _ (DT m ((val j)+2)) G _ _). apply list_eq2; lia.
  - destruct (1 <=? m) eqn:M; [|discriminate]. apply Z.leb_le in M. apply some_inj in K. subst t'; view.
    cbn [map fold_right] in ES, Sr, Hr. assert (HR : pz (map val R)) by now inversion Hr.
    assert (Ha : 0 <= (val a)) by now inversion Hr. pose proof (sm_pz (map val R) HR).
    pose proof (t_eat (m-1) (map val R) ltac:(lia) HR (val a) Ha) as T. replace (m-1+1) with m in T by lia.
    replace (m-1+2) with (m+1) in T by lia. rewrite <-E0, <-E1 in T. cbv zeta in T.
    split; [rewrite sm_app; cbn [fold_right]; repeat (split; [lia|]); pzs; lia|]. intro G. rewrite Q3. apply T.
    refine (eq_ind _ (DT (m+1) ((val a)+1)) G _ _). apply list_eq2; lia.
  - cbn [map fold_right] in ES, Sr, Hr. assert (HR : pz (map val R)) by now inversion Hr.
    assert (Ha : 0 <= (val a)) by now inversion Hr. pose proof (sm_pz (map val R) HR).
    assert (Ej : (val j) = (val v0)+1) by lia.
    destruct ((1 <=? m) && _) eqn:Q; [|destruct ((_ + 2 <=? _) && (_ + 3 <=? _)) eqn:Q';
      [|destruct ((1 <=? m) && _ && _ && _) eqn:Q''; [|discriminate] ] ]; apply some_inj in K; subst t'; view;
      rewrite ES; replace (val a + sm (map val R) - val a) with (sm (map val R)) by lia.
    + vals; rewrite !andb_true_iff, !Z.leb_le in Q.
      pose proof (t_bump (m-1) (map val R) ltac:(lia) HR (val a) Ha) as T. replace (m-1+1) with m in T by lia.
      replace (m-1+2) with (m+1) in T by lia. rewrite <-E0, <-E1 in T. specialize (T ltac:(lia)). cbv zeta in T.
      split; [cbn [fold_right]; rewrite sm_app; cbn [fold_right]; repeat (split; [lia|]); pzs; lia|]. rewrite Ej.
      exact T.
    + vals; rewrite !andb_true_iff, !Z.leb_le in Q'.
      pose proof (t_mid m (map val R) Hm HR (val a)) as T. rewrite <-E0, <-E1 in T.
      specialize (T ltac:(lia) ltac:(lia)). cbv zeta in T.
      split; [cbn [fold_right]; rewrite sm_app; cbn [fold_right]; repeat (split; [lia|]); pzs; lia|]. rewrite Ej.
      exact T.
    + vals; rewrite !andb_true_iff, !Z.leb_le in Q''.
      pose proof (t_upper (m-1) (map val R) (val a) ltac:(lia) HR) as T. replace (m-1+1) with m in T by lia.
      replace (m-1+2) with (m+1) in T by lia. replace (m-1+4) with (m+3) in T by lia. rewrite <-E0, <-E1 in T.
      specialize (T ltac:(lia) ltac:(lia) ltac:(lia)). cbv zeta in T.
      split; [cbn [fold_right]; rewrite sm_app; cbn [fold_right]; repeat (split; [lia|]); pzs; lia|]. rewrite Ej.
      exact T.
Qed.

(** ** Many rounds, with the new blocks known only by approximate size *)
(* level m, V m, V (m+1), j, the old blocks, then e, lo, hi and s: the sum is between 2^e lo and 2^e hi with
   parity s; then the new blocks, last one first *)
Definition pst := (Z*BZ*BZ*BZ*list BZ*BZ*BZ*BZ*bool*list segB)%type.
Definition PI (t:pst) r := let '(m,v0,v1,j,L,e,lo,hi,s,g) := t in
  val v0 = V m /\ val v1 = V (m+1) /\ 0 <= m /\ 1 <= val j /\ 0 <= val e /\ 0 < val lo /\
  2^val e * val lo <= sm r <= 2^val e * val hi /\ Z.odd (sm r) = s /\ pz r /\
  exists l, r = map val L ++ l /\ Bs (val lo) (val hi) (rev (map vg g)) l.
Definition PJ (t:pst) := let '(_,_,_,_,_,_,_,_,_,g) := t in segs_ok (rev (map vg g)) = true.
Definition nwt := (fac*Z*bool)%type.
Definition near S d (x:nwt) b := let '(f,i,q) := x in 0 <= i /\ fz f * 2^i * S - d <= b <= fz f * 2^i * S + d /\
  Z.odd b = q /\ 0 <= b.
Lemma Bl_mono lo hi lo' hi' f i a : 0 <= i -> lo' <= lo -> hi <= hi' -> Bl lo hi f i a -> Bl lo' hi' f i a.
Proof.
  unfold Bl. intros Hi A B [K1 K2]. pose proof (Z.pow_pos_nonneg 2 i ltac:(lia) Hi).
  assert (0 < fz f * 2^i) by (destruct f; cbn [fz]; lia).
  pose proof (Z.mul_le_mono_pos_l lo' lo _ H0). pose proof (Z.mul_le_mono_pos_l hi hi' _ H0). lia.
Qed.
Lemma Cl_mono lo hi lo' hi' q : lo' <= lo -> hi <= hi' -> forall k i l, 0 <= i -> Cl lo hi q i k l ->
  Cl lo' hi' q i k l.
Proof.
  intros A B. induction k as [|k IH]; intros i l Hi K; [exact K|].
  destruct K as (a & b & l' & E & K1 & K2 & K3 & K4 & K).
  exists a, b, l'. split; [exact E|]. split; [now apply (Bl_mono lo hi)|].
  split; [apply (Bl_mono lo hi); try assumption; lia|]. split; [exact K3|]. split; [exact K4|].
  apply IH; [lia|exact K].
Qed.
Lemma Bs_mono lo hi lo' hi' : lo' <= lo -> hi <= hi' -> forall g l, segs_ok g = true -> Bs lo hi g l -> Bs lo' hi' g l.
Proof.
  intros A B. induction g as [|[f i q|i k q] g IH]; intros l S K; cbn [Bs segs_ok] in *; [exact K|..];
    apply andb_true_iff in S as [S1 S]; apply Z.leb_le in S1.
  - destruct K as (b & l' & E & K1 & K2 & K). exists b, l'.
    repeat (split; [try assumption; now apply (Bl_mono lo hi)|]). now apply IH.
  - destruct K as (l1 & l2 & E & K1 & K). exists l1, l2. split; [exact E|]. split; [now apply (Cl_mono lo hi)|].
    now apply IH.
Qed.
Lemma Bs_app lo hi g' l' : forall g l, Bs lo hi g l -> Bs lo hi g' l' -> Bs lo hi (g++g') (l++l').
Proof.
  induction g as [|[f i q|i k q] g IH]; intros l K K'; cbn [Bs List.app] in *; [subst l; exact K'|..].
  - destruct K as (b & l1 & -> & K1 & K2 & K). exists b, (l1++l'). auto.
  - destruct K as (l1 & l2 & -> & K1 & K). exists l1, (l2++l'). rewrite app_assoc. auto.
Qed.
Lemma segs_app g' : forall g, segs_ok (g++g') = segs_ok g && segs_ok g'.
Proof. induction g as [|[f i q|i k q] g IH]; cbn [segs_ok List.app]; rewrite ?IH, ?andb_assoc; reflexivity. Qed.
Definition ones e (nw:list nwt) := map (fun x => let '(f,i,q) := x in OneB f (e+$i)%B q) nw.
Definition push (t:pst) m v0 v1 j L nw de d s' : option pst := let '(_,_,_,_,_,e,lo,hi,_,g) := t in let w :=
  width d e in
  if ($0 <? lo - w)%B && ($0 <? d)%B then Some (m,v0,v1,j,L,(e+$de)%B,(lo-w)%B,(hi+w)%B,s',rev_append (ones e nw) g)
    else None.
Definition PD (t:pst) := forall r, PI t r -> PJ t -> let '(m,_,_,j,_,_,_,_,_,_) := t in DT m (val j) r.
Lemma push_ok m1 u0 u1 j1 L1 e lo hi s1 g m v0 v1 j L nw de d s' t' r l nb j' Y : let t :=
  (m1,u0,u1,j1,L1,e,lo,hi,s1,g) in
  push t m v0 v1 j L nw de d s' = Some t' -> PD t' -> PI t r -> PJ t -> Bs (val lo) (val hi) (rev (map vg g)) l ->
    r = map val L1 ++ l ->
  Y = map val L ++ l ++ nb -> j' = val j -> val v0 = V m -> val v1 = V (m+1) -> 0 <= m -> 1 <= val j -> 0 <= de ->
    pz (map val L) ->
  Forall2 (near (sm r) (val d)) nw nb -> 2^de * sm r - val d <= sm Y <= 2^de * sm r + val d -> Z.odd (sm Y) = s' ->
    DT m j' Y.
Proof.
  intros t K G (_ & _ & _ & _ & P1 & P2 & P3 & _ & P4 & _) J Hl Er -> -> V0' V1' Hm Hj Hde HL N Sm Hs. subst t.
  unfold push in K. destruct ((_ <? _)%B && _) eqn:Q; [|discriminate]. vals. rewrite andb_true_iff, !Z.ltb_lt in Q.
  destruct Q as [Q1 Q2]. apply some_inj in K. subst t'.
  refine ((fun H => G (map val L ++ l ++ nb) (proj1 H) (proj2 H)) _); clear G.
  destruct (width_ok d e Q2 P1) as [W1 W0]. unfold PI, PJ in *. vals. set (w := val (width d e)) in *. clearbody w.
  pose proof (Z.pow_pos_nonneg 2 (val e) ltac:(lia) P1) as E0. set (S := sm r) in *.
  rewrite rev_append_rev, map_app, map_rev, rev_app_distr, rev_involutive.
  assert (F : forall x, 0 <= x -> 2^(val e+x) = 2^val e * 2^x) by (intros; apply Z.pow_add_r; lia).
  assert (G : forall x, 1 <= x -> x * (2^val e * (val lo-w)) <= x*S - val d /\
    x*S + val d <= x * (2^val e * (val hi+w))).
  { intros x Hx. assert (x * (2^val e*val lo) <= x*S) by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (x*S <= x * (2^val e*val hi)) by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (1 * (w*2^val e) <= x * (w*2^val e)) by (apply Z.mul_le_mono_nonneg_r; lia). lia. }
  assert (Zn : pz nb /\ Bs (val lo-w) (val hi+w) (map vg (ones e nw)) nb /\ segs_ok (map vg (ones e nw)) = true).
  { clear -N F G P1. induction N as [|[ [f i] q] b nw nb X _ IH]; [repeat split; constructor|].
    destruct X as (X0 & X1 & X2 & X3). destruct IH as (I1 & I2 & I3).
    split; [now constructor|]. split; [|cbn [segs_ok ones map vg]; vals; apply andb_true_iff; split; [apply Z.leb_le;
      lia|exact I3] ].
    cbn [ones map vg Bs]. vals. exists b, nb. split; [reflexivity|]. split; [|split; [exact X2|exact I2] ]. unfold Bl.
    rewrite F by exact X0. pose proof (Z.pow_pos_nonneg 2 i ltac:(lia) X0).
    specialize (G (fz f * 2^i) ltac:(destruct f; cbn [fz]; lia)). lia. }
  destruct Zn as (Z1 & Z2 & Z3). rewrite Er in P4. apply Forall_app in P4 as [_ P4].
  split; [|rewrite segs_app, J, Z3; reflexivity]. do 4 (split; [assumption|]). split; [lia|]. split; [exact Q1|].
  split. { rewrite F by exact Hde. pose proof (Z.pow_pos_nonneg 2 de ltac:(lia) Hde).
  specialize (G (2^de) ltac:(lia)). lia. }
  split; [exact Hs|]. split; [pzs|]. exists (l++nb). split; [reflexivity|].
  apply Bs_app; [|exact Z2]. apply (Bs_mono (val lo) (val hi)); try assumption; lia.
Qed.

Definition pstep (t:pst) : option pst := let '(m,v0,v1,j,L,e,lo,hi,s,g) := t in
  let o := bodd in let w1 := (v0+v1+$2)%B in let v3 := (v1+w1+$2)%B in
  if (v0+$2 <=? j)%B then push t (m+1) v1 w1 (j-v0-$1)%B L [(F1,0,xorb s (o j))] 1 j (o j) else
  if (j <? v0)%B then let k := bhalf (v0+$1-j)%B in let q := negb (o v1) in let w := width v0 e in
    if (2 <=? m) && ($1 <=? k)%B && eqb (xorb s (o (j+v0)%B)) q then
      Some (m,v0,v1,(j+$2*k)%B,L,(e+$3*k)%B,lo,(hi+w)%B,s,ClmB e k q::g) else None else
  match L with [] => None | a::L =>
  if (j =? v0)%B then if (1 <=? m) && ($0 <=? a)%B then push t (m+1) v1 w1 (a+$1)%B L [(F1,0,xorb s (o (v0+v1)%B));
    (F1,1,o v1)] 2 (a+$3*v0+$2*v1+$6)%B (o (a+v0)%B) else None else
  if (1 <=? m) && ($0 <=? a)%B && (a+$2 <=? v1)%B then push t (m+1) v1 w1 ($1)%B ((a+$1)%B::L) [(F1,0,xorb s (o
    (v0+$1)%B)); (F3,1,o (v0+v1+$1)%B); (F1,3,o (v0+v1+$1)%B)] 4 ($4*a+$9*v0+$2*v1+$8)%B (o v0) else
  if (v1+$2 <=? a)%B && (a+$3 <=? v3)%B then push t (m+1) v1 w1 ($1)%B ((a+$1)%B::L) [(F1,0,xorb s (o (v0+$1)%B));
    (F1,1,o (v0+$1)%B); (F3,2,o (v0+$1)%B)] 4 ($4*a+$9*v0+$2*v1+$8)%B (o v0) else
  if (1 <=? m) && (v3+$1 <=? a)%B && (a+$2 <=? $2*v3)%B && ($3 <=? v1)%B then
    push t (m+1) v1 w1 ($3)%B ((a+$1)%B::L) [(F1,0,xorb s (o (v0+$1)%B)); (F1,1,o (v0+$1)%B); (F1,2,o (v1+$1)%B);
      (F7,3,true); (F1,6,o (v0+v1+$1)%B)] 7 ($8*a+$65*v0+$14*v1+$42)%B (o v0) else None end.
(* k rounds of a climb *)
Lemma climb_n lo hi e q m : 2 <= m -> 0 <= e -> 0 < lo -> q = Z.odd (V (m+1) + 1) -> forall n i r j Y, 0 <= i ->
  1 <= j -> j + 2 * Z.of_nat n <= V m + 1 -> pz r ->
  2^(e+i) * lo <= sm r -> sm r + V m <= Y -> Y <= 2^(e+i) * hi -> Z.odd (sm r + j + V m) = q ->
  exists l, Cl lo hi q (e+i) n l /\ pz l /\ 2^(e+i+3*Z.of_nat n) * lo <= sm (r++l) /\
    sm (r++l) + V m <= 2^(e+i+3*Z.of_nat n) * hi /\ (n <> O -> Z.odd (sm (r++l) + j + V m) = q) /\
  (DT m (j + 2 * Z.of_nat n) (r++l) -> DT m j r).
Proof.
  intros Hm He Hlo Hq. induction n as [|n IH]; intros i r j Y Hi Hj Hn Hr A1 A2 A3 Hp.
  - exists []. rewrite app_nil_r. change (Z.of_nat 0) with 0. rewrite Z.mul_0_r, !Z.add_0_r. split; [reflexivity|].
    split; [constructor|]. split; [exact A1|]. split; [lia|]. split; [congruence|auto].
  - pose proof (V_ge m). pose proof (V_ge (m-1)). pose proof (V_ge (m-2)). pose proof (V_rec (m-2) ltac:(lia)) as R1.
    pose proof (V_rec1 (m-2) ltac:(lia)) as R2.
    replace (m-2+2) with m in * by lia. replace (m-2+1) with (m-1) in * by lia. replace (m-2+3) with (m+1) in * by lia.
    pose proof (sm_pz r Hr) as Sr. pose proof (t_climb (m-2) r ltac:(lia) Hr j) as T.
    replace (m-2+2) with m in T by lia. replace (m-2+1) with (m-1) in T by lia. specialize (T ltac:(lia)).
    cbv zeta in T.
    set (b := 3 * sm r + j + V m - 2) in *. set (c := 4 * sm r + 2 * j + V m + V (m-1) + 1) in *.
    assert (Srb : sm (r ++ [b;c]) = 8 * sm r + 3 * j + 2 * V m + V (m-1) - 1) by (rewrite sm_app; cbn [fold_right];
      unfold b, c; lia).
    assert (F : forall x, 0 <= x -> 2^(e+i+x) = 2^(e+i) * 2^x) by (intros; apply Z.pow_add_r; lia).
    assert (F3' : 2^(e+(i+3)) = 2^(e+i)*8) by (rewrite Z.add_assoc, F by lia; reflexivity).
    assert (F2' : 2^(e+i+2) = 2^(e+i)*4) by (rewrite F by lia; reflexivity).
    assert (Ob : Z.odd b = q) by (rewrite <-Hp; unfold b; rewrite !Z.odd_sub, !Z.odd_add, Z.odd_mul;
      destruct (Z.odd (sm r)), (Z.odd j), (Z.odd (V m)); reflexivity).
    assert (Oc : Z.odd c = q) by (rewrite Hq, R2; unfold c; rewrite !Z.odd_add, !Z.odd_mul;
      destruct (Z.odd (V (m-1))), (Z.odd (V m)); reflexivity).
    destruct (IH (i+3) (r++[b;c]) (j+2) (8*Y) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(pzs; lia) ltac:(rewrite F3', Srb;
      lia) ltac:(rewrite Srb; lia) ltac:(rewrite F3'; lia)) as (l & L1 & L2 & L3 & L4 & L5 & L6).
    { rewrite Srb, Hq, R2. rewrite !Z.odd_add, ?Z.odd_sub, !Z.odd_add, !Z.odd_mul.
      destruct (Z.odd j), (Z.odd (V (m-1))), (Z.odd (V m)); reflexivity. }
    rewrite <-app_assoc in *. cbn [List.app] in *. exists (b::c::l).
    replace (e+i+3*Z.of_nat (S n)) with (e+(i+3)+3*Z.of_nat n) by lia.
    split. { exists b, c, l. split; [reflexivity|]. unfold Bl; cbn [fz]; rewrite F2'. split; [unfold b; lia|].
    split; [unfold c; lia|]. split; [exact Ob|]. split; [exact Oc|]. replace (e+i+3) with (e+(i+3)) by lia. exact L1.
    }
    split; [pzs; lia|]. split; [exact L3|]. split; [exact L4|]. split.
    + intros _. destruct n as [|n]; [|specialize (L5 ltac:(discriminate));
      replace (sm (r ++ b::c::l) + (j+2) + V m) with (sm (r ++ b::c::l) + j + V m + 2*1) in L5 by lia;
      rewrite Z.odd_add_mul_2 in L5; exact L5].
      cbn [Cl] in L1. subst l. rewrite Srb, Hq, R2. rewrite !Z.odd_add, ?Z.odd_sub, !Z.odd_add, !Z.odd_mul.
      destruct (Z.odd j), (Z.odd (V (m-1))), (Z.odd (V m)); reflexivity.
    + intro G. apply T. apply L6. now replace (j + 2 + 2 * Z.of_nat n) with (j + 2 * Z.of_nat (S n)) by lia.
Qed.
Ltac lets := try match goal with x := _ : list Z |- _ => unfold x end.
Ltac par := subst; lets; cbn [map fold_right List.app]; rewrite ?sm_app;
  repeat progress rewrite ?Z.odd_sub, ?Z.odd_add, ?Z.odd_mul;
  repeat match goal with |- context[Z.odd (val ?x)] => destruct (Z.odd (val x)) | |- context[Z.odd (sm ?x)] =>
    destruct (Z.odd (sm x))
  | |- context[Z.odd (V ?x)] => destruct (Z.odd (V x)) end; vm_compute; reflexivity.
Ltac nears := repeat (apply Forall2_cons || apply Forall2_nil); (split; [lia|split; [cbn [fz]; lia|split;
  [par|lia] ] ]).
Ltac sums := rewrite ?sm_app; cbn [fold_right List.app]; rewrite ?sm_app; cbn [fold_right].
Lemma pstep_ok t t' : pstep t = Some t' -> PD t' -> PD t.
Proof.
  destruct t as [ [ [ [ [ [ [ [ [m v0] v1] j] L] e] lo] hi] s] g]. intros K G r HP J.
  pose proof HP as (E0 & E1 & Hm & Hj & He & Hlo & Hs & Ps & Hr & l & Er & Hl).
  pose proof (V_ge m) as W0. pose proof (V_ge (m+1)) as W1. pose proof (V_rec m Hm) as W2.
  pose proof (V_rec1 m Hm) as W3.
  pose proof (V_S m Hm) as W4. rewrite <-E0, <-E1 in *.
  assert (W2' : val v0 + val v1 + 2 = V (m+1+1)) by (replace (m+1+1) with (m+2) by lia; lia).
  Ltac use K G HP J Hl Er := eapply push_ok; [exact K|exact G|exact HP|exact J|exact Hl|exact Er|lets; view;
    rewrite <-?app_assoc; reflexivity|now vals|..];
    vals; try assumption; try reflexivity; try lia.
  unfold pstep in K. cbv zeta in K.
  destruct (v0+$2 <=? j)%B eqn:Q1; [|destruct (j <? v0)%B eqn:Q2; [|destruct L as [|a L];
    [discriminate|destruct (j =? v0)%B eqn:Q3] ] ]; vals.
  - apply Z.leb_le in Q1. rewrite Er in Hr. apply Forall_app in Hr as [HL Hr'].
    assert (Hr : pz r) by (rewrite Er; now apply Forall_app).
    apply (t_up m r Hm Hr (val j)); [lia|]. rewrite <-E0. rewrite Er at 1. rewrite <-app_assoc.
    use K G HP J Hl Er; rewrite ?app_assoc, <-?Er; [nears|sums; lia|sums; par].
  - (* a climb *)
    apply Z.ltb_lt in Q2. destruct (_ && _ && _) eqn:Q; [|discriminate]. vals. rewrite !andb_true_iff, !Z.leb_le in Q.
    destruct Q as [ [M2 K1] K2]. apply eqb_prop in K2. apply some_inj in K. subst t'.
    set (kb := bhalf _) in *. assert (Ek : val kb = (val v0+1-val j)/2) by (unfold kb; now vals).
    set (k := (val v0+1-val j)/2) in *.
    pose proof (Z.div_mod (val v0+1-val j) 2 ltac:(lia)) as D1.
    pose proof (Z.mod_pos_bound (val v0+1-val j) 2 ltac:(lia)) as D2. fold k in D1.
    destruct (width_ok v0 e ltac:(lia) He) as [X1 X2]. unfold PD, PI, PJ in G. vals. rewrite Ek in G.
    set (w := val (width v0 e)) in *. clearbody w k. pose proof (Z.pow_pos_nonneg 2 (val e) ltac:(lia) He) as X3.
    destruct (climb_n (val lo) (val hi+w) (val e) (negb (Z.odd (val v1))) m M2 He Hlo ltac:(rewrite <-E1, Z.odd_add;
      destruct (Z.odd (val v1)); reflexivity)
      (Z.to_nat k) 0 r (val j) (2^val e*(val hi+w)) ltac:(lia) Hj ltac:(lia) Hr ltac:(rewrite Z.add_0_r;
        lia) ltac:(lia) ltac:(rewrite Z.add_0_r; lia)) as (l' & L1 & L2 & L3 & L4 & L5 & L6).
    { rewrite <-K2, <-E0, <-Ps, <-Z.add_assoc, (Z.odd_add (sm r)). reflexivity. }
    rewrite Z.add_0_r, Z2Nat.id in * by lia. specialize (L5 ltac:(lia)). apply L6. subst r. rewrite <-app_assoc in *.
    apply G.
    + do 4 (split; [try assumption; lia|]). split; [lia|]. split; [exact Hlo|]. split; [lia|].
      split; [|split; [rewrite app_assoc; apply Forall_app; split; assumption|] ].
      { rewrite <-K2, <-E0 in L5. rewrite <-Z.add_assoc, Z.odd_add in L5.
        destruct (Z.odd (sm (map val L++l++l'))), s, (Z.odd (val j+val v0)); cbn in *; congruence. }
      exists (l++l'). split; [reflexivity|]. cbn [map vg rev]. vals. rewrite Ek.
      apply Bs_app; [apply (Bs_mono (val lo) (val hi)); try assumption; lia|].
      exists l', []. rewrite app_nil_r. repeat split. exact L1.
    + cbn [map vg rev]. rewrite segs_app. apply andb_true_iff. split; [exact J|]. cbn. rewrite andb_true_r.
      now apply Z.leb_le.
  - (* a block is eaten *)
    apply Z.eqb_eq in Q3. destruct (_ && _) eqn:Q; [|discriminate]. vals. rewrite andb_true_iff, !Z.leb_le in Q.
    destruct Q as [M1 Ha].
    assert (Er' := Er). cbn [map List.app] in Er'. set (R := map val L++l) in *.
    assert (HR : pz R) by (rewrite Er' in Hr; now inversion Hr).
    assert (SR : sm r = val a + sm R) by (rewrite Er'; reflexivity).
    pose proof (sm_pz R HR). assert (HL : pz (map val L)) by (unfold R in HR; now apply Forall_app in HR).
    pose proof (t_eat (m-1) R ltac:(lia) HR (val a) Ha) as T. replace (m-1+1) with m in T by lia.
    replace (m-1+2) with (m+1) in T by lia.
    rewrite <-E0, <-E1 in T. cbv zeta in T. rewrite Er', Q3.
    apply T.  use K G HP J Hl Er; fold R; [nears|sums; lia|sums; par].
  - (* a block is reset *)
    apply Z.leb_gt in Q1. apply Z.ltb_ge in Q2. apply Z.eqb_neq in Q3. assert (Ej : val j = val v0+1) by lia.
    assert (Er' := Er). cbn [map List.app] in Er'. set (R := map val L++l) in *.
    assert (HR : pz R) by (rewrite Er' in Hr; now inversion Hr).
    assert (SR : sm r = val a + sm R) by (rewrite Er'; reflexivity).
    pose proof (sm_pz R HR). assert (HL : pz (map val L)) by (unfold R in HR; now apply Forall_app in HR).
    assert (Ha : 0 <= val a) by (rewrite Er' in Hr; now inversion Hr).
    assert (HL' : pz (map val ((a+$1)%B::L))) by (view; constructor; [lia|exact HL]). rewrite Er', Ej.
    destruct ((1 <=? m) && _ && _) eqn:Q; [|destruct ((_ + 2 <=? _) && _) eqn:Q';
      [|destruct ((1 <=? m) && _ && _ && _) eqn:Q''; [|discriminate] ] ].
    + vals. rewrite !andb_true_iff, !Z.leb_le in Q.
      pose proof (t_bump (m-1) R ltac:(lia) HR (val a) Ha) as T. replace (m-1+1) with m in T by lia.
      replace (m-1+2) with (m+1) in T by lia.
      rewrite <-E0, <-E1 in T. specialize (T ltac:(lia)). apply T.
      use K G HP J Hl Er; fold R; [nears|sums; lia|sums; par].
    + vals. rewrite !andb_true_iff, !Z.leb_le in Q'.
      pose proof (t_mid m R Hm HR (val a)) as T. rewrite <-E0, <-E1 in T. specialize (T ltac:(lia) ltac:(lia)).
      apply T. use K G HP J Hl Er; fold R; [nears|sums; lia|sums; par].
    + vals. rewrite !andb_true_iff, !Z.leb_le in Q''.
      pose proof (t_upper (m-1) R (val a) ltac:(lia) HR) as T. replace (m-1+1) with m in T by lia.
      replace (m-1+2) with (m+1) in T by lia. replace (m-1+4) with (m+3) in T by lia.
      rewrite <-E0, <-E1 in T. specialize (T ltac:(lia) ltac:(lia) ltac:(lia)). apply T.
      use K G HP J Hl Er; fold R; [nears|sums; lia|sums; par].
Qed.

Fixpoint itn {A} (f:A -> option A) n x := match n with O => Some x | S n => match f x with Some y => itn f n y | None
  => None end end.
Lemma xiter n : forall t t', XI t -> itn xstep n t = Some t' -> XI t' /\ (XD t' -> XD t).
Proof.
  induction n as [|n IH]; intros t t' I K; cbn [itn] in K; [apply some_inj in K; subst; auto|].
  destruct (xstep t) as [t1|] eqn:E; [|discriminate].
  destruct (xstep_ok _ _ I E) as [I1 G1]. destruct (IH _ _ I1 K) as [I2 G2]. auto.
Qed.
Lemma piter n : forall t t', itn pstep n t = Some t' -> PD t' -> PD t.
Proof.
  induction n as [|n IH]; intros t t' K; cbn [itn] in K; [apply some_inj in K; now subst|].
  destruct (pstep t) as [t1|] eqn:E; [|discriminate].
  intro G. apply (pstep_ok _ _ E). now apply (IH _ t').
Qed.

(** ** Reading exact blocks *)
Fixpoint rx n m v0 v1 x (l:list BZ) : option (Z*BZ) := match n with O => None | S n => let w1 := (v0+v1+$2)%B in
  if (v0+$2 <=? x)%B then rx n (m+1) v1 w1 (x-v0-$1)%B l else
  match l with [] => if ($1 <=? x)%B && (x <=? v0)%B then Some (m,x) else None | a::l' =>
  if (x <? v0)%B then if (2 <=? m) && ($1 <=? x)%B then rx n m v0 v1 (if eqb (bodd x) (bodd v0) then v0 else
    (v0+$1)%B) l else None else
  if (x =? v0)%B then if 1 <=? m then rx n (m+1) v1 w1 (a+$1)%B l' else None else
  let v3 := (v1+w1+$2)%B in
  if (1 <=? m) && ((a+$2 <=? v1)%B || ((v1+$2 <=? a)%B && (a+$3 <=? v3)%B) || ((v3+$1 <=? a)%B && (a+$2 <=? $2*v3)%B))
    then rx n (m+1) v1 w1 ($1)%B ((a+$1)%B::l') else None end end.
Lemma rx_ok l0 : pz l0 -> forall n m v0 v1 x l m' x', val v0 = V m -> val v1 = V (m+1) -> 0 <= m -> pz (map val l) ->
  rx n m v0 v1 x l = Some (m',x') -> 0 <= m' /\ 1 <= val x' <= V m' /\ (RG m' (val x') l0 ->
    RG m (val x) (map val l++l0)).
Proof.
  intros H0. induction n as [|n IH]; intros m v0 v1 x l m' x' E0 E1 Hm Hl K; [discriminate|]. cbn [rx] in K.
  cbv zeta in K.
  assert (E2 : val (v0 + v1 + $2)%B = V (m+1+1)) by (vals; replace (m+1+1) with (m+2) by lia; pose proof (V_rec m Hm);
    lia).
  destruct (v0 + $2 <=? x)%B eqn:Q1; vals.
  { apply Z.leb_le in Q1. apply IH in K as (K1 & K2 & K3); try assumption; [|vals; assumption|lia].
    split; [exact K1|]. split; [exact K2|].
    intro G. vals. rewrite E0 in *. apply g_up; try assumption; [pzs|auto]. }
  apply Z.leb_gt in Q1. destruct l as [|a l].
  { destruct (_ && _) eqn:Q; [|discriminate]. apply some_inj in K. apply pair_equal_spec in K as [<- <-].
    rewrite andb_true_iff, !Z.leb_le in Q. rewrite E0 in Q. auto. }
  cbn [map] in *. assert (Ha : 0 <= val a) by now inversion Hl. assert (Hl' : pz (map val l)) by now inversion Hl.
  rewrite E0, E1 in *. destruct (val x <? V m) eqn:Q2; [|destruct (val x =? V m) eqn:Q3].
  - destruct (_ && _) eqn:Q; [|discriminate]. rewrite andb_true_iff, !Z.leb_le in Q. apply Z.ltb_lt in Q2.
    apply IH in K as (K1 & K2 & K3); try assumption. split; [exact K1|]. split; [exact K2|]. intro G. specialize (K3 G).
    pose proof (r_climb (Rr:=goal_reader Gl) (m-2) ((val a::map val l)++l0)) as T. replace (m-2+2) with m in T by lia.
    apply T; try lia; [pzs|].
    destruct (eqb _ _); vals; rewrite E0 in K3; exact K3.
  - apply Z.eqb_eq in Q3. destruct (1 <=? m) eqn:M; [|discriminate]. apply Z.leb_le in M.
    apply IH in K as (K1 & K2 & K3); try assumption; [|vals; lia|lia]. split; [exact K1|]. split; [exact K2|].
    intro G. rewrite Q3. cbn [List.app]. vals.
    pose proof (g_eats (m-1) (val a) (map val l++l0)) as T. replace (m-1+2) with (m+1) in T by lia.
    replace (m-1+1) with m in T by lia. apply T; try lia; [pzs|auto].
  - apply Z.eqb_neq in Q3. apply Z.ltb_ge in Q2. destruct (_ && _) eqn:Q in K; [|discriminate].
    pose proof (V_rec m Hm) as W2. pose proof (V_rec1 m Hm) as W3.
    vals. rewrite E0, E1, !andb_true_iff, !orb_true_iff, !andb_true_iff, !Z.leb_le in Q. destruct Q as [M Q].
    apply IH in K as (K1 & K2 & K3); try assumption; [|vals; lia|lia|cbn [map]; vals; constructor; [lia|exact Hl'] ].
    split; [exact K1|]. split; [exact K2|]. intro G. replace (val x) with (V m + 1) by lia. cbn [map List.app] in *.
    vals.
    pose proof (g_zero (m-1) (val a) (map val l++l0)) as T. replace (m-1+2) with (m+1) in T by lia.
    replace (m-1+1) with m in T by lia.
    apply T; try lia; [pzs| |exact (K3 G)]. unfold ok_size. replace (m-1+1+1) with (m+1) by lia.
    replace (m-1+1+3) with (m+3) by lia. lia.
Qed.

End Rounds.

(** ** The table, and good fractions near 3 log 2 *)
Definition spec := (Z*Z*Z*Z*bool)%type.
Section Conv.
Variables (C : Con) (sp : list spec).
Notation D := (cD C).
Definition cutv (x:spec) := let '(a,b,c,l,p) := x in (a * t1 C + b * h1 C + c * D, l, p).
Definition tab c0 := mkc (c0 + 6*D) (map cutv sp).
(* p, q, then q times 1, t1, h1, D, t2 *)
Definition vec := (BZ*BZ*BZ*BZ*BZ*BZ)%type.
Definition vadd (u v:vec) : vec := let '(a,b,c,d,e,f) := u in let '(a',b',c',d',e',f') := v in
  ((a+a')%B,(b+b')%B,(c+c')%B,(d+d')%B,(e+e')%B,(f+f')%B).
Definition VI (u:vec) := let '(p,q,x,y,z,w) := u in
  val x = val q * t1 C /\ val y = val q * h1 C /\ val z = val q * D /\ val w = val q * t2 C.
Definition babs x := if ($0 <=? x)%B then x else (-x)%B.
Definition bmax x y := if (x <=? y)%B then y else x.
Lemma babs_ok x : val (babs x) = Z.abs (val x).
Proof. unfold babs. vals. destruct (Z.leb_spec 0 (val x)); vals; lia. Qed.
Lemma bmax_ok x y : val (bmax x y) = Z.max (val x) (val y).
Proof. unfold bmax. vals. destruct (Z.leb_spec (val x) (val y)); lia. Qed.
Variable (n0 : nat).
Definition emit (u:vec) : rowB := let '(p,q,x,y,z,w) := u in let pd := bshl n0 p in
  (q, bmax (babs ($3*x - pd)%B) (babs ($3*w - pd)%B), fun _ => map (fun s:spec => let '(a,b,c,_,_) := s in
    ($a*x + $b*y + $c*z)%B) sp).
(* the fractions p/q between a/b and the last one, by Euclid's algorithm *)
Fixpoint conv n a b (u v:vec) : list rowB := match n with O => [] | S n =>
  if (b <=? a)%B then conv n (a-b)%B b u (vadd v u) else
  if ($0 <? snd (fst (fst (fst (fst v)))))%B then emit v :: conv n b a v u else conv n b a v u end.
Lemma vadd_ok u v : VI u -> VI v -> VI (vadd u v).
Proof. destruct u as [ [ [ [ [a b] c] d] e] f], v as [ [ [ [ [a' b'] c'] d'] e'] f']. cbn. vals. lia. Qed.
Lemma map_cl b l : map cl (mkc b l) = map (fun x => fst (fst x)) l.
Proof. induction l as [|[ [x l0] p] l IH]; [reflexivity|]. cbn [mkc map cl fst]. now rewrite IH. Qed.
Hypothesis (HP : cP C = wz n0) (HD : D = 2^cP C).
Lemma emit_ok c0 u : VI u -> 0 < val (snd (fst (fst (fst (fst u))))) -> okrow C (tab c0) (vr (emit u)).
Proof.
  destruct u as [ [ [ [ [p q] x] y] z] w]. cbn [fst snd VI emit vr okrow]. intros (X & Y & Z & W) Q. exists (val p).
  rewrite bmax_ok, !babs_ok. vals. rewrite <-HP, <-HD, X, W. split; [f_equal; f_equal; ring|]. split; [|exact Q].
  rewrite <-(map_map cl (fun c => val q * c)). unfold tab. rewrite map_cl, !map_map. apply map_ext.
  intros [ [ [ [a b] c] l] r]. cbn [cutv fst]. vals. rewrite X, Y, Z. ring.
Qed.
Lemma conv_ok c0 : forall n a b u v, VI u -> VI v -> Forall (okrow C (tab c0)) (map vr (conv n a b u v)).
Proof.
  induction n as [|n IH]; intros a b u v U V; [constructor|]. cbn [conv].
  destruct (b <=? a)%B; [apply IH; [exact U|now apply vadd_ok]|].
  destruct (_ <? _)%B eqn:Q; [|now apply IH]. vals. apply Z.ltb_lt in Q. constructor; [now apply emit_ok|now apply IH].
Qed.
End Conv.
Definition ofC C := {| bu := cu C; w := Z.to_nat (cP C / 54); d2 := bz (2 * cD C); bt1 := bz (t1 C); bt2 := bz (t2 C);
  bh1 :=
  bz (h1 C); bh2 := bz (h2 C); bs1 := bz (s1 C); bs2 := bz (s2 C); bb1 := bz (b1 C); bb2 := bz (b2 C) |}.
Lemma ofC_ok C : wz (w (ofC C)) = cP C -> cD C = 2^cP C -> cv (ofC C) = C /\ val (d2 (ofC C)) = 2 * 2^wz (w (ofC C)).
Proof. intros W D. unfold cv. rewrite W. unfold ofC. cbn [bu d2 bt1 bt2 bh1 bh2 bs1 bs2 bb1 bb2]. rewrite !bz_ok, <-D.
  destruct C. split; reflexivity. Qed.
(* the smaller of k / 6 and (A - g D) / (18 log 2 - g), from the leading parts and the numbers 2^(2P) / (18 log 2 - g)
  in l *)
Definition blen x := match x with Bp a => len a | Bn _ => O end.
Definition jfB (c:CB) (l:list (Z*BZ)) (A k _:BZ) (g:Z) : BZ := let k6 := bdiv6 k in let A := (A - bshl (w c) $g)%B in
  if (bmul $18 (bt2 c) <=? bshl (w c) $g)%B then k6 else match find (fun x => fst x =? g) l with None => ($0)%B | Some
    (_,r) =>
  if (A <=? $0)%B then ($0)%B else let n := S (blen A - w c) in
  let j := bshr (S n) (bshr (w c - 1) A * bshr (w c - n) r)%B in if (j <=? k6)%B then j else k6 end.

(** ** The whole computation *)
Record Par := { pP : Z; pn : nat; pE : Z; pE' : Z; pg : Z; px : nat; pp : nat; prx : nat; pcv : nat; pcl : nat }.
Definition cons_ok C e' cs g := (b1 C <=? b2 C) && (t1 C <=? t2 C) && (h1 C <=? h2 C) && (h2 C <=? 2 * t2 C) && (0 <?
  g) && (3 * t2 C <=? 6 * cD C) && match cs with [] => false | _ => true end && forallb (okcell C e' cs g) cs.
Definition cB (x:cell) : cellB := let '(a,b,l,p) := x in (bz a, bz b, bz l, p).
Lemma cB_ok cs : map vc (map cB cs) = cs.
Proof. induction cs as [|[ [ [a b] l] p] cs IH]; [reflexivity|]. cbn [map cB vc]. now rewrite !bz_ok, IH. Qed.
Definition ivB c i := ((bb1 c + i * bt1 c)%B, (bb2 c + i * bt2 c)%B).
Lemma ivB_ok c i : vp (ivB c i) = iv (cv c) F1 (val i).
Proof. unfold vp, ivB, iv. cbn [fst snd]. now rewrite !badd_ok, !bmul_ok. Qed.
Definition finish (A:Par) (sp:list spec) C m1 x f i q gs := let P := pP A in let c := ofC C in
  let e := Z.shiftl 1 (P - pE A) in let e' := Z.shiftl 1 (P - pE' A) in let G0 := Z.max (2*pE A+40) (2*pE' A+40) in
  let y := ivB c i in let J := ad c f y in
  let c0 := cut0 0 (map (cutv C) sp) in let cs := tab C sp c0 in
  let rs := conv sp (w c) (pcv A) ($3 * bt1 c)%B (bshl (w c) $1)%B (($1)%B,($0)%B,($0)%B,($0)%B,($0)%B,($0)%B)
    (($0)%B,($1)%B,bt1 c,bh1 c,bshl (w c) ($1)%B,bt2 c) in
  let r := map (fun g => (g, bz (Z.shiftl 1 (2*P) / (18 * t2 C - g * cD C)))) [18;24] in
  (wz (w c) =? cP C) && (cP C =? P) && (0 <=? pE A) && (pE A <=? P) && (0 <=? pE' A) && (pE' A <=? P) && (G0 <=? m1)
    && ($0 <=? i)%B && cons_ok C e' cs (pg A) &&
  match zeros C e 3 m1 (bodd x) q (vp J) with Some (m2,p2) => run c (bz e) (map cB cs) (bz c0) (bz (pg A)) rs (jfB c
    r) (pcl A) ((bz m2,p2,f,i),J,(i + $1)%B,mv c y ($1)%B) gs | None => false end.
Definition check A sp (t:xst) := match itn xstep (px A) t with None => false | Some (m,v0,v1,j,r,s) => if ($0 <? s)%B
  then
  match itn pstep (pp A) (m,v0,v1,j,r,($0)%B,s,s,bodd s,[]) with None => false | Some (m,v0,v1,j,L,e,lo,hi,_,g) =>
  match rx (prx A) m v0 v1 j L with None => false | Some (m1,x) =>
  match rev g with OneB f i q::gs => match mkCon true (pP A) (pn A) (val lo) (val hi) with None => false | Some C =>
    finish
    A sp C m1 x f i q gs end | _ => false end end end else false end.
Section Final.
Context {Gl : Goal} {Ff : Fat Gl}.
Lemma finish_ok A sp C lo hi m1 x f i q gs : Ok C lo hi -> 1 <= val x <= V m1 -> segs_ok (map vg gs) = true ->
  finish A sp C m1 x f i q gs = true ->
  forall l, Bs lo hi (map vg (OneB f i q::gs)) l -> RG m1 (val x) l.
Proof.
  intros H Hx Sg K l B. change (RD m1 (val x) l). unfold finish in K. cbv zeta in K.
    set (c0 := cut0 0 (map (cutv C) sp)) in *.
  set (cs := tab C sp c0) in *. set (rs := conv _ _ _ _ _ _ _) in *. set (jf := jfB _ _) in *.
  apply andb_true_iff in K as [K R]. unfold cons_ok in K.
  rewrite !andb_true_iff, bleb_ok, bz_ok, !Z.leb_le, !Z.eqb_eq, Z.ltb_lt in K.
  destruct K as [ [ [ [ [ [ [ [W EP] K1] K2] K3] K4] K5] K6] [ [ [ [ [ [ [B12 T12] H12] H22] Hg] T6] Ne] Tb] ].
  destruct (ofC_ok C W (oD _ _ _ H)) as [CV D2]. set (c := ofC C) in *. clearbody c.
  rewrite !Z.shiftl_mul_pow2, !Z.mul_1_l in * by lia. rewrite <-EP in *.
  assert (Ch : chain c0 cs (c0 + 6 * cD C)).
  { unfold cs, tab in *. pose proof (mkc_chain (c0 + 6*cD C) (map (cutv C) sp)) as X.
    destruct sp as [|s sp']; [discriminate|exact X]. }
  assert (CP : cD C = 2^wz (w c)) by (rewrite W; apply (oD _ _ _ H)).
  assert (Hrs : Forall (okrow C cs) (map vr rs)).
  { apply conv_ok; [now symmetry|apply (oD _ _ _ H)|..]; cbn [VI]; rewrite ?bshl_ok, ?bz_ok; [lia|]. rewrite <-CP.
    change (val (bt1 c)) with (t1 (cv c)). change (val (bh1 c)) with (h1 (cv c)).
    change (val (bt2 c)) with (t2 (cv c)). rewrite CV. lia. }
  clearbody cs rs c0 jf. pose proof (ivB_ok c i) as Y. pose proof (ad_iv c (ivB c i) f (val i) Y) as YJ.
  rewrite CV in *. rewrite bodd_ok, YJ in R. destruct (zeros _ _ _ _ _ _ _) as [ [m2 p2]|] eqn:Z0; [|discriminate].
  set (e := 2^(cP C - pE A)) in *. set (e' := 2^(cP C - pE' A)) in *. set (G0 := Z.max (2*pE A+40) (2*pE' A+40)) in *.
  destruct B as (b & l' & -> & B1 & B2 & B). pose proof (iv_Sz C lo hi H f (val i) b ltac:(lia) B1) as Sb.
  assert (Hl : pz l') by (refine (Bs_pz c lo hi 0 (bz 0) jf _ (map vg gs) l' Sg B);
    rewrite ?CV, ?cB_ok, ?bz_ok; assumption).
  destruct (zeros_sound C e (pE A) (conj K1 K2) eq_refl (oD _ _ _ H) (ot1 _ _ _ H) (oL1 _ _ _ H) (oU _ _ _ H) _ b Sb 3
    m1 _ q (val
    x) 0 m2 p2 ltac:(lia) Hx eq_refl ltac:(now rewrite Z.add_0_r) ltac:(lia) ltac:(lia) Z0) as (z & _ & C1 & C2 & C3 &
    C4).
  specialize (C4 l' Hl). rewrite Z.add_0_r in C4. apply C4.
  assert (Fs : fine_st c G0 ((bz m2,p2,f,i),ad c f (ivB c i),(i + $1)%B,mv c (ivB c i) ($1)%B)).
  { unfold fine_st. cbn [vs fst snd]. rewrite CV, bz_ok. split; [split; lia|]. split; [exact YJ|].
    pose proof (mv_iv c (ivB c i) (val i) ($1)%B) as Y'. rewrite CV in Y'. specialize (Y' Y).
    rewrite badd_ok, bz_ok in *. split; [lia|exact Y']. }
  assert (J : forall v s i k y z s', 1 <= i -> 0 <= k -> good G0 s -> y = iv C F1 i -> z = iv C F1 (i+3*k) ->
    jump C cs c0 (pg A) v (map vr rs) s i k (fst y) (snd y) (fst z) (snd z) = Some s' ->
    Go lo hi G0 s (Cl lo hi false i (Z.to_nat k)) s').
  { intros v s i1 k y u s' a1 a2 a3 a4 a5 a6. assert (2 * pE' A + 40 <= G0) by lia. pose proof (conj K3 K4).
    eapply (jump_sound C lo hi (pE' A) e' G0) with (y:=y) (z:=u); try eassumption; reflexivity. }
  pose proof (fun a1 a2 a3 a4 a5 => run_ok c lo hi (pE A) (bz e) G0 (map cB cs) (bz c0) (bz (pg A)) rs jf
    D2 a1 a2 a3 a4 a5) as X. rewrite CV, !cB_ok, !bz_ok in X.
  specialize (X H (conj K1 K2) eq_refl ltac:(lia) H22 J _ (pcl A) gs _ Sg Fs R l' B).
  cbn [vs fst snd] in X. rewrite bz_ok in X. apply (X b z); assumption.
Qed.
Theorem check_ok A sp t : XI t -> check A sp t = true -> XD t.
Proof.
  intros I K. unfold check in K. destruct (itn xstep _ t) as [ [ [ [ [ [m v0] v1] j] r] s]|] eqn:E1; [|discriminate].
  apply xiter in E1 as [I1 G1]; [|exact I]. apply G1. clear I G1. destruct I1 as (E0 & E1 & Hm & Hj & Es & Hr).
  destruct (_ <? s)%B eqn:S0; [|discriminate]. rewrite bltb_ok, bz_ok in S0. apply Z.ltb_lt in S0.
  destruct (itn pstep _ _) as [ [ [ [ [ [ [ [ [ [m' v0'] v1'] j'] L] e] lo] hi] s'] g]|] eqn:E2; [|discriminate].
  destruct (rx _ _ _ _ _ _) as [ [m1 x]|] eqn:E3; [|discriminate].
  destruct (rev g) as [|[f i q|] gs] eqn:Eg; try discriminate.
  destruct (mkCon _ _ _ _) as [C|] eqn:E4; [|discriminate]. apply mkCon_ok in E4; [|reflexivity].
  assert (Eg' : rev (map vg g) = map vg (OneB f i q::gs)) by now rewrite <-map_rev, Eg.
  refine (piter _ _ _ E2 _ (map val r) _ _).
  - intros r' (F0 & F1' & Fm & Fj & _ & _ & _ & _ & Fr & l & Er & B) J. subst r'. unfold PJ in J. rewrite Eg' in *.
    apply Forall_app in Fr as [FL Fl].
    apply (rx_ok l Fl) in E3 as (X1 & X2 & X3); try assumption. cbn [map vg segs_ok] in J.
    apply andb_true_iff in J as [_ J].
    specialize (X3 (finish_ok _ _ _ _ _ _ _ _ _ _ _ E4 X2 J K l B)). unfold DT.
    specialize (X3 [] (sm (map val L++l) + val j' - 1) ltac:(constructor)). rewrite app_nil_r in X3. apply X3.
    pose proof (sm_pz (map val L++l) ltac:(pzs)). lia.
  - pose proof (sm_pz (map val r) Hr). unfold PI. vals. rewrite <-Es. change (2^0) with 1.
    do 5 (split; [assumption || lia|]). split; [lia|]. split; [lia|].
    split; [reflexivity|]. split; [exact Hr|]. exists []. split; [now rewrite app_nil_r|reflexivity].
  - reflexivity.
Qed.
(* the first round start, one round before the check begins *)
Lemma check_doomed A sp j r N : 2 <= j -> pz r -> 0 <= N -> let r' := r ++ [N+1] in
  check A sp (1,$1,$3,$(j-1),map bz r',$(sm r'))%B = true -> DM 0 j r N.
Proof.
  intros Hj Hr HN r' K. assert (Er : map val (map bz r') = r') by (rewrite map_map; rewrite <-(map_id r') at 2;
    apply map_ext, bz_ok).
  assert (V0 : V 0 = 0) by reflexivity. apply z_up; try assumption; try lia.
  apply check_ok in K.
  - unfold XD in K. rewrite Er, bz_ok in K. refine (DM_eq _ _ _ _ _ _ _ _ K _ _ _ _); try reflexivity.
    + lia.
    + unfold r'. rewrite sm_app. cbn [fold_right]. lia.
  - unfold XI. rewrite Er, !bz_ok. repeat split; try lia. unfold r'. apply Forall_app. split; [exact Hr|].
    constructor; [lia|constructor].
Qed.
End Final.
#[export] Instance doomed_goal : Goal := {| Shown := Doomed; back := d_next |}.
#[export] Instance doomed_fat : Fat doomed_goal := d_fatal.
