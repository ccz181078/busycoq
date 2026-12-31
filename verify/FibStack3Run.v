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
Ltac inj2 H := apply some_inj in H; apply pair_equal_spec in H as [<- <-].
Export FibStackHalt.TM1.Writer(segB(..), vg, xst, XI, XD, xstep, xiter, pst, PI, PD, push, spare, pstep, piter, itn).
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
End Run.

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
Lemma segs_app g' : forall g, segs_ok (g++g') = segs_ok g && segs_ok g'.
Proof. induction g as [|[f i q|i k q] g IH]; cbn [segs_ok List.app]; rewrite ?IH, ?andb_assoc; reflexivity. Qed.
Definition ofC C := {| bu := cu C; w := Z.to_nat (cP C / 54); d2 := bz (2 * cD C); bt1 := bz (t1 C); bt2 := bz (t2 C);
  bh1 :=
  bz (h1 C); bh2 := bz (h2 C); bs1 := bz (s1 C); bs2 := bz (s2 C); bb1 := bz (b1 C); bb2 := bz (b2 C) |}.
Lemma ofC_ok C : wz (w (ofC C)) = cP C -> cD C = 2^cP C -> cv (ofC C) = C /\ val (d2 (ofC C)) = 2 * 2^wz (w (ofC C)).
Proof. intros W D. unfold cv. rewrite W. unfold ofC. cbn [bu d2 bt1 bt2 bh1 bh2 bs1 bs2 bb1 bb2]. rewrite !bz_ok, <-D.
  destruct C. split; reflexivity. Qed.
(* the smaller of k / 6 and (A - g D) / (18 log 2 - g), from the leading parts and the numbers 2^(2P) / (18 log 2 - g)
  in l *)
Fixpoint len a := match a with BigUint.BigUintNil => O | BigUint.BigUintCons _ a => S (len a) end.
Definition blen x := match x with Bp a => len a | Bn _ => O end.
Lemma len_ok a : BigUint.toZ a < 2^wz (len a).
Proof.
  induction a as [|a0 a IH]; [reflexivity|]. cbn [len BigUint.toZ]. rewrite wz_S, BigUint.mask_spec.
  pose proof (Z.mod_pos_bound (Uint63.to_Z a0) (2^54) ltac:(lia)). lia.
Qed.
Transparent val.
(* a bound for the number of bits *)
Definition bsz x := bz (wz (blen x)).
Lemma bsz_ok x : val x < 2^val (bsz x).
Proof. unfold bsz. rewrite bz_ok. destruct x as [a|a]; [apply len_ok|]. cbn [val blen]. pose proof (BigUint.toZ_ge0 a). change (2^wz 0) with 1.
  lia. Qed.
Opaque val.
Definition jfB (c:CB) (l:list (Z*BZ)) (A k _:BZ) (g:Z) : BZ := let k6 := bdiv6 k in let A := (A - bshl (w c) $g)%B in
  if (bmul $18 (bt2 c) <=? bshl (w c) $g)%B then k6 else match find (fun x => fst x =? g) l with None => ($0)%B | Some
    (_,r) =>
  if (A <=? $0)%B then ($0)%B else let n := S (blen A - w c) in
  let j := bshr (S n) (bshr (w c - 1) A * bshr (w c - n) r)%B in if (j <=? k6)%B then j else k6 end.
Definition ivB c i := ((bb1 c + i * bt1 c)%B, (bb2 c + i * bt2 c)%B).
Lemma ivB_ok c i : vp (ivB c i) = iv (cv c) F1 (val i).
Proof. unfold vp, ivB, iv. cbn [fst snd]. now rewrite !badd_ok, !bmul_ok. Qed.
