(* Long49: words are written from left to right; the head returns as <C10. *)
From Coq Require Import QArith.QArith micromega.Lqa.
From BusyCoq Require Import Individual62 Longitudinal DivModCases.
Require Import String List PeanoNat Wf_nat ZifyNat Lia.
Open Scope list.
Local Unset Lia Cache.

Module Long49.
Definition tm := Eval compute in (TM_from_str "1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---").
Notation hR := (B,<[0;1]).
Notation hL := (C,[1;0]).
Notation h := [(hR,hL)].
Notation bp := [1;0].
Notation bq := [0;1;0].
Notation t := [1;0;1;0].
Notation d0 := [0;1;0;1;0].
Notation d1 := [1;1;0;1;0].
Notation a0 := [0;1;0;0;1;0;1;0].
Notation a1 := [1;1;0;0;1;0;1;0].
Notation u0 := ([1;0;0;1;0;1] *> 0inf).
Notation run k := (sideRLs tm (h^^k)).
Notation seg k j := (segRLs tm (h^^k) (h^^j)).
Open Scope nat.
Definition start := t^^4 *> d1 *> d0^^3 *> u0.
Definition ready r := 0inf {{{ (hL,L) }}} r.

Lemma init: c0 -[tm]->* ready start.
Proof. unfold start, ready. esx. Qed.

Lemma round r r': run 1 (bp *> r) r' -> ready r -[tm]->+ ready r'.
Proof.
  intros H. unfold ready.
  eapply progress_trans; [|exact (sideRLs_1 _ _ _ _ _ H 0inf)]. esx.
Qed.

Ltac small := apply BoundedConfig.segRLs_c_spec with (T:=100); vm_compute; reflexivity.
Lemma by_rounds (Good : side -> Prop):
  Good start ->
  (forall r, Good r -> exists s, run 1 (bp *> r) s /\ Good s) ->
  ~halts tm c0.
Proof.
  intros H K. eapply multistep_nonhalt; [apply init|].
  eapply progress_nonhalt_cond with (P:=Good); [|exact H].
  intros r Hr. destruct (K r Hr) as (s & U & V).
  exists s. split; [apply round|]; assumption.
Qed.

Lemma flows a b k i j p q u v :
  p=k*a+i -> q=k*b+j -> seg i j u v -> seg a b v v -> seg p q u v.
Proof. intros -> ->. apply segRLs_addmul_v2. Qed.
Ltac flow a b k i j :=
  eapply (flows a b k i j); [lia|lia|small|small].

Lemma twice k : seg k (k*2) t t.
Proof. flow 1 2 k 0 0. Qed.

Definition bit (n:nat) := if Nat.even n then S0 else S1.
Local Close Scope nat_scope.
Notation w11 := [1;0;1;1].
Definition dig n := bit n :: [1;0;1;0].
Definition relay n := bit n :: [1;0;0;1;0;1;0].

Lemma bit0 m : bit (m*2) = S0.
Proof. unfold bit. rewrite Nat.even_mul. destruct (Nat.even m); reflexivity. Qed.
Lemma bit1 m : bit (1+m*2) = S1.
Proof. unfold bit. rewrite Nat.even_add, Nat.even_mul. destruct (Nat.even m); reflexivity. Qed.

Lemma bit2 m : bit (1+(1+m*2)) = S0.
Proof. exact (bit0 m). Qed.

Ltac split_digit k :=
  destruct (mod2 k); subst k; unfold dig, relay; rewrite ?bit0, ?bit1, ?bit2.

Open Scope nat.
Lemma digit k : seg k (k/2) d0 (dig k).
Proof. split_digit k; [flow 2 1 a 0 0|flow 2 1 a 1 0]. Qed.
Lemma middle k : seg k (k/2*2) a0 (relay k).
Proof. split_digit k; [flow 2 2 a 0 0|flow 2 2 a 1 0]. Qed.
Lemma first1 k : seg (1+k) (1+k*2) w11 t.
Proof. flow 1 2 k 1 1. Qed.

Lemma put0 : seg 1 2 (bp++d0) (d0++bp).
Proof. small. Qed.
Lemma puta : seg 1 2 (bp++a0) (a0++bp).
Proof. small. Qed.
Lemma putb : seg 1 0 (bp++a1) (t++t++bp).
Proof. small. Qed.
Lemma take1 : seg 2 0 (bq++d1) (d0++bq).
Proof. small. Qed.
Lemma takeb : seg 4 0 (bq++a1) (d0++t++bp).
Proof. small. Qed.

Local Close Scope nat_scope.
(* The two calls are separated by the insertion of 10, not adjacent. *)
Lemma nested x y z :
  run 1 x y -> run 1 (bp *> y) z ->
  run 2 ([0;1;0;0;1;0;0] *> x) (d0 *> z).
Proof.
  intros H K. eapply sideRLseq_S with (r2:=[1;1;0;0;1;0;0] *> x).
  - intro l. esx.
  - econstructor; [|constructor]. intro l.
    eapply evstep_progress_trans; [|eapply progress_trans;
      [exact (sideRLs_1 _ _ _ _ _ H (l <* <[0;1;1;0;1;1;1]))|]].
    + esx.
    + eapply evstep_progress_trans; [|eapply progress_trans;
        [exact (sideRLs_1 _ _ _ _ _ K (l <* <[0;1;1;0;1]))|]]; esx.
Qed.

Open Scope nat.
Notation insP k x := (run k (bp *> x)).
Notation insQ k x := (run k (bq *> x)).
Notation lift := segRLs_sideRLs_concat.

Lemma chain {k j x y z} : run k x y -> run j y z -> run (k+j) x z.
Proof. apply sideRLs_trans_add. Qed.

(* Ten rules. The outer argument is written as its minimum plus k. *)
Lemma PT k x y : insP (k*2) x y -> insP k (t *> x) (t *> y).
Proof. intro H. exact (lift (twice k) H). Qed.

Lemma P1 k x y : insQ (1+k*2) x y -> insP (1+k) (d1 *> x) (t *> y).
Proof. intro H. exact (lift (first1 k) H). Qed.

Lemma P0 k x y z : run 2 x y -> insP (k/2) y z ->
  insP (1+k) (d0 *> x) (dig k *> z).
Proof. intros H K. exact (chain (lift put0 H) (lift (digit k) K)). Qed.

Lemma Pa k x y z : run 2 x y -> insP (k/2*2) y z ->
  insP (1+k) (a0 *> x) (relay k *> z).
Proof. intros H K. exact (chain (lift puta H) (lift (middle k) K)). Qed.

Lemma Pb k x y : insP (k*2*2) x y -> insP (1+k) (a1 *> x) (t *> t *> y).
Proof.
  intro H. exact (chain (lift putb (sideRLseq_O tm x))
    (lift (twice k) (lift (twice (k*2)) H))).
Qed.

Lemma QT k x y : insP (k/2) x y -> insQ k (t *> x) (dig k *> y).
Proof. intro H. exact (lift (digit k) H). Qed.

Lemma Q1 k x y : insQ (k/2) x y -> insQ (2+k) (d1 *> x) (dig k *> y).
Proof. intro H. exact (chain (lift take1 (sideRLseq_O tm x)) (lift (digit k) H)). Qed.

Lemma Q0 k x y : run (k/2*2) x y -> insQ k (d0 *> x) (relay k *> y).
Proof. intro H. exact (lift (middle k) H). Qed.

Lemma Qa k x y z : run 2 x y -> insP (2+k/2*2) y z ->
  insQ (2+k) (a0 *> x) (dig k *> t *> z).
Proof.
  intros H K. rewrite lpow_add in K.
  destruct (sideRLs_split K) as (w & K1 & K2).
  exact (chain (nested _ _ _ (lift (twice 1) H) (PT 1 _ _ K1))
    (lift (digit k) (lift (twice (k/2)) K2))).
Qed.

Lemma Qb k x y : insP (k/2*2) x y -> insQ (4+k) (a1 *> x) (dig k *> t *> y).
Proof.
  intro H. exact (chain (lift takeb (sideRLseq_O tm x))
    (lift (digit k) (lift (twice (k/2)) H))).
Qed.

Local Close Scope nat_scope.
Notation x3 := ([1] *> 0inf).
Notation x4 := ([0;1;0;1] *> 0inf).
Notation x5 := ([1;1;0;1] *> 0inf).
Notation o1 := ([1;1] *> 0inf).
Notation o2 := ([0;1;0;0;1] *> 0inf).
Notation o3 := ([1;1;0;0;1] *> 0inf).
Open Scope nat.

Ltac edge :=
  eapply sideRLs_c_spec with (T:=200);
  [vm_compute; reflexivity|st; reflexivity].

Fixpoint cap i :=
  match i with O => u0 | S j => bp *> d0 *> d0 *> cap j end.
Lemma cap_inc i : run 1 (cap i) (d0 *> cap i).
Proof.
  induction i as [|i IH].
  - cbn [cap]. edge.
  - exact (lift put0 (lift (digit 2) IH)).
Qed.

(* A at level 0 starts at 3, R_i at level i+1 starts at 1. *)
Inductive Num : nat -> nat -> side -> Prop :=
| NA3 : Num 0 3 x3
| NA4 : Num 0 4 x4
| NA5 : Num 0 5 x5
| NU i : Num (S i) 1 (cap i)
| NE i n x : Num i n x -> Num i (n*2) (d0 *> x)
| NO i n x : Num i n x -> Num i (1+n*2) (d1 *> x).

Lemma num_one i n x : Num i n x -> exists y, run 1 x y /\ Num i (1+n) y.
Proof.
  intro H. induction H.
  - exists x4. split; [edge|constructor].
  - exists x5. split; [edge|constructor].
  - exists (d0 *> x3). split; [edge|exact (NE _ _ _ NA3)].
  - exists (d0 *> cap i). split; [apply cap_inc|exact (NE _ _ _ (NU i))].
  - exists (d1 *> x). split; [exact (lift (digit 1) (sideRLseq_O tm x))|now apply NO].
  - destruct IHNum as (y & K & V).
    exists (d0 *> y). split; [|exact (NE _ _ _ V)].
    eapply lift; [|exact K]. small.
Qed.
Lemma num_add i n x k : Num i n x -> exists y, run k x y /\ Num i (k+n) y.
Proof.
  intro H. induction k.
  - exists x. split; [constructor|assumption].
  - destruct IHk as (u & I & J), (num_one _ _ _ J) as (v & K & M).
    exists v. split; [eapply sideRLs_trans_S; eassumption|exact M].
Qed.

Definition last3 i := match i with O => x3 | S j => d1 *> cap j end.
Definition last4 i := match i with O => x4 | S j => d0 *> d0 *> cap j end.
Definition last5 i := match i with O => x5 | S j => d1 *> d0 *> cap j end.

Lemma dig1 k : seg k ((1+k)/2) d1 (dig (1+k)).
Proof. split_digit k; [flow 2 1 a 0 0|flow 2 1 a 1 1]. Qed.
Lemma mid1 k : seg k ((1+k)/2*2) a1 (relay (1+k)).
Proof. split_digit k; [flow 2 2 a 0 0|flow 2 2 a 1 2]. Qed.

Lemma firstX i : insP 1 (d0 *> last3 i) (d0 *> bp *> last5 i).
Proof.
  apply (P0 0 _ (last5 i)); [|constructor].
  destruct i as [|i]; [cbn [last3 last5]; edge|].
  exact (lift (dig1 2) (cap_inc i)).
Qed.

(* At a pure end only 1..5 need inspection; the other values have a
   leading binary digit, determined even when Num has several levels. *)
Definition bottom i n (x:side) :=
  match n with
  | O => False
  | 1 => match i with O => False | S j => x = cap j end
  | 2 => match i with O => False | S j => x = d0 *> cap j end
  | 3 => x = last3 i
  | 4 => x = last4 i
  | 5 => x = last5 i
  | _ => True
  end.
Lemma below6 i n x : Num i n x -> bottom i n x.
Proof.
  intro H. induction H; try reflexivity;
    destruct n as [|[|[|n]]], i; cbn in *; subst; auto; contradiction.
Qed.
Lemma even_tail i m x : 3<=m -> Num i (m*2) x ->
  exists u, x=d0 *> u /\ Num i m u.
Proof.
  intros H N. inversion N; subst; try lia.
  eexists. split; [reflexivity|]. replace m with n by lia. assumption.
Qed.
Lemma odd_tail i m x : 3<=m -> Num i (1+m*2) x ->
  exists u, x=d1 *> u /\ Num i m u.
Proof.
  intros H N. inversion N; subst; try lia.
  eexists. split; [reflexivity|]. replace m with n by lia. assumption.
Qed.

Lemma last3_num i : Num i 3 (last3 i).
Proof. destruct i; [exact NA3|exact (NO _ _ _ (NU i))]. Qed.
Lemma last4_num i : Num i 4 (last4 i).
Proof. destruct i; [exact NA4|exact (NE _ _ _ (NE _ _ _ (NU i)))]. Qed.
Lemma last5_num i : Num i 5 (last5 i).
Proof. destruct i; [exact NA5|exact (NO _ _ _ (NE _ _ _ (NU i)))]. Qed.

Lemma Bcap i : bp *> cap i = t *> last4 i.
Proof. destruct i; reflexivity. Qed.
Lemma Ccap i : bq *> cap i = d0 *> last4 i.
Proof. destruct i; reflexivity. Qed.

Definition qbudget i n p :=
  (n=3 -> i=0 \/ 2<=p) /\ (n=4 -> 2<=p) /\
  (n=5 -> 4<=p) /\ (6<=n -> n*2<=p+8).

(* m = n-4. The strict inequality is stable under P0, including rounding.
   At 3 times a power of two, shifted ends require one more visit. *)
Definition need i := match i with O => 2 | S _ => 3 end.
Definition pbudget i m p :=
  3*m < 5*(p+2) /\ forall j, m=3*2^j -> need i * 2^j <= 1+p.

Lemma p_half i a k : pbudget i (a*2) (1+k) -> pbudget i a (k/2).
Proof.
  intros (H & G). split; [lia|].
  intros j J. specialize (G (S j)). cbn [Nat.pow] in G.
  rewrite (Nat.mul_assoc (need i) 2), (Nat.mul_comm (need i) 2), <-Nat.mul_assoc in G. lia.
Qed.

Lemma p_to_q i a p : 1<=a -> pbudget i (1+a*2) p ->
  1<=p /\ qbudget i (2+a) (1+(p-1)*2).
Proof.
  intros L (H & G). specialize (G 0). destruct i; cbn [need Nat.pow] in G;
    unfold qbudget; lia.
Qed.

(* Costs are local to the cut. After the first deleted relay the old
   suffix has four times the allowance; pending calls do not. From then
   on the output pays 5/4 even when there is no remaining relay. *)
Module Cost.
Local Open Scope Q_scope.
Notation rat := QArith_base.Q.

Definition P (late : bool) (p q x y : rat) :=
  if late then
    8*y <= 56*p + 4*x + 7*q + 22 /\
    (0<q -> 8*y <= 56*p + 4*x + 7*q + 10)
  else
    (8*y <= 56*p + 24 \/ 8*y <= 56*p + x) /\
    8*y <= 56*p + x + 21.
Definition C (late : bool) (p q x y : rat) :=
  if late then 8*y <= 56*p + 16*x + 28*q + 88
  else 8*y <= 56*p + 4*x + 28*q + 78.

Lemma top x y : x<=32 -> P false 4 0 x y -> y<=32.
Proof. intros X [[H|H] _]; lra. Qed.

End Cost.

(* A single witness controls the physical suffix, its parsing and both
   prices. Height counts the preceding T's minus the preceding D's. *)
Module Layout.
Local Open Scope Q_scope.
Notation rat := QArith_base.Q.
Definition cast (n:nat) := inject_Z (Z.of_nat n).
Definition bump n : rat := if Nat.even n then 0 else 7.
Definition extra (has:bool) : rat := if has then 0 else 5#4.
Notation priceV := (118#8). (* 59/4, convertible to N0 followed by a 3 *)
Inductive Prev := PD | PN | T1 | T2.
Definition afterT u := match u with T1 | T2 => true | _ => false end.
Definition pushT u := if afterT u then T2 else T1.
Definition legal u i := afterT u = true -> Nat.even i = false.
Definition bound (seen:bool) (h:Z) := seen=true -> (1<=h)%Z.
Definition tbound (seen:bool) u (h:Z) :=
  seen=true -> (1<=h)%Z /\ (afterT u=true -> (3<=h)%Z).

Inductive Fit : bool -> Prev -> Z -> side -> bool -> rat -> Prop :=
| FT s u h x b a :
    tbound s u h -> Fit s (pushT u) (h+1)%Z x b a ->
    Fit s u h (t *> x) b (a*(1#2))
| FD s u h i x b a :
    legal u i -> Fit s PD (h-1)%Z x b a ->
    Fit s u h (dig i *> x) b (4+bump i+2*a)
| FN s u h i x b a :
    legal u i -> bound s h -> Fit true PN h x b a ->
    Fit s u h (relay i *> x) true ((21#2)+bump i+a+extra b)
| FU s u h : Fit s u h u0 false 3
| F3 s u h i : Fit s u h (last3 i) false 3
| F4 s u h i : (i=0%nat \/ afterT u=false) ->
    Fit s u h (last4 i) false 3
| F5 s u h i : Fit s u h (last5 i) false
    (match i with O => 3 | S _ => 6 end)
| FX s h i : (0<=h)%Z -> Fit s PD h (bp *> last5 i) false 3
| FY s h i : (1<=h)%Z -> Fit s PD h (bp *> d0 *> last3 i) false 3
| FO1 s u h : (2<=h)%Z -> Fit s u h o1 false 3
| FO2 s h : (2<=h)%Z -> Fit s PD h o2 false 3
| FO3 s u h : (2<=h)%Z -> Fit s u h o3 false 3
| FV s u h i : (1<=h)%Z -> Fit s u h (a1 *> cap i) true priceV
| Foff s u h i k x :
    afterT u=true -> (i=0%nat \/ u=T2) ->
    (s=true -> h=2%Z -> k=0%nat) ->
    Num i (6+k*2) x -> Fit s u h x false (7*cast (2+k*2)).

Definition Good r :=
  exists x b a, r=t *> t *> x /\ Fit false T2 2 x b a /\ a<=32.

Lemma start_good : Good start.
Proof.
  exists (t^^2 *> d1 *> d0^^3 *> u0), false. eexists.
  split; [reflexivity|]. split.
  - apply FT; [discriminate|]. apply FT; [discriminate|].
    apply (FD _ _ _ 1); [now intro|].
    do 3 (apply (FD _ _ _ 0); [discriminate|]).
    apply FU.
  - vm_compute. discriminate.
Qed.

Lemma cast_pos n : 0<=cast n.
Proof. unfold cast, Qle; cbn. lia. Qed.
Lemma cast_plus a b : cast (a+b) == cast a + cast b.
Proof. unfold cast. rewrite Nat2Z.inj_add, inject_Z_plus. reflexivity. Qed.
Lemma cast_twice a : cast (a*2) == 2*cast a.
Proof.
  replace (a*2)%nat with (a+a)%nat by lia. rewrite cast_plus. lra.
Qed.
Lemma bump_pos n : 0<=bump n.
Proof. unfold bump. destruct (Nat.even n); lra. Qed.
Lemma extra_bounds b : 0<=extra b<= (5#4).
Proof. destruct b; cbn [extra]; split; lra. Qed.

Lemma positive s u h x b a : Fit s u h x b a -> 0<a.
Proof.
  intro H. induction H; try lra.
  - pose proof (bump_pos i); lra.
  - pose proof (bump_pos i). destruct (extra_bounds b); lra.
  - destruct i; lra.
  - rewrite cast_plus. change (cast 2) with 2. pose proof (cast_pos (k*2)); lra.
Qed.

(* Simultaneous linear bounds avoid computing the highest nonzero bit. *)
Definition plain i n a :=
  a <= 7*cast n-18 /\
  ((4<=n)%nat -> a <= 7*cast n-25) /\
  ((5<=n)%nat -> i=0%nat -> a <= 7*cast n-32) /\
  ((6<=n)%nat -> a <= 7*cast n-32) /\
  ((8<=n)%nat -> a <= 7*cast n-46).
Definition fits_after u i n :=
  afterT u=true -> Nat.even n=false \/ (i=0%nat /\ n=4%nat).

Lemma plain_digit i n a : (3<=n)%nat -> plain i n a ->
  plain i (n*2) (4+2*a) /\ plain i (1+n*2) (11+2*a).
Proof.
  intros H (M & K & _).
  unfold plain. rewrite cast_plus, cast_twice. change (cast 1) with 1.
  split; repeat split; intros; try lra; specialize (K ltac:(lia)); lra.
Qed.

Lemma plain_fit i n x s u h :
  (3<=n)%nat -> Num i n x -> fits_after u i n ->
  exists a, Fit s u h x false a /\ plain i n a.
Proof.
  revert x u h. induction n using lt_wf_ind. intros x u h L N A.
  destruct (Nat.le_gt_cases n 5).
  - apply below6 in N.
    assert (n=3%nat \/ n=4%nat \/ n=5%nat) as [-> | [-> | ->]] by lia;
      cbn [bottom] in N; subst x.
    + exists 3. split; [apply F3|]. unfold plain. change (cast 3) with 3.
      repeat split; intros; first [lia|lra].
    + exists 3. split.
      * apply F4. destruct (afterT u) eqn:J; [|now right].
        destruct (A J) as [K|[K _]]; [discriminate|auto].
      * unfold plain. change (cast 4) with 4. repeat split; intros; first [lia|lra].
    + eexists. split; [apply F5|]. unfold plain. change (cast 5) with 5.
      destruct i; repeat split; intros; first [lia|lra].
  - destruct (mod2 n); subst n.
    + destruct (even_tail i a x ltac:(lia) N) as (r & -> & V).
      destruct (H a ltac:(lia) r PD (h-1)%Z ltac:(lia) V ltac:(discriminate)) as (b & J & K).
      exists (4+2*b). split.
      * apply (FD _ _ _ 0); [|exact J]. intro T. destruct (A T) as [M|[_ M]]; [|lia].
        rewrite Nat.even_mul in M. destruct (Nat.even a); discriminate.
      * exact (proj1 (plain_digit i a b ltac:(lia) K)).
    + destruct (odd_tail i a x ltac:(lia) N) as (r & -> & V).
      destruct (H a ltac:(lia) r PD (h-1)%Z ltac:(lia) V ltac:(discriminate)) as (b & J & K).
      exists (11+2*b). split.
      * apply (FD _ _ _ 1); [now intro|exact J].
      * exact (proj2 (plain_digit i a b ltac:(lia) K)).
Qed.

Definition room (h:Z) a := (-1<=h)%Z /\ a <= 4*cast (2^Z.to_nat (h+1)).
Lemma room_T h a : room h (a*(1#2)) -> room (h+1) a.
Proof.
  intros (L & H). unfold room. split; [lia|].
  rewrite (Z2Nat.inj_add (h+1) 1) by lia.
  change (Z.to_nat 1) with 1%nat. rewrite Nat.pow_add_r, cast_twice. lra.
Qed.
Lemma room_D h i a : 0<a -> room h (4+bump i+2*a) -> room (h-1) a.
Proof.
  intros A (L & H). pose proof (bump_pos i).
  assert (0<=h)%Z.
  { destruct (Z.eq_dec h (-1)) as [-> |]; [change (cast (2^Z.to_nat (-1+1))) with 1 in H; lra|lia]. }
  unfold room. split; [lia|]. replace (h-1+1)%Z with h by lia.
  rewrite Z2Nat.inj_add in H by lia. change (Z.to_nat 1) with 1%nat in H.
  rewrite Nat.pow_add_r, cast_twice in H. lra.
Qed.
Lemma room_N h i a b :
  room h ((21#2)+bump i+a+extra b) -> room h a.
Proof.
  intros (L & H). pose proof (bump_pos i). destruct (extra_bounds b).
  split; [assumption|lra].
Qed.

Lemma carry k : bump k + 7*(2*cast (k/2)) == 7*cast k.
Proof.
  unfold bump. destruct (mod2 k); subst k.
  - rewrite Nat.even_mul. replace (a*2/2)%nat with a by lia.
    rewrite cast_twice. change (Nat.even 2) with true. rewrite Bool.orb_true_r. lra.
  - rewrite Nat.even_add, Nat.even_mul. replace ((1+a*2)/2)%nat with a by lia.
    change (Nat.even 2) with true. rewrite Bool.orb_true_r.
    rewrite cast_plus, cast_twice. change (cast 1) with 1.
    change (Bool.eqb (Nat.even 1) true) with false. cbn iota. lra.
Qed.

Lemma pure_U n x s u h : Num 1 n x -> (afterT u=true -> Nat.even n=false) ->
  exists a, Fit s u h x false a /\ a<=7*cast n-4.
Proof.
  intro N. remember 1%nat as i. revert u h Heqi.
  induction N; intros u h J H; try discriminate.
  - injection J as J. subst. exists 3. split; [apply FU|change (cast 1) with 1; lra].
  - destruct (IHN PD (h-1)%Z J ltac:(discriminate)) as (a & I & K).
    exists (4+2*a). split.
    + apply (FD _ _ _ 0); [|exact I]. intro W. specialize (H W).
      rewrite Nat.even_mul in H. destruct (Nat.even n); discriminate.
    + rewrite cast_twice; lra.
  - destruct (IHN PD (h-1)%Z J ltac:(discriminate)) as (a & I & K).
    exists (11+2*a). split; [apply (FD _ _ _ 1); [now intro|exact I]|].
    rewrite cast_plus, cast_twice. change (cast 1) with 1; lra.
Qed.

(* Ordinary visits on the suffix after absorption. b=true records a
   relay that must still be present, to transfer the last-relay fee. *)
Definition Add s v g k x (b:bool) a :=
  exists y c z, run k x y /\ Fit s v g y c z /\ (b=true -> c=true) /\
    z<=a+7*cast k.
Definition wide u v (g:Z) k :=
  afterT u = afterT v /\ (u=T2 -> v=T2) /\
  (u=PD -> v=PD \/ (2<=k)%nat) /\ (v=PD \/ Nat.even k=true \/ (v=PN /\ (2<=k)%nat)) /\
  (2<=g)%Z /\ (afterT v=true -> (3<=g)%Z).

Definition adj i k := if Nat.even i then k else (1+k)%nat.
Lemma adj_digit i k : seg k (adj i k/2) (dig i) (dig (adj i k)).
Proof.
  unfold adj, dig, bit at 1. destruct (Nat.even i); [apply digit|apply dig1].
Qed.
Lemma adj_relay i k : seg k (adj i k/2*2) (relay i) (relay (adj i k)).
Proof.
  unfold adj, relay, bit at 1. destruct (Nat.even i); [apply middle|apply mid1].
Qed.
Lemma adj_cost i k :
  bump (adj i k)+7*(2*cast (adj i k/2)) == bump i+7*cast k.
Proof.
  rewrite carry. unfold adj, bump. destruct (Nat.even i); [lra|].
  rewrite cast_plus. change (cast 1) with 1. lra.
Qed.
Lemma adj_legal u v g k i : wide u v g k -> legal u i -> legal v (adj i k).
Proof.
  intros (J & _ & _ & [-> | [E|[-> _]]] & _) L H; [discriminate| |discriminate].
  unfold adj. rewrite L by congruence. rewrite Nat.even_add, E. reflexivity.
Qed.

Lemma add_D s u v g i k x b a :
  wide u v g k -> legal u i ->
  Add s PD (g-1) (adj i k/2) x b a ->
  Add s v g k (dig i *> x) b (4+bump i+2*a).
Proof.
  intros W L (y & c & z & H & I & B & Z).
  do 3 eexists. split; [exact (lift (adj_digit i k) H)|].
  split; [exact (FD _ _ _ _ _ _ _ (adj_legal _ _ _ _ _ W L) I)|].
  split; [exact B|pose proof (adj_cost i k); lra].
Qed.

Lemma add_N s u v g i k x b a :
  wide u v g k -> legal u i ->
  Add true PN g (adj i k/2*2) x b a ->
  Add s v g k (relay i *> x) true ((21#2)+bump i+a+extra b).
Proof.
  intros W L (y & c & z & H & I & B & Z).
  assert (J:bound s g) by (unfold wide in W; intros _; lia).
  do 3 eexists. split; [exact (lift (adj_relay i k) H)|].
  split; [exact (FN _ _ _ _ _ _ _ (adj_legal _ _ _ _ _ W L) J I)|].
  split; [auto|]. rewrite cast_twice in Z. pose proof (adj_cost i k).
  assert (extra c<=extra b) by (destruct b, c; cbn [extra]; first [lra|congruence]).
  lra.
Qed.

Lemma wide_even u v g k : wide u v g k -> afterT v=true -> Nat.even k=true.
Proof. intros (_ & _ & _ & [-> | [E|[-> _]]] & _) T; congruence || discriminate. Qed.

Lemma add_T s v g k x b a : tbound s v g ->
  Add s (pushT v) (g+1) (k*2) x b a -> Add s v g k (t *> x) b (a*(1#2)).
Proof.
  intros L (y & c & z & H & I & B & Z).
  do 3 eexists. split; [exact (lift (twice k) H)|].
  split; [eapply FT; [exact L|exact I]|].
  split; [exact B|rewrite cast_twice in Z; lra].
Qed.

Lemma add_U s u v g k : wide u v g k -> Add s v g k u0 false 3.
Proof.
  intro W. destruct (num_add _ _ _ k (NU 0)) as (y & I & K).
  destruct (pure_U _ _ s v g K) as (a & F & H).
  - intro J. rewrite Nat.even_add, (wide_even _ _ _ _ W J). reflexivity.
  - exists y, false, a. repeat split; auto.
    rewrite cast_plus in H. change (cast 1) with 1 in H. lra.
Qed.

Lemma add_odd s u v g k i n x a :
  wide u v g k -> Num i n x -> Nat.even n=false ->
  (n=3%nat /\ 3<=a \/ n=5%nat /\ (i=0%nat \/ (0<k)%nat) /\ 3<=a) ->
  Add s v g k x false a.
Proof.
  intros W N O J. destruct (num_add _ _ _ k N) as (y & I & K).
  destruct (plain_fit i (k+n) y s v g ltac:(lia) K) as (r & F & H).
  - intro T. left. rewrite Nat.even_add, O, (wide_even _ _ _ _ W T). reflexivity.
  - exists y, false, r. split; [exact I|]. split; [exact F|]. split; [discriminate|].
    unfold plain in H. rewrite cast_plus in H. destruct H as (M & _ & P & C & _).
    destruct J as [[-> A]|[-> [[E|E] A]]].
    + change (cast 3) with 3 in M. lra.
    + specialize (P ltac:(lia) E). change (cast 5) with 5 in P. lra.
    + specialize (C ltac:(lia)). change (cast 5) with 5 in C. lra.
Qed.

Lemma add_5 s u v g k i :
  wide u v g k -> Add s v g k (last5 i) false (match i with O => 3 | S _ => 6 end).
Proof.
  intro W. destruct k.
  - do 3 eexists. split; [constructor|]. split; [apply F5|].
    split; [discriminate|change (cast 0) with 0; lra].
  - eapply add_odd; [exact W|apply last5_num|reflexivity|].
    right. split; [reflexivity|]. split; [right; lia|destruct i; lra].
Qed.

Lemma add_off s u v g k i m x : wide u v g k -> afterT u=true ->
  (i=0%nat \/ u=T2) -> Num i (6+m*2) x ->
  Add s v g k x false (7*cast (2+m*2)).
Proof.
  intros W T J N. destruct W as (E & K & _ & L & _ & G). rewrite E in T.
  assert (F:Nat.even k=true) by (destruct L as [-> | [E'|[-> _]]]; auto; discriminate).
  apply Nat.even_spec in F. destruct F as [r ->].
  destruct (num_add _ _ _ (2*r) N) as (y & I & U).
  replace (2*r+(6+m*2))%nat with (6+(m+r)*2)%nat in U by lia.
  exists y, false, (7*cast (2+(m+r)*2)).
  split; [exact I|]. split; [apply (Foff _ _ _ i (m+r)); auto; [tauto|specialize (G T); lia]|].
  split; [discriminate|]. rewrite (Nat.mul_comm 2 r).
  repeat rewrite cast_plus, ?cast_twice. lra.
Qed.

Lemma add_4 s u v g k i : wide u v g k -> (i=0%nat \/ afterT u=false) ->
  Add s v g k (last4 i) false 3.
Proof.
  intros W J. destruct (num_add _ _ _ k (last4_num i)) as (y & I & N).
  destruct (afterT v) eqn:T.
  - pose proof (wide_even _ _ _ _ W T) as E. apply Nat.even_spec in E.
    destruct E as [[|r] ->].
    + do 3 eexists. split; [constructor|]. split.
      * apply F4. destruct W as [H _]. intuition congruence.
      * split; [discriminate|vm_compute; discriminate].
    + replace (2*S r+4)%nat with (6+r*2)%nat in N by lia.
      exists y, false, (7*cast (2+r*2)). split; [exact I|]. split.
      * destruct W as (H & _ & _ & _ & _ & G).
        apply (Foff _ _ _ i r); [assumption|intuition congruence|specialize (G T); lia|exact N].
      * split; [discriminate|replace (2*S r)%nat with (2+r*2)%nat by lia; lra].
  - destruct (plain_fit i (k+4) y s v g ltac:(lia) N ltac:(intro; congruence)) as (a & F & _ & H & _).
    exists y, false, a. split; [exact I|]. split; [exact F|].
    split; [discriminate|]. specialize (H ltac:(lia)).
    rewrite cast_plus in H. change (cast 4) with 4 in H. lra.
Qed.

Lemma add_V s u v g k i : wide u v g k ->
  Add s v g k (a1 *> cap i) true priceV.
Proof.
  intro W. pose proof (adj_legal _ _ _ _ 1 W ltac:(now intro)) as L.
  destruct W as (_ & _ & _ & _ & G & _).
  destruct k as [|k].
  - do 3 eexists. split; [constructor|]. split; [apply FV; lia|].
    split; [auto|vm_compute; discriminate].
  - set (n:=(1+S k)%nat) in *.
    destruct (num_add _ _ _ (n/2*2) (NU i)) as (y & H & N).
    destruct (plain_fit (S i) (n/2*2+1) y true PN g ltac:(unfold n; lia) N
      ltac:(discriminate)) as (a & I & K & _).
    do 3 eexists. split; [exact (lift (mid1 (S k)) H)|].
    split; [apply FN; [exact L|intro; lia|exact I]|].
    split; [auto|]. cbn [extra]. pose proof (carry n) as C.
    rewrite cast_plus, cast_twice in K. unfold n in *. rewrite cast_plus in C.
    change (cast 1) with 1 in K,C. lra.
Qed.

Lemma add_refl s v g x b a : Fit s v g x b a -> Add s v g 0 x b a.
Proof.
  intro H. exists x,b,a. split; [constructor|]. split; [exact H|].
  split; [auto|change (cast 0) with 0; lra].
Qed.
Lemma add_head s v g x y k a a' : run 1 x y -> a'<=a+7 ->
  Add s v g k y false a' -> Add s v g (S k) x false a.
Proof.
  intros R D (z & c & d & H & I & _ & K).
  exists z,c,d. split; [exact (chain R H)|]. split; [exact I|]. split; [discriminate|].
  change (S k) with (1+k)%nat. rewrite cast_plus. change (cast 1) with 1. lra.
Qed.
Lemma add_O3 s v g k : (3<=g)%Z -> (afterT v=true -> Nat.even k=true) ->
  Add s v g k o3 false 3.
Proof.
  intros G J. destruct k as [|k]; [apply add_refl, FO3; lia|].
  eapply (add_head _ _ _ _ (d0 *> t *> x4) _ _ (4+bump 0+2*(3*(1#2)))).
  - edge.
  - change (bump 0) with 0. lra.
  - assert (L:legal v k).
    { intro V. specialize (J V). change (S k) with (1+k)%nat in J.
      rewrite Nat.even_add in J. destruct (Nat.even k); [discriminate|reflexivity]. }
    assert (W:wide T1 T1 g (k/2*2)).
    { unfold wide. repeat split; try discriminate; auto; try lia.
      right; left. rewrite Nat.even_mul. destruct (Nat.even (k/2)); reflexivity. }
    destruct (add_4 s _ _ _ _ 0 W (or_introl eq_refl)) as (y & c & z & H & I & _ & K).
    do 3 eexists. split; [exact (lift (digit k) (lift (twice (k/2)) H))|].
    split; [apply FD; [exact L|apply FT; [unfold tbound; cbn; intuition lia|]]|].
    + replace (g-1+1)%Z with g by lia. exact I.
    + split; [discriminate|]. rewrite cast_twice in K.
      change (bump 0) with 0. pose proof (carry k); lra.
Qed.

Lemma add_O2 s v g k : (3<=g)%Z -> afterT v=false -> (v=PD \/ (2<=k)%nat) ->
  Add s v g k o2 false 3.
Proof.
  intros G T J. destruct k as [|k].
  - destruct J as [-> |]; [apply add_refl, FO2; lia|lia].
  - eapply (add_head _ _ _ _ o3 _ _ 3); [edge|lra|].
    apply add_O3; [lia|congruence].
Qed.

Lemma add_O1 s v g k : (3<=g)%Z -> (v=PD \/ Nat.even k=true \/ (v=PN /\ (2<=k)%nat)) ->
  Add s v g k o1 false 3.
Proof.
  intros G J. destruct k as [|[|k]].
  - apply add_refl, FO1; lia.
  - destruct J as [-> | [J|[_ J]]]; [|discriminate|lia].
    eapply (add_head _ _ _ _ o2 _ _ 3); [edge|lra|apply add_refl, FO2; lia].
  - eapply (add_head _ _ _ _ o2 _ _ 3); [edge|lra|].
    eapply (add_head _ _ _ _ o3 _ _ 3); [edge|lra|].
    apply add_O3; [lia|]. destruct J as [-> |[H|[-> _]]]; [discriminate|exact (fun _ => H)|discriminate].
Qed.

Lemma wide_T u v g k : wide u v g k ->
  wide (pushT u) (pushT v) (g+1) (k*2).
Proof.
  intros (E & _ & _ & _ & G & _). unfold pushT, wide. rewrite E.
  assert (J:Nat.even (k*2)=true) by (rewrite Nat.even_mul; destruct (Nat.even k); reflexivity).
  destruct (afterT v); intuition (congruence || lia).
Qed.

Lemma add_X s v g k i : (2<=g)%Z -> afterT v=false -> (v=PD \/ (2<=k)%nat) ->
  Add s v g k (bp *> last5 i) false 3.
Proof.
  intros G A J. destruct k as [|k].
  - destruct J as [-> |]; [apply add_refl, FX; lia|lia].
  - assert (W:tbound s v g) by (intro; split; [lia|congruence]).
    destruct i as [|i].
    + eapply (add_head _ _ _ _ (t *> o1) _ _ (3*(1#2))); [cbn [last5]; edge|lra|].
      apply (add_T _ _ _ _ _ _ _ W). apply add_O1; [lia|].
      right; left. rewrite Nat.even_mul; destruct (Nat.even k); reflexivity.
    + eapply (add_head _ _ _ _ (t *> a1 *> cap i) _ _ (priceV*(1#2))).
      * apply (P1 0). apply Q0. constructor.
      * lra.
      * apply (add_T _ _ _ _ _ _ _ W).
        assert (J':wide T1 (pushT v) (g+1) (k*2)).
        { unfold pushT, wide. rewrite A. repeat split; try discriminate; auto; try lia.
          right; left; rewrite Nat.even_mul; destruct (Nat.even k); reflexivity. }
        destruct (add_V s _ _ _ _ i J') as (y & b & z & R & F & _ & K).
        exists y,b,z. repeat split; auto; discriminate.
Qed.

Lemma add_Y s v g k i : (3<=g)%Z -> afterT v=false -> (v=PD \/ (2<=k)%nat) ->
  Add s v g k (bp *> d0 *> last3 i) false 3.
Proof.
  intros G A J. destruct k as [|k].
  - destruct J as [-> |]; [apply add_refl, FY; lia|lia].
  - eapply (add_head _ _ _ _ _ _ _ 10); [apply firstX|lra|].
    destruct (add_X s PD (g-1) (k/2) i ltac:(lia) eq_refl (or_introl eq_refl))
      as (y & c & z & R & I & _ & K).
    do 3 eexists. split; [exact (lift (digit k) R)|].
    split; [apply FD; [intro; congruence|exact I]|].
    split; [discriminate|pose proof (carry k); lra].
Qed.

Theorem after_absorption s u h x b a : Fit s u h x b a -> room h a ->
  forall s' v g k, (h+3<=g)%Z -> wide u v g k -> Add s' v g k x b a.
Proof.
  intro F. induction F; intros R s' v g k' G W.
  - apply add_T.
    + destruct W as (_ & _ & _ & _ & U & V). intro; split; [lia|exact V].
    + apply IHF; [apply room_T, R|lia|now apply wide_T].
  - apply (add_D _ _ _ _ _ _ _ _ _ W H).
    pose proof (room_D h i a (positive _ _ _ _ _ _ F) R) as J.
    apply IHF; [exact J|lia|]. destruct J as (L & _). unfold wide.
    repeat split; try discriminate; auto; try lia.
  - apply (add_N _ _ _ _ _ _ _ _ _ W H).
    pose proof (room_N h i a b R) as J.
    apply IHF; [exact J|lia|]. destruct J as (L & _). unfold wide.
    repeat split; try discriminate; auto; try lia.
    right; left. rewrite Nat.even_mul. destruct (Nat.even (adj i k'/2)); reflexivity.
  - exact (add_U _ _ _ _ _ W).
  - eapply add_odd; [exact W|apply last3_num|reflexivity|left; split; [reflexivity|lra]].
  - eapply add_4; eassumption.
  - eapply add_5; exact W.
  - destruct W as (E & _ & D & _). apply add_X; [lia|symmetry; exact E|auto].
  - destruct W as (E & _ & D & _). apply add_Y; [lia|symmetry; exact E|auto].
  - apply add_O1; [lia|]. destruct W as (_ & _ & _ & K & _); exact K.
  - destruct W as (E & _ & D & _). apply add_O2; [lia|symmetry; exact E|auto].
  - apply add_O3; [lia|exact (wide_even _ _ _ _ W)].
  - eapply add_V; exact W.
  - eapply add_off; eassumption.
Qed.

(* A cut first settles q old visits, then inserts the request word.
   The price and the parsing constraints refer to the same result y. *)
Definition amount (late b:bool) z := if late then z+extra b else z.
Definition Act (take late:bool) v g p q x a :=
  exists r y b z, run q x r /\ run p ((if take then bq else bp) *> r) y /\
    Fit late v g y b z /\
    (if take then Cost.C else Cost.P) late (cast p) (cast q) a (amount late b z).
Lemma split_run i j x y : run (i+j) x y -> exists u, run i x u /\ run j u y.
Proof. rewrite lpow_add. apply sideRLs_split. Qed.

Lemma absorb late v g s h x b a i p q :
  Fit s PD (h-1) x b a -> room h (4+bump i+2*a) ->
  (h+2<=g)%Z -> legal v p -> (2<=p)%nat -> Nat.even (adj i q)=true ->
  Act true late v g p q (dig i *> x) (4+bump i+2*a).
Proof.
  intros H R G L P E. pose proof (positive _ _ _ _ _ _ H) as A.
  pose proof (room_D _ _ _ A R) as D.
  set (u:=(adj i q/2)%nat).
  assert (U:(2<=g)%Z) by (destruct D; lia).
  destruct (after_absorption _ _ _ _ _ _ H D true PN g (u+p/2*2)
    ltac:(lia) ltac:(unfold wide; intuition (discriminate || lia)))
    as (y & c & z & T & F & _ & Y).
  destruct (split_run _ _ _ _ T) as (r & I & K).
  assert (D0:dig (adj i q)=d0) by (unfold dig, bit; now rewrite E).
  pose proof (lift (adj_digit i q) I) as J. rewrite D0 in J.
  exists (d0 *> r), (relay p *> y), true, ((21#2)+bump p+z+extra c).
  split; [exact J|]. split; [now apply Q0|]. split.
  - apply FN; [exact L|intro; lia|exact F].
  - pose proof (adj_cost i q) as B. unfold bump at 1 in B. rewrite E in B. cbn iota in B.
    rewrite cast_plus, cast_twice in Y. unfold u in Y.
    pose proof (carry p). pose proof (bump_pos i). destruct (extra_bounds c).
    destruct late; cbn [Cost.C amount extra]; lra.
Qed.

Definition Closes := forall x b a, Fit false T2 2 x b a -> a<=32 ->
  Act false false T2 2 4 0 x a.

Theorem by_cut : Closes -> ~halts tm c0.
Proof.
  intro K. apply (by_rounds Good start_good).
  intros r (x & b & a & -> & F & B).
  destruct (K x b a F B) as (u & y & c & z & R & P & I & H).
  inversion R; subst.
  exists (t *> t *> y). split; [apply PT, PT; exact P|].
  exists y,c,z. split; [reflexivity|]. split; [exact I|exact (Cost.top a z B H)].
Qed.

Lemma act_PT c v g p q x a : tbound c v g ->
  Act false c (pushT v) (g+1) (p*2) (q*2) x a ->
  Act false c v g p q (t *> x) (a*(1#2)).
Proof.
  intros G (u & y & b & z & R & I & F & H).
  exists (t *> u), (t *> y), b, (z*(1#2)).
  split; [exact (lift (twice q) R)|]. split; [now apply PT|]. split; [now apply FT|].
  destruct c; cbn [Cost.P amount] in *; rewrite !cast_twice in H.
  - destruct H as [B D]. destruct (extra_bounds b).
    split; [lra|intro; specialize (D ltac:(lra)); lra].
  - destruct H as [[B|B] D]; split; [left| |right|]; lra.
Qed.

Lemma act_QT c v g p q x a : legal v p ->
  Act false c PD (g-1) (p/2) (q*2) x a ->
  Act true c v g p q (t *> x) (a*(1#2)).
Proof.
  intros L (u & y & b & z & R & I & F & H).
  exists (t *> u), (dig p *> y), b, (4+bump p+2*z).
  split; [exact (lift (twice q) R)|]. split; [now apply QT|]. split; [now apply FD|].
  pose proof (carry p). pose proof (cast_pos q). destruct (extra_bounds b).
  destruct c; cbn [Cost.P Cost.C amount] in *; destruct H as [H J];
    rewrite ?cast_twice in H,J; lra.
Qed.

Ltac adjust i q E :=
  let K := fresh "Aq" in
  pose proof (adj_cost i q) as K; unfold bump at 1 in K; rewrite E in K; cbn iota in K;
  pose proof (bump_pos i); pose proof (cast_pos q).
Ltac d_read i q R E :=
  let J := fresh "J" in pose proof (lift (adj_digit i q) R) as J;
  unfold dig at 2, bit at 1 in J; rewrite E in J; exact J.

Lemma act_P0 v g k q x a i :
  Nat.even (adj i q)=true -> legal v k ->
  Act false true PD (g-1) (k/2) (adj i q/2+2) x a ->
  Act false true v g (1+k) q (dig i *> x) (4+bump i+2*a).
Proof.
  intros E L (u & y & b & z & R & I & F & H).
  destruct (split_run _ _ _ _ R) as (r & J & K).
  exists (d0 *> r), (dig k *> y), b, (4+bump k+2*z).
  split; [d_read i q J E|]. split; [eapply P0; eassumption|]. split; [now apply FD|].
  cbn [Cost.P amount] in *. destruct H as [_ H].
  rewrite cast_plus in H. change (cast 2) with 2 in H.
  specialize (H ltac:(pose proof (cast_pos (adj i q/2)); lra)).
  adjust i q E. pose proof (carry k). destruct (extra_bounds b).
  rewrite cast_plus. change (cast 1) with 1. split; [|intro]; lra.
Qed.
Lemma act_P1 c v g k q x a i :
  Nat.even (adj i q)=false -> (c=false -> q=0%nat) -> tbound c v g ->
  Act true c (pushT v) (g+1) (1+k*2) (adj i q/2) x a ->
  Act false c v g (1+k) q (dig i *> x) (4+bump i+2*a).
Proof.
  intros E O G (u & y & b & z & R & I & F & H).
  exists (d1 *> u), (t *> y), b, (z*(1#2)).
  split; [d_read i q R E|]. split; [now apply P1|]. split; [now apply FT|].
  adjust i q E. destruct (extra_bounds b).
  destruct c; cbn [Cost.C Cost.P amount] in *; rewrite cast_plus, cast_twice in H;
    rewrite cast_plus; change (cast 1) with 1 in *.
  - split; [|intro]; lra.
  - specialize (O eq_refl); subst q. change (cast 0) with 0 in *.
    assert (B:bump i==7) by (unfold adj in E; unfold bump; destruct (Nat.even i);
      [discriminate|reflexivity]).
    split; [right|]; lra.
Qed.
Lemma act_Q1 c v g k q x a i :
  Nat.even (adj i q)=false -> legal v k ->
  Act true c PD (g-1) (k/2) (adj i q/2) x a ->
  Act true c v g (2+k) q (dig i *> x) (4+bump i+2*a).
Proof.
  intros E L (u & y & b & z & R & I & F & H).
  exists (d1 *> u), (dig k *> y), b, (4+bump k+2*z).
  split; [d_read i q R E|]. split; [now apply Q1|]. split; [now apply FD|].
  adjust i q E. pose proof (carry k). destruct (extra_bounds b).
  destruct c; cbn [Cost.C amount] in *; rewrite cast_plus; change (cast 2) with 2; lra.
Qed.

Lemma weaken s u h x b a : Fit s u h x b a -> forall c, (c=true -> s=true) ->
  Fit c u h x b a.
Proof.
  intro F. induction F; intros c E; econstructor; unfold tbound, bound in *; eauto.
Qed.

Ltac n_read i q R E :=
  let J := fresh "J" in pose proof (lift (adj_relay i q) R) as J;
  unfold relay at 2, bit at 1 in J; rewrite E in J; exact J.

Lemma act_Pa v g k q x a i b0 :
  Nat.even (adj i q)=true -> legal v k -> (1<=g)%Z ->
  Act false true PN g (k/2*2) (adj i q/2*2+2) x a ->
  Act false true v g (1+k) q (relay i *> x) ((21#2)+bump i+a+extra b0).
Proof.
  intros E L G (u & y & b & z & R & I & F & H).
  destruct (split_run _ _ _ _ R) as (r & J & K).
  exists (a0 *> r), (relay k *> y), true, ((21#2)+bump k+z+extra b).
  split; [n_read i q J E|]. split; [eapply Pa; eassumption|].
  split; [apply FN; [exact L|intro; lia|exact F]|].
  cbn [Cost.P amount extra] in *. destruct H as [_ H].
  rewrite cast_plus, !cast_twice in H. change (cast 2) with 2 in H.
  specialize (H ltac:(pose proof (cast_pos (adj i q/2)); lra)).
  adjust i q E. pose proof (carry k). destruct (extra_bounds b0).
  rewrite cast_plus. change (cast 1) with 1. split; [|intro]; lra.
Qed.

Lemma act_Pb c v g k q x a i b0 :
  0<=a -> Nat.even (adj i q)=false -> (c=false -> q=0%nat) ->
  tbound c v g -> (c=true -> (2<=g)%Z) ->
  Act false true T2 (g+2) (k*2*2) (adj i q/2*2) x a ->
  Act false c v g (1+k) q (relay i *> x) ((21#2)+bump i+a+extra b0).
Proof.
  intros A E O B G (u & y & b & z & R & I & F & H).
  exists (a1 *> u), (t *> t *> y), b, (z*(1#2)*(1#2)).
  split; [n_read i q R E|]. split; [now apply Pb|]. split.
  - apply FT; [exact B|]. apply FT.
    + intro V. specialize (G V). split; [lia|intro; lia].
    + replace (g+1+1)%Z with (g+2)%Z by lia.
      replace (pushT (pushT v)) with T2 by (destruct v; reflexivity).
      eapply weaken; [exact F|auto].
  - cbn [Cost.P amount] in H. destruct H as [H _]. rewrite !cast_twice in H.
    adjust i q E. destruct (extra_bounds b), (extra_bounds b0).
    destruct c; cbn [Cost.P amount]; rewrite cast_plus; change (cast 1) with 1.
    + split; [|intro]; lra.
    + specialize (O eq_refl). subst q. change (cast 0) with 0 in *. split; [right|]; lra.
Qed.

Lemma fit_DT c v g k y b z : legal v k -> (c=true -> (2<=g)%Z) ->
  Fit true T1 g y b z -> Fit c v g (dig k *> t *> y) b (4+bump k+2*(z*(1#2))).
Proof.
  intros L G F. apply FD; [exact L|]. apply FT.
  - intro J. split; [apply G in J; lia|discriminate].
  - replace (g-1+1)%Z with g by lia. eapply weaken; [exact F|auto].
Qed.

Lemma act_Qa c v g k q x a i b0 :
  0<=a -> Nat.even (adj i q)=true -> legal v k -> (c=true -> (2<=g)%Z) ->
  Act false true T1 g (2+k/2*2) (adj i q/2*2+2) x a ->
  Act true c v g (2+k) q (relay i *> x) ((21#2)+bump i+a+extra b0).
Proof.
  intros A E L G (u & y & b & z & R & I & F & H).
  destruct (split_run _ _ _ _ R) as (r & J & K).
  exists (a0 *> r), (dig k *> t *> y), b, (4+bump k+2*(z*(1#2))).
  split; [n_read i q J E|]. split; [eapply Qa; eassumption|].
  split; [now apply fit_DT|]. cbn [Cost.P amount] in H.
  destruct H as [H _]. rewrite !cast_plus, !cast_twice in H.
  adjust i q E. pose proof (carry k). destruct (extra_bounds b), (extra_bounds b0).
  destruct c; cbn [Cost.C amount]; rewrite cast_plus; change (cast 2) with 2 in *; lra.
Qed.

Lemma act_Qb c v g k q x a i b0 :
  0<=a -> Nat.even (adj i q)=false -> legal v k -> (c=true -> (2<=g)%Z) ->
  Act false true T1 g (k/2*2) (adj i q/2*2) x a ->
  Act true c v g (4+k) q (relay i *> x) ((21#2)+bump i+a+extra b0).
Proof.
  intros A E L G (u & y & b & z & R & I & F & H).
  exists (a1 *> u), (dig k *> t *> y), b, (4+bump k+2*(z*(1#2))).
  split; [n_read i q R E|]. split; [now apply Qb|]. split; [now apply fit_DT|].
  cbn [Cost.P amount] in H. destruct H as [H _]. rewrite !cast_twice in H.
  adjust i q E. pose proof (carry k). destruct (extra_bounds b), (extra_bounds b0).
  destruct c; cbn [Cost.C amount]; rewrite cast_plus; change (cast 4) with 4; lra.
Qed.

(* A history of cuts through the OLD finite prefix. The first bit is
   whether a relay has been deleted, the second whether Q (rather than P)
   is pending. 'a' is the actual price of the unvisited old suffix. *)
(* One ordinary visit can unfold the terminal V into N0 R(3).
   The transient N0 may follow a T, but its adjusted phase is odd there. *)
Definition readN u i r q := (legal u i /\ r=q) \/ (i=0%nat /\ r=(1+q)%nat).

Inductive Reach : bool -> Prev -> Z -> bool -> Prev -> Z -> nat -> nat -> rat -> Prop :=
| entry a : a<=32 -> Reach false T2 2 false T2 2 4 0 a
| rPT c u h v g p q a :
    tbound c u h -> Reach c u h false v g p q (a*(1#2)) ->
    Reach c (pushT u) (h+1) false (pushT v) (g+1) (p*2) (q*2) a
| rQT c u h v g p q a :
    tbound c u h -> Reach c u h true v g p q (a*(1#2)) ->
    Reach c (pushT u) (h+1) false PD (g-1) (p/2) (q*2) a
| rP0 u h v g k q a i :
    (0<=h)%Z -> legal u i -> Nat.even (adj i q)=true ->
    Reach true u h false v g (1+k) q (4+bump i+2*a) ->
    Reach true PD (h-1) false PD (g-1) (k/2) (adj i q/2+2) a
| rP1 c u h v g k q a i :
    (0<=h)%Z -> legal u i -> Nat.even (adj i q)=false ->
    Reach c u h false v g (1+k) q (4+bump i+2*a) ->
    Reach c PD (h-1) true (pushT v) (g+1) (1+k*2) (adj i q/2) a
| rQ1 c u h v g k q a i :
    (0<=h)%Z -> legal u i -> Nat.even (adj i q)=false ->
    Reach c u h true v g (2+k) q (4+bump i+2*a) ->
    Reach c PD (h-1) true PD (g-1) (k/2) (adj i q/2) a
| rPa u h v g k r q a i b :
    (1<=h)%Z -> readN u i r q -> Nat.even (adj i q)=true ->
    Reach true u h false v g (1+k) r ((21#2)+bump i+a+extra b) ->
    Reach true PN h false PN g (k/2*2) (adj i q/2*2+2) a
| rPb c u h v g k r q a i b :
    (1<=h)%Z -> readN u i r q -> Nat.even (adj i q)=false ->
    Reach c u h false v g (1+k) r ((21#2)+bump i+a+extra b) ->
    Reach true PN h false T2 (g+2) (k*2*2) (adj i q/2*2) a
| rQa c u h v g k r q a i b :
    (1<=h)%Z -> readN u i r q -> Nat.even (adj i q)=true ->
    Reach c u h true v g (2+k) r ((21#2)+bump i+a+extra b) ->
    Reach true PN h false T1 g (2+k/2*2) (adj i q/2*2+2) a
| rQb c u h v g k r q a i b :
    (1<=h)%Z -> readN u i r q -> Nat.even (adj i q)=false ->
    Reach c u h true v g (4+k) r ((21#2)+bump i+a+extra b) ->
    Reach true PN h false T1 g (k/2*2) (adj i q/2*2) a.

Lemma heights c u h t v g p q a : Reach c u h t v g p q a ->
  (h+(if c then 2 else 0)+(if t then 2 else 0)<=g)%Z /\
  (c=true -> afterT v=true -> (3<=g)%Z).
Proof.
  intro R. induction R; try destruct c; unfold tbound in *;
    cbn [afterT] in *; intuition (discriminate || lia).
Qed.
Lemma zeros c u h t v g p q a : Reach c u h t v g p q a ->
  c=false -> q=0%nat /\ (t=false -> afterT u=true).
Proof.
  intro R. induction R; intro E; try discriminate.
  1: auto.
  all: destruct (IHR E) as [-> _]; split;
    first [reflexivity|discriminate|unfold pushT; destruct (afterT u); reflexivity|
      unfold adj; destruct (Nat.even i); reflexivity].
Qed.
Lemma parity c u h t v g p q a : Reach c u h t v g p q a ->
  afterT v=true -> Nat.even p=negb t.
Proof.
  intro R. induction R; intro E; try discriminate; try reflexivity;
    rewrite ?Nat.even_add, Nat.even_mul; change (Nat.even 2) with true;
    rewrite Bool.orb_true_r; reflexivity.
Qed.

Definition enough (c t:bool) p a :=
  if t then (if c then 2*a else a*(1#2)) + 1 <= cast p
  else a <= (if c then 2 else 8) * cast p.

Lemma half_low k : cast k <= 2*cast (k/2)+1.
Proof.
  pose proof (carry k). unfold bump in *. destruct (Nat.even k); lra.
Qed.
Lemma bare_one i q : q=0%nat -> Nat.even (adj i q)=false -> bump i==7.
Proof.
  intros -> H. unfold bump. unfold adj in H. destruct (Nat.even i);
    [discriminate|reflexivity].
Qed.

Lemma credits c u h t v g p q a : Reach c u h t v g p q a -> enough c t p a.
Proof.
  intro R. induction R; unfold enough in *.
  - change (cast 4) with 4. lra.
  - rewrite cast_twice. destruct c; lra.
  - pose proof (half_low p). destruct c; lra.
  - pose proof (half_low k). pose proof (bump_pos i).
    rewrite cast_plus in IHR. change (cast 1) with 1 in IHR. lra.
  - rewrite cast_plus, cast_twice. rewrite cast_plus in IHR. change (cast 1) with 1 in *.
    destruct c.
    + pose proof (bump_pos i). lra.
    + destruct (zeros _ _ _ _ _ _ _ _ _ R eq_refl) as (Z & _).
      pose proof (bare_one _ _ Z H1). lra.
  - pose proof (half_low k). rewrite cast_plus in IHR. change (cast 2) with 2 in IHR.
    destruct c.
    + pose proof (bump_pos i). lra.
    + destruct (zeros _ _ _ _ _ _ _ _ _ R eq_refl) as (Z & _).
      pose proof (bare_one _ _ Z H1). lra.
  - pose proof (half_low k). pose proof (bump_pos i). destruct (extra_bounds b).
    rewrite cast_plus in IHR. change (cast 1) with 1 in IHR. rewrite cast_twice. lra.
  - pose proof (cast_pos k). pose proof (bump_pos i). destruct (extra_bounds b).
    rewrite cast_plus in IHR. change (cast 1) with 1 in IHR.
    rewrite !cast_twice. destruct c; lra.
  - pose proof (cast_pos k). pose proof (half_low k). pose proof (bump_pos i).
    destruct (extra_bounds b). rewrite cast_plus in IHR. rewrite cast_plus, cast_twice.
    change (cast 2) with 2 in *. destruct c; lra.
  - pose proof (cast_pos k). pose proof (half_low k). pose proof (bump_pos i).
    destruct (extra_bounds b). rewrite cast_plus in IHR. change (cast 4) with 4 in IHR.
    rewrite cast_twice. destruct c; lra.
Qed.

Lemma can_P c u h v g p q a : Reach c u h false v g p q a -> 0<a -> (1<=p)%nat.
Proof.
  intros R A. pose proof (credits _ _ _ _ _ _ _ _ _ R).
  destruct p; [|lia]. unfold enough in *. change (cast 0) with 0 in *. destruct c; lra.
Qed.
Lemma can_Q c u h v g p q a : Reach c u h true v g p q a -> 0<a -> (2<=p)%nat.
Proof.
  intros R A. pose proof (credits _ _ _ _ _ _ _ _ _ R).
  destruct p as [|[|p]]; try lia; unfold enough in *;
    change (cast 0) with 0 in *; change (cast 1) with 1 in *; destruct c; lra.
Qed.
Lemma can_Qb c u h v g p q a : Reach c u h true v g p q a -> (21#2)<=a -> (4<=p)%nat.
Proof.
  intros R A. pose proof (credits _ _ _ _ _ _ _ _ _ R).
  destruct p as [|[|[|[|p]]]]; try lia; unfold enough in *;
    change (cast 0) with 0 in *; change (cast 1) with 1 in *;
    change (cast 2) with 2 in *; change (cast 3) with 3 in *; destruct c; lra.
Qed.
Lemma was_late c u h v g p q a i :
  Reach c u h false v g p q a -> legal u i -> Nat.even (adj i q)=true -> c=true.
Proof.
  intros R L E. destruct c; [reflexivity|].
  destruct (zeros _ _ _ _ _ _ _ _ _ R eq_refl) as (-> & J).
  unfold adj in E. rewrite L in E by auto. discriminate.
Qed.

Definition AtCut c u h x a := room h a -> forall t v g p q,
  Reach c u h t v g p q a -> Act t c v g p q x a.

Lemma pass_T c u h x a : tbound c u h ->
  AtCut c (pushT u) (h+1) x a -> AtCut c u h (t *> x) (a*(1#2)).
Proof.
  intros B K R [|] v g p q J.
  - apply act_QT.
    + exact (parity _ _ _ _ _ _ _ _ _ J).
    + apply K; [now apply room_T|exact (rQT _ _ _ _ _ _ _ _ B J)].
  - apply act_PT.
    + destruct (heights _ _ _ _ _ _ _ _ _ J) as (G & F).
      intro C. destruct (B C). subst c. split; [lia|now apply F].
    + apply K; [now apply room_T|exact (rPT _ _ _ _ _ _ _ _ B J)].
Qed.

Lemma pred_even v k : (afterT v=true -> Nat.even (1+k)=true) -> legal v k.
Proof.
  intros H E. specialize (H E). rewrite Nat.even_add in H.
  destruct (Nat.even k); [discriminate|reflexivity].
Qed.

Lemma pass_D c u h x a b i : legal u i -> Fit c PD (h-1) x b a ->
  AtCut c PD (h-1) x a -> AtCut c u h (dig i *> x) (4+bump i+2*a).
Proof.
  intros L F K R w v g p q J.
  pose proof (positive _ _ _ _ _ _ F) as A.
  pose proof (room_D h i a A R) as D.
  assert (X:(0<=h)%Z) by (destruct D; lia).
  assert (Y:0<4+bump i+2*a) by (pose proof (bump_pos i); lra).
  destruct (heights _ _ _ _ _ _ _ _ _ J) as (G & B).
  pose proof (parity _ _ _ _ _ _ _ _ _ J) as Z.
  destruct w.
  - pose proof (can_Q _ _ _ _ _ _ _ _ J Y) as M.
    destruct (Nat.even (adj i q)) eqn:E.
    + eapply absorb; [exact F|exact R|destruct c; lia|exact Z|exact M|exact E].
    + destruct p as [|[|k]]; try lia. apply act_Q1; [exact E|exact Z|].
      apply K; [exact D|exact (rQ1 _ _ _ _ _ _ _ _ _ X L E J)].
  - pose proof (can_P _ _ _ _ _ _ _ _ J Y) as M.
    destruct p as [|k]; [lia|]. destruct (Nat.even (adj i q)) eqn:E.
    + pose proof (was_late _ _ _ _ _ _ _ _ _ J L E) as C. subst c.
      apply act_P0; [exact E|now apply pred_even|].
      apply K; [exact D|exact (rP0 _ _ _ _ _ _ _ _ X L E J)].
    + apply act_P1; [exact E| | |].
      * intro C. now destruct (zeros _ _ _ _ _ _ _ _ _ J C).
      * intro C. subst c. split; [lia|now apply B].
      * apply K; [exact D|exact (rP1 _ _ _ _ _ _ _ _ _ X L E J)].
Qed.

Lemma relay_height h a : room h a -> (21#2)<=a -> (1<=h)%Z.
Proof.
  intros (L & H) A. assert (h=(-1)%Z \/ h=0%Z \/ (1<=h)%Z) by lia.
  destruct H0 as [->|[->|]]; [change (a<=4*1) in H|change (a<=4*2) in H|lia]; lra.
Qed.

Lemma read_N c u h x a b i w v g p r q :
  readN u i r q -> Fit true PN h x b a -> AtCut true PN h x a ->
  room h ((21#2)+bump i+a+extra b) ->
  Reach c u h w v g p r ((21#2)+bump i+a+extra b) ->
  Act w c v g p q (relay i *> x) ((21#2)+bump i+a+extra b).
Proof.
  intros L F K R J.
  pose proof (positive _ _ _ _ _ _ F) as A.
  pose proof (room_N h i a b R) as D.
  assert (Y:(21#2)<=(21#2)+bump i+a+extra b)
    by (pose proof (bump_pos i); destruct (extra_bounds b); lra).
  pose proof (relay_height _ _ R Y) as X.
  destruct (heights _ _ _ _ _ _ _ _ _ J) as (G & B).
  pose proof (parity _ _ _ _ _ _ _ _ _ J) as Z.
  assert (M:c=true -> (2<=g)%Z) by (intros ->; destruct w; lia).
  destruct w.
  - pose proof (can_Qb _ _ _ _ _ _ _ _ J Y) as N.
    destruct p as [|[|k]]; try lia. destruct (Nat.even (adj i q)) eqn:E.
    + apply act_Qa; [lra|exact E|exact Z|exact M|].
      apply K; [exact D|exact (rQa _ _ _ _ _ _ _ _ _ _ _ X L E J)].
    + destruct k as [|[|k]]; try lia. apply act_Qb; [lra|exact E|exact Z|exact M|].
      apply K; [exact D|exact (rQb _ _ _ _ _ _ _ _ _ _ _ X L E J)].
  - pose proof (can_P _ _ _ _ _ _ _ _ J ltac:(lra)) as N.
    destruct p as [|k]; [lia|]. destruct (Nat.even (adj i q)) eqn:E.
    + assert (C:c=true).
      { destruct L as [[W ->]|[_ Z1]]; [exact (was_late _ _ _ _ _ _ _ _ _ J W E)|].
        destruct c; [auto|]. destruct (zeros _ _ _ _ _ _ _ _ _ J eq_refl); lia. }
      subst c.
      apply act_Pa; [exact E|now apply pred_even|lia|].
      apply K; [exact D|exact (rPa _ _ _ _ _ _ _ _ _ _ X L E J)].
    + apply act_Pb; [lra|exact E| | |exact M|].
      * intro C. destruct (zeros _ _ _ _ _ _ _ _ _ J C), L as [[_ H1]|[_ H1]]; lia.
      * intro C. subst c. split; [lia|now apply B].
      * apply K; [exact D|exact (rPb _ _ _ _ _ _ _ _ _ _ _ X L E J)].
Qed.

Lemma pass_N c u h x a b i : legal u i -> Fit true PN h x b a ->
  AtCut true PN h x a -> AtCut c u h (relay i *> x) ((21#2)+bump i+a+extra b).
Proof.
  intros L F K R w v g p q J.
  eapply read_N; [left; split; [exact L|reflexivity]|exact F|exact K|exact R|exact J].
Qed.


Lemma emit_cap c u g i k : (1<=k)%nat -> tbound c u g ->
  (i=0%nat \/ afterT u=true) -> (c=true -> g=1%Z -> k=1%nat) ->
  exists y, insP k (cap i) y /\ Fit c u g y false (7*cast (k*2)*(1#2)).
Proof.
  intros L G I D. destruct (num_add _ _ _ (k*2) (last4_num i)) as (x & J & N).
  exists (t *> x). split; [rewrite Bcap; exact (lift (twice k) J)|].
  apply FT; [exact G|]. destruct k as [|k]; [lia|].
  replace (S k*2)%nat with (2+k*2)%nat by lia.
  apply (Foff _ _ _ i k).
  - unfold pushT. destruct (afterT u); reflexivity.
  - destruct I as [I|I]; [auto|]. right. unfold pushT. now rewrite I.
  - intros C H. specialize (D C). lia.
  - replace (6+k*2)%nat with (S k*2+4)%nat by lia. exact N.
Qed.

Lemma pv c v g i k : (1<=k)%nat -> (c=true -> (3<=g)%Z) ->
  Act false c v g (1+k) 0 (a1 *> cap i) priceV.
Proof.
  intros L G.
  destruct (emit_cap c T2 (g+1+1) i (k*2*2) ltac:(lia)
    ltac:(intro C; specialize (G C); split; [lia|intro; lia]) ltac:(now right)
    ltac:(intros C; specialize (G C); lia)) as (y & I & F).
  do 4 eexists. split; [constructor|]. split; [exact (Pb _ _ _ I)|]. split.
  - apply FT; [intro C; specialize (G C); split; [lia|intro; lia]|].
    apply FT; [intro C; specialize (G C); split; [lia|intro; lia]|].
    replace (pushT (pushT v)) with T2 by (destruct v; reflexivity). exact F.
  - destruct c; cbn [Cost.P amount extra]; rewrite cast_plus, !cast_twice;
      change (cast 0) with 0; change (cast 1) with 1; [split; [|intro]|split; [left|]]; lra.
Qed.

Lemma qv c v g i k : (2<=k)%nat -> legal v k -> (c=true -> (5<=g)%Z) ->
  Act true c v g (4+k) 0 (a1 *> cap i) priceV.
Proof.
  intros L Z G.
  destruct (emit_cap c T1 (g-1+1) i (k/2*2) ltac:(lia)
    ltac:(intro C; specialize (G C); split; [lia|intro; lia]) ltac:(now right)
    ltac:(intros C; specialize (G C); lia)) as (y & I & F).
  do 4 eexists. split; [constructor|]. split; [exact (Qb _ _ _ I)|]. split.
  - apply FD; [exact Z|]. apply FT; [intro C; specialize (G C); split; [lia|intro; lia]|].
    exact F.
  - pose proof (carry k). destruct c; cbn [Cost.C amount extra];
      rewrite cast_plus, !cast_twice; change (cast 0) with 0; change (cast 4) with 4; lra.
Qed.


Lemma not_one c u h w v g p q a : Reach c u h w v g p q a ->
  w=false -> q<>1%nat.
Proof. intro R. destruct R; intros; discriminate || lia. Qed.

Lemma advance w c v g p q x y a : run 1 x y -> (w=false -> (0<q)%nat) ->
  Act w c v g p q y a -> Act w c v g p (1+q) x a.
Proof.
  intros H D (r & z & b & d & I & J & F & K).
  exists r,z,b,d. split; [exact (chain H I)|]. split; [exact J|]. split; [exact F|].
  destruct w, c; cbn [Cost.C Cost.P] in *; try assumption;
    rewrite cast_plus; change (cast 1) with 1; try lra.
  assert (A:0<cast q).
  { specialize (D eq_refl). destruct q as [|q]; [lia|].
    change (0<cast (1+q)). rewrite cast_plus. change (cast 1) with 1.
    pose proof (cast_pos q). lra. }
  destruct K as [K L]. specialize (L A). split; [|intro]; lra.
Qed.

Lemma pass_V c u h i : (1<=h)%Z -> AtCut true PN h (last3 (S i)) 3 ->
  AtCut c u h (a1 *> cap i) priceV.
Proof.
  intros H K R w v g p [|q] J.
  - destruct (heights _ _ _ _ _ _ _ _ _ J) as (G & _).
    pose proof (credits _ _ _ _ _ _ _ _ _ J) as B.
    pose proof (parity _ _ _ _ _ _ _ _ _ J) as L. unfold enough in B.
    destruct w.
    + assert (6<=p)%nat.
      { destruct (Nat.le_gt_cases 6 p); [lia|].
        assert (cast p<=5) by (unfold cast, Qle; cbn; lia). destruct c; lra. }
      destruct p as [|[|[|[|k]]]]; try lia. apply qv; [lia|exact L|intros ->; lia].
    + destruct p as [|[|k]].
      * change (cast 0) with 0 in B. destruct c; lra.
      * change (cast 1) with 1 in B. destruct c; lra.
      * apply pv; [lia|intros ->; lia].
  - eapply (advance _ _ _ _ _ q _ (a0 *> last3 (S i))).
    + exact (lift (mid1 1) (chain (cap_inc i) (lift (digit 1) (sideRLseq_O tm (cap i))))).
    + pose proof (not_one _ _ _ _ _ _ _ _ _ J). intros; lia.
    + exact (read_N c u h _ 3 false 0 w v g p _ q (or_intror (conj eq_refl eq_refl))
        (F3 _ _ _ _) K R J).
Qed.


(* In a pure tail the old price is no longer needed.  Keep the raw
   excess over 7 per call, measured at the current output position. *)
Definition paid c v g k x (f:rat->Prop) :=
  exists y b z, run k x y /\ Fit c v g y b z /\ f (z-7*cast k).
Definition qc n e := e<=10 \/ 4*e<=14*cast n-25.
Definition pc m e := e<=3 \/ 8*e<=7*cast m-32.
Definition scale (g:Z) := (2^Z.to_nat g)%nat.
Definition tight g p := (0<=g)%Z /\ (p<scale g)%nat.
Lemma scale_up g : (0<=g)%Z -> scale (g+1)=(scale g*2)%nat.
Proof.
  intro G. unfold scale. rewrite Z2Nat.inj_add by lia.
  change (Z.to_nat 1) with 1%nat. now rewrite Nat.pow_add_r.
Qed.
Lemma scale_down g : (1<=g)%Z -> scale g=(scale (g-1)*2)%nat.
Proof. intro G. rewrite <- scale_up by lia. now rewrite Z.sub_add. Qed.
Lemma scale_min g k p : tight g p -> (scale k<=p)%nat -> (k<g)%Z.
Proof.
  intros (G & P) L. destruct (Z.lt_ge_cases k g); [lia|].
  assert (scale g<=scale k)%nat by (unfold scale; apply Nat.pow_le_mono_r; lia). lia.
Qed.
Lemma tight_down g k : tight g (2+k) -> tight (g-1) (k/2).
Proof.
  intro H. pose proof (scale_min g 0 _ H ltac:(change (1<=2+k)%nat; lia)).
  destruct H. rewrite scale_down in H1 by lia. split; lia.
Qed.

Lemma pay_q0 c v g p i n x : (1<=g)%Z -> legal v p ->
  (3<=n)%nat -> Num i n x ->
  paid c v g p (bq *> d0 *> x) (qc (n*2)%nat).
Proof.
  intros G L M N. destruct (num_add _ _ _ (p/2*2) N) as (y & I & U).
  destruct (plain_fit i (p/2*2+n) y true PN g ltac:(lia) U ltac:(discriminate))
    as (a & F & K & _).
  do 3 eexists. split; [exact (Q0 _ _ _ I)|].
  split; [apply FN; [exact L|intro; lia|exact F]|].
  right. cbn [extra]. rewrite cast_twice. rewrite cast_plus, cast_twice in K.
  pose proof (carry p). lra.
Qed.

Lemma pay_q1 c v g k n x : legal v k ->
  paid c PD (g-1) (k/2) (bq *> x) (qc n) ->
  paid c v g (2+k) (bq *> d1 *> x) (qc (1+n*2)%nat).
Proof.
  intros L (y & b & z & I & F & H).
  do 3 eexists. split; [exact (Q1 _ _ _ I)|].
  split; [apply FD; [exact L|exact F]|]. unfold qc in *.
  rewrite !cast_plus, cast_twice. change (cast 1) with 1. change (cast 2) with 2.
  pose proof (carry k). destruct H; [left|right]; lra.
Qed.


Lemma pay_q3 c v g p i : legal v p -> (i=0%nat \/ (2<=p)%nat) ->
  paid c v g p (bq *> last3 i) (qc 3%nat).
Proof.
  intros L H. destruct i as [|i].
  - destruct (num_add _ _ _ p NA4) as (y & I & N).
    destruct (plain_fit 0 (p+4) y c v g ltac:(lia) N) as (a & F & _ & K & _).
    + intro T. left. rewrite Nat.even_add, L by assumption. reflexivity.
    + exists y,false,a. split; [exact I|]. split; [exact F|left].
      specialize (K ltac:(lia)). rewrite cast_plus in K. change (cast 4) with 4 in K. lra.
  - destruct p as [|[|k]]; try lia.
    destruct (num_add _ _ _ (k/2) (NE _ _ _ (last4_num i))) as (y & I & N).
    destruct (plain_fit i (k/2+8) y c PD (g-1) ltac:(lia) N ltac:(discriminate))
      as (a & F & _ & _ & _ & _ & K).
    exists (dig k *> y),false,(4+bump k+2*a).
    split; [apply Q1; now rewrite Ccap|]. split; [apply FD; [exact L|exact F]|left].
    specialize (K ltac:(lia)). rewrite cast_plus in K. change (cast 8) with 8 in K.
    change (S (S k)) with (2+k)%nat. rewrite cast_plus.
    change (cast 2) with 2. pose proof (carry k). lra.
Qed.

Lemma pay_q4 c v g k i : legal v k -> (1<=g)%Z ->
  paid c v g (2+k) (bq *> last4 i) (qc 4%nat).
Proof.
  intros L G. destruct i as [|i].
  - destruct (num_add _ _ _ (k/2*2) NA4) as (y & I & N).
    destruct (plain_fit 0 (k/2*2+4) y true PN g ltac:(lia) N ltac:(discriminate))
      as (a & F & _ & K & _).
    assert (J:insQ 2 x4 (a0 *> x4)) by edge.
    do 3 eexists. split; [exact (chain J (lift (middle k) I))|].
    split; [apply FN; [exact L|intro; lia|exact F]|left].
    specialize (K ltac:(lia)). rewrite cast_plus, cast_twice in K.
    change (cast 4) with 4 in K. cbn [extra]. rewrite cast_plus.
    change (cast 2) with 2. pose proof (carry k). lra.
  - destruct (num_add _ _ _ ((2+k)/2*2) (NE _ _ _ (NU i))) as (y & I & N).
    destruct (plain_fit (S i) ((2+k)/2*2+2) y true PN g ltac:(lia) N ltac:(discriminate))
      as (a & F & _ & K & _).
    do 3 eexists. split; [exact (Q0 _ _ _ I)|].
    split; [apply FN; [exact L|intro; lia|exact F]|left].
    specialize (K ltac:(lia)). rewrite cast_plus, cast_twice in K.
    change (cast 2) with 2 in K. cbn [extra]. pose proof (carry (2+k)); lra.
Qed.


Lemma pay_q2 c v g p i : (1<=g)%Z -> (1<=p)%nat -> legal v p ->
  paid c v g p (bq *> d0 *> cap i) (qc 2%nat).
Proof.
  intros G L Z. destruct (Nat.eq_dec p 1) as [->|H].
  - exists (a1 *> cap i), true, priceV.
    split; [apply (Q0 1); constructor|]. split; [apply FV; lia|left].
    change (cast 1) with 1. lra.
  - destruct (num_add _ _ _ (p/2*2) (NU i)) as (y & I & N).
    destruct (plain_fit (S i) (p/2*2+1) y true PN g ltac:(lia) N ltac:(discriminate))
      as (a & F & K & _).
    do 3 eexists. split; [exact (Q0 _ _ _ I)|].
    split; [apply FN; [exact Z|intro; lia|exact F]|left].
    rewrite cast_plus, cast_twice in K. change (cast 1) with 1 in K.
    cbn [extra]. pose proof (carry p). lra.
Qed.

Lemma pay_q5 c v g k i : legal v k -> tight g (4+k) ->
  paid c v g (4+k) (bq *> last5 i) (qc 5%nat).
Proof.
  intros L T. pose proof (scale_min g 2 _ T ltac:(change (4<=4+k)%nat; lia)) as G.
  destruct i as [|i].
  - assert (A:Add c PD (g-1) (k/2) o1 false 3).
    { destruct (Nat.le_gt_cases 4 k).
      - pose proof (scale_min g 3 _ T ltac:(change (8<=4+k)%nat; lia)).
        apply add_O1; [lia|now left].
      - destruct (k/2)%nat as [|[|r]] eqn:E; try lia.
        + apply add_refl, FO1; lia.
        + eapply (add_head _ _ _ _ o2 _ _ 3); [edge|lra|apply add_refl, FO2; lia]. }
    destruct A as (y & b & z & I & F & _ & K).
    assert (J:insQ 4 x5 (d0 *> o1)) by edge.
    do 3 eexists. split; [exact (chain J (lift (digit k) I))|].
    split; [apply FD; [exact L|exact F]|left].
    rewrite cast_plus. change (cast 4) with 4. pose proof (carry k). lra.
  - apply (pay_q1 _ _ _ (2+k) 2); [exact L|]. apply pay_q2; [lia|lia|discriminate].
Qed.

Theorem paid_Q i n x : (3<=n)%nat -> Num i n x ->
  forall c v g p, qbudget i n p -> legal v p -> tight g p ->
  paid c v g p (bq *> x) (qc n).
Proof.
  revert x. induction n using lt_wf_ind. intros x L N c v g p (A & B & C & D) Z T.
  destruct (Nat.le_gt_cases n 5).
  - apply below6 in N.
    assert (n=3%nat \/ n=4%nat \/ n=5%nat) as [-> | [-> | ->]] by lia;
      cbn [bottom] in N; subst x.
    + apply pay_q3; auto.
    + specialize (B eq_refl).
      pose proof (scale_min g 0 _ T ltac:(change (1<=p)%nat; lia)).
      replace p with (2+(p-2))%nat in * by lia. apply pay_q4; [exact Z|lia].
    + specialize (C eq_refl). replace p with (4+(p-4))%nat in * by lia.
      apply pay_q5; [exact Z|exact T].
  - specialize (D ltac:(lia)).
    destruct (mod2 n); subst n.
    + destruct (even_tail i a x ltac:(lia) N) as (y & -> & U).
      pose proof (scale_min g 0 _ T ltac:(change (1<=p)%nat; lia)).
      eapply pay_q0; [lia|exact Z|lia|exact U].
    + destruct (odd_tail i a x ltac:(lia) N) as (y & -> & U).
      replace p with (2+(p-2))%nat in * by lia.
      apply pay_q1; [exact Z|]. eapply (H a); [lia|lia|exact U|unfold qbudget; lia|
        discriminate|now apply tight_down].
Qed.


(* Bounding the calls by the available scale also controls the exceptional
   suffixes with no calls left.  At equality only the initial T's can
   have been read. *)
Definition span g p := (0<=g)%Z /\ (p<=scale g)%nat /\
  (p=scale g -> (2<=g)%Z).
Definition place c v g p := span g p /\
  (afterT v=true -> Nat.even p=true /\ (c=true -> (3<=g)%Z)).

Lemma span_pos g k : span g (1+k) -> (1<=g)%Z /\ (g=1%Z -> k=0%nat).
Proof.
  intros (G & L & K). split.
  - destruct (Z.eq_dec g 0) as [->|]; [change (scale 0) with 1%nat in *|]; lia.
  - intros ->. change (scale 1) with 2%nat in *. lia.
Qed.
Lemma place_T c v g k : place c v g (1+k) -> tbound c v g.
Proof.
  intros (S & L) C. destruct (span_pos _ _ S). split; [lia|].
  intro T. exact (proj2 (L T) C).
Qed.
Lemma place_D c v g k : place c v g (1+k) -> legal v k /\ place c PD (g-1) (k/2).
Proof.
  intros (S & L). split; [apply pred_even; intros T; exact (proj1 (L T))|].
  destruct (span_pos _ _ S) as (G & _). destruct S as (_ & H & _).
  rewrite scale_down in H by lia. split; [unfold span; repeat split; lia|discriminate].
Qed.
Lemma place_Q c v g k : place c v g (1+k) -> tight (g+1) (1+k*2).
Proof.
  intros ((G & L & _) & _). split; [lia|rewrite scale_up by lia; lia].
Qed.

Lemma pay_p3 c v g k i : place c v g (1+k) ->
  paid c v g (1+k) (bp *> last3 i) (pc 0%nat).
Proof.
  intro W. pose proof (place_T _ _ _ _ W) as G.
  destruct i as [|i].
  - assert (J:insP 1 x3 (bp *> cap 0)) by edge.
    destruct (Nat.eq_dec k 0) as [->|D].
    + exists (t *> x4),false,(3*(1#2)). split; [exact J|].
      split; [apply FT; [exact G|apply (F4 _ _ _ 0); auto]|left].
      change (cast (1+0)) with 1. lra.
    + destruct (span_pos _ _ (proj1 W)) as (_ & M).
      destruct (emit_cap c v g 0 k ltac:(lia) G ltac:(auto) ltac:(intros; lia))
        as (y & I & F).
      do 3 eexists. split; [exact (chain J I)|]. split; [exact F|left].
      rewrite cast_plus, cast_twice. change (cast 1) with 1. lra.
  - destruct (num_add _ _ _ (1+k*2) (NE _ _ _ (last4_num i))) as (y & I & N).
    destruct (plain_fit i (1+k*2+8) y c (pushT v) (g+1) ltac:(lia) N)
      as (a & F & _ & _ & _ & _ & K).
    + intro. left. rewrite !Nat.even_add, Nat.even_mul.
      destruct (Nat.even k); reflexivity.
    + exists (t *> y),false,(a*(1#2)).
      split; [apply P1; now rewrite Ccap|]. split; [apply FT; assumption|left].
      specialize (K ltac:(lia)). rewrite !cast_plus, cast_twice in K.
      rewrite cast_plus. change (cast 1) with 1 in *. change (cast 8) with 8 in K. lra.
Qed.

Lemma pay_p4 c v g p i : (afterT v=true -> Nat.even p=true) ->
  (i=0%nat \/ (2<=p)%nat) ->
  paid c v g p (bp *> last4 i) (pc 0%nat).
Proof.
  intros L H. assert (E:bp *> last4 i=cap i) by (destruct i; reflexivity).
  rewrite E. destruct (num_add _ _ _ p (NU i)) as (y & I & N).
  assert (A:afterT v=true -> Nat.even (p+1)=false).
  { intro V. rewrite Nat.even_add, L by exact V. reflexivity. }
  destruct i as [|i].
  - destruct (pure_U _ _ c v g N A) as (a & F & K).
    exists y,false,a. split; [exact I|]. split; [exact F|left].
    rewrite cast_plus in K. change (cast 1) with 1 in K. lra.
  - destruct (plain_fit _ (p+1) y c v g ltac:(lia) N ltac:(intro V; left; auto))
      as (a & F & K & _).
    exists y,false,a. split; [exact I|]. split; [exact F|left].
    rewrite cast_plus in K. change (cast 1) with 1 in K. lra.
Qed.


Definition core5 i := match i with O => o1 | S j => a1 *> cap j end.
Definition fee5 (i:nat) := match i with O => 3 | S _ => priceV end.
Lemma unroll5 i : insP 1 (last5 i) (t *> core5 i).
Proof.
  destruct i; [cbn [last5 core5]; edge|].
  apply (P1 0). apply Q0. constructor.
Qed.

Lemma pay_p5 c v g k i : place c v g (1+k) ->
  paid c v g (1+k) (bp *> last5 i) (pc 1%nat).
Proof.
  intro W. pose proof (place_T _ _ _ _ W) as B.
  destruct (span_pos _ _ (proj1 W)) as (G & D).
  assert (A:Add c (pushT v) (g+1) (k*2) (core5 i) false (fee5 i)).
  { destruct (Nat.eq_dec k 0) as [->|K].
    - destruct i.
      + apply add_refl, FO1. lia.
      + exists (a1 *> cap i),true,priceV. split; [constructor|].
        split; [apply FV; lia|]. split; [discriminate|].
        change (cast (0*2)) with 0. cbn [fee5]. lra.
    - assert (E:Nat.even (k*2)=true) by (rewrite Nat.even_mul; destruct (Nat.even k); reflexivity).
      destruct i as [|i].
      + apply add_O1; [lia|auto].
      + assert (J:wide T1 (pushT v) (g+1) (k*2)).
        { unfold wide, pushT. destruct (afterT v); intuition (congruence || lia). }
        destruct (add_V c _ _ _ _ i J) as (y & b & z & I & F & _ & H).
        exists y,b,z. repeat split; auto; discriminate. }
  destruct A as (y & b & z & I & F & _ & H).
  do 3 eexists. split; [exact (chain (unroll5 i) (lift (twice k) I))|].
  split; [apply FT; [exact B|exact F]|left].
  rewrite cast_twice in H. rewrite cast_plus. change (cast 1) with 1.
  destruct i; cbn [fee5] in H; lra.
Qed.

Lemma pay_p0 c v g k m x y : run 2 x y -> legal v k ->
  paid c PD (g-1) (k/2) (bp *> y) (pc m) ->
  paid c v g (1+k) (bp *> d0 *> x) (pc (m*2)%nat).
Proof.
  intros I L (r & b & z & J & F & H).
  do 3 eexists. split; [exact (P0 _ _ _ _ I J)|].
  split; [apply FD; [exact L|exact F]|]. unfold pc in *.
  rewrite cast_twice, cast_plus. change (cast 1) with 1.
  pose proof (carry k). destruct H; [left|right]; lra.
Qed.

Lemma pay_p1 c v g k m x : tbound c v g ->
  paid c (pushT v) (g+1) (1+k*2) (bq *> x) (qc (2+m)%nat) ->
  paid c v g (1+k) (bp *> d1 *> x) (pc (1+m*2)%nat).
Proof.
  intros B (r & b & z & I & F & H).
  do 3 eexists. split; [exact (P1 _ _ _ I)|].
  split; [apply FT; [exact B|exact F]|]. unfold pc. unfold qc in H.
  rewrite !cast_plus, cast_twice. rewrite !cast_plus, cast_twice in H.
  change (cast 1) with 1 in *. change (cast 2) with 2 in H.
  destruct H; [left|right]; lra.
Qed.


Lemma spent i m x c g : Num i (4+m) x -> (1<=m)%nat -> pbudget i m 0 ->
  (0<=g)%Z -> (m<scale g*2)%nat -> paid c PD g 0 (bp *> x) (pc m).
Proof.
  intros N L (H & K) G M. specialize (K 0%nat).
  assert (m=1%nat \/ m=2%nat) as [-> | ->] by (destruct i; cbn [need Nat.pow] in K; lia).
  - apply below6 in N. change (x=last5 i) in N. subst x.
    do 3 eexists. split; [constructor|]. split; [apply FX; lia|left].
    change (cast 0) with 0. lra.
  - destruct (even_tail i 3 x ltac:(lia) N) as (y & -> & J).
    apply below6 in J. cbn [bottom] in J. subst y.
    do 3 eexists. split; [constructor|]. split; [apply FY|left].
    + destruct (Z.eq_dec g 0) as [-> |]; [change (scale 0) with 1%nat in M|]; lia.
    + change (cast 0) with 0. lra.
Qed.

Theorem paid_P i m x : (1<=m)%nat -> Num i (4+m) x ->
  forall c v g p, pbudget i m p -> place c v g p ->
  (m<scale g*2)%nat -> (p=0%nat -> v=PD) ->
  paid c v g p (bp *> x) (pc m).
Proof.
  revert x. induction m using lt_wf_ind. intros x L N c v g [|k] B W M E.
  - rewrite (E eq_refl). apply (spent i); [exact N|exact L|exact B|exact (proj1 (proj1 W))|exact M].
  - destruct (Nat.eq_dec m 1) as [->|F].
    + apply below6 in N. change (x=last5 i) in N. subst x. now apply pay_p5.
    + destruct (mod2 m); subst m.
      * destruct (even_tail i (2+a) x ltac:(lia) N) as (y & -> & U).
        destruct (num_add _ _ _ 2 U) as (z & I & V).
        destruct (place_D _ _ _ _ W) as (J & D). eapply pay_p0; [exact I|exact J|].
        eapply (H a); [lia|lia|exact V|now apply p_half|exact D| |auto].
        destruct (span_pos _ _ (proj1 W)). rewrite scale_down in M by lia. lia.
      * destruct (odd_tail i (2+a) x ltac:(lia) N) as (y & -> & U).
        destruct (p_to_q i a (S k) ltac:(lia) B) as (_ & Q).
        apply pay_p1; [exact (place_T _ _ _ _ W)|].
        apply (paid_Q i); [lia|exact U| | |exact (place_Q _ _ _ _ W)].
        -- replace (S k-1)%nat with k in Q by lia. exact Q.
        -- intro. rewrite Nat.even_add, Nat.even_mul. destruct (Nat.even k); reflexivity.
Qed.


Lemma old_height c u h w v g p q a : Reach c u h w v g p q a -> (-1<=h)%Z.
Proof. intro J. induction J; lia. Qed.

Lemma capacity c u h w v g p q a : Reach c u h w v g p q a ->
  if w then tight g p else span g p.
Proof.
  intro J. induction J; unfold span,tight in *.
  - change (scale 2) with 4%nat. repeat split; lia.
  - rewrite scale_up by lia. repeat split; lia.
  - pose proof (old_height _ _ _ _ _ _ _ _ _ J).
    destruct (heights _ _ _ _ _ _ _ _ _ J).
    assert (1<=g)%Z by (destruct c; lia). rewrite scale_down in IHJ by lia.
    repeat split; lia.
  - destruct (heights _ _ _ _ _ _ _ _ _ J).
    rewrite scale_down in IHJ by lia. repeat split; lia.
  - rewrite scale_up by lia. split; lia.
  - apply tight_down. exact IHJ.
  - repeat split; lia.
  - replace (g+2)%Z with (g+1+1)%Z by lia. rewrite !scale_up by lia. repeat split; lia.
  - repeat split; lia.
  - repeat split; lia.
Qed.

Lemma placed c u h v g p q a : Reach c u h false v g p q a -> place c v g p.
Proof.
  intro J. split; [exact (capacity _ _ _ _ _ _ _ _ _ J)|].
  intro T. split; [exact (parity _ _ _ _ _ _ _ _ _ J T)|].
  intro C. exact (proj2 (heights _ _ _ _ _ _ _ _ _ J) C T).
Qed.


Lemma cast_mono i j : (i<=j)%nat -> cast i<=cast j.
Proof. unfold cast, Qle; cbn; lia. Qed.
Lemma cast_lt i j : (i<j)%nat -> cast i<cast j.
Proof. unfold cast, Qlt; cbn; lia. Qed.
Lemma cast_le i j : cast i<=cast j -> (i<=j)%nat.
Proof. unfold cast, Qle; cbn; lia. Qed.
Lemma cash g d : (d<=g)%Z -> cast (scale d)<=cast (scale g).
Proof. intro. apply cast_mono. unfold scale. apply Nat.pow_le_mono_r; lia. Qed.

(* At equality the entire input budget belongs to the remaining suffix.
   A consumed N has paid strictly more than the price of a D. *)
Definition reserve (c:bool) (h:Z) a :=
  if c then a+4<4*cast (scale (h+1)) else a<=4*cast (scale (h+1)).
Lemma reserve_T c h a : (-1<=h)%Z -> reserve c h (a*(1#2)) -> reserve c (h+1) a.
Proof.
  intro G. unfold reserve. rewrite (scale_up (h+1)) by lia.
  destruct c; rewrite cast_twice; intro; lra.
Qed.
Lemma reserve_D c h a i : (0<=h)%Z ->
  reserve c h (4+bump i+2*a) -> reserve c (h-1) a.
Proof.
  intro G. unfold reserve. replace (h-1+1)%Z with h by lia.
  rewrite scale_up by lia. pose proof (bump_pos i).
  destruct c; rewrite cast_twice; intro; lra.
Qed.
Lemma reserve_N c h i a b :
  reserve c h ((21#2)+bump i+a+extra b) -> reserve true h a.
Proof.
  unfold reserve. pose proof (bump_pos i). destruct (extra_bounds b). destruct c; intro; lra.
Qed.
Lemma reserved c u h w v g p q a : Reach c u h w v g p q a -> reserve c h a.
Proof.
  intro J. induction J.
  1: change (a<=4*8); lra.
  all: first [eapply reserve_T; [exact (old_height _ _ _ _ _ _ _ _ _ J)|exact IHJ]
    |eapply (reserve_D _ _ _ i); [assumption|exact IHJ]|exact (reserve_N _ _ _ _ _ IHJ)].
Qed.


(* Measure Q's remaining calls in P units.  A critical target b=3*2^j
   requires extra credit, but ONLY when q has not yet reached b. *)
Definition goal3 j := cast (3*2^j).
Definition liquid p q a :=
  4*a+(15#2)*q <= 11*p /\
  forall j, q < goal3 j -> 4*a+28*q-17*goal3 j <= 11*p.
Definition hot s p q a :=
  (4*a+3*s-6 <= 11*p /\ 4*a+3*s+10*q-46 <= 11*p /\ 21*q<8*s-4*a+68) \/
  (16*a+(15#2)*q <= 11*p /\ 16*a+11*q-2 <= 11*p).
Definition short p q a :=
  4*a+36 <= 11*p /\ 4*a+10*q-44 <= 11*p /\ 21*q < 264-4*a.
Definition book (c:bool) u h (w:bool) s p q a :=
  if c then
    if w then liquid ((p-1)*(1#4)) q a
    else if afterT u then liquid p q a \/ (h=2%Z /\ u=T1 /\ short p q a)
         else hot s p q a
  else if w then 4*a+3*s<=11*(p-1) else a+3*s<=11*p.

Lemma goal3_step j : goal3 (S j)==2*goal3 j.
Proof.
  unfold goal3. replace (3*2^S j)%nat with (3*2^j*2)%nat by (cbn [Nat.pow]; lia).
  apply cast_twice.
Qed.
Lemma target_gap n j : cast n<goal3 j -> cast n+1<=goal3 j.
Proof.
  unfold goal3. intro L. assert (n<3*2^j)%nat.
  { unfold cast, Qlt in L. cbn in L. lia. }
  pose proof (cast_mono (n+1) (3*2^j) ltac:(lia)). rewrite cast_plus in H0.
  change (cast 1) with 1 in H0. lra.
Qed.

Lemma liquid_double p n a y : liquid p (cast n) a -> 2*p<=y ->
  liquid y (2*cast n) (2*a).
Proof.
  intros (H & K) D. split; [lra|]. intros [|j] L.
  - pose proof (target_gap (n*2) 0 ltac:(rewrite cast_twice; exact L)) as X.
    rewrite cast_twice in X. change (goal3 0) with 3 in *. lra.
  - pose proof (goal3_step j). specialize (K j ltac:(lra)). lra.
Qed.

Lemma hot_double s p n a : 0<=a -> 16<=s -> hot s p (cast n) a ->
  liquid p (cast n) a.
Proof.
  intros A S H. pose proof (cast_pos n). split.
  - destruct H as [(_ & J & _)|(J & _)]; lra.
  - intros j J. pose proof (target_gap n j J).
    destruct H as [(_ & K & W)|(_ & K)]; lra.
Qed.


Lemma through_T p n a y : liquid p (cast n) (a*(1#2)) -> 2*p<=y ->
  liquid y (cast (n*2)) a.
Proof.
  intros L D. destruct (liquid_double _ _ _ _ L D) as (H & K).
  pose proof (cast_twice n). split; [lra|]. intros j J.
  specialize (K j ltac:(lra)). lra.
Qed.

Lemma ledger_PT u h g p q a : 0<a -> (h+2<=g)%Z -> tbound true u h ->
  book true u h false (cast (scale g)) (cast p) (cast q) (a*(1#2)) ->
  book true (pushT u) (h+1) false (cast (scale (g+1))) (cast (p*2)) (cast (q*2)) a.
Proof.
  intros A G B. destruct (B eq_refl) as (X & Y).
  unfold book, pushT. pose proof (cast_twice p) as P.
  destruct (afterT u) eqn:E; cbn [afterT].
  - intros [L|[H _]]; [left; eapply through_T; [exact L|lra]|specialize (Y eq_refl); lia].
  - intro L. destruct (Z.le_gt_cases 4 g).
    + left. eapply through_T; [eapply hot_double; [lra| |exact L]|lra].
      exact (cash g 4 H).
    + assert (g=3%Z) by lia. subst g. change (cast (scale 3)) with 8 in L.
      destruct L as [(L & M & N)|J].
      * right. split; [lia|]. split; [reflexivity|]. unfold short.
        rewrite !cast_twice. repeat split; lra.
      * left. eapply through_T; [eapply (hot_double 16); [lra|lra|now right]|lra].
Qed.

Lemma before_D h a i : (0<=h)%Z -> 0<a ->
  reserve true h (4+bump i+2*a) -> (1<=h)%Z.
Proof.
  intros G A H. destruct (Z.eq_dec h 0) as [->|]; [|lia].
  change (4+bump i+2*a+4<4*2) in H. pose proof (bump_pos i). lra.
Qed.


Lemma even_on_T c u h w v g p q a : Reach c u h w v g p q a ->
  afterT u=true -> Nat.even q=true.
Proof.
  intro J. destruct J; intros; try discriminate; try reflexivity;
    rewrite Nat.even_mul; destruct (Nat.even q); reflexivity.
Qed.
Lemma even_read u i r q : readN u i r q ->
  (afterT u=true -> Nat.even r=true) -> Nat.even (adj i q)=true -> afterT u=false.
Proof.
  intros [[L ->]|[-> ->]] H E; destruct (afterT u) eqn:F; auto.
  - specialize (L F). specialize (H eq_refl).
    unfold adj in E. rewrite L, Nat.even_add, H in E. discriminate.
  - specialize (H eq_refl). change (Nat.even q=true) in E.
    rewrite Nat.even_add, E in H. discriminate.
Qed.
Lemma ledger_P0 g k i q a : (1<=g)%Z -> Nat.even (adj i q)=true ->
  hot (cast (scale g)) (cast (1+k)) (cast q) (4+bump i+2*a) ->
  hot (cast (scale (g-1))) (cast (k/2)) (cast (adj i q/2+2)) a.
Proof.
  intros G E L. unfold hot in *. rewrite scale_down in L by lia.
  rewrite cast_twice, cast_plus in L. rewrite cast_plus.
  change (cast 2) with 2. change (cast 1) with 1 in L.
  adjust i q E. pose proof (half_low k).
  destruct L as [(A & B & C)|(A & B)]; [left|right]; repeat split; lra.
Qed.
Lemma ledger_Pa s k i r q a b : (q<=r)%nat -> Nat.even (adj i q)=true ->
  hot s (cast (1+k)) (cast r) ((21#2)+bump i+a+extra b) ->
  hot s (cast (k/2*2)) (cast (adj i q/2*2+2)) a.
Proof.
  intros D E L. unfold hot in *. rewrite cast_plus in L. rewrite cast_plus, !cast_twice.
  change (cast 2) with 2. change (cast 1) with 1 in L.
  adjust i q E. pose proof (half_low k). pose proof (cast_mono _ _ D).
  destruct (extra_bounds b). destruct L as [(A & B & C)|(A & B)];
    [left|right]; repeat split; lra.
Qed.


(* The two odd-D rules have the same lower bound on the new credit:
   in P units the new balance is at least (old - 1)/2. *)
Lemma liquid_D p q a b y r : 0<=b ->
  7+14*cast r == b+7*q -> p-1<=2*y ->
  liquid p q (4+b+2*a) -> liquid y (cast r) a.
Proof.
  intros B E D (M & K). split; [lra|]. intros j J.
  pose proof (target_gap _ _ J). pose proof (goal3_step j).
  specialize (K (S j) ltac:(lra)). lra.
Qed.
Lemma hot_D s p q a b y r : 8<=s -> 0<a -> 0<=b ->
  7+14*cast r == b+7*q -> p-1<=2*y ->
  hot s p q (4+b+2*a) -> liquid y (cast r) a.
Proof.
  intros S A B E D H. pose proof (cast_pos r).
  destruct H as [(L & M & K)|(L & M)]; split; try lra;
    intros j J; pose proof (target_gap _ _ J); lra.
Qed.
Lemma short_D p q a y r : 0<a -> 14*cast r == 7*q -> p-1<=2*y ->
  short p q (4+7+2*a) -> liquid y (cast r) a.
Proof.
  intros A E D (L & M & K). split; [lra|].
  intros j J. pose proof (target_gap _ _ J). lra.
Qed.


Lemma first_loss s p q a : p<=s -> q<=2 -> 4*a+3*s-6<=11*p -> hot s p q a.
Proof. intros. left. repeat split; lra. Qed.
Lemma again s p q a : 0<=q -> 16*a+11*q<=11*p -> hot s p q a.
Proof. intros. right. split; lra. Qed.
Lemma left_P u h s p q a : 0<a -> 8<=s ->
  book true u h false s p q a -> 4*a+(15#2)*q-24<=11*p.
Proof.
  unfold book. intros A S. destruct (afterT u).
  - intros [[K _]|[_ [_ [L [M _]]]]]; lra.
  - intros [(L & M & _)|[L _]]; lra.
Qed.

Lemma ledger_Pb c u h g k i r q a b :
  (1<=g)%Z -> (c=true -> (3<=g)%Z) -> 0<a -> span g (1+k) ->
  (c=false -> r=0%nat) -> (q<=r)%nat -> Nat.even (adj i q)=false ->
  book c u h false (cast (scale g)) (cast (1+k)) (cast r) ((21#2)+bump i+a+extra b) ->
  hot (cast (scale (g+2))) (cast (k*2*2)) (cast (adj i q/2*2)) a.
Proof.
  intros G X A (_ & Y & _) Z D E L. pose proof (cast_mono _ _ Y).
  pose proof (cast_mono _ _ D). adjust i q E. destruct (extra_bounds b).
  destruct c.
  - pose proof (left_P u h (cast (scale g)) _ _ ((21#2)+bump i+a+extra b)
      ltac:(lra) (cash g 3 (X eq_refl)) L) as J.
    apply again; [apply cast_pos|].
    rewrite !cast_twice. rewrite cast_plus in J. change (cast 1) with 1 in J. lra.
  - unfold book in L. specialize (Z eq_refl). subst r.
    replace (g+2)%Z with (g+1+1)%Z by lia. rewrite !scale_up by lia.
    rewrite cast_plus in L,H. change (cast 0) with 0 in *. change (cast 1) with 1 in *.
    pose proof (bare_one i q ltac:(lia) E).
    apply first_loss; rewrite !cast_twice; lra.
Qed.


Lemma ledger_QN c u h s p r i a b y z :
  p<=s -> 0<=r -> (c=false -> r==0) -> 0<=z -> z<=r+3 ->
  (c=false -> z<=2) -> p-5<=y<=p ->
  book c u h true s p r ((21#2)+bump i+a+extra b) ->
  hot s y z a.
Proof.
  intros G R Z L U M D. unfold book.
  destruct (extra_bounds b). pose proof (bump_pos i). destruct c.
  - intros [K _]. apply again; lra.
  - specialize (M eq_refl). intro J. apply first_loss; try lra.
Qed.


Ltac use_QN c u h k r q a i b N E0 J IHJ :=
  let E := fresh "Eqc" in let D := fresh "D" in let Z := fresh "Z" in
  adjust i q E0; destruct (extra_bounds b); specialize (IHJ ltac:(lra));
    destruct (capacity _ _ _ _ _ _ _ _ _ J) as (_ & G);
    pose proof (cast_mono _ _ (Nat.lt_le_incl _ _ G)) as D;
    pose proof (cast_mono q r ltac:(unfold readN in N; lia)) as M;
    pose proof (half_low k); pose proof (carry k); pose proof (bump_pos k);
    assert (Z:c=false -> cast r==0) by
      (intro E; rewrite (proj1 (zeros _ _ _ _ _ _ _ _ _ J E)); reflexivity);
    eapply (ledger_QN c u h _ _ _ i a b); [exact D|apply cast_pos|exact Z|apply cast_pos|
      | | |exact IHJ];
    rewrite ?cast_plus, ?cast_twice; change (cast 2) with 2; change (cast 4) with 4;
    assert (bump i<=7) by (unfold bump; destruct (Nat.even i); lra);
    first [intro E; assert (q=0%nat) by (pose proof (proj1 (zeros _ _ _ _ _ _ _ _ _ J E)); unfold readN in N; lia);
          subst q; unfold adj; destruct (Nat.even i); vm_compute; discriminate
      |solve [try split; lra] | idtac].

Lemma booked c u h w v g p q a : Reach c u h w v g p q a -> 0<a ->
  book c u h w (cast (scale g)) (cast p) (cast q) a.
Proof.
  intro J. induction J; intro A.
  - change (a+3*4<=11*4). lra.
  - specialize (IHJ ltac:(lra)). destruct (heights _ _ _ _ _ _ _ _ _ J) as (G & _).
    destruct c.
    + apply (ledger_PT u h g p q a); [exact A|lia|exact H|exact IHJ].
    + destruct (capacity _ _ _ _ _ _ _ _ _ J) as (Y & _).
      unfold book in *. rewrite scale_up by lia. rewrite !cast_twice. lra.
  - specialize (IHJ ltac:(lra)). pose proof (half_low p) as L. destruct c.
    + cbn [book] in IHJ. unfold book, pushT. destruct (afterT u);
        cbn [afterT]; left; eapply through_T; [exact IHJ|lra|exact IHJ|lra].
    + pose proof (old_height _ _ _ _ _ _ _ _ _ J).
      destruct (heights _ _ _ _ _ _ _ _ _ J) as (G & _).
      unfold book in *. rewrite (scale_down g) in IHJ by lia. rewrite cast_twice in IHJ. lra.
  - pose proof (bump_pos i). specialize (IHJ ltac:(lra)).
    pose proof (even_read u i q q (or_introl (conj H0 eq_refl))
      (even_on_T _ _ _ _ _ _ _ _ _ J) H1) as T.
    unfold book in IHJ. rewrite T in IHJ.
    destruct (heights _ _ _ _ _ _ _ _ _ J) as (G & _).
    apply ledger_P0; [lia|exact H1|exact IHJ].
  - adjust i q H1. specialize (IHJ ltac:(lra)).
    destruct c.
    + pose proof (before_D h a i H A (reserved _ _ _ _ _ _ _ _ _ J)) as D.
      destruct (heights _ _ _ _ _ _ _ _ _ J) as (G & _).
      assert (Y:cast (1+k)-1<=2*((cast (1+k*2)-1)*(1#4)))
        by (rewrite !cast_plus, cast_twice; change (cast 1) with 1; lra).
      unfold book in IHJ. destruct (afterT u) eqn:T.
      * destruct IHJ as [K|(_ & _ & K)].
        -- eapply liquid_D; [apply bump_pos| |exact Y|exact K]; lra.
        -- unfold bump in K,Aq. rewrite (H0 T) in K,Aq. cbn iota in K,Aq.
           eapply short_D; [exact A| |exact Y|exact K]; lra.
      * eapply hot_D; [exact (cash g 3 ltac:(lia))|exact A|apply bump_pos| |exact Y|exact IHJ]; lra.
    + pose proof (bare_one i q (proj1 (zeros _ _ _ _ _ _ _ _ _ J eq_refl)) H1).
      destruct (capacity _ _ _ _ _ _ _ _ _ J) as (Y & _).
      unfold book in *. rewrite cast_plus in IHJ. rewrite scale_up by lia.
      rewrite cast_plus, !cast_twice. change (cast 1) with 1 in *. lra.
  - adjust i q H1. specialize (IHJ ltac:(lra)). pose proof (half_low k).
    destruct c.
    + eapply liquid_D with (q:=cast q) (b:=bump i); [now apply bump_pos|lra| |exact IHJ].
      rewrite cast_plus. change (cast 2) with 2. lra.
    + pose proof (bare_one i q (proj1 (zeros _ _ _ _ _ _ _ _ _ J eq_refl)) H1).
      destruct (heights _ _ _ _ _ _ _ _ _ J) as (G & _).
      unfold book in *. rewrite cast_plus in IHJ. change (cast 2) with 2 in IHJ.
      rewrite scale_down in IHJ by lia. rewrite cast_twice in IHJ. lra.
  - pose proof (bump_pos i). destruct (extra_bounds b). specialize (IHJ ltac:(lra)).
    pose proof (even_read _ _ _ _ H0 (even_on_T _ _ _ _ _ _ _ _ _ J) H1) as T.
    unfold book in IHJ. rewrite T in IHJ.
    eapply ledger_Pa; [|exact H1|exact IHJ]. unfold readN in H0; lia.
  - pose proof (bump_pos i). destruct (extra_bounds b). specialize (IHJ ltac:(lra)).
    destruct (heights _ _ _ _ _ _ _ _ _ J) as (G & _).
    eapply (ledger_Pb c u h g k i r q a b); [destruct c; lia|intros ->; lia|exact A|
      exact (capacity _ _ _ _ _ _ _ _ _ J)| |unfold readN in H0; lia|exact H1|exact IHJ].
    intro E. exact (proj1 (zeros _ _ _ _ _ _ _ _ _ J E)).
  - use_QN c u h k r q a i b H0 H1 J IHJ.
  - use_QN c u h k r q a i b H0 H1 J IHJ.
Qed.


Lemma cast_mul m n : cast (m*n)==cast m*cast n.
Proof. unfold cast. rewrite Nat2Z.inj_mul. reflexivity. Qed.
Lemma ratio m p : 15*cast m<=22*cast p -> (15*m<=22*p)%nat.
Proof. intro H. apply cast_le. rewrite !cast_mul. exact H. Qed.
Lemma room_price g h a : room h a -> (h<=g)%Z -> (0<=g)%Z -> a<=8*cast (scale g).
Proof.
  intros (_ & K) H G. pose proof (cash (g+1) (h+1) ltac:(lia)) as D.
  rewrite (scale_up g) in D by lia. rewrite cast_twice in D.
  change (a<=4*cast (scale (h+1))) in K. lra.
Qed.
Lemma pow_gap j g : (7*cast (3*2^j)<=8*cast (scale g)) ->
  4*cast (3*2^j)<=3*cast (scale g).
Proof.
  unfold scale. destruct (Nat.le_gt_cases (j+2) (Z.to_nat g)).
  - assert (2^(j+2)<=2^Z.to_nat g)%nat by (apply Nat.pow_le_mono_r; lia).
    rewrite Nat.pow_add_r in H0. change (2^2)%nat with 4%nat in H0.
    intro. pose proof (cast_mono (4*(3*2^j)) (3*2^Z.to_nat g) ltac:(lia)) as K.
    rewrite (cast_mul 4), (cast_mul 3 (2^Z.to_nat g)) in K. exact K.
  - assert (2^Z.to_nat g<=2^(j+1))%nat by (apply Nat.pow_le_mono_r; lia).
    rewrite Nat.pow_add_r in H0. change (2^1)%nat with 2%nat in H0.
    intro K. assert (7*(3*2^j)<=8*2^Z.to_nat g)%nat.
    { apply cast_le. rewrite (cast_mul 7), (cast_mul 8). exact K. }
    pose proof (Nat.pow_nonzero 2 j ltac:(lia)). lia.
Qed.
Lemma T_not_Q c u h v g p q a :
  Reach c u h true v g p q a -> afterT u=true -> False.
Proof. intros J H. inversion J; subst; discriminate. Qed.
Lemma offset_guard c u h v g p q i m :
  afterT u=true -> (i=0%nat \/ u=T2) -> (c=true -> h=2%Z -> m=2%nat) ->
  (2<=m)%nat -> room h (7*cast m) ->
  Reach c u h false v g p q (7*cast m) ->
  (15*(q+m)<=22*p)%nat /\ (forall j, (q+m=3*2^j)%nat -> i=0%nat \/ (q+m<=p)%nat).
Proof.
  intros T U V M R J. pose proof (cast_mono 2 m M) as D. change (cast 2) with 2 in D.
  pose proof (booked _ _ _ _ _ _ _ _ _ J ltac:(lra)) as B.
  unfold book in B. rewrite T in B. destruct c.
  - destruct B as [(L & K)|[E [F (L & K & _)]]].
    + split; [apply ratio; rewrite cast_plus; lra|].
      intros j W. right. apply cast_le. rewrite cast_plus.
      assert (goal3 j==cast q+cast m) by (unfold goal3; rewrite <- W; apply cast_plus).
      specialize (K j ltac:(lra)). lra.
    + specialize (V eq_refl E). subst m. change (cast 2) with 2 in *.
      split; [apply ratio; rewrite cast_plus; change (cast 2) with 2; lra|].
      destruct U; [auto|congruence].
  - destruct (zeros _ _ _ _ _ _ _ _ _ J eq_refl) as [-> _].
    destruct (heights _ _ _ _ _ _ _ _ _ J) as (G & _).
    destruct (capacity _ _ _ _ _ _ _ _ _ J) as (A & _).
    pose proof (room_price g _ _ R ltac:(lia) A) as H.
    change (0+m)%nat with m. split; [apply ratio; lra|].
    intros j W. right. apply cast_le. rewrite W in *.
    pose proof (pow_gap j g H). lra.
Qed.


Lemma pass_off c u h i m x : afterT u=true -> (i=0%nat \/ u=T2) ->
  (c=true -> h=2%Z -> m=2%nat) ->
  (2<=m)%nat -> Num i (4+m) x -> AtCut c u h x (7*cast m).
Proof.
  intros T U V L N R [|] v g p q J; [exfalso; exact (T_not_Q _ _ _ _ _ _ _ _ J T)|].
  destruct (offset_guard c u h v g p q i m T U V L R J) as (D & K).
  pose proof (placed _ _ _ _ _ _ _ _ J) as W.
  assert (B:pbudget i (q+m) p).
  { split; [lia|]. intros j E. specialize (K j E). destruct i; cbn [need]; lia. }
  destruct (num_add _ _ _ q N) as (y & I & A).
  replace (q+(4+m))%nat with (4+(q+m))%nat in A by lia.
  destruct (proj1 W) as (_ & M & _).
  destruct (paid_P i (q+m) y ltac:(lia) A c v g p B W ltac:(lia) ltac:(intros; lia))
    as (z & b & a & H & F & Y).
  exists y,z,b,a. split; [exact I|]. split; [exact H|]. split; [exact F|].
  pose proof (cast_mono 2 m L). change (cast 2) with 2 in H0.
  pose proof (cast_pos q). destruct (extra_bounds b).
  unfold pc in Y. rewrite cast_plus in Y.
  destruct c; cbn [Cost.P amount].
  - split; [|intro]; destruct Y; lra.
  - destruct (zeros _ _ _ _ _ _ _ _ _ J eq_refl) as [-> _].
    change (cast 0) with 0 in *. split; [destruct Y; [left|right]|destruct Y]; lra.
Qed.


(* At a non-offset end the price is at least 3. *)
Lemma before_Q u h v g p q a : Reach false u h true v g p q a ->
  3<=a -> (1<=h)%Z.
Proof.
  intros J A. inversion J; subst;
    match goal with
    | R:Reach false _ ?d _ _ _ _ _ (4+bump ?i+2*a), E:Nat.even (adj ?i _)=false |- _ =>
      pose proof (bare_one _ _ (proj1 (zeros _ _ _ _ _ _ _ _ _ R eq_refl)) E);
      pose proof (reserved _ _ _ _ _ _ _ _ _ R) as B;
      unfold reserve in B; destruct (Z.le_gt_cases 2 d); [lia|];
      pose proof (cash 2 (d+1) ltac:(lia)) as D;
      change (cast (scale 2)) with 4 in D; lra
    end.
Qed.
Lemma q_guard c u h v g p q a : Reach c u h true v g p q a -> 3<=a ->
  (5<=p /\ 3*(p/2)>=6+4*q /\ ((2<=h)%Z -> 6<=p))%nat.
Proof.
  intros J A. pose proof (booked _ _ _ _ _ _ _ _ _ J ltac:(lra)) as B.
  destruct (heights _ _ _ _ _ _ _ _ _ J) as (G & _). unfold book in B.
  destruct c.
  - destruct B as [B _]. pose proof (cast_pos q).
    assert (59+30*q<=11*p)%nat.
    { apply cast_le. rewrite cast_plus, !cast_mul.
      change (cast 59) with 59. change (cast 30) with 30. change (cast 11) with 11. lra. }
    lia.
  - destruct (zeros _ _ _ _ _ _ _ _ _ J eq_refl) as [-> _].
    pose proof (before_Q _ _ _ _ _ _ _ J A). pose proof (cash g 3 ltac:(lia)) as S.
    change (cast (scale 3)) with 8 in S.
    assert (5<=p)%nat.
    { destruct (Nat.le_gt_cases 5 p); [lia|]. pose proof (cast_mono p 4 ltac:(lia)) as M.
      change (cast 4) with 4 in M. lra. }
    split; [lia|]. split; [lia|]. intro L. pose proof (cash g 4 ltac:(lia)) as T.
    change (cast (scale 4)) with 16 in T.
    destruct (Nat.le_gt_cases 6 p); [lia|]. pose proof (cast_mono p 5 ltac:(lia)) as M.
    change (cast 5) with 5 in M. lra.
Qed.


Lemma cash_round i j : cast i<cast j+1 -> (i<=j)%nat.
Proof.
  intro H. destruct (Nat.le_gt_cases i j); [lia|].
  pose proof (cast_mono (j+1) i ltac:(lia)) as D.
  rewrite cast_plus in D. change (cast 1) with 1 in D. lra.
Qed.

Ltac cash_nat :=
  apply cash_round; rewrite ?cast_plus, ?cast_mul, ?cast_plus;
  change (cast 1) with 1; change (cast 2) with 2;
  change (cast 3) with 3; change (cast 4) with 4;
  change (cast 5) with 5; change (cast 6) with 6;
  change (cast 7) with 7; change (cast 8) with 8;
  change (cast 10) with 10; change (cast 11) with 11;
  change (cast 14) with 14; change (cast 15) with 15;
  change (cast 22) with 22; change (cast 30) with 30;
  change (cast 36) with 36; change (cast 48) with 48;
  change (cast 59) with 59; lra.

Lemma hot_guard g p q a : (2<=g)%Z -> 3<=a ->
  hot (cast (scale g)) (cast p) (cast q) a ->
  (2<=p)%nat /\ ((q<=p)%nat \/ (q<=4)%nat \/ (q=5%nat /\ (3<=p)%nat /\ a<6)).
Proof.
  intros G A H. pose proof (cast_pos q).
  pose proof (cash g 2 G) as S. change (cast (scale 2)) with 4 in S.
  destruct H as [(L & M & K)|(_ & K)]; split; try solve [cash_nat].
  - destruct (Z.le_gt_cases 4 g).
    + pose proof (cash g 4 H). change (cast (scale 4)) with 16 in H1.
      left. cash_nat.
    + destruct (Z.eq_dec g 2) as [->|D].
      * change (cast (scale 2)) with 4 in K. right. left.
        cash_nat.
      * assert (g=3%Z) by lia. subst g. change (cast (scale 3)) with 8 in *.
        destruct (Nat.le_gt_cases q 4); [right; left; lia|].
        assert (q=5%nat).
        { assert (q<=5)%nat by cash_nat. lia. }
        subst q. change (cast 5) with 5 in *.
        destruct (Nat.le_gt_cases 5 p); [left; lia|].
        pose proof (cast_mono p 4 ltac:(lia)) as Y. change (cast 4) with 4 in Y.
        right. right. split; [reflexivity|]. split; [cash_nat|lra].
  - left. cash_nat.
Qed.


Definition Pguard p q :=
  (1<=p /\ q<>1 /\ (2<=q -> 2<=p) /\
    (2*q<=3*p+1 \/ (q=4 /\ p=2)))%nat.

Lemma p_guard c u h v g p q a : Reach c u h false v g p q a -> 3<=a ->
  Pguard p q /\
  (afterT u=false ->
    (2<=p)%nat /\ ((q<=p)%nat \/ (q<=4)%nat \/ (q=5%nat /\ (3<=p)%nat /\ a<6))).
Proof.
  intros J A. pose proof (booked _ _ _ _ _ _ _ _ _ J ltac:(lra)) as B.
  pose proof (not_one _ _ _ _ _ _ _ _ _ J eq_refl).
  unfold book in B. unfold Pguard. destruct c.
  - destruct (afterT u) eqn:T.
    + split; [|discriminate]. pose proof (cast_pos q).
      destruct B as [[L _]|(_ & _ & L & M & K)].
      * assert (2<=p)%nat by cash_nat. assert (2*q<=3*p+1)%nat by cash_nat. lia.
      * assert (5<=p)%nat by cash_nat. assert (10*q<=11*p+4*8)%nat by cash_nat. lia.
    + pose proof (reserved _ _ _ _ _ _ _ _ _ J) as R. unfold reserve in R.
      destruct (heights _ _ _ _ _ _ _ _ _ J) as (G & _).
      pose proof (old_height _ _ _ _ _ _ _ _ _ J).
      assert (0<=h)%Z.
      { destruct (Z.eq_dec h (-1)) as [->|]; [|lia].
        change (cast (scale (-1+1))) with 1 in R. lra. }
      pose proof (hot_guard g p q a ltac:(lia) A B) as K. split; [|auto].
      destruct K as (L & [D|[D|(D & E & _)]]); lia.
  - destruct (zeros _ _ _ _ _ _ _ _ _ J eq_refl) as [-> Z].
    specialize (Z eq_refl). pose proof (can_P _ _ _ _ _ _ _ _ J ltac:(lra)).
    split; [lia|congruence].
Qed.

Lemma final_budget c u h v g p q a i m :
  Reach c u h false v g p q a -> 3<=a ->
  (m<=q+1)%nat -> (i<>0%nat -> afterT u=true ->
     (m+3=q \/ m+1=q \/ m=q+1)%nat) ->
  (i<>0%nat -> (m=q+1)%nat -> 6<=a) ->
  pbudget i m p /\ (m<scale g*2)%nat.
Proof.
  intros J A M U V.
  destruct (p_guard _ _ _ _ _ _ _ _ J A) as ((P & Q & K & D) & H).
  destruct (capacity _ _ _ _ _ _ _ _ _ J) as (G & W & R).
  split.
  - split; [lia|]. intros j E.
    destruct i as [|i]; cbn [need]; [lia|].
    specialize (U ltac:(lia)). specialize (V ltac:(lia)).
    destruct (afterT u) eqn:T.
    + pose proof (even_on_T _ _ _ _ _ _ _ _ _ J T) as F. apply Nat.even_spec in F.
      destruct F as [b F]. specialize (U eq_refl). destruct j as [|j]; cbn [Nat.pow] in E; lia.
    + destruct (H eq_refl) as (B & [B1|[B1|(B1 & B2 & B3)]]).
      * lia.
      * destruct j; cbn [Nat.pow] in E; lia.
      * assert (m<>S q) by (intro T'; specialize (V ltac:(lia)); lra).
        destruct j; cbn [Nat.pow] in E; lia.
  - destruct (Z.le_gt_cases 2 g).
    + assert (4<=scale g)%nat by (apply cast_le; exact (cash g 2 H0)). lia.
    + assert (g=0%Z \/ g=1%Z) as [-> | ->] by lia.
      * change (scale 0) with 1%nat in *. lia.
      * change (scale 1) with 2%nat in *. lia.
Qed.


Lemma ending_Q i n x c v g p q : Num i (q+n) x ->
  (n=1%nat /\ i=1%nat \/ (3<=n<=5)%nat) ->
  (5<=p)%nat -> (6+4*q<=3*(p/2))%nat -> tight g p -> legal v p ->
  paid c v g p (bq *> x) (qc (q+n)%nat).
Proof.
  intros N M A D T L. destruct (Nat.le_gt_cases 3 (q+n)).
  - apply (paid_Q i); [lia|exact N|unfold qbudget; lia|exact L|exact T].
  - assert (i=1%nat) by lia. subst i.
    assert ((q+n)%nat=1%nat \/ (q+n)%nat=2%nat) as [E|E] by lia;
      rewrite E in *; apply below6 in N; cbn [bottom] in N; subst x.
    + rewrite Ccap. destruct (num_add _ _ _ p (NE _ _ _ NA4)) as (y & I & U).
      destruct (plain_fit 0 (p+8) y c v g ltac:(lia) U) as (a & F & _ & _ & _ & _ & K).
      * intro W. left. rewrite Nat.even_add, (L W). reflexivity.
      * exists y,false,a. split; [exact I|]. split; [exact F|left].
        specialize (K ltac:(lia)). rewrite cast_plus in K. change (cast 8) with 8 in K. lra.
    + pose proof (scale_min g 0 p T ltac:(change (1<=p)%nat; lia)).
      apply pay_q2; [lia|lia|exact L].
Qed.


Definition terminal i n u a :=
  (n=1%nat /\ i=1%nat \/ (3<=n<=5)%nat) /\
  (n=4%nat -> i=0%nat \/ afterT u=false) /\
  (n=5%nat -> i<>0%nat -> 6<=a) /\ 3<=a.

Lemma ending_P c u h v g p q a i n x : Reach c u h false v g p q a ->
  terminal i n u a -> Num i (q+n) x ->
  paid c v g p (bp *> x) (pc (q+n-4)%nat).
Proof.
  intros J (M & T & F & A) N.
  destruct (p_guard _ _ _ _ _ _ _ _ J A) as ((P & Q & D & _) & K).
  pose proof (placed _ _ _ _ _ _ _ _ J) as W.
  destruct (Nat.le_gt_cases 5 (q+n)).
  - set (m:=(q+n-4)%nat). replace (q+n)%nat with (4+m)%nat in N by (unfold m; lia).
    destruct (final_budget _ _ _ _ _ _ _ _ i m J A) as (B & G).
    + unfold m. lia.
    + intros E V. unfold m. destruct M as [[L _]|L]; [lia|].
      assert (n<>4%nat) by (intro R; destruct (T R); congruence). lia.
    + intros E R. apply F; [unfold m in R; lia|exact E].
    + apply (paid_P i); [unfold m; lia|exact N|exact B|exact W|exact G|lia].
  - assert ((q+n)%nat=1%nat \/ (q+n)%nat=3%nat \/ (q+n)%nat=4%nat)
      as [E|[E|E]] by lia; rewrite E in N |- *; apply below6 in N.
    + assert (i=1%nat) by lia. subst i. cbn [bottom] in N. subst x.
      destruct p as [|k]; [lia|]. destruct (span_pos _ _ (proj1 W)) as (G & L).
      destruct (emit_cap c v g 0 (1+k) ltac:(lia) (place_T _ _ _ _ W) ltac:(auto)
        ltac:(intros; lia)) as (y & I & R).
      do 3 eexists. split; [exact I|]. split; [exact R|left]. rewrite cast_twice.
      change (S k) with (1+k)%nat. lra.
    + cbn [bottom] in N. subst x. destruct p as [|k]; [lia|]. now apply pay_p3.
    + cbn [bottom] in N. subst x. apply pay_p4.
      * exact (parity _ _ _ _ _ _ _ _ _ J).
      * destruct (Nat.eq_dec n 4) as [L|]; [|right; lia].
        destruct (T L) as [Z|Z]; [auto|right; now destruct (K Z)].
Qed.


Lemma pass_terminal c u h x a i n : terminal i n u a -> Num i n x ->
  AtCut c u h x a.
Proof.
  intros T N R w v g p q J.
  destruct (num_add _ _ _ q N) as (r & I & M).
  destruct T as (L & U & V & A). assert (n<=5)%nat by lia.
  pose proof (cast_mono n 5 H) as B. change (cast 5) with 5 in B.
  pose proof (cast_pos q) as D. destruct w.
  - destruct (q_guard _ _ _ _ _ _ _ _ J A) as (K & G & _).
    destruct (ending_Q i n r c v g p q M L K G (capacity _ _ _ _ _ _ _ _ _ J)
      (parity _ _ _ _ _ _ _ _ _ J)) as (y & b & z & Y & F & Z).
    exists r,y,b,z. split; [exact I|]. split; [exact Y|]. split; [exact F|].
    unfold qc in Z. rewrite cast_plus in Z. destruct (extra_bounds b).
    destruct c; cbn [Cost.C amount]; destruct Z; lra.
  - destruct (ending_P _ _ _ _ _ _ _ _ i n r J (conj L (conj U (conj V A))) M)
      as (y & b & z & Y & F & Z).
    exists r,y,b,z. split; [exact I|]. split; [exact Y|]. split; [exact F|].
    unfold pc in Z. pose proof (cast_mono (q+n-4) (q+1) ltac:(lia)) as W.
    rewrite cast_plus in W. change (cast 1) with 1 in W. destruct (extra_bounds b).
    destruct c; cbn [Cost.P amount].
    + split; [destruct Z; lra|]. intro C.
      pose proof (not_one _ _ _ _ _ _ _ _ _ J eq_refl).
      destruct q as [|q]; [change (cast 0) with 0 in C; lra|].
      pose proof (cast_mono 2 (S q) ltac:(lia)) as E. change (cast 2) with 2 in E.
      destruct Z; lra.
    + destruct (zeros _ _ _ _ _ _ _ _ _ J eq_refl) as [-> _].
      change (cast 0) with 0 in *. split; [left|]; destruct Z; lra.
Qed.


(* O1, O2, O3 are the first three positions on a binary arm with a
   single T immediately after its lowest digit. *)
Inductive Osc : nat -> side -> Prop :=
| OC1 : Osc 1 o1
| OC2 : Osc 2 o2
| OC3 : Osc 3 o3
| OC4 k x : Num 0 (4+k/2*2) x -> Osc (4+k) (dig k *> t *> x).

Lemma osc_add n x r : Osc n x -> exists y, run r x y /\ Osc (r+n) y.
Proof.
  intro M. induction r as [|r [y [I U]]].
  - eexists. split; [constructor|exact M].
  - enough (exists z, run 1 y z /\ Osc (1+(r+n)) z) as (z & J & V).
    { exists z. split; [eapply sideRLs_trans_S; eassumption|exact V]. }
    clear M I. remember (r+n)%nat as u. clear Hequ r n x.
    destruct U.
    + exists o2. split; [edge|exact OC2].
    + exists o3. split; [edge|exact OC3].
    + exists (d0 *> t *> x4). split; [edge|exact (OC4 0 _ NA4)].
    + destruct (num_add _ _ _ (adj k 1/2*2) H) as (y & I & F).
      eexists. split; [exact (lift (adj_digit k 1) (lift (twice _) I))|].
      replace (1+(4+k))%nat with (4+(k+1))%nat by lia.
      assert (E:dig (adj k 1)=dig (k+1)).
      { unfold adj, dig, bit. rewrite Nat.even_add. destruct (Nat.even k); reflexivity. }
      rewrite E. apply OC4.
      replace (4+(k+1)/2*2)%nat with (adj k 1/2*2+(4+k/2*2))%nat; [exact F|].
      unfold adj. destruct (mod2 k); subst k; rewrite ?Nat.even_add, Nat.even_mul;
        change (Nat.even 2) with true; rewrite Bool.orb_true_r; cbn [Bool.eqb Nat.even]; lia.
Qed.


Lemma pay_A c v g k m x : place c v g k -> tight g k -> (1<=k)%nat ->
  (2*m<=3*(k+1))%nat -> Num 0 (4+m) x ->
  paid c v g k (bp *> x) (pc m).
Proof.
  intros W (_ & S) L H N. destruct (Nat.eq_dec m 0) as [-> | M].
  - apply below6 in N. change (x=last4 0) in N. subst x.
    apply pay_p4; [intro T; exact (proj1 (proj2 W T))|auto].
  - apply (paid_P 0); [lia|exact N| |exact W|lia|lia].
    split; [lia|intros; cbn [need]; lia].
Qed.

Definition oddfee r e := 8*e<=12 \/ 8*e+16<=14*cast r.
Lemma pay_o1 c v g k : place c v g (1+k) ->
  paid c v g (1+k) (bp *> o1) (oddfee 1%nat).
Proof.
  intro W. assert (J:insP 1 o1 (t *> x3)) by edge.
  destruct (num_add _ _ _ (k*2) NA3) as (y & I & N).
  destruct (plain_fit 0 (k*2+3) y c (pushT v) (g+1) ltac:(lia) N) as (a & F & K & _).
  - intro. left. rewrite Nat.even_add, Nat.even_mul. destruct (Nat.even k); reflexivity.
  - do 3 eexists. split; [exact (chain J (lift (twice k) I))|].
    split; [apply FT; [exact (place_T _ _ _ _ W)|exact F]|left].
    rewrite cast_plus, cast_twice in K. change (cast 3) with 3 in K.
    rewrite cast_plus. change (cast 1) with 1. lra.
Qed.

Lemma pay_o3 c v g k : place c v g (2+k) ->
  paid c v g (2+k) (bp *> o3) (oddfee 2%nat).
Proof.
  intro W. assert (J:insP 2 o3 (t *> t *> d0 *> x3)) by edge.
  destruct (span_pos g (1+k) (proj1 W)) as (G & H).
  assert (D:(2<=g)%Z) by lia.
  destruct (num_add _ _ _ (k*2*2) (NE _ _ _ NA3)) as (y & I & N).
  do 3 eexists. split; [exact (chain J (lift (twice k) (lift (twice _) I)))|].
  split.
  - apply FT; [exact (place_T _ _ _ _ W)|].
    apply FT; [intro; split; [lia|intro; lia]|].
    apply (Foff _ _ _ 0 (k*2)).
    + unfold pushT. destruct (afterT v); reflexivity.
    + auto.
    + intros; lia.
    + replace (6+k*2*2)%nat with (k*2*2+3*2)%nat by lia. exact N.
  - left. rewrite !cast_plus, !cast_twice. change (cast 2) with 2. lra.
Qed.


Lemma osc_odd a x : Osc (1+(2+a)*2) x ->
  exists y, x=d1 *> t *> y /\ Num 0 (4+a*2) y.
Proof.
  intro M. remember (1+(2+a)*2)%nat as n. destruct M; try lia.
  replace k with (1+a*2)%nat in * by lia.
  unfold dig. rewrite bit1. eexists. split; [reflexivity|].
  replace ((1+a*2)/2)%nat with a in * by lia. assumption.
Qed.
Lemma osc_even a x : Osc (4+a*2) x ->
  exists y, x=d0 *> t *> y /\ Num 0 (4+a*2) y.
Proof.
  intro M. remember (4+a*2)%nat as n. destruct M; try lia.
  replace k with (a*2)%nat in * by lia.
  unfold dig. rewrite bit0. eexists. split; [reflexivity|].
  replace (a*2/2)%nat with a in * by lia. assumption.
Qed.

Lemma odd_step k x y : insP k x y -> insP (1+k) (d1 *> t *> x) (t *> d1 *> y).
Proof.
  intro I. apply P1.
  replace d1 with (dig (1+k*2)) by (unfold dig; now rewrite bit1).
  apply QT. now replace ((1+k*2)/2)%nat with k by lia.
Qed.
Lemma paid_odd c v g p r x : Osc (1+r*2) x -> place c v g p ->
  (1<=p)%nat -> (1<=r -> 2<=p)%nat -> (4*r<=3*p+8)%nat ->
  paid c v g p (bp *> x) (oddfee (1+r)%nat).
Proof.
  intros M W L B R. destruct r as [|[|a]].
  - assert (x=o1) by (inversion M; reflexivity). subst x.
    destruct p; [lia|]. now apply pay_o1.
  - assert (x=o3) by (inversion M; reflexivity). subst x.
    destruct p as [|[|k]]; try lia. now apply pay_o3.
  - destruct (osc_odd a _ M) as (y & -> & N).
    destruct p as [|k]; [lia|].
    assert (D:tight g k) by (destruct W as ((G & H & _) & _); split; lia).
    assert (F:place c PD g k) by (split; [unfold span; destruct D; repeat split; lia|discriminate]).
    destruct (pay_A c PD g k (a*2) y F D ltac:(lia) ltac:(lia) N) as (z & b & d & I & U & K).
    exists (t *> d1 *> z),b,((4+7+2*d)*(1#2)).
    split; [exact (odd_step _ _ _ I)|]. split.
    + apply FT; [exact (place_T _ _ _ _ W)|]. apply (FD _ _ _ 1); [now intro|].
      replace (g+1-1)%Z with g by lia. exact U.
    + unfold oddfee, pc in *. change (S k) with (1+k)%nat.
      change (S (S a)) with (2+a)%nat. rewrite !cast_plus.
      rewrite cast_twice in K. change (cast 1) with 1. change (cast 2) with 2.
      destruct K; [left|right]; lra.
Qed.


Lemma from_D c u h v g p q a :
  Reach c u h false v g p q a ->
  (u=PD \/ Nat.even q=false) -> c=true /\ (2<=q)%nat /\ u=PD.
Proof.
  intro J. remember false as w. destruct J; try discriminate; unfold pushT;
    try (destruct (afterT u)); intros [E|E]; try discriminate;
    try (rewrite ?Nat.even_add, Nat.even_mul in E;
         change (Nat.even 2) with true in E; rewrite Bool.orb_true_r in E; discriminate);
    repeat split; lia.
Qed.
Lemma hot_D_bound g p q a : hot (cast (scale g)) (cast p) (cast q) a ->
  3<=a -> (3<=g)%Z ->
  (3<=p /\ 10*q<=11*p+10 /\ ((4<=g)%Z -> 5<=p /\ 14+10*q<=11*p))%nat.
Proof.
  intros H A G. pose proof (cash g 3 G) as D. change (cast (scale 3)) with 8 in D.
  pose proof (cast_pos q).
  destruct H as [(L & M & K)|(L & M)].
  - split; [cash_nat|]. split; [cash_nat|]. intro G4.
    pose proof (cash g 4 G4) as Y. change (cast (scale 4)) with 16 in Y.
    split; cash_nat.
  - split; [cash_nat|]. split; [cash_nat|]. intro. split; cash_nat.
Qed.
Lemma P_after_D c u h v g p q a : Reach c u h false v g p q a -> 3<=a ->
  (u=PD \/ Nat.even q=false) -> (1<=h)%Z ->
  c=true /\ (2<=q)%nat /\ (3<=p)%nat /\ (10*q<=11*p+10)%nat /\
  ((2<=h)%Z -> (5<=p /\ 14+10*q<=11*p)%nat).
Proof.
  intros J A E H. destruct (from_D _ _ _ _ _ _ _ _ J E) as (-> & L & ->).
  destruct (heights _ _ _ _ _ _ _ _ _ J) as (G & _).
  destruct (hot_D_bound g p q a (booked _ _ _ _ _ _ _ _ _ J ltac:(lra)) A ltac:(lia))
    as (X & Y & D).
  repeat split; auto; intros; apply D; lia.
Qed.


Definition pO q e := 8*e<=12+7*cast q.
Lemma pay_even_P c v g k q a x : Osc (4+a*2) x -> place c v g (1+k) ->
  (4<=g)%Z -> (5<=1+k)%nat -> (14+10*q<=11*(1+k))%nat ->
  (4+a*2<=q+3)%nat ->
  paid c v g (1+k) (bp *> x) (pO q).
Proof.
  intros M W G K H L. destruct (osc_even _ _ M) as (r & -> & N).
  destruct (num_add _ _ _ 4 N) as (y & I & U).
  assert (T:tight g (k/2*2)) by (destruct W as ((_ & D & _) & _); split; lia).
  assert (F:place c T1 g (k/2*2)).
  { split; [destruct T; unfold span; repeat split; lia|].
    intro. split; [rewrite Nat.even_mul; destruct (Nat.even (k/2)); reflexivity|intros; lia]. }
  assert (D:pbudget 0 (4+a*2) (k/2*2)).
  { split; [lia|]. intros j E. cbn [need]. lia. }
  assert (Y:(16<=scale g)%nat) by (apply cast_le; exact (cash g 4 G)).
  destruct T as (_ & T).
  destruct (paid_P 0 (4+a*2) y ltac:(lia) U _ _ _ _ D F ltac:(lia) ltac:(lia))
    as (z & b & d & J & R & P).
  do 3 eexists. split; [exact (P0 _ _ _ _ (lift (twice 2) I) (PT _ _ _ J))|].
  split.
  - apply FD; [exact (proj1 (place_D _ _ _ _ W))|].
    apply FT; [intro; split; [lia|discriminate]|]. replace (g-1+1)%Z with g by lia. exact R.
  - unfold pO. unfold pc in P. pose proof (cast_mono _ _ L) as B.
    rewrite (cast_plus 4), (cast_plus q) in B. rewrite cast_twice, cast_plus in P.
    change (cast 4) with 4 in *. change (cast 3) with 3 in B.
    rewrite cast_plus. change (cast 1) with 1.
    pose proof (carry k). pose proof (cast_pos q). destruct P; lra.
Qed.


Lemma p_large c u h v g p q a : Reach c u h false v g p q a -> 3<=a ->
  (2<=h)%Z -> (2<=p)%nat.
Proof.
  intros J A H. pose proof (booked _ _ _ _ _ _ _ _ _ J ltac:(lra)) as B.
  destruct (heights _ _ _ _ _ _ _ _ _ J) as (G & _).
  pose proof (cast_pos q). unfold book in B. destruct c.
  - destruct (afterT u) eqn:E.
    + destruct B as [[L _]|(_ & _ & L & _)]; cash_nat.
    + exact (proj1 (hot_guard g p q a ltac:(lia) A B)).
  - pose proof (cash g 2 ltac:(lia)) as S. change (cast (scale 2)) with 4 in S. cash_nat.
Qed.


Lemma ending_OP c u h v g p q n x : Reach c u h false v g p q 3 ->
  (2<=h)%Z -> (1<=n<=3)%nat -> (n=2%nat -> u=PD) ->
  Osc (q+n) x -> paid c v g p (bp *> x) (pO q).
Proof.
  intros J H L D M. pose proof (placed _ _ _ _ _ _ _ _ J) as W.
  destruct (mod2 (q+n)) as [a E|a E]; rewrite E in M.
  - assert (U:u=PD \/ Nat.even q=false).
    { destruct (Nat.eq_dec n 2) as [->|]; [auto|]. right.
      destruct (Nat.even q) eqn:F; [|auto]. apply Nat.even_spec in F.
      destruct F as (b & F). lia. }
    destruct (P_after_D _ _ _ _ _ _ _ _ J ltac:(lra) U ltac:(lia)) as (-> & Q & _ & _ & K).
    specialize (K H). destruct (heights _ _ _ _ _ _ _ _ _ J) as (G & _).
    destruct a as [|[|a]]; try lia. destruct p as [|k]; [lia|].
    apply (pay_even_P _ _ _ _ _ a); [exact M|exact W|lia|lia|lia|lia].
  - pose proof (p_large _ _ _ _ _ _ _ _ J ltac:(lra) H).
    destruct (p_guard _ _ _ _ _ _ _ _ J ltac:(lra)) as ((_ & _ & _ & K) & _).
    destruct (paid_odd c v g p a x M W ltac:(lia) ltac:(lia) ltac:(lia))
      as (y & b & z & I & F & R).
    exists y,b,z. split; [exact I|]. split; [exact F|].
    unfold pO. unfold oddfee in R.
    pose proof (cast_mono ((1+a)*2) (q+4) ltac:(lia)) as Y.
    rewrite cast_twice, (cast_plus q) in Y. change (cast 4) with 4 in Y.
    pose proof (cast_pos q).
    destruct R; lra.
Qed.


Definition qO q e := 8*e<=90+28*cast q.
Lemma open_Q c v g j k q x y a :
  insQ j x (d0 *> y) -> legal v k -> Add c PD (g-1) (k/2) y false a ->
  4+2*a<=10+7*cast j -> paid c v g (j+k) (bq *> x) (qO q).
Proof.
  intros J L (r & b & d & I & F & _ & H) A.
  do 3 eexists. split; [exact (chain J (lift (digit k) I))|].
  split; [apply FD; [exact L|exact F]|].
  unfold qO. rewrite cast_plus. pose proof (carry k). pose proof (cast_pos q). lra.
Qed.

Lemma small_OQ c v g p q n x :
  Osc n x -> (n<=3)%nat -> (6<=p)%nat -> legal v p -> (4<=g)%Z ->
  paid c v g p (bq *> x) (qO q).
Proof.
  intros M L P Z G. destruct M; [| | |lia].
  - replace p with (4+(p-4))%nat in * by lia.
    eapply (open_Q _ _ _ 4 _ _ _ x3 3); [edge|exact Z| |change (cast 4) with 4; lra].
    eapply (add_odd _ PD _ _ _ 0 3); [unfold wide; intuition (congruence || lia)|
      exact NA3|reflexivity|left; split; [reflexivity|lra]].
  - replace p with (2+(p-2))%nat in * by lia.
    eapply (open_Q _ _ _ 2 _ _ _ (d0 *> u0) (4+bump 0+2*3));
      [edge|exact Z| |change (cast 2) with 2; change (bump 0) with 0; lra].
    eapply (add_D _ PD _ _ 0 _ u0 _ 3); [unfold wide; intuition (congruence || lia)|discriminate|].
    apply (add_U _ PD). unfold wide. cbn [afterT]. intuition (congruence || lia).
  - replace p with (6+(p-6))%nat in * by lia.
    eapply (open_Q _ _ _ 6 _ _ _ (t *> x4) (3*(1#2))); [edge|exact Z| |change (cast 6) with 6; lra].
    apply add_T; [intro; split; [lia|discriminate]|].
    apply (add_4 _ T1 _ _ _ 0); [|auto].
    unfold wide. cbn [pushT afterT]. repeat split; try discriminate; auto; try lia.
    right; left. rewrite Nat.even_mul. destruct (Nat.even ((p-6)/2)); reflexivity.
Qed.


Lemma even_OQ c v g p q a x : Osc (4+a*2) x -> (4+a*2<=q+3)%nat ->
  (6<=p)%nat -> legal v p -> (4<=g)%Z ->
  paid c v g p (bq *> x) (qO q).
Proof.
  intros M L P Z G. destruct (osc_even _ _ M) as (r & -> & N).
  destruct (num_add _ _ _ (p/2*2*2) N) as (y & J & U).
  do 3 eexists. split; [exact (Q0 _ _ _ (lift (twice _) J))|].
  split.
  - apply FN; [exact Z|intro; lia|].
    apply FT; [intro; split; [lia|discriminate]|].
    apply (Foff _ _ _ 0 (p/2*2+a-1)); [reflexivity|auto|intros; lia|].
    replace (6+(p/2*2+a-1)*2)%nat with (p/2*2*2+(4+a*2))%nat by lia. exact U.
  - unfold qO. cbn [extra].
    replace (2+(p/2*2+a-1)*2)%nat with ((p/2*2)*2+a*2)%nat by lia.
    pose proof (cast_mono (a*2+1) q ltac:(lia)) as E.
    rewrite cast_plus, cast_twice in E. change (cast 1) with 1 in E.
    rewrite cast_plus, (cast_twice (p/2*2)), (cast_twice (p/2)), (cast_twice a).
    pose proof (carry p). lra.
Qed.


Lemma odd_OQ c v g k q a x : Osc (1+(2+a)*2) x -> (5+a*2<=q+3)%nat ->
  (6+4*q<=3*((2+k)/2))%nat -> legal v k -> (4<=g)%Z -> tight g (2+k) ->
  paid c v g (2+k) (bq *> x) (qO q).
Proof.
  intros M L P Z G T. destruct (osc_odd _ _ M) as (r & -> & N).
  assert (D:tight (g-1-1) (k/2/2)).
  { destruct (tight_down _ _ T) as (_ & H).
    rewrite scale_down in H by lia. split; lia. }
  assert (F:place c PD (g-1-1) (k/2/2)).
  { split; [destruct D; unfold span; repeat split; lia|discriminate]. }
  destruct (pay_A c PD (g-1-1) (k/2/2) (a*2) _ F D ltac:(lia) ltac:(lia) N)
    as (y & b & z & I & R & E).
  do 3 eexists. split; [exact (Q1 k _ _ (QT _ _ _ I))|]. split.
  - apply FD; [exact Z|]. apply FD; [discriminate|exact R].
  - unfold qO. unfold pc in E. rewrite cast_plus. change (cast 2) with 2.
    pose proof (cast_mono (a*2) q ltac:(lia)).
    pose proof (cast_pos q). pose proof (carry k). pose proof (carry (k/2)).
    destruct E; lra.
Qed.

Lemma ending_OQ c u h v g p q n x : Reach c u h true v g p q 3 ->
  (2<=h)%Z -> (1<=n<=3)%nat -> Osc (q+n) x ->
  paid c v g p (bq *> x) (qO q).
Proof.
  intros J H L M. destruct (q_guard _ _ _ _ _ _ _ _ J ltac:(lra)) as (_ & D & K).
  specialize (K H). destruct (heights _ _ _ _ _ _ _ _ _ J) as (B & _).
  pose proof (parity _ _ _ _ _ _ _ _ _ J) as Z.
  assert (G:(4<=g)%Z) by (destruct c; lia).
  destruct (Nat.le_gt_cases (q+n) 3).
  - eapply small_OQ; [exact M|lia|lia|exact Z|lia].
  - destruct (mod2 (q+n)) as [a E|a E]; rewrite E in M;
      destruct a as [|[|a]]; try lia.
    + apply (even_OQ _ _ _ _ _ a); [exact M|lia|lia|exact Z|lia].
    + destruct p as [|[|k]]; try lia. apply (odd_OQ _ _ _ _ _ a);
        [exact M|lia|lia|exact Z|lia|exact (capacity _ _ _ _ _ _ _ _ _ J)].
Qed.

Definition batch w c v g p q x f :=
  exists r, run q x r /\ paid c v g p ((if w : bool then bq else bp) *> r) f.

Lemma collect c u h w v g p q x : Reach c u h w v g p q 3 ->
  batch w c v g p q x (if w then qO q else pO q) -> Act w c v g p q x 3.
Proof.
  intros J (r & I & y & b & z & Y & F & K).
  exists r,y,b,z. split; [exact I|]. split; [exact Y|]. split; [exact F|].
  destruct (extra_bounds b). destruct w.
  - unfold qO in K. destruct c; cbn [Cost.C amount]; lra.
  - unfold pO in K. destruct c; cbn [Cost.P amount].
    + split; [|intro]; lra.
    + destruct (zeros _ _ _ _ _ _ _ _ _ J eq_refl) as [-> _].
      change (cast 0) with 0 in *. split; [left|]; lra.
Qed.

Lemma pass_O c u h n x : (2<=h)%Z -> (1<=n<=3)%nat -> (n=2%nat -> u=PD) ->
  Osc n x -> AtCut c u h x 3.
Proof.
  intros H N D O _ w v g p q J. eapply collect; [exact J|].
  destruct (osc_add _ _ q O) as (r & I & M). exists r. split; [exact I|].
  destruct w.
  - exact (ending_OQ _ _ _ _ _ _ _ _ _ J H N M).
  - exact (ending_OP _ _ _ _ _ _ _ _ _ J H N D M).
Qed.

(* A shifted X, after removing the two T's produced by Pb. *)
Lemma X_shift c g p r j x : place c T2 g p -> (4<=p)%nat ->
  (2*r<=3+p)%nat -> Num (S j) (r*2+1) x ->
  paid c T2 g p (bp *> x) (pc (r*2)%nat).
Proof.
  intros W L R N. pose proof (proj1 W) as (G & P & B).
  pose proof (proj2 (proj2 W eq_refl)) as H.
  destruct r as [|[|r]].
  - apply below6 in N. change (x=cap j) in N. subst x.
    destruct (emit_cap c T2 g j p ltac:(lia) ltac:(intro C; specialize (H C); split; [lia|intro; lia])
      ltac:(now right) ltac:(intros C; specialize (H C); lia)) as (y & I & F).
    do 3 eexists. split; [exact I|]. split; [exact F|left]. rewrite cast_twice. lra.
  - apply below6 in N. change (x=last3 (S j)) in N. subst x. destruct p as [|k]; [lia|].
    destruct (pay_p3 c T2 g k (S j) W)
      as (y & b & z & I & F & K).
    exists y,b,z. split; [exact I|]. split; [exact F|left].
    change (S k) with (1+k)%nat. unfold pc in K. change (cast 0) with 0 in K. destruct K; lra.
  - set (m:=(1+r*2)%nat).
    replace (S (S r)*2+1)%nat with (4+m)%nat in N by (unfold m; lia).
    assert (M:(1<=m<=p)%nat) by (unfold m; lia).
    destruct (paid_P _ _ _ (proj1 M) N c T2 g p
      ltac:(split; [lia|intros; cbn [need]; lia])
      W ltac:(lia) ltac:(intros; lia))
      as (y & b & z & I & F & K).
    exists y,b,z. split; [exact I|]. split; [exact F|].
    pose proof (cast_mono m (S (S r)*2) ltac:(unfold m; lia)).
    unfold pc in *. destruct K; [left|right]; lra.
Qed.

Lemma core_call c v g p r i : place c v g p -> (2<=p)%nat ->
  (4*r<=3*p+8)%nat -> exists x, run (r*2) (core5 i) x /\
    paid c v g p (bp *> x) (oddfee (1+r)%nat).
Proof.
  intros W L R. destruct i as [|j].
  - destruct (osc_add _ _ (r*2) OC1) as (x & I & O).
    replace (r*2+1)%nat with (1+r*2)%nat in O by lia.
    exists x. split; [exact I|]. apply paid_odd; auto; lia.
  - destruct p as [|k]; [lia|].
    pose proof (proj1 W) as Sg. destruct (span_pos _ _ Sg) as (G & G1).
    assert (G2:(2<=g)%Z) by lia.
    assert (D:place c T2 (g+1+1) (k*2*2)).
    { split.
      - destruct Sg as (_ & M & _). unfold span. rewrite !scale_up by lia. repeat split; lia.
      - intro. split; [rewrite Nat.even_mul; destruct (Nat.even (k*2)); reflexivity|lia]. }
    destruct (num_add _ _ _ (r*2) (NU j)) as (x & I & N).
    exists (a1 *> x). split.
    + pose proof (mid1 (r*2)) as E. unfold relay in E. rewrite bit1 in E.
      replace ((1+r*2)/2*2)%nat with (r*2)%nat in E by lia. exact (lift E I).
    + destruct (X_shift _ _ _ r _ _ D ltac:(lia) ltac:(lia) N)
        as (y & b & z & J & F & K).
      do 3 eexists. split; [exact (Pb _ _ _ J)|]. split.
      * apply FT; [exact (place_T _ _ _ _ W)|].
        apply FT; [intro; split; [lia|intro; lia]|].
        replace (pushT (pushT v)) with T2 by (destruct v; reflexivity). exact F.
      * unfold oddfee. unfold pc in K. change (S k) with (1+k)%nat.
        rewrite !cast_plus. rewrite !cast_twice in K. change (cast 1) with 1.
        pose proof (cast_pos r). destruct K; [left|right]; lra.
Qed.

Definition xp q e := 8*e<=6 \/ 8*e<=7*cast q.
Definition xq q e := e<=10 \/ 2*e<=7*cast q.

Lemma X_P c v g p r i : place c v g p -> (2<=g)%Z -> (1<=p)%nat ->
  (4*r<=3*(p*2)+8)%nat ->
  batch false c v g p (1+r) (bp *> last5 i) (xp (1+r)%nat).
Proof.
  intros W G L R. pose proof (proj1 W) as (_ & M & _).
  assert (D:place c (pushT v) (g+1) (p*2)).
  { split.
    - unfold span. rewrite scale_up by lia. repeat split; lia.
    - intro. split; [rewrite Nat.even_mul; destruct (Nat.even p); reflexivity|lia]. }
  destruct (core_call c _ _ _ r i D ltac:(lia) R) as (x & I & y & b & z & J & F & K).
  eexists. split; [exact (chain (unroll5 i) (lift (twice r) I))|].
  do 3 eexists. split; [exact (PT _ _ _ J)|]. split.
  - apply FT; [destruct p; [lia|exact (place_T _ _ _ _ W)]|exact F].
  - unfold oddfee in K. rewrite cast_twice in K. destruct K; [left|right]; lra.
Qed.

(* With no preliminary calls Q and the leading 10 are already a D0. *)
Lemma X_zero c v g p i n x : legal v p -> (4<=p)%nat ->
  (n=5%nat \/ n=6%nat) -> Num i n x ->
  batch true c v g p 0 (bp *> x) (xq 0%nat).
Proof.
  intros L P D N. destruct (num_add _ _ _ (p/2) N) as (y & I & M).
  destruct (plain_fit i (p/2+n) y c PD (g-1) ltac:(lia) M ltac:(discriminate))
    as (z & F & _ & _ & _ & A & B).
  exists (bp *> x). split; [constructor|].
  do 3 eexists. split; [exact (lift (digit p) I)|]. split; [apply FD; [exact L|exact F]|left].
  pose proof (carry p). destruct D as [-> | ->].
  - specialize (A ltac:(lia)). rewrite cast_plus in A. change (cast 5) with 5 in A. lra.
  - specialize (B ltac:(lia)). rewrite cast_plus in B. change (cast 6) with 6 in B. lra.
Qed.

Lemma X_Q c v g p q i : legal v p -> tight g p -> (4<=p)%nat ->
  (4*q<=3*(p/2)+12)%nat ->
  batch true c v g p q (bp *> last5 i) (xq q).
Proof.
  intros L (G & T) P R. destruct q as [|r].
  - eapply X_zero; [exact L|lia|now left|apply last5_num].
  - assert (D:place c PD (g-1) (p/2)).
    { assert (1<=g)%Z by (destruct (Z.eq_dec g 0); [subst; vm_compute in T; lia|lia]).
      rewrite scale_down in T by lia. split; [unfold span; repeat split; lia|discriminate]. }
    destruct (core_call c _ _ _ r i D ltac:(lia) ltac:(lia))
      as (x & I & y & b & z & J & F & K).
    eexists. split; [exact (chain (unroll5 i) (lift (twice r) I))|].
    do 3 eexists. split; [exact (QT _ _ _ J)|]. split; [apply FD; [exact L|exact F]|].
    unfold oddfee in K. pose proof (carry p). change (S r) with (1+r)%nat.
    destruct K; [left|right]; lra.
Qed.

Lemma pass_X c h i : (0<=h)%Z -> AtCut c PD h (bp *> last5 i) 3.
Proof.
  intros H _ w v g p q J. eapply collect; [exact J|]. destruct w.
  - destruct (q_guard _ _ _ _ _ _ _ _ J ltac:(lra)) as (P & L & _).
    destruct (X_Q c v g p q i (parity _ _ _ _ _ _ _ _ _ J)
      (capacity _ _ _ _ _ _ _ _ _ J) ltac:(lia) ltac:(lia))
      as (r & I & y & b & z & Y & F & K).
    exists r. split; [exact I|]. exists y,b,z. split; [exact Y|]. split; [exact F|].
    unfold xq in K. unfold qO. pose proof (cast_pos q). destruct K; lra.
  - destruct (from_D _ _ _ _ _ _ _ _ J (or_introl eq_refl)) as (-> & L & _).
    destruct (p_guard _ _ _ _ _ _ _ _ J ltac:(lra)) as [(P & _ & _ & R) _].
    destruct (heights _ _ _ _ _ _ _ _ _ J) as (G & _).
    destruct q as [|q]; [lia|].
    destruct (X_P true v g p q i (placed _ _ _ _ _ _ _ _ J) ltac:(lia) P ltac:(lia))
      as (r & I & y & b & z & Y & F & K).
    exists r. split; [exact I|]. exists y,b,z. split; [exact Y|]. split; [exact F|].
    unfold xp in K. unfold pO. change (S q) with (1+q)%nat.
    pose proof (cast_pos (1+q)). destruct K; lra.
Qed.

(* The first call turns X6 into D0 X5; the ensuing pairs go to X5. *)
Lemma Yodd i r x : run r (bp *> last5 i) x ->
  run (1+r*2) (bp *> d0 *> last3 i) (d0 *> x).
Proof.
  intro I. pose proof (digit (r*2)) as D. unfold dig in D. rewrite bit0 in D.
  replace (r*2/2)%nat with r in D by lia. exact (chain (firstX i) (lift D I)).
Qed.
Lemma Yeven i r x : run r (bp *> last5 i) x ->
  run (2+r*2) (bp *> d0 *> last3 i) (d1 *> x).
Proof.
  intro I. pose proof (digit (1+r*2)) as D. unfold dig in D. rewrite bit1 in D.
  replace ((1+r*2)/2)%nat with r in D by lia. exact (chain (firstX i) (lift D I)).
Qed.

Lemma Y_P v g k q i : place true v g (1+k) -> (3<=g)%Z ->
  (2<=k /\ 2<=q /\ 10*q<=11*(1+k)+10)%nat ->
  batch false true v g (1+k) q (bp *> d0 *> last3 i) (pO q).
Proof.
  intros W G (P & L & R).
  destruct (mod2 q) as [a E|a E].
  - destruct a as [|r]; [lia|]. replace q with (2+r*2)%nat by lia.
    assert (Z:legal (pushT v) (1+k*2)).
    { intro. rewrite Nat.even_add, Nat.even_mul. destruct (Nat.even k); reflexivity. }
    destruct (X_Q true _ _ _ r i Z (place_Q _ _ _ _ W) ltac:(lia) ltac:(lia))
      as (x & I & y & b & z & J & F & K).
    eexists. split; [exact (Yeven _ _ _ I)|].
    do 3 eexists. split; [exact (P1 k _ _ J)|]. split; [apply FT; [exact (place_T _ _ _ _ W)|exact F]|].
    unfold pO. unfold xq in K. rewrite !cast_plus, cast_twice.
    rewrite cast_plus, cast_twice in K. change (cast 1) with 1 in *. change (cast 2) with 2.
    pose proof (cast_pos r). destruct K; lra.
  - subst q. destruct (place_D _ _ _ _ W) as (Z & D).
    destruct (X_P true _ _ _ (1+a) i D ltac:(lia) ltac:(lia) ltac:(lia))
      as (x & I & y & b & z & J & F & K).
    replace (1+(1+a))%nat with (a+2)%nat in I,K by lia.
    destruct (split_run _ _ _ _ I) as (s & I1 & I2).
    eexists. split; [exact (Yodd _ _ _ I1)|].
    do 3 eexists. split; [exact (P0 k _ _ _ I2 J)|]. split; [apply FD; [exact Z|exact F]|].
    unfold pO. unfold xp in K. rewrite !cast_plus, cast_twice.
    rewrite cast_plus in K. change (cast 1) with 1. change (cast 2) with 2 in K.
    pose proof (carry k). pose proof (cast_pos a). destruct K; lra.
Qed.

Lemma Y_Q c v g p q i : legal v p -> tight g p -> (3<=g)%Z ->
  (5<=p /\ 6+4*q<=3*(p/2))%nat ->
  batch true c v g p q (bp *> d0 *> last3 i) (qO q).
Proof.
  intros Z D G (P & R). destruct (mod2 q) as [a E|a E].
  - destruct a as [|r].
    + subst q. destruct (X_zero c v g p i 6 _ Z ltac:(lia) ltac:(now right) (NE _ _ _ (last3_num i)))
        as (x & I & y & b & z & J & F & K).
      exists x. split; [exact I|]. exists y,b,z. split; [exact J|]. split; [exact F|].
      unfold qO. unfold xq in K. change (0*2)%nat with 0%nat. change (cast 0) with 0 in *. destruct K; lra.
    + replace q with (2+r*2)%nat by lia. destruct p as [|[|k]]; try lia.
      change (tight g (2+k)) in D.
      destruct (X_Q c PD _ _ r i ltac:(discriminate) (tight_down _ _ D) ltac:(lia) ltac:(lia))
        as (x & I & y & b & z & J & F & K).
      eexists. split; [exact (Yeven _ _ _ I)|].
      do 3 eexists. split; [exact (Q1 k _ _ J)|]. split; [apply FD; [exact Z|exact F]|].
      unfold qO. unfold xq in K. change (S (S k)) with (2+k)%nat.
      rewrite !cast_plus, cast_twice. change (cast 2) with 2.
      pose proof (carry k). pose proof (cast_pos r). destruct K; lra.
  - subst q. destruct (add_X true PN g (a+p/2*2) i ltac:(lia) eq_refl ltac:(right; lia))
      as (y & b & z & I & F & _ & K).
    destruct (split_run _ _ _ _ I) as (x & I1 & I2).
    eexists. split; [exact (Yodd _ _ _ I1)|].
    do 3 eexists. split; [exact (Q0 p _ _ I2)|]. split; [apply FN; [exact Z|intro; lia|exact F]|].
    unfold qO. rewrite cast_plus, cast_twice. change (cast 1) with 1.
    rewrite cast_plus, cast_twice in K. destruct (extra_bounds b). pose proof (carry p). lra.
Qed.

Lemma pass_Y c h i : (1<=h)%Z -> AtCut c PD h (bp *> d0 *> last3 i) 3.
Proof.
  intros H _ w v g p q J. eapply collect; [exact J|].
  destruct (heights _ _ _ _ _ _ _ _ _ J) as (G & _). destruct w.
  - destruct (q_guard _ _ _ _ _ _ _ _ J ltac:(lra)) as (P & R & _).
    apply Y_Q; [exact (parity _ _ _ _ _ _ _ _ _ J)|exact (capacity _ _ _ _ _ _ _ _ _ J)
      |destruct c; lia|lia].
  - destruct (P_after_D _ _ _ _ _ _ _ _ J ltac:(lra) (or_introl eq_refl) H)
      as (-> & L & P & R & _).
    destruct p as [|k]; [lia|].
    apply Y_P; [exact (placed _ _ _ _ _ _ _ _ J)|lia|lia].
Qed.

(* Induct on the parse of the old suffix, not on the number of calls. *)
Theorem closure : Closes.
Proof.
  assert (A:forall c u h i, AtCut c u h (last3 i) 3).
  { intros. eapply pass_terminal; [|apply last3_num]. unfold terminal; intuition (lia || lra). }
  assert (K:forall c u h x b a, Fit c u h x b a -> AtCut c u h x a).
  { intros c u h x b a I. induction I; eauto using pass_T, pass_D, pass_N, pass_V, pass_X, pass_Y.
    - eapply pass_terminal; [|exact (NU 0)]. unfold terminal; intuition (lia || lra).
    - eapply pass_terminal; [|apply last4_num]. unfold terminal; intuition (lia || lra).
    - eapply pass_terminal; [|apply last5_num]. destruct i; unfold terminal; intuition (lia || lra).
    - apply (pass_O _ _ _ 1); [assumption|lia|discriminate|exact OC1].
    - apply (pass_O _ _ _ 2); [assumption|lia|auto|exact OC2].
    - apply (pass_O _ _ _ 3); [assumption|lia|discriminate|exact OC3].
    - apply (pass_off _ _ _ i (2+k*2)); [assumption|assumption| |lia|exact H2].
      intros C' K. specialize (H1 C' K). lia. }
  intros x b a F A0. apply (K _ _ _ _ _ _ F).
  - split; [lia|change (a<=4*8); lra].
  - now apply entry.
Qed.
End Layout.

Theorem nonhalt: ~halts tm c0.
Proof. exact (Layout.by_cut Layout.closure). Qed.
End Long49.
