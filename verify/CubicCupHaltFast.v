From Coq Require Import ZArith Lia PArray.
Require Uint63.

(* One computation for CubicCup.WF36--38.  A group of three middle
   units moves two to the left and one to the right. *)
Local Open Scope Z_scope.
Inductive Done : Z -> Z -> Z -> Prop :=
| stop a : Done a 0 0
| r0 a q c : 0 < q+ c -> Done (a+2*q+2) (q+ c-1) 0 -> Done a (3*q) c
| r1 a q c : Done 0 (a+3*q+ c+3) 0 -> Done a (3*q+1) c
| r2 a q c : Done 0 (a+2*q+1) (q+ c+2) -> Done a (3*q+2) c.

(* After r1 we only have to keep the sum.  Until then it increases by
   one per step.  Return the increment of the sum (including r1),
   1 for a halt, or 0 for an exhausted budget. *)
Module Jump.
Import Uint63.
Local Notation z := Uint63.to_Z.
Local Open Scope uint63_scope.
Fixpoint first (t:nat) (a b c d:int) : int :=
  match t with
  | O => 0
  | S t =>
    let q := b / 3 in
    let r := b mod 3 in
    if r =? 1 then d else
    let v := q + c in
    let u := a + q + q in
    if r =? 0 then
      if v =? 0 then 1 else first t (u+2) (v-1) 0 (d+1)
    else first t 0 (u+1) (v+2) (d+1)
  end.
Local Close Scope uint63_scope.

Local Notation "'W'" := 9223372036854775808. (* 2^63 *)
Ltac num :=
  change (z 0%uint63) with 0 in *;
  change (z 1%uint63) with 1 in *;
  change (z 2%uint63) with 2 in *;
  change (z 3%uint63) with 3 in *;
  change wB with W in *.

Ltac uint :=
  repeat first [rewrite add_spec | rewrite sub_spec | rewrite div_spec | rewrite mod_spec];
  num;
  repeat match goal with
  | |- context[?x mod W] => rewrite (Z.mod_small x W) by lia
  end.

Ltac same_done F :=
  match type of F with ?P => match goal with |- ?R =>
    replace R with P by (f_equal; nia); exact F end end.

(* A return within t steps works with arbitrary additional multiples of
   3^t. A halt at a small representative, on the other hand, is not lifted. *)
Lemma first_spec t a b c d :
  2 <= z d -> z a + z b + z c + z d + 2 * Z.of_nat t < W ->
  let e := z (first t a b c d) in
  e = 0 \/ (e = 1 /\ Done (z a) (z b) (z c)) \/
  (z d <= e <= z d + Z.of_nat t /\
   forall i j k, 0 <= i -> 0 <= j -> 0 <= k ->
   let m := 3 ^ Z.of_nat t in
   Done 0 (z a+z b+z c+(i+j+k)*m+e-z d+2) 0 ->
   Done (z a+i*m) (z b+j*m) (z c+k*m)).
Proof.
  revert a b c d. induction t; intros a b c d Hd H.
  { left. reflexivity. }
  cbn [first]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  rewrite Nat2Z.inj_succ in H.
  pose proof (to_Z_bounded a). pose proof (to_Z_bounded b).
  pose proof (to_Z_bounded c).
  pose proof (Z.mod_pos_bound (z b) 3 ltac:(lia)).
  pose proof (Z.div_mod (z b) 3 ltac:(lia)).
  assert (Hpow : 0 < 3 ^ Z.of_nat t) by (apply Z.pow_pos_nonneg; lia).
  destruct (eqbP (b mod 3) 1) as [E|E]; rewrite mod_spec in E; num.
  { right. right. split; [lia|]. intros i j k Hi Hj Hk F.
    replace (z b+j*(3*3^Z.of_nat t)) with (3*(z b/3+j*3^Z.of_nat t)+1) by nia.
    apply r1. same_done F. }
  destruct (eqbP (b mod 3) 0) as [R|R]; rewrite mod_spec in R; num.
  - destruct (eqbP (b/3+ c) 0) as [V|V]; rewrite add_spec,div_spec in V;
      num; rewrite Z.mod_small in V by lia.
    { right; left. split; [reflexivity|].
      replace (z b) with 0 by lia. replace (z c) with 0 by lia. constructor. }
    specialize (IHt (a+b/3+b/3+2)%uint63 (b/3+ c-1)%uint63 0%uint63 (d+1)%uint63
      ltac:(uint; lia) ltac:(uint; lia)).
    destruct IHt as [->|[[-> F]|[D F]]].
    + now left.
    + right; left. split; [reflexivity|].
      replace (z b) with (3*(z b/3)) by lia. apply r0; [lia|].
      revert F; uint; intro F; same_done F.
    + right; right. split; [revert D; uint; lia|].
      intros i j k Hi Hj Hk G.
      replace (z b+j*(3*3^Z.of_nat t)) with (3*(z b/3+j*3^Z.of_nat t)) by nia.
      apply r0; [nia|].
      specialize (F (3*i+2*j) (j+3*k) 0 ltac:(lia) ltac:(lia) ltac:(lia)).
      revert F; uint. intro F. specialize (F ltac:(same_done G)). same_done F.
  - specialize (IHt 0%uint63 (a+b/3+b/3+1)%uint63 (b/3+ c+2)%uint63 (d+1)%uint63
      ltac:(uint; lia) ltac:(uint; lia)).
    destruct IHt as [->|[[-> F]|[D F]]].
    + now left.
    + right; left. split; [reflexivity|].
      replace (z b) with (3*(z b/3)+2) by lia. apply r2.
      revert F; uint; intro F; same_done F.
    + right; right. split; [revert D; uint; lia|].
      intros i j k Hi Hj Hk G.
      replace (z b+j*(3*3^Z.of_nat t)) with (3*(z b/3+j*3^Z.of_nat t)+2) by nia.
      apply r2.
      specialize (F 0 (3*i+2*j) (j+3*k) ltac:(lia) ltac:(lia) ltac:(lia)).
      revert F; uint. intro F. specialize (F ltac:(same_done G)). same_done F.
Qed.

Local Opaque first.

(* A zero entry is always valid. Compose consecutive returns by
   filling a single array of 3^13 increments in descending order. *)
Local Notation M := (3^13)%Z.
Definition modulus := Eval vm_compute in of_Z M.
Local Open Scope array_scope.
Local Open Scope uint63_scope.
Local Notation table := (array int).

Polymorphic Lemma get_write A (p:array A) i j v :
  p.[i<-v].[j] = p.[j] \/ (i=j /\ p.[i<-v].[j]=v).
Proof.
  destruct (Uint63.eq_dec i j) as [->|H].
  - destruct (j <? length p) eqn:E.
    + right. split; [reflexivity|now apply get_set_same].
    + left. rewrite !get_out_of_bounds, default_set; try rewrite length_set; auto.
  - left. now apply get_set_other.
Qed.

Definition fill (p:table) i :=
  let d := first 13 0 i 0 2 in
  if d <=? 1 then p else p.[i <- d + p.[i+d]].

Definition build n :=
  N.iter n (fun '(i,p) => let j := i-1 in (j, fill p j))
    (modulus, make modulus 0).
Local Close Scope uint63_scope.

Definition Valid (p:table) := forall i,
  let d := z (p.[i]) in
  d=0 \/ (2 <= d /\ z i+d <= M+15 /\
    forall j, 0 <= j -> Done 0 (z i+j*M+d) 0 -> Done 0 (z i+j*M) 0).

Lemma fill_spec p i : Valid p -> z i < M -> Valid (fill p i).
Proof.
  intros V Hi j. unfold fill.
  destruct (lebP (first 13 0 i 0 2) 1) as [L|L]; [apply V|].
  destruct (get_write _ p i j (first 13 0 i 0 2 + p.[i+first 13 0 i 0 2])%uint63)
    as [->|[<- ->]]; [apply V|].
  pose proof (first_spec 13 0 i 0 2 ltac:(num; lia) ltac:(num; lia)) as H.
  remember (first 13 0 i 0 2) as d.
  pose proof (to_Z_bounded i). num.
  change (Z.of_nat 13) with 13 in H.
  destruct H as [H|[[H _]|[D F]]]; try lia.
  specialize (V (i+d)%uint63).
  assert (E: z (i+d)%uint63 = z i+z d) by (uint; lia).
  rewrite E in V.
  assert (B : 0 <= z (p.[i+d]) /\ z i + z d + z (p.[i+d]) <= M+15)
    by (destruct V as [?|[? [? _]]]; lia).
  right. rewrite add_spec, Z.mod_small by (num; lia).
  split; [lia|]. split; [lia|]. intros j Hj G.
  specialize (F 0 j 0 ltac:(lia) Hj ltac:(lia)).
  specialize (F ltac:(destruct V as [?|[_ [_ V]]]; [same_done G|specialize (V j Hj ltac:(same_done G));same_done V])).
  same_done F.
Qed.

Lemma build_spec n : Z.of_N n <= M ->
  let '(i,p) := build n in z i = M-Z.of_N n /\ Valid p.
Proof.
  unfold build. induction n using N.peano_ind; intro H.
  - split; [reflexivity|]. intro i. rewrite get_make. now left.
  - rewrite N.iter_succ, N2Z.inj_succ. rewrite N2Z.inj_succ in H.
    specialize (IHn ltac:(lia)).
    destruct (N.iter _ _ _) as [i p]. split.
    + destruct IHn. uint; lia.
    + apply fill_spec; [apply IHn|]. destruct IHn. uint; lia.
Qed.

Local Open Scope uint63_scope.
Definition advance p n :=
  let d := p.[n mod modulus] in
  if d =? 0 then
    let e := first 256 0 n 0 2 in
    if e =? 1 then 0 else n + e
  else n + d.
(* About 2.31 billion jumps. Reaching the limit without a halt fails. *)
Definition fuel := (2500 * 10^6)%N.
Definition check : bool :=
  let p := snd (build (3^13)%N) in
  N.iter fuel (advance p) 9 =? 0.
Local Close Scope uint63_scope.
Lemma advance_spec p n : Valid p -> z n + M + 1024 < W ->
  z (advance p n) <= z n + M+15 /\
  (Done 0 (z (advance p n)) 0 -> Done 0 (z n) 0).
Proof.
  intros V H. pose proof (to_Z_bounded n). unfold advance.
  specialize (V (n mod modulus)%uint63).
  destruct (eqbP (p.[n mod modulus]) 0) as [D|D].
  - pose proof (first_spec 256 0 n 0 2 ltac:(num; lia) ltac:(num; lia)) as F.
    destruct (eqbP (first 256 0 n 0 2) 1) as [E|E]; num;
    change (Z.of_nat 256) with 256 in F;
    destruct F as [F|[[F G]|[F G]]]; try lia.
    + split; [lia|auto].
    + rewrite add_spec, F, Z.add_0_r, Z.mod_small by (num; lia). split; auto; lia.
    + rewrite add_spec,Z.mod_small by (num; lia). split; [lia|]. intro J.
      specialize (G 0 0 0 ltac:(lia) ltac:(lia) ltac:(lia)).
      cbv zeta in G. change (0+0+0) with 0 in G. rewrite !Z.mul_0_l in G.
      specialize (G ltac:(same_done J)). same_done G.
  - num. destruct V as [V|[B [C V]]]; [contradiction|].
    rewrite mod_spec in C, V. change (z modulus) with M in C,V.
    pose proof (Z.mod_pos_bound (z n) M ltac:(lia)).
    pose proof (Z.div_mod (z n) M ltac:(lia)).
    rewrite add_spec,Z.mod_small by (num; lia).
    split; [lia|]. intro J.
    specialize (V (z n/M) ltac:(lia) ltac:(same_done J)). same_done V.
Qed.


Lemma run_spec p t : Valid p -> Z.of_N t <= Z.of_N fuel ->
  let n := N.iter t (advance p) 9%uint63 in
  z n <= 9+Z.of_N t*(M+15) /\ (Done 0 (z n) 0 -> Done 0 9 0).
Proof.
  unfold fuel. intro V. induction t using N.peano_ind; intro B.
  - split; [apply Z.le_refl|auto].
  - rewrite N.iter_succ, N2Z.inj_succ. rewrite N2Z.inj_succ in B.
    destruct (IHt ltac:(lia)) as [A F].
    destruct (advance_spec p (N.iter t (advance p) 9%uint63) V ltac:(lia)) as [C G].
    split; [lia|auto].
Qed.

Lemma check_spec : check = true -> Done 0 9 0.
Proof.
  pose proof (build_spec (3^13)%N (Z.le_refl _)) as H.
  unfold check. destruct (build _) as [i p]. cbn [snd].
  destruct H as [_ V].
  specialize (run_spec p fuel V (Z.le_refl _)) as [_ F].
  rewrite eqb_spec. intro E. rewrite E in F. apply F. apply stop.
Qed.

Local Transparent first.
End Jump.

Local Close Scope Z_scope.
From BusyCoq Require Import Individual62.
Require Import String.

(* After a carry, WF38 has two fewer units on the left than WF36/37.
   Before it, the same offset may instead sit in the middle and right:
     (a+2,b,c) ~ (a,b,c),     (a,b+3,c) ~ (a,b,c+1).
   d counts the carries needed to align the two representations. *)
Local Open Scope nat_scope.
Section Transfer.
Variable s : nat.
Hypothesis small : s <= 1.
Variable P : nat -> nat -> nat -> Prop.
Hypothesis inc : forall a b c, P (2+a) b (1+c) -> P a (3+b) c.
Hypothesis h : forall a, P a 0 0.
Hypothesis h0 : forall a c, P (2+a) c 0 -> P a 0 (1+c).
Hypothesis h1 : forall a c, P 0 (3-s+a+c) s -> P a 1 c.
Hypothesis h2 : forall a c, P 0 (1-s+a) (2+s+c) -> P a 2 c.

Lemma carry q a b c : P (a+2*q) b (c+q) -> P a (3*q+b) c.
Proof.
  revert a c. induction q; intros a c H.
  - applys_eq H; lia.
  - applys_eq (inc a (3*q+b) c); try lia.
    apply IHq. applys_eq H; lia.
Qed.

Lemma transfer a b c : Done a b c ->
  forall x y z d : nat,
  (a+2*Z.of_nat d = Z.of_nat x+2*Z.of_nat s)%Z ->
  (b = 3*Z.of_nat d+Z.of_nat y)%Z -> (c+Z.of_nat d = Z.of_nat z)%Z ->
  P x y z.
Proof.
  induction 1; intros x y z d A B C.
  - applys_eq (h x); lia.
  - applys_eq (carry (Z.to_nat q-d) x 0 z); try lia.
    destruct (z+(Z.to_nat q-d)) eqn:E; [lia|]. apply h0. apply IHDone with (d:=0); lia.
  - applys_eq (carry (Z.to_nat q-d) x 1 z); try lia.
    apply h1. apply IHDone with (d:=s); lia.
  - applys_eq (carry (Z.to_nat q-d) x 2 z); try lia.
    apply h2. apply IHDone with (d:=s); lia.
Qed.

End Transfer.

Definition cfg (q:Q) a b c :=
  (const 0 <* [1]^^(2+a) {{q}}> [1]^^b *> [0] *> [1]^^c *> const 0)%sym.

From BusyCoq Require Import Helper.

Lemma computed : Done 0 9 0.
Proof. apply Jump.check_spec. native_check_eq. Qed.

Ltac solve_cup q shift :=
  lazymatch goal with |- halts ?tm c0 =>
    eapply halts_evstep with (c':=cfg q 0 (9-3*shift) shift);
    [ eapply transfer with (P:=fun a b c => halts tm (cfg q a b c))
        (s:=shift) (d:=shift) (a:=0%Z) (b:=9%Z) (c:=0%Z);
      [ lia | | | | | | exact computed | lia | lia | lia ];
      intros; first [eapply halts_evstep; [eassumption|es] | unfold cfg; solve_halt]
    | unfold cfg; esx ]
  end.

Definition tm36 := Eval compute in (TM_from_str "1LB1RA_1LC0LC_1RA1LD_1RE1LD_---1RF_1RE0RA").
Lemma halt36 : halts tm36 c0.
Proof. solve_cup F 0. Qed.

Definition tm37 := Eval compute in (TM_from_str "1LB1RA_1LC0LC_1RA1LD_1RE1LD_---1RF_0RD0RA").
Lemma halt37 : halts tm37 c0.
Proof. solve_cup F 0. Qed.

Definition tm38 := Eval compute in (TM_from_str "1LB1LE_1LC1RB_1RB0LD_0RA1LD_1RF0RB_---1RE").
Lemma halt38 : halts tm38 c0.
Proof. solve_cup E 1. Qed.
