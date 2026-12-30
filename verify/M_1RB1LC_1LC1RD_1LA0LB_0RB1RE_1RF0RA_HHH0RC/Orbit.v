(** The orbit of the visit map of 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC, checked in 63-bit integers.

    A visit is the configuration A(a, b) = 0^inf 1^a 0 C> 1^b 0^inf; [op] is the map from a visit to the next
    (rules from the bbchallenge wiki, analysis by Racheline; proved on the tape in Halt.v).  Its orbit from
    (2, 9) reaches (279508792558980, 3), a halting visit, after 79,859,656,218,974 visits.
    Based on the proof in PR #163.  Store s = a+b and b.  Each fast
    step uses one division and one table lookup for 15 visits.  The table
    and each of the 16 slices are checked independently. *)
From Coq Require Import ZArith Lia List Bool PeanoNat PArith Uint63 PArray ZifyUint63.
Import ListNotations.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation "'φ' x" := (Uint63.to_Z x) (at level 0).

Local Open Scope nat_scope.
(** The map on visits A(a, b) of 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC (the wiki's rules, analysis by
    Racheline), and its iterates. [None] is the halt. *)

Definition op (x : nat * nat) : option (nat * nat) :=
  let (a, b) := x in
  if b =? 3 then None
  else if b =? 2 then Some (a - 3, 7)
  else if b <=? a then Some (a - b + 1, 2 * b + 3)
  else if b =? a + 1 then Some (4, 2 * a + 4)
  else if b =? a + 2 then Some (1, 2 * a + 7)
  else if Nat.even a then Some (2 * a + 4, b - a - 1)
  else if b =? a + 3 then Some (2 * a + 1, 9)
  else Some (2 * a + 3, b - a).

Fixpoint opIter (k : nat) (x : nat * nat) : option (nat * nat) :=
  match k with
  | O => Some x
  | S k => match op x with Some y => opIter k y | None => None end
  end.

Lemma opIter_add m n x : opIter (m + n) x = match opIter m x with Some y => opIter n y | None => None end.
Proof.
  revert x. induction m as [|m IH]; intros x; [reflexivity|]. cbn. destruct (op x); [apply IH|reflexivity].
Qed.

Local Open Scope uint63_scope.
(** One visit of the rules, for b <> 3 (b = 3 is the halt). *)
Definition ex1 (a b : int) : int * int :=
  if b =? 2 then (if a <? 3 then 0 else a - 3, 7) else
  if b <=? a then (a - b + 1, 2 * b + 3) else
  if b =? a + 1 then (4, 2 * a + 4) else
  if b =? a + 2 then (1, 2 * a + 7) else
  if is_even a then (2 * a + 4, b - a - 1) else
  if b =? a + 3 then (2 * a + 1, 9) else (2 * a + 3, b - a).

Fixpoint exact_steps (n : nat) (a b : int) : int * int :=
  match n with
  | O => (a + b, b)
  | S n => if b =? 3 then (a + b, b) else
    let (u,v) := ex1 a b in exact_steps n u v
  end.
Local Close Scope uint63_scope.
Local Open Scope Z_scope.

(** Many visits at once: a formal run of grow/swap digits on integers that ends with
    both coordinates at least 16 * 2^K is the orbit of [op] for those K visits. *)

Definition dstep (g : bool) (x : Z * Z) : Z * Z :=
  let (a, b) := x in
  if g then (if Z.even a then (2 * a + 4, b - a - 1) else (2 * a + 3, b - a)) else (a - b + 1, 2 * b + 3).

Fixpoint drun (L : list bool) (x : Z * Z) : Z * Z :=
  match L with [] => x | g :: L => drun L (dstep g x) end.

Lemma drun_app L1 L2 x : drun (L1 ++ L2) x = drun L2 (drun L1 x).
Proof. revert x. induction L1; intros x; [reflexivity|]. apply IHL1. Qed.

Lemma dstep_sum g a b : fst (dstep g (a, b)) + snd (dstep g (a, b)) >= a + b + 3.
Proof. destruct g; cbn [dstep fst snd]; [destruct (Z.even a)|]; cbn [fst snd]; lia. Qed.

Lemma dstep_min g a b T : 0 <= a + b -> T <= fst (dstep g (a, b)) -> T <= snd (dstep g (a, b)) ->
  T <= 2 * a + 4 /\ T <= 2 * b + 4.
Proof. intros. destruct g; cbn [dstep fst snd] in *; [destruct (Z.even a)|]; cbn [fst snd] in *; lia. Qed.

Lemma drun_back L : forall a b X, 0 <= a + b ->
  2 ^ Z.of_nat (List.length L) * (X + 4) <= fst (drun L (a, b)) + 4 ->
  2 ^ Z.of_nat (List.length L) * (X + 4) <= snd (drun L (a, b)) + 4 -> X <= a /\ X <= b.
Proof.
  induction L as [|g L IH]; intros a b X Hs H1 H2; cbn [drun List.length] in *.
  - cbn [List.length Z.of_nat drun fst snd] in *. rewrite Z.pow_0_r in *. lia.
  - destruct (dstep g (a, b)) as [a1 b1] eqn:Hf.
    pose proof (dstep_sum g a b) as S1. rewrite Hf in S1. cbn [fst snd] in S1.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in H1, H2 by lia.
    assert (E : 2 * 2 ^ Z.of_nat (List.length L) * (X + 4) = 2 ^ Z.of_nat (List.length L) * ((2 * X + 4) + 4)) by ring.
    rewrite E in H1, H2.
    destruct (IH a1 b1 (2 * X + 4) ltac:(lia) H1 H2) as [K1 K2].
    pose proof (dstep_min g a b (2 * X + 4) Hs) as M. rewrite Hf in M. cbn [fst snd] in M. specialize (M K1 K2). lia.
Qed.

Lemma Zeven_of_nat n : Z.even (Z.of_nat n) = Nat.even n.
Proof.
  induction n as [|n IH]; [reflexivity|].
  rewrite Nat2Z.inj_succ, Z.even_succ, Nat.even_succ, <- Z.negb_even, <- Nat.negb_even, IH. reflexivity.
Qed.

Lemma dstep_op g (a b : nat) :
  28 <= fst (dstep g (Z.of_nat a, Z.of_nat b)) -> 28 <= snd (dstep g (Z.of_nat a, Z.of_nat b)) ->
  op (a, b) = Some (Z.to_nat (fst (dstep g (Z.of_nat a, Z.of_nat b))), Z.to_nat (snd (dstep g (Z.of_nat a, Z.of_nat b)))).
Proof.
  intros H1 H2. unfold op.
  destruct g; cbn [dstep fst snd] in *.
  - rewrite Zeven_of_nat in *.
    destruct (Nat.even a) eqn:Ev; cbn [fst snd] in *.
    + destruct (Nat.eqb_spec b 3); [lia|]. destruct (Nat.eqb_spec b 2); [lia|].
      destruct (Nat.leb_spec b a); [lia|]. destruct (Nat.eqb_spec b (a + 1)); [lia|].
      destruct (Nat.eqb_spec b (a + 2)); [lia|]. f_equal; f_equal; lia.
    + destruct (Nat.eqb_spec b 3); [lia|]. destruct (Nat.eqb_spec b 2); [lia|].
      destruct (Nat.leb_spec b a); [lia|]. destruct (Nat.eqb_spec b (a + 1)); [lia|].
      destruct (Nat.eqb_spec b (a + 2)); [lia|]. destruct (Nat.eqb_spec b (a + 3)); [lia|].
      f_equal; f_equal; lia.
  - destruct (Nat.eqb_spec b 3); [lia|]. destruct (Nat.eqb_spec b 2); [lia|].
    destruct (Nat.leb_spec b a); [|lia]. f_equal; f_equal; lia.
Qed.

(** The block check: whatever the digits, a formal run ending with both coordinates at least 16 * 2^K is the next
    K visits. *)
Theorem block_ok L : forall (a b : nat),
  16 * 2 ^ Z.of_nat (List.length L) <= fst (drun L (Z.of_nat a, Z.of_nat b)) ->
  16 * 2 ^ Z.of_nat (List.length L) <= snd (drun L (Z.of_nat a, Z.of_nat b)) ->
  opIter (List.length L) (a, b) =
    Some (Z.to_nat (fst (drun L (Z.of_nat a, Z.of_nat b))), Z.to_nat (snd (drun L (Z.of_nat a, Z.of_nat b)))).
Proof.
  induction L as [|g L IH]; intros a b H1 H2; cbn [drun List.length opIter] in *.
  - cbn [fst snd]. rewrite !Nat2Z.id. reflexivity.
  - destruct (dstep g (Z.of_nat a, Z.of_nat b)) as [a1 b1] eqn:Hf.
    pose proof (dstep_sum g (Z.of_nat a) (Z.of_nat b)) as S1. rewrite Hf in S1. cbn [fst snd] in S1.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in H1, H2 by lia.
    pose proof (Z.pow_pos_nonneg 2 (Z.of_nat (List.length L)) ltac:(lia) ltac:(lia)) as Hp.
    destruct (drun_back L a1 b1 28 ltac:(lia) ltac:(lia) ltac:(lia)) as [K1 K2].
    pose proof (dstep_op g a b) as O. rewrite Hf in O. cbn [fst snd] in O. rewrite (O K1 K2).
    replace a1 with (Z.of_nat (Z.to_nat a1)) in * by lia. replace b1 with (Z.of_nat (Z.to_nat b1)) in * by lia.
    rewrite !Nat2Z.id. apply IH; lia.
Qed.

(** For a word of digits with value Q, B = 2^k b - Q s + c, A+B = s + ds.
    Only the two initial parities are needed to compute c and ds. *)
Definition tz (x : Z * Z * Z * Z) (g : bool) :=
  let '(c, ds, ap, sp) := x in
  if g then (2*c + ap - 1 - ds, ds+3, ap, 1-sp)
  else (2*c+3, ds+4, 1-sp, sp).
Definition zfold (L : list bool) (ap sp : Z) := fold_left tz L (0, 0, ap, sp).
Definition dval (L : list bool) : Z := fold_left (fun v (g : bool) => 2 * v + (if g then 1 else 0)) L 0.

Lemma chunk_inv L : forall a b,
  let '(A, B) := drun L (a, b) in
  let '(q, ds, ap, sp) := zfold L (a mod 2) ((a + b) mod 2) in
  B = 2 ^ Z.of_nat (List.length L) * b - (a + b) * dval L + q /\
  A + B = a + b + ds /\ A mod 2 = ap /\ (A + B) mod 2 = sp.
Proof.
  induction L as [|g L IH] using rev_ind; intros a b.
  - cbn [drun zfold dval fold_left List.length Z.of_nat]. rewrite Z.pow_0_r. lia.
  - specialize (IH a b). unfold zfold, dval in *. rewrite drun_app, !fold_left_app, List.length_app.
    cbn [drun fold_left List.length]. rewrite Nat.add_1_r, Nat2Z.inj_succ, Z.pow_succ_r by lia.
    destruct (drun L (a, b)) as [A B].
    destruct (fold_left tz L (0, 0, a mod 2, (a + b) mod 2)) as [[[q ds] ap] sp].
    set (v := fold_left _ L 0) in *. set (P := 2 ^ Z.of_nat (List.length L)) in *.
    destruct IH as (I1 & I2 & I3 & I4).
    unfold tz, dstep. destruct g.
    + destruct (Z.even A) eqn:E.
      * apply Z.even_spec in E as [k Hk]. split; [nia|split; [lia|split; lia]].
      * assert (O : Z.odd A = true) by (rewrite <- Z.negb_even, E; reflexivity).
        apply Z.odd_spec in O as [k Hk]. split; [nia|split; [lia|split; lia]].
    + split; [nia|split; [lia|split; lia]].
Qed.

Local Open Scope uint63_scope.

Fixpoint entry (n : nat) (x ap sp off c:int) : int :=
 match n with
 | O => ((c + (1<<20)) << 6) lor off
 | S n =>
   if (x >> 62) land 1 =? 0 then
     entry n (x<<1) (sp lxor 1) sp (off+4) (2*c+3)
   else entry n (x<<1) ap (sp lxor 1) (off+3) (2*c+ap-1-off)
 end.
Fixpoint fill (n : nat) (k : nat) (j:int) (p:array int) :=
 match n with O=>p
 | S n=>fill n k (j+1) p.[j <- entry k ((j>>2) << (63-of_Z (Z.of_nat k))) (j land 1) ((j>>1) land 1) 0 0]
 end.
Definition table (k : nat) :=
 let w:=(4<<of_Z (Z.of_nat k)) in fill (Z.to_nat (to_Z w)) k 0 (make w 0).

Definition TP := table 15.
Local Close Scope uint63_scope.
Definition digits (q : Z) := map (fun j => Z.testbit q (14 - Z.of_nat j)) (seq 0 15).

Definition valid (i : Z) :=
  let q := i/4 in let L := digits q in
  let '(c,ds,_,_) := zfold L (i mod 2) (i / 2 mod 2) in
  let r := TP.[of_Z i] in
  (dval L =? q) && (φ (r land 63)%uint63 =? ds) &&
  (φ (r >> 6)%uint63 =? c + 1048576) &&
  (-1048576 <=? c) && (c <=? 1048576) && (0 <=? ds) && (ds <=? 60).

Fixpoint check (n : nat) (i : Z) : bool :=
  match n with O => true | S n => if valid i then check n (i+1) else false end.
Lemma checked : check 131072 0 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
Opaque TP.
Lemma entry_ok i : 0 <= i < 131072 -> valid i = true.
Proof.
  assert (H : forall n j, check n j = true -> j <= i < j + Z.of_nat n -> valid i = true).
  { induction n; intros j E R; [lia|]. cbn [check] in E.
    destruct (valid j) eqn:F; [|discriminate].
    destruct (Z.eq_dec i j) as [->|]; [assumption|]. eapply IHn; eauto; lia. }
  intros. apply (H _ _ checked). change (0 <= i < 0 + 131072). lia.
Qed.

Definition decode (x : int * int) :=
  (Z.to_nat (φ (fst x) - φ (snd x)), Z.to_nat φ (snd x)).
Definition index (q s b : int) :=
  (4*q + ((s-b) land 1) + 2*(s land 1))%uint63.

Lemma dlen x : List.length (digits x) = 15%nat. Proof. reflexivity. Qed.
Local Opaque dval digits.
Lemma lookup q s b : φ q < 32768 -> φ b <= φ s ->
  let r := TP.[index q s b] in
  let '(A,B) := drun (digits φ q) (φ s - φ b, φ b) in
  B = 32768*φ b - φ s*φ q + φ (r >> 6)%uint63 - 1048576 /\
  A+B = φ s + φ (r land 63)%uint63 /\ φ (r land 63)%uint63 <= 60 /\ φ (r >> 6)%uint63 <= 2097152.
Proof.
  intros Hq Hs.
  assert (Mask : forall w, φ (w land 1)%uint63 = φ w mod 2).
  { intros. rewrite land_spec'. change φ 1 with (Z.ones 1). apply Z.land_ones. lia. }
  assert (I : φ (index q s b) = 4*φ q + (φ s - φ b) mod 2 + 2*(φ s mod 2)).
  { unfold index. pose proof (Mask (s-b)%uint63). pose proof (Mask s). lia. }
  set (j := index q s b) in *.
  clearbody j. clear Mask.
  assert (E1 : 0 <= φ j < 131072) by lia.
  assert (E2 : φ j / 4 = φ q) by lia.
  assert (E3 : φ j mod 2 = (φ s - φ b) mod 2) by lia.
  assert (E4 : φ j / 2 mod 2 = φ s mod 2) by lia.
  pose proof (entry_ok φ j E1) as E.
  unfold valid in E. rewrite of_to_Z in E.
  rewrite E2,E3,E4 in E.
  pose proof (chunk_inv (digits φ q) (φ s - φ b) φ b) as R.
  replace (φ s - φ b + φ b) with φ s in R by lia.
  destruct (drun _ _) as [A B] eqn:HR. destruct (zfold _ _ _) as [[[c ds] ap] sp] eqn:HF.
  set (r := TP.[j]) in *. clearbody r. cbv zeta.
  do 6 (apply andb_prop in E as [E ?]).
  apply Z.eqb_eq in E.
  rewrite dlen in R.
  change (2 ^ Z.of_nat 15) with 32768 in R. rewrite E in R. clear HR HF. lia.
Qed.

Lemma quotient s b : φ b < φ s -> φ s < 2^48 ->
  let x := (b << 15)%uint63 in let q := (x/s)%uint63 in
  φ q < 32768 /\ φ (x - s*q)%uint63 = 32768*φ b - φ s * φ q /\ φ (x - s*q)%uint63 < φ s.
Proof.
  intros B H. cbv zeta. set (x := (b << 15)%uint63).
  assert (X : φ x = 32768*φ b) by (unfold x; lia).
  assert (D : 0 < φ s) by lia.
  assert (Q : φ (x/s)%uint63 < 32768).
  { rewrite Uint63.div_spec. apply Z.div_lt_upper_bound; lia. }
  rewrite sub_spec, mul_spec, Uint63.div_spec in *.
  assert (R := Z.mod_pos_bound φ x φ s D).
  pose proof (Z.div_mod φ x φ s ltac:(lia)).
  assert (D0 : 0 <= φ x / φ s) by (apply Z.div_pos; lia).
  assert (M : 0 <= φ s * (φ x / φ s) < wB) by (change wB with (2^63); nia).
  rewrite (Z.mod_small _ _ M).
  rewrite Z.mod_small with (b:=wB) by (change wB with (2^63); lia).
  lia.
Qed.

Lemma unpack s u v w : 1048576 <= φ s < 2^48 -> φ u < φ s -> φ v <= 2097152 -> φ w <= 60 ->
  let y := (u + v - 1048576)%uint63 in let t := (s + w)%uint63 in
  (y - 524288 <? t - 1048576)%uint63 = true ->
  φ t = φ s + φ w /\ φ y = φ u + φ v - 1048576 /\ 524288 <= φ y <= φ t - 524288.
Proof. cbv zeta; intros. lia. Qed.

Definition reaches (x y : nat * nat) := exists n, opIter n x = Some y.
Lemma join x y z : reaches x y -> reaches y z -> reaches x z.
Proof. intros [m H] [n G]. exists (m+n)%nat. rewrite opIter_add, H. exact G. Qed.

Lemma jump_ok s b x q r :
  φ b < φ s -> 1048576 <= φ s < 2^48 ->
  x = (b << 15)%uint63 -> q = (x/s)%uint63 -> r = TP.[index q s b] ->
  let t := (s + (r land 63))%uint63 in
  let y := (x - s*q + (r >> 6) - 1048576)%uint63 in
  (y - 524288 <? t - 1048576)%uint63 = true ->
  φ y <= φ t /\ φ t <= φ s + 105 /\ reaches (decode (s,b)) (decode (t,y)).
Proof.
  intros B H X Q R t y E.
  pose proof (quotient s b B (proj2 H)) as [Hq [Hr Lu]].
  rewrite <- X, <- Q in Hq, Hr, Lu.
  pose proof (lookup q s b Hq (Z.lt_le_incl _ _ B)) as T. rewrite <- R in T. clear R X Q.
  set (L := digits φ q) in *.
  pose proof (block_ok L (Z.to_nat (φ s - φ b)) (Z.to_nat φ b)) as O.
  rewrite !Z2Nat.id in O by (clear -B; lia).
  destruct (drun L _) as [A C]. destruct T as (C1 & C2 & W & V).
  pose proof (unpack _ _ _ _ H Lu V W E) as U. fold t y in U.
  unfold L in O. rewrite dlen in O. cbn [fst snd] in O.
  clear E. clearbody t y. split; [lia|]. split; [lia|].
  exists 15%nat. unfold decode; cbn [fst snd].
  replace (φ t - φ y) with A by lia. replace φ y with C by lia.
  apply O; lia.
Qed.

Definition nat_of (x : int) : nat := Z.to_nat φ x.

(** Soundness of one visit: [ex1] is [op]. *)
Lemma ex1_ok a b : φ a < 2 ^ 58 -> φ b < 2 ^ 58 -> φ b <> 3 ->
  op (nat_of a, nat_of b) = Some (nat_of (fst (ex1 a b)), nat_of (snd (ex1 a b))) /\
  φ (fst (ex1 a b)) + φ (snd (ex1 a b)) <= φ a + φ b + 7.
Proof.
  intros Ha Hb H3.
  assert (E : Nat.even (nat_of a) = is_even a).
  { pose proof (is_even_spec a). pose proof (Zmod_even φ a). unfold nat_of.
    rewrite <- Zeven_of_nat, Z2Nat.id by lia. destruct (is_even a), (Z.even φ a); lia. }
  unfold ex1, op. rewrite E. unfold nat_of.
  repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end;
    cbn [fst snd]; try (exfalso; lia); (split; [f_equal; f_equal|]; lia).
Qed.
Lemma exact_ok k : forall a b, φ a + φ b + 7*Z.of_nat k < 2^58 ->
  let (t,y) := exact_steps k a b in
  φ y <= φ t /\ φ t <= φ a + φ b + 7*Z.of_nat k /\
  reaches (nat_of a, nat_of b) (decode (t,y)).
Proof.
  induction k as [|k IH]; intros a b B; cbn [exact_steps].
  - split; [lia|]. split; [lia|]. exists O. unfold decode, nat_of. cbn [opIter fst snd]. f_equal; f_equal; lia.
  - destruct (b =? 3)%uint63 eqn:E.
    { split; [lia|]. split; [lia|]. exists O. unfold decode, nat_of. cbn [opIter fst snd]. f_equal; f_equal; lia. }
    destruct (ex1 a b) as [u v] eqn:F.
    pose proof (ex1_ok a b ltac:(lia) ltac:(lia) ltac:(lia)) as [P Q].
    rewrite F in P,Q. cbn [fst snd] in P,Q.
    specialize (IH u v ltac:(lia)). destruct (exact_steps k u v) as [t y].
    destruct IH as (U & V & R). split; [exact U|]. split; [lia|].
    eapply join; [|exact R]. exists 1%nat. cbn [opIter]. rewrite P. reflexivity.
Qed.

Local Open Scope uint63_scope.
Fixpoint fast (p : array int) (n : nat) (s b : int) : int * int :=
  match n with
  | O => (s,b)
  | S n =>
    let x := b << 15 in let q := x/s in let r := p.[index q s b] in
    let t := s + (r land 63) in let y := x - s*q + (r >> 6) - 1048576 in
    if (b <? s) && (1048576 <=? s) && (y - 524288 <? t - 1048576)
    then fast p n t y else
    let (t,y) := exact_steps 15 (s-b) b in fast p n t y
  end.
Local Close Scope uint63_scope.

Lemma slow_ok k s b : φ b <= φ s -> φ s + 7*Z.of_nat k < 2^58 ->
  let (t,y) := exact_steps k (s-b)%uint63 b in
  φ y <= φ t /\ φ t <= φ s + 7*Z.of_nat k /\ reaches (decode (s,b)) (decode (t,y)).
Proof.
  intros. pose proof (exact_ok k (s-b)%uint63 b ltac:(lia)).
  destruct (exact_steps _ _ _). unfold decode, nat_of in *. cbn [fst snd] in *.
  replace (φ s - φ b) with φ (s-b)%uint63 by lia. intuition lia.
Qed.
Definition ok x (p : int * int) := φ (snd p) <= φ (fst p) /\ reaches x (decode p).
Lemma fast_ok n x : forall s b, ok x (s,b) -> φ s + 105*Z.of_nat n < 2^48 ->
  ok x (fast TP n s b).
Proof.
  induction n as [|n IH]; intros s b [B H] R; [exact (conj B H)|].
  cbn [fst snd] in B. cbn [fast].
  destruct (_ && _)%bool eqn:E.
  - apply andb_prop in E as [C E]. apply andb_prop in C as [C D].
    pose proof (jump_ok s b _ _ _ (proj1 (ltb_spec _ _) C)
      ltac:(clear -D R; lia) eq_refl eq_refl eq_refl E) as F.
    set (t := (s + _)%uint63) in *. set (y := (_ - 1048576)%uint63) in F |- *.
    clear E. clearbody t y. destruct F as (P & Q & S1).
    apply IH; [split; [exact P|eapply join; eauto]|lia].
  - clear E. pose proof (slow_ok 15 s b B ltac:(lia)) as F.
    destruct (exact_steps _ _ _) as [t y]. destruct F as (P & Q & S1).
    apply IH; [split; [exact P|eapply join; eauto]|lia].
Qed.

(** The largest possible increase of s in 10,000 blocks is 1,050,000.
    Check this once per batch.  If the guard fails we merely stop advancing. *)
Definition room (s : int) := (s <? 281474975660656)%uint63.
Definition batch (p : array int) (n : nat) (z : int * int) :=
  let (s,b) := z in if room s then fast p n s b else z.
Definition tail (n : nat) (z : int * int) :=
  let (s,b) := z in if room s then exact_steps n (s-b)%uint63 b else z.
Definition run (n : N) (z : int * int) :=
  let t := N.iter (n / 150000)%N (batch TP 10000) z in
  tail (N.to_nat (n mod 15)) (batch TP (N.to_nat (n / 15 mod 10000)) t).

Lemma batch_ok x k : Z.of_nat k <= 10000 -> forall z, ok x z -> ok x (batch TP k z).
Proof.
  intros K [s b] H. unfold batch, room. destruct (_ <? _)%uint63 eqn:E; [|exact H].
  eapply fast_ok; [exact H|lia].
Qed.

Lemma run_ok x n z : ok x z -> ok x (run n z).
Proof.
  intros H. unfold run.
  pose proof (N.iter_invariant (n/150000)%N _ _ _ (batch_ok x 10000 ltac:(vm_compute; discriminate)) z H) as I.
  apply (batch_ok x (N.to_nat (n/15 mod 10000))) in I.
  2:{ rewrite N_nat_Z. pose proof (N.mod_lt (n / 15) 10000 ltac:(discriminate)); lia. }
  unfold tail. destruct (batch _ _ _) as [s b]. unfold room. destruct (_ <? _)%uint63 eqn:E; [|exact I].
  destruct I as [B R]. cbn [fst snd] in B.
  pose proof (N.mod_lt n 15 ltac:(discriminate)).
  pose proof (slow_ok (N.to_nat (n mod 15)) s b B ltac:(rewrite N_nat_Z; lia)) as S.
  destruct (exact_steps _ _ _) as [t y]. destruct S as (P & _ & Q).
  split; [exact P|eapply join; eauto].
Qed.

(** Only slice boundaries are data. The last slice is shorter. *)
Definition checkpoints : list (int * int) := [
  (2, 9);
  (2009061144720, 15490938245740);
  (5463315675700, 29536685348756);
  (11287665987749, 41212333587837);
  (18248008867861, 51751990389988);
  (66416727935036, 21083272234301);
  (91149945479538, 13850054002941);
  (7973936274681, 114526064230340);
  (139355739780769, 644259132371);
  (58844642941976, 98655355483623);
  (164326255220613, 10673740952825);
  (41331200525564, 151168793194077);
  (114550517048765, 95449475955457);
  (80374150853029, 147125843746885);
  (48460717623886, 196539278044101);
  (108182792061376, 154317202940564);
  (279508792558980, 3)
]%uint63.
Definition pt (j : nat) :=
  let (a,b) := nth j checkpoints (0,0)%uint63 in ((a+b)%uint63,b).
Definition count (j : nat) := (if Nat.eqb j 15 then 4859656218974 else 5000000000000)%N.
Definition slice (j : nat) :=
  let (s,b) := run (count j) (pt j) in
  let (t,c) := pt (S j) in ((s =? t) && (b =? c))%uint63.

Strategy opaque [run].
Lemma slice_ok j : ok (2%nat,9%nat) (pt j) -> slice j = true -> ok (2%nat,9%nat) (pt (S j)).
Proof.
  intro H. pose proof (run_ok _ (count j) _ H) as R. unfold slice.
  destruct (run _ _) as [s b], (pt (S j)) as [t c].
  rewrite andb_true_iff, !Uint63.eqb_spec. intros [<- <-]. exact R.
Qed.

Theorem orbit_halts : (forall i, (i < 16)%nat -> slice i = true) ->
  exists n a, opIter n (2,9)%nat = Some (a,3%nat).
Proof.
  assert (H : forall j, (forall i, (i < j)%nat -> slice i = true) -> ok (2%nat,9%nat) (pt j)).
  { induction j; intros E.
    - split; [vm_compute; discriminate|exists O; reflexivity].
    - apply slice_ok; [apply IHj; intros|]; apply E; lia. }
  intros S. destruct (H 16%nat S) as [_ [n R]]. exists n. eexists. exact R.
Qed.
