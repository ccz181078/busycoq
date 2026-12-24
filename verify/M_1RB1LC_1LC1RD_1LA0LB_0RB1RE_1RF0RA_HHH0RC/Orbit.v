(** The orbit of the visit map of 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC, checked in 63-bit integers.

    A visit is the configuration A(a, b) = 0^inf 1^a 0 C> 1^b 0^inf; [op] is the map from a visit to the next
    (rules from the bbchallenge wiki, analysis by Racheline; proved on the tape in Halt.v).  Its orbit from
    (2, 9) reaches (279508792558980, 3), a halting visit, after 79,859,656,218,974 visits.

    This file has no tape in it: [op], a fast checker [seg] for stretches of the orbit, its soundness
    ([seg_ok], no native_compute), and the list [cps] of every 2*10^11-th visit.  [orbit_halts] reduces the
    halt to 16 statements [slice j = true], each 25 segments; S00.v ... S15.v check them by native_compute. *)
From Coq Require Import ZArith Lia List Bool PeanoNat PArith Uint63 PArray.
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
(** The orbit checker for 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC: the visits A(a, b) followed in 63-bit
    machine integers, one at a time ([ex1]) or in blocks of K = 12, 24 or 36 visits ([blk]).

    Write s = a + b. Away from the diagonal, a visit either grows ((a, b) -> (2a + 4, b - a - 1) for a even,
    (2a + 3, b - a) for a odd; digit 1) or swaps ((a, b) -> (a - b + 1, 2b + 3); digit 0). The digits of a block
    are guessed as the K top bits Q of b / s; the K formal steps of those digits are applied in three (or two, or
    one) table lookups of 12 digits each ([chunk]); the block is kept only if both final coordinates are at least
    16 * 2^K, which makes the K visits that formal run whatever the guess was ([blk_ok] below).  A refused block is
    redone one visit at a time. *)

(** One visit of the rules, for b <> 3 (b = 3 is the halt). *)
Definition ex1 (a b : int) : int * int :=
  if b =? 2 then (if a <? 3 then 0 else a - 3, 7) else
  if b <=? a then (a - b + 1, 2 * b + 3) else
  if b =? a + 1 then (4, 2 * a + 4) else
  if b =? a + 2 then (1, 2 * a + 7) else
  if is_even a then (2 * a + 4, b - a - 1) else
  if b =? a + 3 then (2 * a + 1, 9) else (2 * a + 3, b - a).

(** [k] visits one at a time, stopping at a halt (b = 3); the visit index [i] counts along. *)
Fixpoint exn (k : nat) (i a b : int) : int * int * int :=
  match k with
  | O => (i, a, b)
  | S k => if b =? 3 then (i, a, b) else let (a', b') := ex1 a b in exn k (i + 1) a' b'
  end.

(** The 12-digit table. From the low state st = (a mod 2) + 2 (s mod 2) and the digits bt (12 bits, most
    significant first): the formal run takes d = b - a and s to 2^12 d - s (2 bt - 4095) + q and s + ds, and
    the low state to st'. *)
Fixpoint tab_go (n : nat) (bt i ap sp q ds : int) : int * int * int :=
  match n with
  | O => (q, ds, ap lor (sp << 1))
  | S n =>
    if (bt >> (11 - i)) land 1 =? 1
    then tab_go n bt (i + 1) ap (sp lxor 1) (2 * q + (if ap =? 1 then 0 - 3 else 0 - 5) - ds) (ds + 3)
    else tab_go n bt (i + 1) ((sp + 1) land 1) sp (2 * q + 2 + ds) (ds + 4)
  end.
Definition tabent (k : int) : int * int * int := tab_go 12 (k land 4095) 0 ((k >> 12) land 1) (k >> 13) 0 0.
(** packed: (q + 2^30) * 2^8 + ds * 4 + st' *)
Definition pack (e : int * int * int) : int :=
  let '(q, ds, st) := e in ((q + (1 << 30)) << 8) lor (ds << 2) lor st.
Fixpoint fill (n : nat) (k : int) (t : array int) : array int :=
  match n with O => t | S n => fill n (k + 1) (t.[k <- pack (tabent k)]) end.
Definition TP : array int := fill 16384 0 (make 16384 0).

(** One chunk of 12 digits of Q, at shift sh: new low state, offset of s, correction E. *)
Definition chunk (tp : array int) (Q sh st off E : int) : int * int * int :=
  let bt := (Q >> sh) land 4095 in
  let v := tp.[(st << 12) + bt] in
  (v land 3, off + ((v >> 2) land 63), E + ((off * (2 * bt - 4095) - ((v >> 8) - (1 << 30))) << sh)).

(** A block of K visits (K = 12, 24 or 36) from (a, b); (0, 0) if refused. *)
Definition blk (tp : array int) (K a b : int) : int * int :=
  let s := a + b in
  let Q0 := if K =? 12 then (b << 12) / s else (b << 13) / ((s >> (K - 13)) + 1) in
  let Q := Q0 + ((b << K) - s * Q0) / s in
  let '(h, l) := mulc s Q in
  let nl := b << K in
  if (Q <? 1 << K) && (h =? b >> (63 - K)) && (l <=? nl) && (nl - l <? s) then
    let rem := nl - l in
    let st0 := (a land 1) + ((s land 1) << 1) in
    let '(st1, off1, E1) := chunk tp Q (K - 12) st0 0 0 in
    let '(st2, off2, E2) := if K =? 12 then (st1, off1, E1) else chunk tp Q (K - 24) st1 off1 E1 in
    let '(_, off, E) := if K =? 36 then chunk tp Q 0 st2 off2 E2 else (st2, off2, E2) in
    let sK := s + off in
    let b2 := sK + 2 * rem - s - E in
    let a2 := 2 * sK - b2 in
    let G := 32 << K in
    if (G <=? a2) && (G <=? b2) && (a2 <? 1 << 62) && (b2 <? 1 << 62) then (a2 >> 1, b2 >> 1) else (0, 0)
  else (0, 0).

(** The block length for a + b = s. *)
Definition kof (s : int) : int :=
  if 1 << 46 <=? s then 36 else if 1 << 34 <=? s then 24 else if 1 << 22 <=? s then 12 else 0.
Definition knat (K : int) : nat := if K =? 36 then 36 else if K =? 24 then 24 else 12.

(** Stop at visit n, at the halt, or if a coordinate gets too large for the arithmetic above. *)
Definition stop (n i a b : int) : bool := (i =? n) || (b =? 3) || (1 << 56 <=? a) || (1 << 56 <=? b).

Definition one (tp : array int) (n i a b : int) : int * int * int :=
  if stop n i a b then (i, a, b) else
  let K := kof (a + b) in
  if (K =? 0) || (n - i <? K) then exn 1 i a b else
  let '(a', b') := blk tp K a b in
  if a' =? 0 then exn (knat K) i a b else (i + K, a', b').

Fixpoint run (tp : array int) (p : positive) (n i a b : int) : int * int * int :=
  if stop n i a b then (i, a, b) else
  match p with
  | xH => one tp n i a b
  | xO p => let '(i, a, b) := run tp p n i a b in run tp p n i a b
  | xI p => let '(i, a, b) := run tp p n i a b in let '(i, a, b) := run tp p n i a b in one tp n i a b
  end.

(** n visits from (a, b) end at (a', b'). *)
Definition seg (p : positive) (n a b a' b' : int) : bool :=
  let '(i, x, y) := run TP p n 0 a b in (i =? n) && (x =? a') && (y =? b').
Local Close Scope uint63_scope.
Local Open Scope Z_scope.
Opaque TP.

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

(** The 12-digit table: what the formal run of a chunk of digits does (chunk_inv, for all lists), and
    that the table holds it (TP_spec, checked entry by entry). *)

(** The accumulators along the digits: (q, ds, a mod 2, s mod 2). *)
Definition tz (x : Z * Z * Z * Z) (g : bool) : Z * Z * Z * Z :=
  let '(q, ds, ap, sp) := x in
  if g then (2 * q + (if ap =? 1 then -3 else -5) - ds, ds + 3, ap, 1 - sp)
  else (2 * q + 2 + ds, ds + 4, (sp + 1) mod 2, sp).
Definition zfold (L : list bool) (ap sp : Z) := fold_left tz L (0, 0, ap, sp).
Definition dval (L : list bool) : Z := fold_left (fun v (g : bool) => 2 * v + (if g then 1 else 0)) L 0.

Lemma chunk_inv L : forall a b,
  let '(A, B) := drun L (a, b) in
  let '(q, ds, ap, sp) := zfold L (a mod 2) ((a + b) mod 2) in
  B - A = 2 ^ Z.of_nat (List.length L) * (b - a) - (a + b) * (2 * dval L - 2 ^ Z.of_nat (List.length L) + 1) + q /\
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
      * apply Z.even_spec in E as [k Hk]. destruct (Z.eqb_spec ap 1). { clear -I3 Hk e; lia. } (split; [clear I3 I4; nia|split; [clear I1 I3 I4; lia|split; clear I1; lia]]).
      * assert (O : Z.odd A = true) by (rewrite <- Z.negb_even, E; reflexivity).
        apply Z.odd_spec in O as [k Hk]. destruct (Z.eqb_spec ap 1) as [e|e]; [|clear -I3 Hk e; lia]. (split; [clear I3 I4; nia|split; [clear I1 I3 I4; lia|split; clear I1; lia]]).
    + (split; [clear I3 I4; nia|split; [clear I1 I3 I4; lia|split; clear I1; lia]]).
Qed.

(** The digits of a 12-bit chunk, most significant first. *)
Definition bits12 (bt : Z) : list bool := map (fun i => Z.testbit bt (11 - Z.of_nat i)) (seq 0 12).

Definition ent_ok (k : Z) : bool :=
  let st := k / 4096 in let bt := k mod 4096 in
  let '(q, ds, ap, sp) := zfold (bits12 bt) (st mod 2) (st / 2) in
  let v := TP.[of_Z k] in
  (φ (v land 3) =? ap + 2 * sp) && (φ ((v >> 2) land 63) =? ds) &&
  (φ ((v >> 8) - (1 << 30))%uint63 =? q mod wB) &&
  (- 2 ^ 20 <? q) && (q <? 2 ^ 20) && (0 <=? ds) && (ds <=? 48) && (dval (bits12 bt) =? bt).

Fixpoint all_ok (n : nat) : bool := match n with O => true | S n => ent_ok (Z.of_nat n) && all_ok n end.

Lemma all_ok_true : all_ok 16384 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma all_ok_spec n : all_ok n = true -> forall k, 0 <= k < Z.of_nat n -> ent_ok k = true.
Proof.
  induction n as [|n IH]; intros H k Hk; [lia|]. cbn [all_ok] in H. apply andb_prop in H as [H1 H2].
  destruct (Z.eq_dec k (Z.of_nat n)) as [->|]; [exact H1|]. apply IH; [exact H2|lia].
Qed.

Lemma TP_spec k : 0 <= k < 16384 -> ent_ok k = true.
Proof.
  intros. apply (all_ok_spec 16384 all_ok_true).
  assert (E : Z.of_nat 16384 = 16384) by (vm_compute; reflexivity). lia.
Qed.

Lemma bits12_length bt : List.length (bits12 bt) = 12%nat.
Proof. reflexivity. Qed.

(** Arithmetic modulo 2^63 for the block checker. *)

Definition cg (x y : Z) : Prop := x mod wB = y mod wB.

Lemma wB_pos : 0 < wB. Proof. reflexivity. Qed.
Lemma cg_refl x : cg x x. Proof. reflexivity. Qed.
Lemma cg_sym x y : cg x y -> cg y x. Proof. unfold cg. auto. Qed.
Lemma cg_trans x y z : cg x y -> cg y z -> cg x z. Proof. unfold cg. congruence. Qed.
Lemma cg_add x x' y y' : cg x x' -> cg y y' -> cg (x + y) (x' + y').
Proof. unfold cg. intros. rewrite Z.add_mod, H, H0, <- Z.add_mod; [reflexivity|apply Z.neq_sym, Z.lt_neq, wB_pos..]. Qed.
Lemma cg_sub x x' y y' : cg x x' -> cg y y' -> cg (x - y) (x' - y').
Proof. unfold cg. intros. rewrite Zminus_mod, H, H0, <- Zminus_mod. reflexivity. Qed.
Lemma cg_mul x x' y y' : cg x x' -> cg y y' -> cg (x * y) (x' * y').
Proof. unfold cg. intros. rewrite Z.mul_mod, H, H0, <- Z.mul_mod; [reflexivity|apply Z.neq_sym, Z.lt_neq, wB_pos..]. Qed.
Lemma cg_mod x : cg (x mod wB) x.
Proof. unfold cg. apply Z.mod_mod. apply Z.neq_sym, Z.lt_neq, wB_pos. Qed.

Lemma cg_phi_add x y : cg φ (x + y) (φ x + φ y). Proof. rewrite add_spec. apply cg_mod. Qed.
Lemma cg_phi_sub x y : cg φ (x - y) (φ x - φ y). Proof. rewrite sub_spec. apply cg_mod. Qed.
Lemma cg_phi_mul x y : cg φ (x * y) (φ x * φ y). Proof. rewrite mul_spec. apply cg_mod. Qed.
Lemma cg_phi_lsl x y : cg φ (x << y) (φ x * 2 ^ φ y). Proof. rewrite lsl_spec. apply cg_mod. Qed.

(** A residue in [0, 2^62) congruent to a value in [-2^62, 2^62) is that value. *)
Lemma cg_eq x y : cg x y -> 0 <= x < 2 ^ 62 -> - 2 ^ 62 <= y < 2 ^ 62 -> x = y.
Proof. unfold cg. change wB with (2 ^ 63). intros. lia. Qed.
Lemma cg_phi x y : cg φ x y -> 0 <= y < wB -> φ x = y.
Proof. unfold cg. intros H B. rewrite Z.mod_small in H by apply to_Z_bounded. rewrite H. apply Z.mod_small. exact B. Qed.

(** exact operations *)
Lemma phi_add_small x y : φ x + φ y < wB -> φ (x + y) = φ x + φ y.
Proof. intros. rewrite add_spec. apply Z.mod_small. pose proof (to_Z_bounded x). pose proof (to_Z_bounded y). lia. Qed.
Lemma phi_sub_small x y : φ y <= φ x -> φ (x - y) = φ x - φ y.
Proof. intros. rewrite sub_spec. apply Z.mod_small. pose proof (to_Z_bounded x). pose proof (to_Z_bounded y). lia. Qed.
Lemma phi_mul_small x y : φ x * φ y < wB -> φ (x * y) = φ x * φ y.
Proof. intros. rewrite mul_spec. apply Z.mod_small. pose proof (to_Z_bounded x). pose proof (to_Z_bounded y). nia. Qed.
Lemma land_1 x : φ (x land 1) = φ x mod 2.
Proof. rewrite land_spec'. change φ 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land_3 x : φ (x land 3) = φ x mod 4.
Proof. rewrite land_spec'. change φ 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land_63 x : φ (x land 63) = φ x mod 64.
Proof. rewrite land_spec'. change φ 63 with (Z.ones 6). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land_4095 x : φ (x land 4095) = φ x mod 4096.
Proof. rewrite land_spec'. change φ 4095 with (Z.ones 12). rewrite Z.land_ones by lia. reflexivity. Qed.

(** int comparisons as Z comparisons, and ints as nats. *)

Definition nat_of (x : int) : nat := Z.to_nat φ x.

Lemma eqb_Z x y : (x =? y)%uint63 = (φ x =? φ y).
Proof.
  destruct (x =? y)%uint63 eqn:E; symmetry.
  - apply Uint63.eqb_spec in E. subst. apply Z.eqb_refl.
  - apply Z.eqb_neq. intro H. apply to_Z_inj in H. subst. rewrite (proj2 (Uint63.eqb_spec y y) eq_refl) in E. discriminate.
Qed.
Lemma ltb_Z x y : (x <? y)%uint63 = (φ x <? φ y).
Proof. destruct (x <? y)%uint63 eqn:E; symmetry; [apply Z.ltb_lt, ltb_spec, E|apply Z.ltb_ge; rewrite <- Z.nlt_ge, <- ltb_spec, E; discriminate]. Qed.
Lemma leb_Z x y : (x <=? y)%uint63 = (φ x <=? φ y).
Proof. destruct (x <=? y)%uint63 eqn:E; symmetry; [apply Z.leb_le, leb_spec, E|apply Z.leb_gt; rewrite <- Z.nle_gt, <- leb_spec, E; discriminate]. Qed.

(** Soundness of one visit: [ex1] is [op]. *)

Lemma even_to_nat x : 0 <= x -> Nat.even (Z.to_nat x) = Z.even x.
Proof. intros. rewrite <- Zeven_of_nat, Z2Nat.id by lia. reflexivity. Qed.

Lemma ev_mod x : Z.even x = (x mod 2 =? 0).
Proof.
  rewrite (Z.div_mod x 2) at 1 by lia. rewrite Z.add_comm, Z.even_add_mul_2.
  assert (x mod 2 = 0 \/ x mod 2 = 1) as [E|E] by lia; rewrite E; reflexivity.
Qed.

Ltac nsplit := match goal with
  | |- (if (?x =? ?y)%nat then _ else _) = _ /\ _ => destruct (Nat.eqb_spec x y); try (exfalso; lia)
  | |- (if (?x <=? ?y)%nat then _ else _) = _ /\ _ => destruct (Nat.leb_spec x y); try (exfalso; lia)
  end.
Ltac isplit := match goal with
  | Hx : (if (?x =? ?y)%uint63 then _ else _) = _ |- _ => rewrite (eqb_Z x y) in Hx; revert Hx; destruct (Z.eqb_spec φ x φ y); intro Hx; try (exfalso; lia)
  | Hx : (if (?x <=? ?y)%uint63 then _ else _) = _ |- _ => rewrite (leb_Z x y) in Hx; revert Hx; destruct (Z.leb_spec φ x φ y); intro Hx; try (exfalso; lia)
  | Hx : context [if (?x <? ?y)%uint63 then _ else _] |- _ => rewrite (ltb_Z x y) in Hx; revert Hx; destruct (Z.ltb_spec φ x φ y); intro Hx; try (exfalso; lia)
  end.

Lemma ex1_ok a b : φ a < 2 ^ 58 -> φ b < 2 ^ 58 -> φ b <> 3 ->
  op (nat_of a, nat_of b) = Some (nat_of (fst (ex1 a b)), nat_of (snd (ex1 a b))) /\
  φ (fst (ex1 a b)) + φ (snd (ex1 a b)) <= φ a + φ b + 7.
Proof.
  intros Ha Hb H3. pose proof (to_Z_bounded a) as Ba. pose proof (to_Z_bounded b) as Bb.
  assert (W : wB = 2 ^ 63) by reflexivity.
  assert (A1 : φ (a + 1) = φ a + 1) by (apply phi_add_small; change (φ 1) with 1; lia).
  assert (A2 : φ (a + 2) = φ a + 2) by (apply phi_add_small; change (φ 2) with 2; lia).
  assert (A3 : φ (a + 3) = φ a + 3) by (apply phi_add_small; change (φ 3) with 3; lia).
  assert (C : φ 2 = 2 /\ φ 3 = 3 /\ φ 0 = 0 /\ φ 1 = 1 /\ φ 4 = 4 /\ φ 7 = 7 /\ φ 9 = 9) by repeat split.
  destruct C as (C2 & C3 & C0 & C1 & C4 & C7 & C9).
  assert (M2a : φ (2 * a) = 2 * φ a) by (rewrite phi_mul_small; lia).
  assert (M2b : φ (2 * b) = 2 * φ b) by (rewrite phi_mul_small; lia).
  destruct (ex1 a b) as [x y] eqn:Hx. cbn [fst snd]. unfold ex1 in Hx.
  unfold op, nat_of. cbv beta iota zeta.
  destruct (Nat.eqb_spec (Z.to_nat φ b) 3); [exfalso; lia|].
  isplit.
  { nsplit. isplit; injection Hx as <- <-; (split; [f_equal; f_equal|]); try rewrite phi_sub_small; lia. }
  nsplit. isplit.
  { nsplit. injection Hx as <- <-.
    rewrite phi_add_small, phi_sub_small, phi_add_small, M2b, ?phi_sub_small by (rewrite ?phi_sub_small, ?M2b; lia).
    split; [f_equal; f_equal|]; lia. }
  nsplit. isplit.
  { nsplit. injection Hx as <- <-. rewrite phi_add_small, M2a by (rewrite ?M2a; lia). split; [f_equal; f_equal|]; lia. }
  nsplit. isplit.
  { nsplit. injection Hx as <- <-. rewrite phi_add_small, M2a by (rewrite ?M2a; lia). split; [f_equal; f_equal|]; lia. }
  nsplit. pose proof (is_even_spec a) as Ev. rewrite even_to_nat, ev_mod by lia. revert Hx.
  destruct (is_even a); intro Hx; destruct (Z.eqb_spec (φ a mod 2) 0); try (exfalso; lia).
  { injection Hx as <- <-. rewrite phi_add_small, M2a, !phi_sub_small by (rewrite ?M2a, ?phi_sub_small; lia).
    split; [f_equal; f_equal|]; lia. }
  isplit.
  { nsplit. injection Hx as <- <-. rewrite phi_add_small, M2a by (rewrite ?M2a; lia). split; [f_equal; f_equal|]; lia. }
  nsplit. injection Hx as <- <-. rewrite phi_add_small, M2a, phi_sub_small by (rewrite ?M2a; lia).
  split; [f_equal; f_equal|]; lia.
Qed.

(** Soundness of one chunk of a block. *)

Lemma chunk_spec Q sh st off E st' off' E' Ai Bi :
  φ sh <= 62 -> φ st = Ai mod 2 + 2 * ((Ai + Bi) mod 2) ->
  chunk TP Q sh st off E = (st', off', E') ->
  let bt := (φ Q / 2 ^ φ sh) mod 4096 in
  exists q ds,
    (let '(A, B) := drun (bits12 bt) (Ai, Bi) in
     B - A = 4096 * (Bi - Ai) - (Ai + Bi) * (2 * bt - 4095) + q /\ A + B = Ai + Bi + ds /\
     φ st' = A mod 2 + 2 * ((A + B) mod 2)) /\
    - 2 ^ 20 < q < 2 ^ 20 /\ 0 <= ds <= 48 /\
    cg φ off' (φ off + ds) /\ cg φ E' (φ E + (φ off * (2 * bt - 4095) - q) * 2 ^ φ sh).
Proof.
  intros Hsh Hst C bt. unfold chunk in C.
  remember (TP.[(st << 12) + (Q >> sh) land 4095]) as v eqn:Hv.
  injection C as <- <- <-.
  assert (Hbt : φ ((Q >> sh) land 4095) = bt) by (rewrite land_4095, lsr_spec; reflexivity).
  assert (Hbt' : 0 <= bt < 4096) by (unfold bt; apply Z.mod_pos_bound; lia).
  set (k := φ st * 4096 + bt).
  assert (Hk : φ ((st << 12) + (Q >> sh) land 4095) = k).
  { rewrite add_spec, lsl_spec, Hbt. change φ 12 with 12. unfold k. change wB with (2 ^ 63).
    clear Hv. lia. }
  assert (Hk' : 0 <= k < 16384) by (unfold k; lia).
  pose proof (TP_spec k Hk') as T. unfold ent_ok in T.
  replace (k / 4096) with (φ st) in T by (unfold k; lia).
  replace (k mod 4096) with bt in T by (unfold k; lia).
  rewrite <- Hk, of_to_Z in T.
  replace (φ st mod 2) with (Ai mod 2) in T by lia.
  replace (φ st / 2) with ((Ai + Bi) mod 2) in T by lia.
  pose proof (chunk_inv (bits12 bt) Ai Bi) as CI.
  destruct (zfold (bits12 bt) (Ai mod 2) ((Ai + Bi) mod 2)) as [[[q ds] ap] sp].
  rewrite !andb_true_iff in T. rewrite <- Hv in T.
  destruct T as [[[[[[[T1 T2] T3] T4] T5] T6] T7] T8].
  apply Z.eqb_eq in T1, T2, T3, T8. apply Z.ltb_lt in T4, T5. apply Z.leb_le in T6, T7.
  rewrite bits12_length, T8 in CI. change (2 ^ Z.of_nat 12) with 4096 in CI.
  exists q, ds. destruct (drun (bits12 bt) (Ai, Bi)) as [A B]. destruct CI as (C1 & C2 & C3 & C4).
  split; [split; [lia | split; [lia | rewrite T1; lia]]|].
  split; [lia|]. split; [lia|]. split.
  - eapply cg_trans; [apply cg_phi_add|]. rewrite T2. apply cg_refl.
  - eapply cg_trans; [apply cg_phi_add|]. apply cg_add; [apply cg_refl|].
    eapply cg_trans; [apply cg_phi_lsl|]. apply cg_mul; [|apply cg_refl].
    eapply cg_trans; [apply cg_phi_sub|]. apply cg_sub.
    + eapply cg_trans; [apply cg_phi_mul|]. apply cg_mul; [apply cg_refl|].
      eapply cg_trans; [apply cg_phi_sub|]. apply cg_sub; [|apply cg_refl].
      eapply cg_trans; [apply cg_phi_mul|]. rewrite Hbt. apply cg_refl.
    + apply (cg_trans _ (q mod wB)); [unfold cg; f_equal; exact T3|apply cg_mod].
Qed.

(** Soundness of [blk]: an accepted block of K visits is K visits of [op]. *)

(** After the chunks of the digits of Q above bit sh (n digits, the list L): the formal run from (a, b) is
    tracked exactly up to an error e, known modulo 2^63 as E / 2^sh. *)
Definition inv (a b s : Z) (Q : int) (sh n : Z) (L : list bool) (st off E : int) (e : Z) : Prop :=
  let '(A, B) := drun L (a, b) in
  B - A = 2 ^ n * (b - a) - s * (2 * (φ Q / 2 ^ sh) - 2 ^ n + 1) - e /\
  A + B = s + φ off /\ φ st = A mod 2 + 2 * ((A + B) mod 2) /\ cg φ E (e * 2 ^ sh) /\
  Z.of_nat (List.length L) = n.

Lemma inv_init a b Q K st : 0 <= K -> 0 <= φ Q < 2 ^ K -> φ st = a mod 2 + 2 * ((a + b) mod 2) ->
  inv a b (a + b) Q K 0 [] st 0 0 0.
Proof.
  intros HK HQ Hst. unfold inv. cbn [drun List.length]. rewrite Z.div_small by lia.
  split; [rewrite Z.pow_0_r; ring|]. split; [change φ 0 with 0; ring|]. split; [exact Hst|].
  split; [apply cg_refl|reflexivity].
Qed.

Lemma inv_step a b s Q sh n L st off E e sh' st' off' E' :
  φ sh' + 12 = sh -> φ sh' <= 62 -> 0 <= n -> 0 <= φ off <= 96 ->
  inv a b s Q sh n L st off E e -> chunk TP Q sh' st off E = (st', off', E') ->
  exists e', inv a b s Q (φ sh') (n + 12) (L ++ bits12 ((φ Q / 2 ^ φ sh') mod 4096)) st' off' E' e' /\
    Z.abs e' <= 4096 * Z.abs e + 2 ^ 21 /\ φ off <= φ off' <= φ off + 48.
Proof.
  intros Hsh Hsh62 Hn Hoff I C. unfold inv in *. rewrite drun_app.
  destruct (drun L (a, b)) as [A B] eqn:HL. destruct I as (D & S & Hst & CE & Len).
  destruct (chunk_spec Q sh' st off E st' off' E' A B Hsh62 Hst C) as (q & ds & R & Hq & Hds & Coff & CE').
  set (bt := (φ Q / 2 ^ φ sh') mod 4096) in *.
  destruct (drun (bits12 bt) (A, B)) as [A' B']. destruct R as (D' & S' & Hst').
  assert (Ho : φ off' = φ off + ds) by (apply cg_phi; [exact Coff|change wB with (2 ^ 63); lia]).
  pose proof (to_Z_bounded sh') as Bsh.
  assert (HP : φ Q / 2 ^ φ sh' = 4096 * (φ Q / 2 ^ sh) + bt).
  { unfold bt. subst sh. rewrite Z.pow_add_r, <- Z.div_div by lia. change (2 ^ 12) with 4096.
    apply Z.div_mod. lia. }
  assert (Hbt : 0 <= bt < 4096) by (unfold bt; apply Z.mod_pos_bound; lia).
  exists (4096 * e + φ off * (2 * bt - 4095) - q). split; [|split].
  - split; [|split; [|split; [|split]]].
    + rewrite D', S, D, HP, Z.pow_add_r by lia. change (2 ^ 12) with 4096. ring.
    + lia.
    + exact Hst'.
    + eapply cg_trans; [exact CE'|].
      replace ((4096 * e + φ off * (2 * bt - 4095) - q) * 2 ^ φ sh')
        with (e * 2 ^ sh + (φ off * (2 * bt - 4095) - q) * 2 ^ φ sh')
        by (subst sh; rewrite Z.pow_add_r by lia; change (2 ^ 12) with 4096; ring).
      apply cg_add; [exact CE|apply cg_refl].
    + rewrite List.length_app, bits12_length. lia.
  - assert (- (96 * 4095) <= φ off * (2 * bt - 4095) <= 96 * 4095) by nia. lia.
  - lia.
Qed.

Lemma phi_lsl_small x k : φ x * 2 ^ φ k < wB -> φ (x << k) = φ x * 2 ^ φ k.
Proof.
  intros. rewrite lsl_spec. apply Z.mod_small. pose proof (to_Z_bounded x). pose proof (to_Z_bounded k).
  split; [|lia]. apply Z.mul_nonneg_nonneg; [lia|apply Z.pow_nonneg; lia].
Qed.

Lemma split_mul x k : 0 <= k <= 63 -> x * 2 ^ k = (x / 2 ^ (63 - k)) * 2 ^ 63 + (x * 2 ^ k) mod 2 ^ 63.
Proof.
  intros Hk. rewrite Z.mod_eq by (apply Z.pow_nonzero; lia).
  replace (2 ^ 63) with (2 ^ (63 - k) * 2 ^ k) at 3 by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  rewrite Z.div_mul_cancel_r by (apply Z.pow_nonzero; lia). ring.
Qed.

(** The end of an accepted block: the two final coordinates are the formal run's. *)
Lemma fin_ok (a b s Q K st off E rem a' b' : int) L e :
  inv φ a φ b (φ a + φ b) Q 0 φ K L st off E e -> φ s = φ a + φ b ->
  φ rem = φ b * 2 ^ φ K - (φ a + φ b) * φ Q -> 0 <= φ rem < φ a + φ b ->
  Z.abs e < 2 ^ 47 -> φ off <= 144 -> φ a < 2 ^ 56 -> φ b < 2 ^ 56 -> φ K <= 36 ->
  (let sK := (s + off)%uint63 in
   let b2 := (sK + 2 * rem - s - E)%uint63 in
   let a2 := (2 * sK - b2)%uint63 in
   let G := (32 << K)%uint63 in
   if ((G <=? a2) && (G <=? b2) && (a2 <? 1 << 62) && (b2 <? 1 << 62))%uint63 then ((a2 >> 1)%uint63, (b2 >> 1)%uint63)
   else (0%uint63, 0%uint63)) = (a', b') -> φ a' <> 0 ->
  opIter (Z.to_nat φ K) (nat_of a, nat_of b) = Some (nat_of a', nat_of b') /\ 0 < φ a' /\
  φ a' + φ b' <= φ a + φ b + 144.
Proof.
  intros I Hs Hrem Br Be Ho Ha Hb HK H Ha'.
  assert (LL : Z.to_nat φ K = List.length L) by (unfold inv in I; destruct (drun L _); lia). rewrite LL.
  pose proof (to_Z_bounded a). pose proof (to_Z_bounded b). pose proof (to_Z_bounded off). pose proof (to_Z_bounded K).
  pose proof (to_Z_bounded rem).
  unfold inv in I. destruct (drun L (φ a, φ b)) as [A B] eqn:HL. destruct I as (D & S & _ & CE & Len).
  rewrite Z.pow_0_r, Z.div_1_r in D. rewrite Z.pow_0_r, Z.mul_1_r in CE.
  cbv zeta in H.
  set (b2 := (s + off + 2 * rem - s - E)%uint63) in H. set (a2 := (2 * (s + off) - b2)%uint63) in H.
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|injection H as <- <-; elim Ha'; reflexivity] end.
  injection H as <- <-.
  rewrite !andb_true_iff, !leb_Z, !ltb_Z in Hc. destruct Hc as [[[G1 G2] G3] G4].
  apply Z.leb_le in G1, G2. apply Z.ltb_lt in G3, G4.
  assert (HG : φ (32 << K) = 32 * 2 ^ φ K).
  { rewrite phi_lsl_small; [reflexivity|]. change (φ 32) with 32. change wB with (2 ^ 63).
    assert (2 ^ φ K <= 2 ^ 36) by (apply Z.pow_le_mono_r; lia). lia. }
  rewrite HG in G1, G2. change (φ (1 << 62)) with (2 ^ 62) in G3, G4.
  assert (Hso : φ (s + off) = φ s + φ off) by (apply phi_add_small; change wB with (2 ^ 63); lia).
  assert (Cb : cg φ b2 (φ (s + off) + φ 2 * φ rem - φ s - e)).
  { unfold b2. eapply cg_trans; [apply cg_phi_sub|]. apply cg_sub; [|exact CE].
    eapply cg_trans; [apply cg_phi_sub|]. apply cg_sub; [|apply cg_refl].
    eapply cg_trans; [apply cg_phi_add|]. apply cg_add; [apply cg_refl|]. apply cg_phi_mul. }
  change (φ 2) with 2 in Cb. rewrite Hso in Cb.
  assert (E2 : 2 * B = φ s + φ off + 2 * φ rem - φ s - e).
  { replace (2 * B) with ((A + B) + (B - A)) by ring. rewrite S, D, Hrem, Hs. ring. }
  assert (Hb2 : φ b2 = 2 * B).
  { rewrite E2. apply cg_eq; [exact Cb|lia|]. split; lia. }
  assert (Ca : cg φ a2 (φ 2 * φ (s + off) - φ b2)).
  { unfold a2. eapply cg_trans; [apply cg_phi_sub|]. apply cg_sub; [apply cg_phi_mul|apply cg_refl]. }
  change (φ 2) with 2 in Ca. rewrite Hso, Hb2 in Ca.
  assert (Ha2 : φ a2 = 2 * A).
  { replace (2 * A) with (2 * (φ s + φ off) - 2 * B) by lia. apply cg_eq; [exact Ca|lia|]. split; lia. }
  assert (R1 : φ (a2 >> 1) = A) by (rewrite lsr_spec, Ha2; change (2 ^ φ 1) with 2; lia).
  assert (R2 : φ (b2 >> 1) = B) by (rewrite lsr_spec, Hb2; change (2 ^ φ 1) with 2; lia).
  rewrite R1, R2. split; [|lia].
  assert (Na : Z.of_nat (nat_of a) = φ a) by (unfold nat_of; apply Z2Nat.id; lia).
  assert (Nb : Z.of_nat (nat_of b) = φ b) by (unfold nat_of; apply Z2Nat.id; lia).
  pose proof (block_ok L (nat_of a) (nat_of b)) as BO. rewrite Na, Nb, HL, Len in BO. cbn [fst snd] in BO.
  unfold nat_of at 3 4. rewrite R1, R2. apply BO; lia.
Qed.

Theorem blk_ok K a b a' b' : φ K = 12 \/ φ K = 24 \/ φ K = 36 -> φ a < 2 ^ 56 -> φ b < 2 ^ 56 ->
  blk TP K a b = (a', b') -> φ a' <> 0 ->
  opIter (knat K) (nat_of a, nat_of b) = Some (nat_of a', nat_of b') /\ 0 < φ a' /\
  φ a' + φ b' <= φ a + φ b + 144.
Proof.
  intros HK Ha Hb H Ha'. pose proof (to_Z_bounded a) as Ba. pose proof (to_Z_bounded b) as Bb.
  change wB with (2 ^ 63) in Ba, Bb.
  assert (HKn : knat K = Z.to_nat (φ K)) by (unfold knat; rewrite !eqb_Z; destruct HK as [E|[E|E]]; rewrite E; reflexivity).
  unfold blk in H. cbv zeta in H.
  match type of H with context [mulc _ ?q] => set (Q := q) in H end. clearbody Q.
  assert (Hs : φ ((a + b)%uint63) = φ a + φ b) by (apply phi_add_small; change wB with (2 ^ 63); lia).
  set (s := (a + b)%uint63) in *. clearbody s.
  destruct (mulc s Q) as [h l] eqn:Hm.
  pose proof (mulc_spec s Q) as Mq. rewrite Hm in Mq. cbn [fst snd] in Mq.
  match type of H with context [if ?c then _ else _] =>
    lazymatch c with ((Q <? _)%uint63 && _ && _ && _)%bool => destruct c eqn:Hc; [|injection H as <- <-; elim Ha'; reflexivity] end end.
  rewrite !andb_true_iff, ltb_Z, eqb_Z, leb_Z, ltb_Z in Hc.
  destruct Hc as [[[Q1 Q2] Q3] Q4]. apply Z.ltb_lt in Q1, Q4. apply Z.eqb_eq in Q2. apply Z.leb_le in Q3.
  pose proof (to_Z_bounded Q) as BQ. pose proof (to_Z_bounded h) as Bh. pose proof (to_Z_bounded l) as Bl.
  assert (P2K : φ (1 << K) = 2 ^ φ K) by (rewrite phi_lsl_small; change (φ 1) with 1; try change wB with (2 ^ 63); destruct HK as [E|[E|E]]; rewrite E; lia).
  rewrite P2K in Q1.
  (* the remainder b 2^K - s Q *)
  assert (Hnl : φ (b << K) = φ b * 2 ^ φ K mod 2 ^ 63) by (rewrite lsl_spec; reflexivity).
  assert (Hh : φ (b >> (63 - K)) = φ b / 2 ^ (63 - φ K)).
  { rewrite lsr_spec, phi_sub_small; [reflexivity|]. change φ 63 with 63. lia. }
  rewrite Hh in Q2. rewrite Hnl in Q3.
  set (rem := (b << K - l)%uint63) in *.
  assert (Hrem : φ rem = φ b * 2 ^ φ K - φ s * φ Q).
  { unfold rem. rewrite phi_sub_small by (rewrite Hnl; lia). rewrite Hnl. change wB with (2 ^ 63) in Mq.
    pose proof (split_mul φ b φ K ltac:(lia)). lia. }
  clearbody rem. clear Hnl Hh Q2 Q3 Mq Hm P2K Bh Bl h l. pose proof (to_Z_bounded rem).
  pose proof (Z.mod_pos_bound φ a 2 ltac:(lia)). pose proof (Z.mod_pos_bound φ s 2 ltac:(lia)).
  set (st0 := ((a land 1) + ((s land 1) << 1))%uint63) in H.
  assert (Hst0 : φ st0 = φ a mod 2 + 2 * ((φ a + φ b) mod 2)).
  { assert (L1 : φ ((s land 1) << 1) = 2 * (φ s mod 2)).
    { rewrite phi_lsl_small; rewrite land_1; change (φ 1) with 1; try change wB with (2 ^ 63); lia. }
    unfold st0. rewrite phi_add_small; rewrite ?land_1, L1, ?Hs; try change wB with (2 ^ 63); lia. }
  clearbody st0. revert H. clear H1 H2.
  assert (S1 : φ (K - 12) = φ K - 12) by (rewrite phi_sub_small; change (φ 12) with 12; lia).
  destruct (chunk TP Q (K - 12) st0 0 0) as [[st1 off1] E1] eqn:C1.
  pose proof (inv_init φ a φ b Q φ K st0 ltac:(lia) ltac:(lia) Hst0) as I0.
  pose proof (fun H1 H2 H3 H4 => inv_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 I0 C1) as X.
  change (φ 0) with 0 in X. specialize (X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  destruct X as (e1 & I1 & Be1 & Bo1).
  destruct (K =? 12)%uint63 eqn:K12.
  - rewrite eqb_Z in K12. apply Z.eqb_eq in K12. change (φ 12) with 12 in K12.
    assert (K36 : (K =? 36)%uint63 = false) by (rewrite eqb_Z, K12; reflexivity). rewrite K36.
    intros H. cbv beta iota in H. rewrite HKn.
    rewrite S1 in I1. replace (φ K - 12) with 0 in I1 by (clear - K12; lia). replace (0 + 12) with (φ K) in I1 by (clear - K12; lia).
    eapply (fin_ok a b s Q K st1 off1 E1 rem a' b'); [exact I1|exact Hs|rewrite Hrem, Hs; reflexivity|clear - Q4 Hs H0; lia|clear - Be1; lia|clear - Bo1; lia|clear - Ha; lia|clear - Hb; lia|clear - HK; lia|exact H|exact Ha'].
  - assert (K12' : φ K <> 12) by (intro E; rewrite eqb_Z, E in K12; discriminate).
    assert (S2 : φ (K - 24) = φ K - 24) by (destruct HK as [E|[E|E]]; [lia|..]; rewrite phi_sub_small; change (φ 24) with 24; lia).
    destruct (chunk TP Q (K - 24) st1 off1 E1) as [[st2 off2] E2] eqn:C2.
    pose proof (fun H1 H2 H3 H4 => inv_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 I1 C2) as X.
    specialize (X ltac:(clear - S1 S2; lia) ltac:(clear - S2 HK; lia) ltac:(clear - S1; lia) ltac:(clear - Bo1; lia)).
    destruct X as (e2 & I2 & Be2 & Bo2).
    destruct (K =? 36)%uint63 eqn:K36.
    + rewrite eqb_Z in K36. apply Z.eqb_eq in K36. change (φ 36) with 36 in K36.
      destruct (chunk TP Q 0 st2 off2 E2) as [[st3 off3] E3] eqn:C3.
      pose proof (fun H1 H2 H3 H4 => inv_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 I2 C3) as X.
      change (φ 0) with 0 in X. specialize (X ltac:(clear - S2 K36; lia) ltac:(clear - S2; lia) ltac:(clear - S2; lia) ltac:(clear - Bo1 Bo2; lia)).
      destruct X as (e3 & I3 & Be3 & Bo3).
      intros H. cbv beta iota in H. rewrite HKn.
      change (φ 0) with 0 in I3. replace (0 + 12 + 12 + 12) with (φ K) in I3 by (clear - K36; lia).
      eapply (fin_ok a b s Q K st3 off3 E3 rem a' b'); [exact I3|exact Hs|rewrite Hrem, Hs; reflexivity|clear - Q4 Hs H0; lia|clear - Be1 Be2 Be3; lia|clear - Bo1 Bo2 Bo3; lia|clear - Ha; lia|clear - Hb; lia|clear - HK; lia|exact H|exact Ha'].
    + assert (K24 : φ K = 24) by (destruct HK as [E|[E|E]]; [exfalso; exact (K12' E)|exact E|rewrite eqb_Z, E in K36; discriminate]).
      intros H. cbv beta iota in H. rewrite HKn.
      rewrite S2 in I2. replace (φ K - 24) with 0 in I2 by (clear - K24; lia). replace (0 + 12 + 12) with (φ K) in I2 by (clear - K24; lia).
      eapply (fin_ok a b s Q K st2 off2 E2 rem a' b'); [exact I2|exact Hs|rewrite Hrem, Hs; reflexivity|clear - Q4 Hs H0; lia|clear - Be1 Be2; lia|clear - Bo1 Bo2; lia|clear - Ha; lia|clear - Hb; lia|clear - HK; lia|exact H|exact Ha'].
Qed.

(** Soundness of the runner: [seg] is a statement about [opIter]. *)

Lemma exn_ok k : forall i a b, φ a + φ b + 7 * Z.of_nat k < 2 ^ 58 -> φ i + Z.of_nat k < wB ->
  let '(i', a', b') := exn k i a b in
  exists j, (j <= k)%nat /\ φ i' = φ i + Z.of_nat j /\ opIter j (nat_of a, nat_of b) = Some (nat_of a', nat_of b').
Proof.
  induction k as [|k IH]; intros i a b Hab Hi.
  - exists O. cbn. split; [lia|split; [lia|reflexivity]].
  - pose proof (to_Z_bounded a). pose proof (to_Z_bounded b). pose proof (to_Z_bounded i).
    cbn [exn]. rewrite eqb_Z. change (φ 3) with 3. destruct (Z.eqb_spec φ b 3).
    { exists O. cbn. split; [lia|split; [lia|reflexivity]]. }
    destruct (ex1 a b) as [a1 b1] eqn:E. pose proof (ex1_ok a b ltac:(lia) ltac:(lia) ltac:(lia)) as [O Sb].
    rewrite E in O, Sb. cbn [fst snd] in O, Sb.
    assert (Hi1 : φ (i + 1) = φ i + 1) by (apply phi_add_small; change (φ 1) with 1; lia).
    specialize (IH (i + 1)%uint63 a1 b1 ltac:(lia) ltac:(lia)).
    destruct (exn k (i + 1) a1 b1) as [[i' a'] b']. destruct IH as (j & J1 & J2 & J3).
    exists (S j). split; [lia|split; [lia|]]. cbn [opIter]. rewrite O. exact J3.
Qed.

Lemma kof_cases s : φ (kof s) = 0 \/ φ (kof s) = 12 \/ φ (kof s) = 24 \/ φ (kof s) = 36.
Proof. unfold kof. destruct (_ <=? s)%uint63; [|destruct (_ <=? s)%uint63; [|destruct (_ <=? s)%uint63]]; cbv; auto. Qed.

Lemma knat_eq K : φ K = 12 \/ φ K = 24 \/ φ K = 36 -> knat K = Z.to_nat φ K.
Proof. unfold knat. rewrite !eqb_Z. intros [E|[E|E]]; rewrite E; reflexivity. Qed.

(** The invariant: visit i of the segment from (a0, b0) is (a, b). *)
Definition P (a0 b0 n : int) (t : int * int * int) : Prop :=
  let '(i, a, b) := t in φ i <= φ n /\ opIter (Z.to_nat φ i) (nat_of a0, nat_of b0) = Some (nat_of a, nat_of b).

Lemma P_after a0 b0 n i a b j i' a' b' : P a0 b0 n (i, a, b) -> φ i' = φ i + Z.of_nat j -> φ i' <= φ n ->
  opIter j (nat_of a, nat_of b) = Some (nat_of a', nat_of b') -> P a0 b0 n (i', a', b').
Proof.
  intros [_ H] E L O. split; [exact L|]. pose proof (to_Z_bounded i).
  replace (Z.to_nat φ i') with (Z.to_nat φ i + j)%nat by lia. rewrite opIter_add, H. exact O.
Qed.

Lemma one_ok a0 b0 n i a b : P a0 b0 n (i, a, b) -> P a0 b0 n (one TP n i a b).
Proof.
  intros HP. pose proof HP as [Hin _].
  pose proof (to_Z_bounded a). pose proof (to_Z_bounded b). pose proof (to_Z_bounded i). pose proof (to_Z_bounded n).
  unfold one. destruct (stop n i a b) eqn:St; [exact HP|].
  unfold stop in St. rewrite !orb_false_iff, eqb_Z, eqb_Z, !leb_Z in St.
  destruct St as [[[S1 S2] S3] S4]. apply Z.eqb_neq in S1, S2. apply Z.leb_gt in S3, S4.
  change (φ 3) with 3 in S2. change (φ (1 << 56)) with (2 ^ 56) in S3, S4.
  assert (Hs : φ (a + b) = φ a + φ b) by (apply phi_add_small; change wB with (2 ^ 63) in *; lia).
  set (K := kof (a + b)). pose proof (kof_cases (a + b)) as HK. fold K in HK.
  assert (Hni : φ (n - i) = φ n - φ i) by (apply phi_sub_small; lia).
  destruct ((K =? 0) || (n - i <? K))%uint63 eqn:C.
  - pose proof (exn_ok 1 i a b ltac:(lia) ltac:(change wB with (2 ^ 63) in *; lia)) as X.
    destruct (exn 1 i a b) as [[i' a'] b']. destruct X as (j & J1 & J2 & J3).
    apply (P_after a0 b0 n i a b j); [exact HP|exact J2|lia|exact J3].
  - rewrite orb_false_iff, eqb_Z, ltb_Z, Hni in C. destruct C as [C1 C2]. apply Z.eqb_neq in C1.
    apply Z.ltb_ge in C2. change (φ 0) with 0 in C1.
    assert (HK' : φ K = 12 \/ φ K = 24 \/ φ K = 36) by lia.
    destruct (blk TP K a b) as [a' b'] eqn:B. rewrite eqb_Z. change (φ 0) with 0.
    destruct (Z.eqb_spec φ a' 0).
    + rewrite knat_eq by exact HK'.
      pose proof (exn_ok (Z.to_nat φ K) i a b ltac:(lia) ltac:(change wB with (2 ^ 63) in *; lia)) as X.
      destruct (exn _ i a b) as [[i' a''] b'']. destruct X as (j & J1 & J2 & J3).
      apply (P_after a0 b0 n i a b j); [exact HP|exact J2|lia|exact J3].
    + destruct (blk_ok K a b a' b' HK' ltac:(lia) ltac:(lia) B n0) as (O & _ & _).
      rewrite knat_eq in O by exact HK'.
      assert (Hik : φ (i + K) = φ i + φ K) by (apply phi_add_small; change wB with (2 ^ 63) in *; lia).
      apply (P_after a0 b0 n i a b (Z.to_nat φ K)); [exact HP|lia|lia|exact O].
Qed.

Lemma run_ok a0 b0 n p : forall i a b, P a0 b0 n (i, a, b) -> P a0 b0 n (run TP p n i a b).
Proof.
  induction p as [p IH|p IH|]; intros i a b HP; cbn [run]; destruct (stop n i a b); try exact HP.
  - pose proof (IH i a b HP) as H1. destruct (run TP p n i a b) as [[i1 a1] b1].
    pose proof (IH i1 a1 b1 H1) as H2. destruct (run TP p n i1 a1 b1) as [[i2 a2] b2].
    apply one_ok, H2.
  - pose proof (IH i a b HP) as H1. destruct (run TP p n i a b) as [[i1 a1] b1]. apply IH, H1.
  - apply one_ok, HP.
Qed.

Lemma P_start a b n : P a b n (0%uint63, a, b).
Proof. split; [change (φ 0) with 0; pose proof (to_Z_bounded n); lia|reflexivity]. Qed.

Theorem seg_ok p n a b a' b' : seg p n a b a' b' = true ->
  opIter (Z.to_nat φ n) (nat_of a, nat_of b) = Some (nat_of a', nat_of b').
Proof.
  unfold seg. pose proof (run_ok a b n p 0 a b (P_start a b n)) as R.
  destruct (run TP p n 0 a b) as [[i x] y]. rewrite !andb_true_iff. intros [[E1 E2] E3].
  apply Uint63.eqb_spec in E1, E2, E3. subst. apply R.
Qed.

(** * The orbit from (2, 9)
    Visit 2*10^11 * i of the orbit, for i = 0 .. 399, and the halting visit 79,859,656,218,974. *)
Definition cps : list (int * int) := [
  (2, 9); (3977785707, 696022150165); (1183840927353, 216158537422); (728470578915, 1371529232623);
  (943261329281, 1856738326878); (2371048047986, 1128951743257); (604590894820, 3595408878841); (4357263535201, 542736085389);
  (4866391856084, 733607754173); (3633700803637, 2666299348738); (450756095877, 6549244014055); (6265964340188, 1434035703527);
  (6516543247933, 1883456482299); (3899885666285, 5200113996363); (1911872843568, 7888126836829); (6583418669566, 3916580488195);
  (6472745151579, 4727253848047); (2422472331946, 9477526717989); (8702439615444, 3897559574215); (4178937371332, 9121062100017);
  (7354046713435, 6645952891241); (4229962643084, 10470037033383); (9325111919080, 6074887502040); (10338080609373, 5761918678155);
  (14216556513602, 2583442680837); (2009061144720, 15490938245740); (4648155267297, 13551844278781); (2605729300528, 16294270385945);
  (14584859337031, 5015140601981); (14687990580044, 5612009146452); (3369286748053, 17630712861861); (13509907309657, 8190092281037);
  (10160486248176, 12239513030151); (8096170023751, 15003829348773); (16079351172896, 7720648167167); (19317352749064, 5182646839432);
  (7797926408829, 17402073471846); (22681711849228, 3218288367143); (1323289187957, 25276711033973); (5966251211393, 21333749147090);
  (18386540753989, 9613459834208); (2016265685793, 26683734716797); (27902168257262, 1497832383685); (19714928039122, 10385072406501);
  (29355409769581, 1444591250136); (23379615916380, 8120384822707); (7556424682845, 24643576179266); (4623926814917, 28276074210378);
  (29506878985052, 4093121950013); (15885825644462, 18414175232667); (5463315675700, 29536685348756); (25147820799485, 10552180281380);
  (14511008198033, 21888992866216); (8277515010613, 28822485921059); (12303124513869, 25496876505699); (26584586173528, 11915414837406);
  (32154463711900, 7045537260124); (6234312539197, 33665688742087); (15432927993417, 25167073180502); (11003942497053, 30296058478362);
  (23382487720957, 18617513211555); (33950206558786, 8749794008953); (2519057900047, 40880942334913); (43864076988413, 235923533457);
  (10216200771993, 34583799527437); (41508198478165, 3991801716603); (8817847947609, 37382152220059); (46255016963369, 644983249201);
  (36663936360763, 10936063916447); (31385440704971, 16914559588941); (24904412082197, 24095588246493); (40879978481729, 8820021800680);
  (45029378465772, 5370621612293); (17072117299281, 34027882580120); (1374226296887, 50425773570105); (11287665987749, 41212333587837);
  (44327998975028, 8872001239001); (53580888849312, 319111566466); (51247710142922, 3352290423081); (6460802142638, 48839198460305);
  (12219400551125, 43780599933049); (24555698433687, 32144301916527); (51467479345659, 5932521223433); (30247949614924, 27852051363485);
  (5658658860232, 53141341841769); (7770671770649, 51729329144766); (9964913144633, 50235087553518); (56944665719913, 3955334622667);
  (60986104513276, 613895744283); (42474062660412, 19825937396959); (20555378961908, 42444620790057); (36340693167761, 27359306595645);
  (42812791227613, 21587208309094); (45044037669531, 20055962082439); (59348611731100, 6451388016466); (51045108346942, 15454891290659);
  (37926991126043, 29273008531413); (54984831182237, 12915168705246); (38460942670868, 30139057013301); (40765925587374, 28534073892385);
  (18248008867861, 51751990389988); (65763310048567, 4936689148725); (64822565235319, 6577433941257); (61692008351229, 10407991246115);
  (57273741605316, 15526257647541); (36780414250908, 36719584943002); (54619745250343, 19580253834063); (33150125586368, 41749873995364);
  (74681469194444, 918530508184); (12858808535061, 63441191363297); (61858207678053, 15141792539760); (75379744963086, 2320255108515);
  (69805691789189, 8594308199866); (7476557565702, 71623442411717); (26283917682695, 53516082149565); (72194460371987, 8305539283551);
  (29157977767682, 52042022223237); (12687341871341, 69212658528333); (63239978666877, 19360021783214); (78693557669284, 4606442628668);
  (30937391335836, 53062609135639); (16031881896481, 68668118594986); (73629671194876, 11770329336914); (15903963266200, 70196037297581);
  (75730555032169, 11069445296182); (66416727935036, 21083272234301); (53922379488517, 34277620720572); (37565943060861, 51334057189792);
  (58634631202385, 30965368807634); (2968234038747, 87331765597257); (43374217166054, 47625782394867); (31393409359672, 60306590151609);
  (87272199511902, 5127800228401); (2777040929740, 90322959095773); (69865831890677, 23934168042900); (709377501645, 93790622364216);
  (30652291727719, 64547708053101); (27528871655679, 68371128028159); (74493545470503, 22106454023269); (2551963391684, 94748036381451);
  (51882036979036, 46117962630229); (58621307070464, 40078692629550); (62940699309100, 36459300160104); (86525103276077, 13574896417567);
  (12576329288251, 88223670532309); (16127235586684, 85372764455362); (70044843425632, 32155156596034); (97554964515436, 5345035082519);
  (2541591357308, 101058408156425); (30620294153765, 73679705214157); (91149945479538, 13850054002941); (48390277713203, 57309721828025);
  (10758783877693, 95641215808520); (31213837657852, 75886161853424); (88257549426290, 19542450273117); (95206507611889, 13293491848477);
  (5197989962268, 104002009851211); (50612637149100, 59287362511519); (26497695205992, 84102304459997); (20189909995578, 91110089550477);
  (59318203904837, 52681795675857); (83787113825325, 28912885419198); (6867485313584, 106532514019892); (59944888961509, 54155110829393);
  (22822829630205, 91977169996886); (106276320702116, 9223678835161); (25554372806845, 90645627204662); (42432196943833, 74467803093482);
  (100761034500041, 16838965743366); (21607691494372, 96692308793308); (51480683817500, 67519316270423); (1295459152660, 118404541151348);
  (109183583316412, 11216417111282); (62779234222064, 58320766228796); (53021821889209, 68778178571884); (7973936274681, 114526064230340);
  (1766939322835, 121433061000727); (104820563975476, 19079436405607); (84980060876044, 39619939472175); (78417777511557, 46882223018812);
  (44874727395011, 81125273289823); (113994876492689, 12705123850437); (38958734977694, 88441265349549); (80454126304349, 47645873764657);
  (128124554811709, 675445405176); (112230233412860, 17269767008761); (58638170422090, 71561830109765); (42591241082749, 88308759412360);
  (74627140640188, 56972859739493); (91083274019799, 41216726506761); (83222189625004, 49777810555565); (40597164751046, 93102835280685);
  (4332710604733, 130067289074688); (507454369088, 134592544962658); (108429757202635, 27370241950281); (131183569144737, 5316430180320);
  (28063382117341, 109136617297185); (11934144789843, 125965854128239); (53073811379757, 85526187186396); (6687197935645, 132612800768778);
  (139355739780769, 644259132371); (96307783569140, 44392215627045); (65598808510009, 75801190355180); (98927847312165, 43172151205260);
  (82627978838561, 60172020034030); (8044039722891, 135455959385991); (34478488576893, 109721510407286); (13999563064416, 130900435827698);
  (126009396158623, 19590602373391); (141457150055517, 4842848576982); (134893730211221, 12106268259869); (145433888595689, 2266109669765);
  (147000184048620, 1399814027508); (50908272187565, 98191726203605); (105294862124756, 44505136192133); (32641276032727, 117858722144455);
  (33710083293308, 117489914991653); (113627508212732, 38272490374206); (29126646899328, 123473351678628); (37619578230125, 115680419854044);
  (89543570073722, 64456427823835); (51229208785856, 103470789485390); (143183115183466, 12216883154401); (131511298152545, 24588699983488);
  (41758006864677, 115041991254313); (58844642941976, 98655355483623); (66450220527285, 91749777745285); (147612716500961, 11287281392314);
  (128236752264662, 31363245744369); (24964533424508, 135335464659811); (58536747961329, 102463249814145); (80419351882636, 81280645877349);
  (162099275306187, 300722122493); (81751982572268, 81348014906376); (149777009413148, 14022988186967); (133061008654736, 31438989183661);
  (43572749751997, 121627247946694); (23600769969343, 142299227389997); (34355226734320, 132244770291913); (33020926888975, 134279070322041);
  (105779502599169, 62220494503624); (114291317329997, 54408680046464); (18276481483334, 151123515483153); (127064985212412, 43035011770921);
  (90706889249065, 80093107305418); (92952187672908, 78547808610286); (165086628975869, 7113367250582); (112791559528282, 60108437056845);
  (82202516133724, 91397480383475); (107443216918901, 66856779481300); (164326255220613, 10673740952825); (68573438051367, 107126557913401);
  (54949892447760, 121450103476861); (10370452647677, 166729542934859); (52586110927845, 125213884629812); (146510280162700, 31989715771304);
  (80619008237585, 98580987761725); (51453988691659, 128446007212103); (66742428603101, 113857566948758); (53977359957020, 127322635202903);
  (161412388732872, 20587606596021); (93323214822061, 89376780818696); (110225190904621, 73174804358051); (77011480640584, 107088514716013);
  (71578373942518, 113221621177041); (89550288547656, 95949706418080); (172175629584396, 14024365114634); (51979617834961, 134920376677821);
  (47797009259460, 139802985350613); (52530279706188, 135769714569143); (14776157440640, 174223836835054); (104725000816431, 84974993298967);
  (144023286711293, 46376707024673); (5847373628604, 185252620105517); (1952566119399, 189847427868465); (41331200525564, 151168793194077);
  (164765107693700, 28434886002036); (20825132387332, 173074861519103); (5832723765412, 188767270330383); (27111939301332, 168188055070325);
  (1233543578100, 194766451082577); (94610888792452, 102089106199259); (83569657918893, 113830336920504); (31055666271588, 167044328480887);
  (188200154890236, 10599839805595); (179516408870700, 19983585852500); (90399186421180, 109800808000748); (163704425064008, 37195569444981);
  (12005989461316, 189594005304696); (107664849442685, 94635145071425); (176566398863004, 26433595777779); (102642548933993, 101057445662907);
  (69719619141689, 134680375255597); (72056293085781, 133043700977101); (160525262672224, 45274731362198); (56728834925245, 149771158869510);
  (186345425277285, 20854568465633); (80881550644176, 127018443052055); (116662596222292, 91937397051135); (182045916202456, 27254076996368);
  (114550517048765, 95449475955457); (84977913841485, 125722079327606); (48750023945199, 162649969581229); (159107973093730, 52992020439099);
  (35125503152365, 177674490494101); (142853359823295, 70646634006479); (179317887546496, 34882106288818); (93076166656427, 121823827241549);
  (41795785958205, 173804207780189); (53257757758333, 163042235919655); (141235301866199, 75764691896711); (171643227070857, 46056766876902);
  (51577148286778, 166822845713121); (113677579071076, 105422415156343); (144930886726817, 74869107330870); (749569838488, 219750424072057);
  (13965191651923, 207234802551663); (201393854927009, 20506138936430); (70396617600348, 152203376543800); (98841264555031, 124458729527393);
  (95305496413100, 128694497793608); (183390914409453, 41309079682462); (46229262974172, 179170731580282); (219617484475691, 6482509872551);
  (7930683842773, 218869310520808); (80374150853029, 147125843746885); (36422941313723, 191777053402581); (34543981320, 228865450659245);
  (32943193953515, 196656800831577); (175113373298044, 55186621442090); (170831838456492, 60168156627519); (119800913290440, 111899081629242);
  (148579464382460, 83820530566046); (26652757524925, 206447237567365); (198553002959344, 35246992229898); (169165533619081, 65334461478450);
  (119640503950821, 115559491290785); (14043513037089, 221856482049280); (186053375142153, 50546619608294); (156662850121672, 80637145028374);
  (73676425999292, 164323569119408); (100811358904773, 137888636112730); (97808924976371, 141591070123895); (174709569702188, 65390425328544);
  (10254999823228, 230544995430799); (229154491304868, 12345504018485); (70821338630077, 171378656656832); (197627139819485, 45272855804434);
  (186632767428775, 56967228258973); (133973662470957, 110326333109824); (48460717623886, 196539278044101); (151338299970757, 94361695580698);
  (63914304534067, 182485690853727); (165953227439903, 81146768155069); (66253901050680, 181546094281714); (50610047663062, 197889947604125);
  (241815011611165, 7384983441493); (212958191521340, 36941803383826); (184505213471192, 66094781282253); (30400595936729, 220899398716877);
  (43227340673448, 208772654237725); (80426977485946, 172273017214379); (204218120531633, 49181873582746); (32353180606265, 221746813495691);
  (9371198242302, 245428796046029); (175659283939653, 79840710500215); (185643243832931, 70556750475159); (215506665422932, 41393329169637);
  (252776546512749, 4823448336630); (222839815884306, 35460179038861); (29216144359901, 229783850442018); (236958095342252, 22741899400328);
  (203568126489213, 56831868230395); (201723788408308, 59376206368149); (208550429513685, 53249565428891); (108182792061376, 154317202940564);
  (253066084310284, 10133910597504); (110362862929698, 153537132319419); (85026132254031, 179573863188909); (115330433863948, 149969561812700);
  (223533960848338, 42466034813443); (145920293292007, 120779702097479); (177766100866369, 89633894437602); (213386367355231, 54713628170941);
  (210228772750124, 58571222914335); (75498102322972, 194001893338005); (212632098819204, 57567897006725); (224364083599515, 46535912388809);
  (2483178120411, 269116818182649); (162258688419440, 110041308042598); (69752211705004, 203247784854169); (174201675942544, 99498320530442);
  (239677243860029, 34722752689079); (118890881450300, 156209115260686); (255715458222460, 20084538243766); (70175620758447, 206324375547953);
  (108231556363928, 168968439439789); (130178170558982, 147721825292749); (184320385028918, 94279610774049); (208496432744458, 70803563135337);
  (279508792558980, 3)]%uint63.

Definition pt (i : nat) : int * int := nth i cps (0, 0)%uint63.
Definition npt (i : nat) : nat * nat := (nat_of (fst (pt i)), nat_of (snd (pt i))).
(** Segment i: from checkpoint i to checkpoint i + 1. *)
Definition link (i : nat) : bool :=
  seg 200000000000 (if (i =? 399)%nat then 59656218974 else 200000000000) (fst (pt i)) (snd (pt i))
    (fst (pt (S i))) (snd (pt (S i))).
Fixpoint links (i k : nat) : bool := match k with O => true | S k => link i && links (S i) k end.
(** The segments are checked 25 at a time, in S00.v ... S15.v. *)
Definition slice (j : nat) : bool := links (25 * j) 25.

(* Keep the kernel from running the checker when it compares [link] with [seg]. *)
Strategy opaque [seg].

Lemma links_ok k : forall i, links i k = true -> exists n, opIter n (npt i) = Some (npt (i + k)).
Proof.
  induction k as [|k IH]; intros i H; [exists O; rewrite Nat.add_0_r; reflexivity|].
  cbn [links] in H. apply andb_prop in H as [H1 H2]. apply seg_ok in H1. destruct (IH _ H2) as [n Hn].
  eexists (_ + n)%nat. fold (npt i) (npt (S i)) in H1. rewrite opIter_add, H1, Hn, Nat.add_succ_r. reflexivity.
Qed.

Lemma slices_ok j : (forall i, (i < j)%nat -> slice i = true) -> exists n, opIter n (2, 9)%nat = Some (npt (25 * j)).
Proof.
  induction j as [|j IH]; intros H; [exists O; reflexivity|].
  destruct IH as [n Hn]; [intros; apply H; lia|]. destruct (links_ok _ _ (H j ltac:(lia))) as [m Hm].
  exists (n + m)%nat. rewrite opIter_add, Hn, Hm, Nat.mul_succ_r. reflexivity.
Qed.

Theorem orbit_halts : (forall i, (i < 16)%nat -> slice i = true) -> exists n a, opIter n (2, 9)%nat = Some (a, 3%nat).
Proof. intros H. destruct (slices_ok 16 H) as [n Hn]. exists n. eexists. exact Hn. Qed.
