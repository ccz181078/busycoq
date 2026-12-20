(* Based on Dahoas' BusyCoq PR #92 (ported from is_does_not_halt.lean).
   At the hub a prefix of M copies of P and a tail of K identical
   blocks surround the middle word.  A complete tail cycle spends d
   blocks and adds at least 12*d copies of P.  It thus suffices to
   check its exits at the least admissible K of each residue class,
   preserving M + 12*K >= 4500.  A middle of type NK3 has a third
   counter X; use its parity once X >= 728.
   The last section builds the graph from six cycle representatives.
   All symbolic rules and all exits are checked independently. *)

From BusyCoq Require Import Individual62.
From Coq Require Import String Bool List Lists.Streams Lia ZifyNat NArith ZArith PArith PeanoNat.
From Coq Require FSets.FMapPositive.
From BusyCoq Require Helper.
Import ListNotations.

Module TM1.

Set Default Goal Selector "!".

(* ========================================================================= *)
(* Machine Definition & Primitive Step Infrastructure (Section 1)            *)
(* ========================================================================= *)

Definition tm := Eval compute in (TM_from_str "1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RC---_0RA0LD").
Arguments tm _ : simpl never.

Notation "c --> c'" := (c -[ tm ]-> c') (at level 40).
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

Close Scope sym_scope.
Open Scope list_scope.
Open Scope bool_scope.
Open Scope N_scope.

Local Notation "'0inf'" := (const S0).

(* Compact binary-doubled nat fuel constants so proof terms stay tiny while vm_compute runs in O(fuel) *)
Fixpoint pow2_nat (d : nat) : nat :=
  match d with
  | 0%nat => 1%nat
  | S d' => (pow2_nat d' + pow2_nat d')%nat
  end.
Definition fuel_4 : nat := 4%nat.
Definition fuel_8 : nat := 8%nat.
Definition fuel_32 : nat := 32%nat.
Definition fuel_512 : nat := pow2_nat 9.
Definition fuel_1024 : nat := pow2_nat 10.
Definition fuel_2048 : nat := pow2_nat 11.
Definition fuel_4096 : nat := pow2_nat 12.
Definition fuel_16384 : nat := pow2_nat 14.

Ltac fast_simpl_tape :=
  try rewrite move_left_const;
  try rewrite move_right_const;
  cbn [move_left move_right Streams.hd Streams.tl Str_app].
Ltac fast_step :=
  (eapply evstep_step || eapply progress_step);
  [prove_step | fast_simpl_tape].
Ltac fast_finish :=
  lazymatch goal with
  | |- (?q1, _) -->* (?q2, _) =>
    constr_eq q1 q2; apply evstep_refl'; cbn [Streams.hd Streams.tl];
    repeat rewrite <- const_unfold; reflexivity
  | |- _ => finish_progress
  end.
Ltac fast_execute := intros; repeat (try solve [fast_finish]; fast_step).
Ltac fast_start_progress := eapply progress_intro; [prove_step | fast_simpl_tape]; fast_execute.

Inductive RMode := RM_A | RM_D.
Inductive LMode := LM_B | LM_C.
Inductive Mode := M_R (m : RMode) | M_L (m : LMode).

Definition StateX : Type := Mode * list bool * list bool.

Definition b2s (b : bool) : Sym := if b then S1 else S0.

Fixpoint to_side (xs : list bool) : side :=
  match xs with
  | [] => 0inf
  | b :: rest => b2s b >> to_side rest
  end.

Definition mkCfg (q : Q) (h : bool) (l r : list bool) : Q * tape :=
  (q, (to_side l, b2s h, to_side r)).

Definition pop (xs : list bool) : bool * list bool :=
  match xs with
  | [] => (false, [])
  | b :: rest => (b, rest)
  end.

Definition encode (s : StateX) : Q * tape :=
  match s with
  | (M_R RM_A, l, r) => mkCfg A (fst (pop r)) l (snd (pop r))
  | (M_R RM_D, l, r) => mkCfg D (fst (pop r)) l (snd (pop r))
  | (M_L LM_B, l, r) => mkCfg B (fst (pop l)) (snd (pop l)) r
  | (M_L LM_C, l, r) => mkCfg C (fst (pop l)) (snd (pop l)) r
  end.

Lemma encode_init : encode (M_R RM_A, [], []) = c0.
Proof. reflexivity. Qed.

Definition EqBits (a b : list bool) : Prop := to_side a = to_side b.

Lemma to_side_pop (xs : list bool) :
  to_side xs = b2s (fst (pop xs)) >> to_side (snd (pop xs)).
Proof.
  destruct xs as [|b rest]; [exact (const_unfold Sym S0) | reflexivity].
Qed.

Lemma eqBits_refl (a : list bool) : EqBits a a. Proof. reflexivity. Qed.
Lemma eqBits_symm {a b : list bool} (h : EqBits a b) : EqBits b a. Proof. symmetry; exact h. Qed.
Lemma eqBits_cons (x : bool) {a b : list bool} (h : EqBits a b) : EqBits (x :: a) (x :: b).
Proof. unfold EqBits in *; cbn; rewrite h; reflexivity. Qed.
Lemma eqBits_append_left (p : list bool) {a b : list bool} (h : EqBits a b) : EqBits (p ++ a) (p ++ b).
Proof. induction p as [|x xs ih]; [exact h | exact (eqBits_cons x ih)]. Qed.
Lemma eqBits_zero_nil : EqBits [false] [].
Proof. unfold EqBits; cbn; symmetry; exact (const_unfold Sym S0). Qed.
Lemma eqBits_pop {a b : list bool} (h : EqBits a b) :
  fst (pop a) = fst (pop b) /\ EqBits (snd (pop a)) (snd (pop b)).
Proof.
  unfold EqBits in *.
  rewrite (to_side_pop a), (to_side_pop b) in h.
  inversion h as [[Hhd Htl]].
  split; [destruct (fst (pop a)), (fst (pop b)); discriminate || reflexivity | reflexivity].
Qed.

Lemma encode_congr {m : Mode} {l1 l2 r1 r2 : list bool}
  (hl : EqBits l1 l2) (hr : EqBits r1 r2) :
  encode (m, l1, r1) = encode (m, l2, r2).
Proof.
  destruct m as [[|]|[|]];
  [ destruct (eqBits_pop hr) as [H1 H2]; unfold encode, mkCfg; rewrite H1, hl, H2; reflexivity
  | destruct (eqBits_pop hr) as [H1 H2]; unfold encode, mkCfg; rewrite H1, hl, H2; reflexivity
  | destruct (eqBits_pop hl) as [H1 H2]; unfold encode, mkCfg; rewrite H1, H2, hr; reflexivity
  | destruct (eqBits_pop hl) as [H1 H2]; unfold encode, mkCfg; rewrite H1, H2, hr; reflexivity ].
Qed.

Definition RPlus (s1 s2 : StateX) : Prop := encode s1 -->+ encode s2.
Definition RStar (s1 s2 : StateX) : Prop := encode s1 -->* encode s2.

Lemma rPlus_trans {a b c : StateX} (h1 : RPlus a b) (h2 : RPlus b c) : RPlus a c.
Proof. exact (progress_trans tm _ _ _ h1 h2). Qed.
Lemma rPlus_trans_star {a b c : StateX} (h1 : RPlus a b) (h2 : RStar b c) : RPlus a c.
Proof. exact (progress_evstep_trans tm _ _ _ h1 h2). Qed.
Lemma rStar_trans_plus {a b c : StateX} (h1 : RStar a b) (h2 : RPlus b c) : RPlus a c.
Proof. exact (evstep_progress_trans tm _ _ _ h1 h2). Qed.
Lemma rStar_trans {a b c : StateX} (h1 : RStar a b) (h2 : RStar b c) : RStar a c.
Proof. exact (evstep_trans tm _ _ _ h1 h2). Qed.
Lemma rStar_refl (a : StateX) : RStar a a. Proof. apply evstep_refl. Qed.
Lemma rPlus_to_star {a b : StateX} (h : RPlus a b) : RStar a b.
Proof. exact (progress_evstep tm _ _ h). Qed.

Lemma rPlus_congr {m1 m2 : Mode} {l1 l1' r1 r1' l2 l2' r2 r2' : list bool}
  (hl1 : EqBits l1 l1') (hr1 : EqBits r1 r1') (hl2 : EqBits l2 l2') (hr2 : EqBits r2 r2')
  (h : RPlus (m1, l1', r1') (m2, l2', r2')) : RPlus (m1, l1, r1) (m2, l2, r2).
Proof. unfold RPlus in *; rewrite (encode_congr hl1 hr1), (encode_congr hl2 hr2); exact h. Qed.

Lemma rStar_congr {m1 m2 : Mode} {l1 l1' r1 r1' l2 l2' r2 r2' : list bool}
  (hl1 : EqBits l1 l1') (hr1 : EqBits r1 r1') (hl2 : EqBits l2 l2') (hr2 : EqBits r2 r2')
  (h : RStar (m1, l1', r1') (m2, l2', r2')) : RStar (m1, l1, r1) (m2, l2, r2).
Proof. unfold RStar in *; rewrite (encode_congr hl1 hr1), (encode_congr hl2 hr2); exact h. Qed.

Lemma rPlus_congr_L {m : Mode} {l1 l2 r : list bool} {s' : StateX}
  (hEq : EqBits l1 l2) (h : RPlus (m, l2, r) s') : RPlus (m, l1, r) s'.
Proof. unfold RPlus in *; rewrite (encode_congr hEq (eqBits_refl _)); exact h. Qed.

Lemma rPlus_congr_end {s1 : StateX} {m2 : Mode} {l2 l2' r2 r2' : list bool}
  (hL : EqBits l2 l2') (hR : EqBits r2 r2') (h : RPlus s1 (m2, l2', r2')) :
  RPlus s1 (m2, l2, r2).
Proof. unfold RPlus in *; rewrite (encode_congr hL hR); exact h. Qed.

(* 18 primitive atomic transitions *)
Lemma step_LB_nil (r : list bool) : RPlus (M_L LM_B, [], r) (M_R RM_D, [true], true :: r).
Proof. unfold RPlus, encode, mkCfg; cbn [pop fst snd to_side b2s]; rewrite (to_side_pop r); fast_start_progress. Qed.
Lemma step_LC_nil (r : list bool) : RPlus (M_L LM_C, [], r) (M_R RM_D, [true], r).
Proof. unfold RPlus, encode, mkCfg; cbn [pop fst snd to_side b2s]; rewrite (to_side_pop r); fast_start_progress. Qed.
Lemma step_LB_0 (l r : list bool) : RPlus (M_L LM_B, false :: l, r) (M_L LM_C, l, true :: r).
Proof. unfold RPlus, encode, mkCfg; cbn [pop fst snd to_side b2s]; rewrite (to_side_pop l); fast_start_progress. Qed.
Lemma step_LB_1 (l r : list bool) : RPlus (M_L LM_B, true :: l, r) (M_L LM_B, l, false :: r).
Proof. unfold RPlus, encode, mkCfg; cbn [pop fst snd to_side b2s]; rewrite (to_side_pop l); fast_start_progress. Qed.
Lemma step_LC_0 (l r : list bool) : RPlus (M_L LM_C, false :: l, r) (M_R RM_D, true :: l, r).
Proof. unfold RPlus, encode, mkCfg; cbn [pop fst snd to_side b2s]; rewrite (to_side_pop r); fast_start_progress. Qed.
Lemma step_LC_1 (l r : list bool) : RPlus (M_L LM_C, true :: l, r) (M_L LM_B, l, false :: r).
Proof. unfold RPlus, encode, mkCfg; cbn [pop fst snd to_side b2s]; rewrite (to_side_pop l); fast_start_progress. Qed.
Lemma step_RD_nil (l : list bool) : RPlus (M_R RM_D, l, []) (M_L LM_C, true :: false :: true :: l, [true]).
Proof. unfold RPlus, encode, mkCfg; cbn [pop fst snd to_side b2s]; fast_start_progress. Qed.
Lemma step_RD_00 (l r : list bool) : RPlus (M_R RM_D, l, false :: false :: r) (M_R RM_A, false :: true :: l, r).
Proof. unfold RPlus, encode, mkCfg; cbn [pop fst snd to_side b2s]; rewrite (to_side_pop r); fast_start_progress. Qed.
Lemma step_RD_01_0 (l r : list bool) : RPlus (M_R RM_D, false :: l, false :: true :: r) (M_L LM_B, l, false :: true :: false :: r).
Proof. unfold RPlus, encode, mkCfg; cbn [pop fst snd to_side b2s]; rewrite (to_side_pop l); fast_start_progress. Qed.
Lemma step_RD_01_1 (l r : list bool) : RPlus (M_R RM_D, true :: l, false :: true :: r) (M_R RM_D, true :: true :: false :: l, r).
Proof. unfold RPlus, encode, mkCfg; cbn [pop fst snd to_side b2s]; rewrite (to_side_pop r); fast_start_progress. Qed.
Lemma step_RD_10_0 (l r : list bool) : RPlus (M_R RM_D, false :: l, true :: false :: r) (M_L LM_B, l, false :: true :: false :: r).
Proof. unfold RPlus, encode, mkCfg; cbn [pop fst snd to_side b2s]; rewrite (to_side_pop l); fast_start_progress. Qed.
Lemma step_RD_10_1 (l r : list bool) : RPlus (M_R RM_D, true :: l, true :: false :: r) (M_R RM_D, true :: true :: false :: l, r).
Proof. unfold RPlus, encode, mkCfg; cbn [pop fst snd to_side b2s]; rewrite (to_side_pop r); fast_start_progress. Qed.
Lemma step_RD_11_0 (l r : list bool) : RPlus (M_R RM_D, false :: l, true :: true :: r) (M_L LM_B, l, false :: true :: true :: r).
Proof. unfold RPlus, encode, mkCfg; cbn [pop fst snd to_side b2s]; rewrite (to_side_pop l); fast_start_progress. Qed.
Lemma step_RD_11_1 (l r : list bool) : RPlus (M_R RM_D, true :: l, true :: true :: r) (M_L LM_B, true :: false :: l, false :: r).
Proof. unfold RPlus, encode, mkCfg; cbn [pop fst snd to_side b2s]; fast_start_progress. Qed.
Lemma step_RA_00 (l r : list bool) : RPlus (M_R RM_A, l, false :: false :: r) (M_L LM_C, true :: l, true :: r).
Proof. unfold RPlus, encode, mkCfg; cbn [pop fst snd to_side b2s]; fast_start_progress. Qed.
Lemma step_RA_01 (l r : list bool) : RPlus (M_R RM_A, l, false :: true :: r) (M_L LM_B, true :: l, false :: r).
Proof. unfold RPlus, encode, mkCfg; cbn [pop fst snd to_side b2s]; fast_start_progress. Qed.
Lemma step_RA_100 (l r : list bool) : RPlus (M_R RM_A, l, true :: false :: false :: r) (M_R RM_D, true :: true :: false :: l, r).
Proof. unfold RPlus, encode, mkCfg; cbn [pop fst snd to_side b2s]; rewrite (to_side_pop r); fast_start_progress. Qed.
Lemma step_RA_101 (l r : list bool) : RPlus (M_R RM_A, l, true :: false :: true :: r) (M_L LM_B, true :: false :: l, false :: r).
Proof. unfold RPlus, encode, mkCfg; cbn [pop fst snd to_side b2s]; fast_start_progress. Qed.

(* ========================================================================= *)
(* Section 2: Left/right words and the identity on arbitrary prefixes        *)
(* ========================================================================= *)

Definition bitsA : list bool := [false; true].
Definition bitsB : list bool := [false; true; true; true].
Definition bitsC : list bool := [false; false; true; true; true].
Definition bitsAR : list bool := [false; true].
Definition bitsBR : list bool := [false; false; false; true].

Fixpoint bitsARn (m : nat) : list bool :=
  match m with
  | 0%nat => []
  | S m' => false :: true :: bitsARn m'
  end.

Lemma bitsARn_add (a b : nat) : bitsARn (a + b)%nat = bitsARn a ++ bitsARn b.
Proof.
  induction a as [|a ih]; [reflexivity | cbn [Nat.add bitsARn app]; rewrite ih; reflexivity].
Qed.

Lemma bitsARn_succ_r (k : nat) : bitsARn (S k) = bitsARn k ++ [false; true].
Proof.
  replace (S k) with (k + 1)%nat by lia.
  apply bitsARn_add.
Qed.

Fixpoint powBits (blk : list bool) (n : nat) : list bool :=
  match n with
  | 0%nat => []
  | S n' => blk ++ powBits blk n'
  end.

Lemma powBits_add (blk : list bool) (a b : nat) :
  powBits blk (a + b)%nat = powBits blk a ++ powBits blk b.
Proof.
  induction a as [|a ih]; [reflexivity | cbn [Nat.add powBits]; rewrite ih, app_assoc; reflexivity].
Qed.

Lemma powBits_comm_one (blk : list bool) (n : nat) :
  blk ++ powBits blk n = powBits blk n ++ blk.
Proof.
  induction n as [|n ih]; [cbn; rewrite app_nil_r; reflexivity |].
  cbn [powBits].
  rewrite <- app_assoc, <- ih, app_assoc; reflexivity.
Qed.

Definition powBitsN (blk : list bool) (n : N) : list bool := powBits blk (N.to_nat n).

Lemma powBitsN_one (blk : list bool) : powBitsN blk 1 = blk.
Proof. unfold powBitsN; cbn; apply app_nil_r. Qed.

Lemma powBitsN_add (blk : list bool) (a b : N) :
  powBitsN blk (a + b) = powBitsN blk a ++ powBitsN blk b.
Proof. unfold powBitsN; rewrite N2Nat.inj_add; apply powBits_add. Qed.

Lemma powBitsN_succ (blk : list bool) (n : N) :
  powBitsN blk (n + 1) = blk ++ powBitsN blk n.
Proof.
  replace (n + 1) with (1 + n) by lia.
  rewrite powBitsN_add, powBitsN_one; reflexivity.
Qed.

Inductive SymKind := S_P | S_Q3 | S_Q3_2 | S_R5 | S_W5 | S_Q8.

Definition symKind_eqb (a b : SymKind) : bool :=
  match a, b with
  | S_P, S_P | S_Q3, S_Q3 | S_Q3_2, S_Q3_2 | S_R5, S_R5 | S_W5, S_W5 | S_Q8, S_Q8 => true
  | _, _ => false
  end.

Lemma symKind_eqb_eq (a b : SymKind) : symKind_eqb a b = true <-> a = b.
Proof. destruct a, b; split; intro H; discriminate || reflexivity. Qed.

Definition blkBitsL (k : SymKind) : list bool :=
  match k with
  | S_P => bitsA ++ bitsB ++ bitsB
  | S_Q3 => bitsARn 3 ++ bitsB
  | S_Q3_2 => bitsARn 3 ++ bitsB ++ bitsARn 3 ++ bitsB
  | S_R5 => bitsARn 5 ++ bitsB ++ bitsA ++ bitsB
  | S_W5 => bitsB ++ bitsA ++ bitsB ++ bitsARn 3 ++ bitsB
  | S_Q8 => bitsARn 8 ++ bitsB
  end.

Definition blkBitsR (k : SymKind) : list bool :=
  match k with
  | S_P => bitsBR ++ bitsBR ++ bitsAR
  | S_Q3 => bitsBR ++ bitsARn 3
  | S_Q3_2 => bitsBR ++ bitsARn 3 ++ bitsBR ++ bitsARn 3
  | S_R5 => bitsBR ++ bitsAR ++ bitsBR ++ bitsARn 5
  | S_W5 => bitsBR ++ bitsARn 3 ++ bitsBR ++ bitsAR ++ bitsBR
  | S_Q8 => bitsBR ++ bitsARn 8
  end.

Inductive LTok :=
  | L_b0
  | L_b1
  | L_A (k : nat)
  | L_B
  | L_C
  | L_sym (k : SymKind) (v : bool).

Inductive RTok :=
  | R_b0
  | R_b1
  | R_AR (k : nat)
  | R_BR
  | R_sym (k : SymKind) (v : bool).

Fixpoint evalL (n0 n1 : N) (xs : list LTok) : list bool :=
  match xs with
  | [] => []
  | L_b0 :: rest => false :: evalL n0 n1 rest
  | L_b1 :: rest => true :: evalL n0 n1 rest
  | L_A k :: rest => bitsARn (S k) ++ evalL n0 n1 rest
  | L_B :: rest => bitsB ++ evalL n0 n1 rest
  | L_C :: rest => bitsC ++ evalL n0 n1 rest
  | L_sym k v :: rest => powBitsN (blkBitsL k) (if v then n1 else n0) ++ evalL n0 n1 rest
  end.

Fixpoint evalR (n0 n1 : N) (xs : list RTok) : list bool :=
  match xs with
  | [] => []
  | R_b0 :: rest => false :: evalR n0 n1 rest
  | R_b1 :: rest => true :: evalR n0 n1 rest
  | R_AR k :: rest => bitsARn (S k) ++ evalR n0 n1 rest
  | R_BR :: rest => bitsBR ++ evalR n0 n1 rest
  | R_sym k v :: rest => powBitsN (blkBitsR k) (if v then n1 else n0) ++ evalR n0 n1 rest
  end.

Lemma evalL_append (n0 n1 : N) (xs ys : list LTok) :
  evalL n0 n1 (xs ++ ys) = evalL n0 n1 xs ++ evalL n0 n1 ys.
Proof.
  induction xs as [|x xs ih]; [reflexivity |].
  destruct x; cbn [app evalL]; rewrite ?ih, ?app_assoc; reflexivity.
Qed.

Lemma evalR_append (n0 n1 : N) (xs ys : list RTok) :
  evalR n0 n1 (xs ++ ys) = evalR n0 n1 xs ++ evalR n0 n1 ys.
Proof.
  induction xs as [|x xs ih]; [reflexivity |].
  destruct x; cbn [app evalR]; rewrite ?ih, ?app_assoc; reflexivity.
Qed.

(* Elementary macro sweeps on bits *)
Lemma sweepLB_A (l r : list bool) :
  RPlus (M_L LM_B, bitsA ++ l, r) (M_L LM_B, l, bitsAR ++ r).
Proof. exact (rPlus_trans (step_LB_0 (true :: l) r) (step_LC_1 l (true :: r))). Qed.

Lemma sweepLB_ARn (k : nat) (l r : list bool) :
  RStar (M_L LM_B, bitsARn k ++ l, r) (M_L LM_B, l, bitsARn k ++ r).
Proof.
  revert r; induction k as [|k ih]; intro r; [apply rStar_refl |].
  change (bitsARn (S k) ++ l) with (bitsA ++ (bitsARn k ++ l)).
  pose proof (rPlus_to_star (sweepLB_A (bitsARn k ++ l) r)) as h1.
  pose proof (ih (bitsAR ++ r)) as h2.
  rewrite app_assoc in h2.
  replace (bitsARn k ++ bitsAR) with (bitsARn (S k)) in h2 by exact (bitsARn_succ_r k).
  exact (rStar_trans h1 h2).
Qed.

Lemma sweepLB_B (l r : list bool) :
  RPlus (M_L LM_B, bitsB ++ l, r) (M_L LM_B, l, bitsBR ++ r).
Proof.
  exact (rPlus_trans (step_LB_0 (true :: true :: true :: l) r)
    (rPlus_trans (step_LC_1 (true :: true :: l) (true :: r))
      (rPlus_trans (step_LB_1 (true :: l) (false :: true :: r))
        (step_LB_1 l (false :: false :: true :: r))))).
Qed.

Lemma sweepLB_C (l r : list bool) :
  RPlus (M_L LM_B, bitsC ++ l, r) (M_R RM_D, true :: true :: true :: true :: l, true :: r).
Proof.
  exact (rPlus_trans (step_LB_0 (false :: true :: true :: true :: l) r)
    (step_LC_0 (true :: true :: true :: l) (true :: r))).
Qed.

Lemma sweepRD_ARn (k : nat) (l r : list bool) :
  RStar (M_R RM_D, true :: l, bitsARn (S k) ++ r) (M_R RM_D, true :: true :: bitsARn k ++ false :: l, r).
Proof.
  revert l; induction k as [|k ih]; intro l.
  - exact (rPlus_to_star (step_RD_01_1 l r)).
  - change (bitsARn (S (S k)) ++ r) with (false :: true :: bitsARn (S k) ++ r).
    eapply rStar_trans; [exact (rPlus_to_star (step_RD_01_1 l (bitsARn (S k) ++ r))) |].
    pose proof (ih (true :: false :: l)) as h2.
    replace (bitsARn k ++ false :: true :: false :: l) with (bitsARn (S k) ++ false :: l) in h2
      by (rewrite bitsARn_succ_r, <- app_assoc; reflexivity).
    exact h2.
Qed.

Lemma sweepRD_ARn_any (m : nat) (l r : list bool) :
  RStar (M_R RM_D, true :: true :: l, bitsARn m ++ r) (M_R RM_D, true :: true :: bitsARn m ++ l, r).
Proof.
  destruct m as [|k]; [apply rStar_refl |].
  pose proof (sweepRD_ARn k (true :: l) r) as h.
  replace (bitsARn k ++ false :: true :: l) with (bitsARn (S k) ++ l) in h
    by (rewrite bitsARn_succ_r, <- app_assoc; reflexivity).
  exact h.
Qed.

Lemma sweepRD_1_ARn (k : nat) (l r : list bool) :
  RStar (M_R RM_D, true :: l, true :: bitsARn (S k) ++ r) (M_R RM_D, true :: true :: bitsARn k ++ false :: l, true :: r).
Proof.
  revert l; induction k as [|k ih]; intro l.
  - exact (rPlus_to_star (step_RD_10_1 l (true :: r))).
  - change (true :: bitsARn (S (S k)) ++ r) with (true :: false :: true :: bitsARn (S k) ++ r).
    eapply rStar_trans; [exact (rPlus_to_star (step_RD_10_1 l (true :: bitsARn (S k) ++ r))) |].
    pose proof (ih (true :: false :: l)) as h2.
    replace (bitsARn k ++ false :: true :: false :: l) with (bitsARn (S k) ++ false :: l) in h2
      by (rewrite bitsARn_succ_r, <- app_assoc; reflexivity).
    exact h2.
Qed.

Lemma sweepRD_1_ARn_BR (k : nat) (l r : list bool) :
  RPlus (M_R RM_D, true :: true :: true :: true :: l, true :: bitsARn k ++ bitsBR ++ r)
        (M_R RM_A, bitsB ++ bitsARn k ++ bitsB ++ l, true :: r).
Proof.
  destruct k as [|k'].
  - cbn [bitsARn app bitsBR bitsB].
    exact (rPlus_trans (step_RD_10_1 _ _) (step_RD_00 _ _)).
  - eapply rStar_trans_plus; [exact (sweepRD_1_ARn k' (true :: true :: true :: l) (bitsBR ++ r)) |].
    cbn [bitsBR app].
    eapply rPlus_trans; [exact (step_RD_10_1 _ _) |].
    pose proof (step_RD_00 (true :: true :: false :: true :: bitsARn k' ++ false :: true :: true :: true :: l) (true :: r)) as h2.
    exact h2.
Qed.

Lemma copy_step_B (k m : nat) (rem r' : list bool) :
  RPlus (M_L LM_B, true :: bitsB ++ bitsARn k ++ bitsC ++ rem, false :: bitsARn m ++ bitsBR ++ r')
        (M_L LM_B, true :: bitsB ++ bitsARn m ++ bitsC ++ bitsARn k ++ bitsB ++ rem, false :: r').
Proof.
  eapply rPlus_trans; [exact (step_LB_1 _ _) |].
  eapply rPlus_trans; [exact (sweepLB_B _ _) |].
  eapply rStar_trans_plus; [exact (sweepLB_ARn k _ _) |].
  eapply rPlus_trans; [exact (sweepLB_C rem _) |].
  change (bitsARn k ++ bitsBR ++ false :: false :: bitsARn m ++ bitsBR ++ r')
    with (bitsARn k ++ bitsBR ++ (false :: false :: bitsARn m ++ bitsBR ++ r')).
  eapply rPlus_trans; [exact (sweepRD_1_ARn_BR k rem _) |].
  eapply rPlus_trans; [exact (step_RA_100 _ _) |].
  change (true :: true :: false :: bitsB ++ bitsARn k ++ bitsB ++ rem)
    with (true :: true :: bitsC ++ bitsARn k ++ bitsB ++ rem).
  eapply rStar_trans_plus; [exact (sweepRD_ARn_any m (bitsC ++ bitsARn k ++ bitsB ++ rem) (bitsBR ++ r')) |].
  cbn [bitsBR app].
  eapply rPlus_trans; [exact (step_RD_00 _ _) |].
  exact (step_RA_01 (bitsB ++ bitsARn m ++ bitsC ++ bitsARn k ++ bitsB ++ rem) r').
Qed.

Lemma copy_base_A (k m : nat) (rem : list bool) :
  RPlus (M_L LM_B, true :: bitsB ++ bitsARn k ++ bitsC ++ rem, false :: bitsARn (S m))
        (M_L LM_B, true :: bitsC ++ bitsARn (S m) ++ bitsB ++ bitsARn k ++ bitsB ++ rem, []).
Proof.
  eapply rPlus_trans; [exact (step_LB_1 _ _) |].
  eapply rPlus_trans; [exact (sweepLB_B _ _) |].
  eapply rStar_trans_plus; [exact (sweepLB_ARn k _ _) |].
  eapply rPlus_trans; [exact (sweepLB_C rem _) |].
  eapply rPlus_trans; [exact (sweepRD_1_ARn_BR k rem (false :: false :: bitsARn (S m))) |].
  eapply rPlus_trans; [exact (step_RA_100 _ _) |].
  change (true :: true :: false :: bitsB ++ bitsARn k ++ bitsB ++ rem)
    with (true :: true :: bitsC ++ bitsARn k ++ bitsB ++ rem).
  pose proof (sweepRD_ARn_any (S m) (bitsC ++ bitsARn k ++ bitsB ++ rem) []) as h4.
  rewrite app_nil_r in h4.
  eapply rStar_trans_plus; [exact h4 |].
  eapply rPlus_trans; [exact (step_RD_nil _) |].
  change (true :: false :: true :: true :: true :: bitsARn (S m) ++ bitsC ++ bitsARn k ++ bitsB ++ rem)
    with (true :: bitsB ++ bitsARn (S m) ++ bitsC ++ bitsARn k ++ bitsB ++ rem).
  eapply rPlus_trans; [exact (step_LC_1 _ _) |].
  eapply rPlus_trans; [exact (sweepLB_B _ _) |].
  eapply rStar_trans_plus; [exact (sweepLB_ARn (S m) _ _) |].
  eapply rPlus_trans; [exact (sweepLB_C _ _) |].
  eapply rPlus_trans; [exact (sweepRD_1_ARn_BR (S m) (bitsARn k ++ bitsB ++ rem) [false; true]) |].
  pose proof (step_RA_101 (bitsB ++ bitsARn (S m) ++ bitsB ++ bitsARn k ++ bitsB ++ rem) []) as h8.
  exact (rPlus_congr (eqBits_refl _) (eqBits_refl _) (eqBits_refl _) (eqBits_symm eqBits_zero_nil) h8).
Qed.

Inductive ABWord := AB_A | AB_B.

Fixpoint evalABL (xs : list ABWord) : list bool :=
  match xs with
  | [] => []
  | AB_A :: rest => bitsA ++ evalABL rest
  | AB_B :: rest => bitsB ++ evalABL rest
  end.

Fixpoint evalABR (xs : list ABWord) : list bool :=
  match xs with
  | [] => []
  | AB_A :: rest => bitsAR ++ evalABR rest
  | AB_B :: rest => bitsBR ++ evalABR rest
  end.

Lemma evalABL_append (a b : list ABWord) : evalABL (a ++ b) = evalABL a ++ evalABL b.
Proof. induction a as [|[|] xs ih]; cbn [app evalABL]; rewrite ?ih, <- ?app_assoc; reflexivity. Qed.

Lemma evalABR_append (a b : list ABWord) : evalABR (a ++ b) = evalABR a ++ evalABR b.
Proof. induction a as [|[|] xs ih]; cbn [app evalABR]; rewrite ?ih, <- ?app_assoc; reflexivity. Qed.

(* Accumulate the A's before the next B. The final A supplies the
   positive run needed by copy_base_A. *)
Lemma copy_run u m k rem :
  let w := u ++ [AB_A] in
  RPlus (M_L LM_B, true :: bitsB ++ bitsARn k ++ bitsC ++ rem,
         false :: bitsARn m ++ evalABR w)
        (M_L LM_B, true :: bitsC ++ evalABL (rev w) ++ bitsARn m ++
          bitsB ++ bitsARn k ++ bitsB ++ rem, []).
Proof.
  revert m k rem. induction u as [|[|] u IH]; intros m k rem; cbn zeta.
  - cbn [app evalABR]. rewrite <- bitsARn_succ_r. apply copy_base_A.
  - cbn [app evalABR rev]. rewrite evalABL_append, <- app_assoc.
    rewrite (app_assoc (bitsARn m) bitsAR), <- bitsARn_succ_r.
    exact (IH (S m) k rem).
  - cbn [app evalABR rev]. rewrite evalABL_append, <- app_assoc.
    exact (rPlus_trans (copy_step_B k m rem _) (IH O m (bitsARn k ++ bitsB ++ rem))).
Qed.

Lemma copy_id_ab (w : list ABWord) (hw : exists u, w = u ++ [AB_A])
  (k : nat) (rem : list bool) :
  RPlus (M_L LM_B, true :: bitsB ++ bitsARn k ++ bitsC ++ rem, false :: evalABR w)
        (M_L LM_B, true :: bitsC ++ evalABL (rev w) ++ bitsB ++ bitsARn k ++ bitsB ++ rem, []).
Proof. destruct hw as [u ->]. exact (copy_run u O k rem). Qed.

Definition pushLA (k : nat) (xs : list LTok) : list LTok :=
  match xs with
  | L_A j :: rest => L_A (S k + j)%nat :: rest
  | _ => L_A k :: xs
  end.

Definition pushRAR (k : nat) (xs : list RTok) : list RTok :=
  match xs with
  | R_AR j :: rest => R_AR (S k + j)%nat :: rest
  | _ => R_AR k :: xs
  end.

Lemma evalL_pushLA (n0 n1 : N) (k : nat) (l : list LTok) :
  evalL n0 n1 (pushLA k l) = bitsARn (S k) ++ evalL n0 n1 l.
Proof.
  destruct l as [|[| |j| | | ] rest]; try reflexivity.
  cbn [pushLA evalL].
  rewrite app_assoc, <- bitsARn_add; f_equal; f_equal; lia.
Qed.

Lemma evalR_pushRAR (n0 n1 : N) (k : nat) (r : list RTok) :
  evalR n0 n1 (pushRAR k r) = bitsARn (S k) ++ evalR n0 n1 r.
Proof.
  destruct r as [|[| |j| | ] rest]; try reflexivity.
  cbn [pushRAR evalR].
  rewrite app_assoc, <- bitsARn_add; f_equal; f_equal; lia.
Qed.

Definition pushL0 (l : list LTok) : list LTok :=
  match l with
  | [] => []
  | L_b1 :: L_b1 :: L_b1 :: xs => L_B :: xs
  | L_b1 :: xs => pushLA 0 xs
  | L_B :: xs => L_C :: xs
  | xs => L_b0 :: xs
  end.

Lemma evalL_pushL0 (n0 n1 : N) (l : list LTok) :
  EqBits (evalL n0 n1 (pushL0 l)) (false :: evalL n0 n1 l).
Proof.
  destruct l as [|t1 l1].
  - exact (eqBits_symm eqBits_zero_nil).
  - destruct t1; try apply eqBits_refl.
    destruct l1 as [|t2 l2]; [cbn; apply eqBits_refl |].
    destruct t2; try (cbn [pushL0]; rewrite evalL_pushLA; apply eqBits_refl).
    destruct l2 as [|t3 l3]; [cbn; apply eqBits_refl |].
    destruct t3; try (cbn [pushL0]; rewrite evalL_pushLA; apply eqBits_refl).
    apply eqBits_refl.
Qed.

Lemma evalABR_As k : evalABR (repeat AB_A k) = bitsARn k.
Proof. induction k; [reflexivity|]. cbn [repeat evalABR]. now rewrite IHk. Qed.

Lemma evalABL_As k : evalABL (repeat AB_A k) = bitsARn k.
Proof. induction k; [reflexivity|]. cbn [repeat evalABL]. now rewrite IHk. Qed.

Lemma step_1C_init (w : list bool) :
  RPlus (M_L LM_B, true :: bitsC ++ w, []) (M_L LM_B, w, blkBitsR S_P).
Proof.
  eapply rPlus_trans.
  - exact (rPlus_congr (eqBits_refl _) (eqBits_refl _) (eqBits_refl _) (eqBits_symm eqBits_zero_nil) (step_LB_1 (bitsC ++ w) [])).
  - eapply rPlus_trans; [exact (sweepLB_C w []) |].
    eapply rPlus_trans.
    + exact (rPlus_congr (eqBits_refl _) (eqBits_cons true (eqBits_symm eqBits_zero_nil)) (eqBits_refl _) (eqBits_refl _)
        (step_RD_10_1 (true :: true :: true :: w) [])).
    + eapply rPlus_trans; [exact (step_RD_nil _) |].
      eapply rPlus_trans; [exact (step_LC_1 _ _) |].
      change (false :: true :: true :: true :: false :: true :: true :: true :: w) with (bitsB ++ bitsB ++ w).
      eapply rPlus_trans; [exact (sweepLB_B (bitsB ++ w) [false; true]) |].
      exact (sweepLB_B w (bitsBR ++ [false; true])).
Qed.

Lemma sweepLB_AB (prefAB : list ABWord) (w r : list bool) :
  RStar (M_L LM_B, evalABL prefAB ++ w, r) (M_L LM_B, w, evalABR (rev prefAB) ++ r).
Proof.
  revert r; induction prefAB as [|[|] xs ih]; intro r; [apply rStar_refl | |].
  - cbn [evalABL rev]; rewrite evalABR_append, <- !app_assoc; cbn [evalABR app].
    exact (rStar_trans (rPlus_to_star (sweepLB_A _ r)) (ih (bitsAR ++ r))).
  - cbn [evalABL rev]; rewrite evalABR_append, <- !app_assoc; cbn [evalABR app].
    exact (rStar_trans (rPlus_to_star (sweepLB_B _ r)) (ih (bitsBR ++ r))).
Qed.

(* An open window stops exactly where another bit would be needed.
   We use the same interpreter to compute suffixes, padding only on
   the left, and to discharge the four small block transformations. *)
Definition extend (u v : list bool) (s : StateX) : StateX :=
  let '(m,l,r) := s in (m,l++u,r++v).

Definition tick (s : StateX) : option StateX :=
  match s with
  (* Stop before the last bit of 0111: it may begin a copyAt return. *)
  | (M_L LM_B, false::true::true::l, r) => Some (M_L LM_B,l,false::false::true::r)
  | (M_L LM_B, false::true::l, r) => Some (M_L LM_B,l,false::true::r)
  | (M_L LM_B, false::false::l, r) => Some (M_R RM_D,true::l,true::r)
  | (M_L LM_B, false::l, r) => Some (M_L LM_C,l,true::r)
  | (M_L LM_C, false::l, r) => Some (M_R RM_D,true::l,r)
  | (M_L _, true::l, r) => Some (M_L LM_B,l,false::r)
  | (M_R RM_A,l,false::false::r) => Some (M_L LM_C,true::l,true::r)
  | (M_R RM_A,l,false::true::r) => Some (M_L LM_B,true::l,false::r)
  | (M_R RM_A,l,true::false::false::r) => Some (M_R RM_D,true::true::false::l,r)
  | (M_R RM_A,l,true::false::true::r) => Some (M_L LM_B,true::false::l,false::r)
  | (M_R RM_D,l,false::false::r) => Some (M_R RM_A,false::true::l,r)
  | (M_R RM_D,false::l,true::true::r) => Some (M_L LM_B,l,false::true::true::r)
  | (M_R RM_D,true::l,true::true::r) => Some (M_L LM_B,true::false::l,false::r)
  | (M_R RM_D,false::l,_::_::r) => Some (M_L LM_B,l,false::true::false::r)
  | (M_R RM_D,true::l,_::_::r) => Some (M_R RM_D,true::true::false::l,r)
  | _ => None
  end.

Lemma tick_sound u v s t :
  tick s = Some t -> RPlus (extend u v s) (extend u v t).
Proof.
  destruct s as [[[[|]|[|]] l] r];
    [destruct r as [|[|] [|[|] [|[|] r]]]
    |destruct r as [|[|] [|[|] r]]; destruct l as [|[|] l]
    |destruct l as [|[|] [|[|] [|[|] l]]]|destruct l as [|[|] l]];
    intro E; try discriminate; injection E as <-;
    cbn [extend app]; first [apply step_LB_0|apply step_LB_1|apply step_LC_0|apply step_LC_1|
      apply step_RD_00|apply step_RD_01_0|apply step_RD_01_1|apply step_RD_10_0|apply step_RD_10_1|
      apply step_RD_11_0|apply step_RD_11_1|apply step_RA_00|apply step_RA_01|apply step_RA_100|apply step_RA_101|
      eapply rPlus_trans; [apply step_LB_0 | first [apply step_LC_0 | apply step_LC_1 |
        eapply rPlus_trans; [apply step_LC_1 | apply step_LB_1]]]].
Qed.

Fixpoint runBits (n : nat) (s : StateX) : option StateX :=
  match n with
  | O => Some s
  | S n' => match tick s with Some t => runBits n' t | None => None end
  end.

Lemma runBits_sound u v n s t :
  runBits n s = Some t -> RStar (extend u v s) (extend u v t).
Proof.
  revert s. induction n; intros s E; cbn [runBits] in E.
  - injection E as <-. apply rStar_refl.
  - destruct (tick s) as [p|] eqn:H; [|discriminate].
    exact (rPlus_to_star (rPlus_trans_star (tick_sound u v _ _ H) (IHn p E))).
Qed.

(* Stop on the copy rule 1 B A^k C ... <B 0 (A|B)*.
   The right-hand word continues with an arbitrary AB prefix and BBA. *)
Fixpoint readAB (r : list bool) : option (list ABWord) :=
  match r with
  | [] => Some []
  | false::true::s => option_map (cons AB_A) (readAB s)
  | false::false::false::true::s => option_map (cons AB_B) (readAB s)
  | _ => None
  end.

Lemma readAB_ok r w : readAB r = Some w -> r = evalABR w.
Proof.
  revert r w. fix IH 1. intros [|[|] [|[|] s]] w E; try discriminate.
  - injection E as <-; reflexivity.
  - cbn [readAB] in E. destruct (readAB s) eqn:H; try discriminate.
    injection E as <-. rewrite (IH _ _ H). reflexivity.
  - destruct s as [|[|] [|[|] t]]; try discriminate.
    cbn [readAB] in E. destruct (readAB t) eqn:H; try discriminate.
    injection E as <-. rewrite (IH _ _ H). reflexivity.
Qed.

Fixpoint beforeC (l : list bool) : option (nat * list bool) :=
  match l with
  | false::true::s => option_map (fun x => (S (fst x),snd x)) (beforeC s)
  | false::false::true::true::true::s => Some (O,s)
  | _ => None
  end.

Lemma beforeC_ok l k s : beforeC l = Some (k,s) -> l = bitsARn k ++ bitsC ++ s.
Proof.
  revert l k s. fix IH 1. intros [|[|] [|[|] t]] k s E; try discriminate.
  - cbn [beforeC] in E. destruct (beforeC t) as [[a b]|] eqn:H; try discriminate.
    inversion E; subst. rewrite (IH _ _ _ H). reflexivity.
  - destruct t as [|[|] [|[|] [|[|] t]]]; try discriminate. inversion E; reflexivity.
Qed.

Definition copyAt (s : StateX) : option (list bool) :=
  match s with
  | (M_L LM_B,true::false::true::true::true::l,false::r) =>
      match beforeC l, readAB r with
      | Some (k,u), Some w => Some (evalABL (rev w) ++ bitsB ++ bitsARn k ++ bitsB ++ u)
      | _,_ => None
      end
  | _ => None
  end.

Definition withPrefix a s := extend [] (evalABR (rev a ++ [AB_B;AB_B;AB_A])) s.
Definition returned a out : StateX := (M_L LM_B,true::bitsC++blkBitsL S_P++evalABL a++out,[]).

Lemma copyAt_ok s a out :
  copyAt s = Some out -> RPlus (withPrefix a s) (returned a out).
Proof.
  destruct s as [[[[|]|[|]] l] r]; intro E; try discriminate.
  destruct l as [|[|] [|[|] [|[|] [|[|] [|[|] l]]]]], r as [|[|] r]; try discriminate.
  cbn [copyAt] in E. destruct (beforeC l) as [[k u]|] eqn:H; try discriminate.
  destruct (readAB r) as [w|] eqn:G; try discriminate. injection E as <-.
  rewrite (beforeC_ok _ _ _ H), (readAB_ok _ _ G).
  pose proof (copy_id_ab (w ++ rev a ++ [AB_B;AB_B;AB_A])
    ltac:(exists (w ++ rev a ++ [AB_B;AB_B]); rewrite <- !app_assoc; reflexivity) k u) as P.
  rewrite evalABR_append, !rev_app_distr, rev_involutive, !evalABL_append, <- !app_assoc in P.
  unfold withPrefix, returned; cbn [extend app]. rewrite app_nil_r. exact P.
Qed.

Definition pad (s : StateX) : StateX :=
  match s with (m,[],r) => (m,[false],r) | _ => s end.

Fixpoint suffixRun (fuel : nat) (s : StateX) : option (list bool) :=
  match fuel with
  | O => None
  | S n => match copyAt s with
           | Some out => Some out
           | None => match tick (pad s) with
                     | Some t => suffixRun n t
                     | None => None
                     end
           end
  end.

Lemma suffixRun_ok n s a out :
  suffixRun n s = Some out -> RPlus (withPrefix a s) (returned a out).
Proof.
  revert s. induction n; intros s E; [discriminate|].
  cbn [suffixRun] in E. destruct (copyAt s) as [xs|] eqn:H.
  - injection E as <-; now apply copyAt_ok.
  - destruct (tick (pad s)) as [t|] eqn:J; try discriminate.
    assert (P : RPlus (withPrefix a (pad s)) (returned a out))
      by exact (rPlus_trans (tick_sound _ _ _ _ J) (IHn t E)).
    destruct s as [[m [|b l]] r]; [|exact P].
    exact (rPlus_congr_L (eqBits_symm eqBits_zero_nil) P).
Qed.

Lemma powBits_Q32_eq (n : nat) :
  powBits (blkBitsR S_Q3_2) n = powBits (blkBitsR S_Q3) (n + n)%nat.
Proof.
  induction n as [|n ih]; [reflexivity |].
  replace (S n + S n)%nat with ((n + n) + 2)%nat by lia.
  rewrite powBits_add, <- ih.
  change (powBits (blkBitsR S_Q3) 2) with (blkBitsR S_Q3_2 ++ []).
  rewrite app_nil_r, <- powBits_comm_one; reflexivity.
Qed.

Lemma powBitsN_Q32_L_eq (n : N) :
  powBitsN (blkBitsL S_Q3_2) n = powBitsN (blkBitsL S_Q3) (2 * n).
Proof.
  unfold powBitsN.
  replace (N.to_nat (2 * n)) with (N.to_nat n + N.to_nat n)%nat by lia.
  induction (N.to_nat n) as [|m ih]; [reflexivity |].
  replace (S m + S m)%nat with (2 + (m + m))%nat by lia.
  rewrite powBits_add, <- ih; reflexivity.
Qed.

Lemma runBlock n l r u v x y :
  runBits n (M_L LM_B,l,r ++ y) = Some (M_L LM_B,l ++ x,r) ->
  RStar (M_L LM_B,l ++ u,r ++ y ++ v) (M_L LM_B,l ++ x ++ u,r ++ v).
Proof. intro H. rewrite (app_assoc r y v), (app_assoc l x u). exact (runBits_sound u v _ _ _ H). Qed.

Lemma pass_block_n {lPat rPat outBlk inBlk : list bool}
  (h1 : forall lBot rBot, RStar (M_L LM_B, lPat ++ lBot, rPat ++ inBlk ++ rBot)
                                (M_L LM_B, lPat ++ outBlk ++ lBot, rPat ++ rBot))
  (n : nat) (lBot rBot : list bool) :
  RStar (M_L LM_B, lPat ++ lBot, rPat ++ powBits inBlk n ++ rBot)
        (M_L LM_B, lPat ++ powBits outBlk n ++ lBot, rPat ++ rBot).
Proof.
  revert lBot; induction n as [|n ih]; intro lBot; [cbn [powBits app]; apply rStar_refl |].
  cbn [powBits]; rewrite <- app_assoc.
  eapply rStar_trans; [exact (h1 lBot (powBits inBlk n ++ rBot)) |].
  pose proof (ih (outBlk ++ lBot)) as hb.
  rewrite (app_assoc (powBits outBlk n) outBlk lBot), <- powBits_comm_one in hb; exact hb.
Qed.

(* ========================================================================= *)
(* Section 3: Two-bit word encoding and local suffix evaluator           *)
(* ========================================================================= *)

Fixpoint pos2_ind (P : positive -> Prop)
  (h1 : P xH) (h2 : P (xO xH)) (h3 : P (xI xH))
  (h1q : forall q, P q -> P (xI (xO q)))
  (h2q : forall q, P q -> P (xO (xI q)))
  (h3q : forall q, P q -> P (xI (xI q)))
  (h0q : forall q, P (xO (xO q)))
  (p : positive) {struct p} : P p :=
  match p with
  | xH => h1
  | xO xH => h2
  | xI xH => h3
  | xI (xO q) => h1q q (pos2_ind P h1 h2 h3 h1q h2q h3q h0q q)
  | xO (xI q) => h2q q (pos2_ind P h1 h2 h3 h1q h2q h3q h0q q)
  | xI (xI q) => h3q q (pos2_ind P h1 h2 h3 h1q h2q h3q h0q q)
  | xO (xO q) => h0q q
  end.

Definition mul4Add1 (q : N) : N :=
  match q with N0 => 1 | Npos p => Npos (xI (xO p)) end.
Definition mul4Add2 (q : N) : N :=
  match q with N0 => 2 | Npos p => Npos (xO (xI p)) end.
Definition mul4Add3 (q : N) : N :=
  match q with N0 => 3 | Npos p => Npos (xI (xI p)) end.

Fixpoint decBitsPos (p : positive) : list bool :=
  match p with
  | xH => bitsA
  | xO xH => bitsB
  | xI xH => bitsC
  | xI (xO q) => bitsA ++ decBitsPos q
  | xO (xI q) => bitsB ++ decBitsPos q
  | xI (xI q) => bitsC ++ decBitsPos q
  | xO (xO _) => []
  end.

Definition decBits (n : N) : list bool :=
  match n with N0 => [] | Npos p => decBitsPos p end.

Lemma decBits_zero : decBits 0 = [].
Proof. reflexivity. Qed.

Lemma decBits_mul4Add1 (q : N) : decBits (mul4Add1 q) = bitsA ++ decBits q.
Proof. destruct q as [|p]; reflexivity. Qed.

Lemma decBits_mul4Add2 (q : N) : decBits (mul4Add2 q) = bitsB ++ decBits q.
Proof. destruct q as [|p]; reflexivity. Qed.

Lemma decBits_mul4Add3 (q : N) : decBits (mul4Add3 q) = bitsC ++ decBits q.
Proof. destruct q as [|p]; reflexivity. Qed.

Fixpoint decLTokPos (p : positive) : list LTok :=
  match p with
  | xH => [L_A 0]
  | xO xH => [L_B]
  | xI xH => [L_C]
  | xI (xO q) => pushLA 0 (decLTokPos q)
  | xO (xI q) => L_B :: decLTokPos q
  | xI (xI q) => L_C :: decLTokPos q
  | xO (xO _) => []
  end.

Definition decLTok (n : N) : list LTok :=
  match n with N0 => [] | Npos p => decLTokPos p end.

Lemma evalL_decLTok (n0 n1 c : N) : evalL n0 n1 (decLTok c) = decBits c.
Proof.
  destruct c as [|p]; [reflexivity |].
  cbn [decLTok decBits].
  induction p as [| | |q ih|q ih|q ih|q] using pos2_ind;
    cbn [decLTokPos decBitsPos evalL];
    try rewrite evalL_pushLA;
    try rewrite ih;
    try rewrite app_nil_r;
    reflexivity.
Qed.

Fixpoint prependAs (k : nat) (acc : N) : N :=
  match k with
  | 0%nat => mul4Add1 acc
  | S k' => mul4Add1 (prependAs k' acc)
  end.

Lemma decBits_prependAs (k : nat) (acc : N) :
  decBits (prependAs k acc) = bitsARn (S k) ++ decBits acc.
Proof.
  induction k as [|k ih].
  - cbn [prependAs bitsARn app]; apply decBits_mul4Add1.
  - cbn [prependAs]; rewrite decBits_mul4Add1, ih; reflexivity.
Qed.

Fixpoint encLTok (l : list LTok) : option N :=
  match l with
  | [] => Some 0
  | L_A k :: xs =>
      match encLTok xs with
      | Some a => Some (prependAs k a)
      | None => None
      end
  | L_B :: xs =>
      match encLTok xs with
      | Some a => Some (mul4Add2 a)
      | None => None
      end
  | L_C :: xs =>
      match encLTok xs with
      | Some a => Some (mul4Add3 a)
      | None => None
      end
  | _ => None
  end.

Lemma encLTok_evalL (n0 n1 : N) {l : list LTok} {c : N} (h : encLTok l = Some c) :
  evalL n0 n1 l = decBits c.
Proof.
  revert c h; induction l as [|x xs ih]; intros c h.
  - inversion h; subst; reflexivity.
  - destruct x as [| |k| | |kv vv]; cbn [encLTok] in h; try discriminate;
    destruct (encLTok xs) as [a|] eqn:he; try discriminate;
    inversion h; subst c; cbn [evalL].
    + rewrite decBits_prependAs, (ih a eq_refl); reflexivity.
    + rewrite decBits_mul4Add2, (ih a eq_refl); reflexivity.
    + rewrite decBits_mul4Add3, (ih a eq_refl); reflexivity.
Qed.

Lemma encLTok_sound {l : list LTok} {c : N} (h : encLTok l = Some c) :
  evalL 0 0 l = decBits c.
Proof. exact (encLTok_evalL 0 0 h). Qed.

Fixpoint isABPos (p : positive) : bool :=
  match p with
  | xH | xO xH => true
  | xI (xO q) | xO (xI q) => isABPos q
  | _ => false
  end.

Definition isABCode (c : N) : bool :=
  match c with N0 => true | Npos p => isABPos p end.

Fixpoint decABPos (p : positive) : list ABWord :=
  match p with
  | xH => [AB_A]
  | xO xH => [AB_B]
  | xI (xO q) => AB_A :: decABPos q
  | xO (xI q) => AB_B :: decABPos q
  | _ => []
  end.

Definition decAB (c : N) : list ABWord :=
  match c with N0 => [] | Npos p => decABPos p end.

Fixpoint prependPos (p : positive) (q : N) : N :=
  match p with
  | xH => mul4Add1 q
  | xO xH => mul4Add2 q
  | xI xH => mul4Add3 q
  | xI (xO r) => mul4Add1 (prependPos r q)
  | xO (xI r) => mul4Add2 (prependPos r q)
  | xI (xI r) => mul4Add3 (prependPos r q)
  | xO (xO _) => q
  end.

Definition prependCode (c q : N) : N :=
  match c with N0 => q | Npos p => prependPos p q end.

Lemma evalABL_decAB (c : N) (h : isABCode c = true) :
  evalABL (decAB c) = decBits c.
Proof.
  destruct c as [|p]; [reflexivity |].
  cbn [isABCode decAB decBits] in *.
  induction p as [| | |q ih|q ih|q ih|q] using pos2_ind;
    cbn [isABPos decABPos decBitsPos evalABL] in *;
    try discriminate;
    try rewrite (ih h);
    try rewrite app_nil_r;
    reflexivity.
Qed.

Lemma decBits_prependCode_ab (c q : N) (h : isABCode c = true) :
  decBits (prependCode c q) = evalABL (decAB c) ++ decBits q.
Proof.
  destruct c as [|p]; [reflexivity |].
  cbn [isABCode prependCode decAB] in *.
  induction p as [| | |r ih|r ih|r ih|r] using pos2_ind;
    cbn [isABPos prependPos decABPos evalABL] in *;
    try discriminate.
  - rewrite decBits_mul4Add1; reflexivity.
  - rewrite decBits_mul4Add2; reflexivity.
  - rewrite decBits_mul4Add1, (ih h), app_assoc; reflexivity.
  - rewrite decBits_mul4Add2, (ih h), app_assoc; reflexivity.
Qed.

Definition peelDigit1 (w : N) : option N :=
  match w with
  | Npos xH => Some 0
  | Npos (xI (xO r)) => Some (Npos r)
  | _ => None
  end.

Definition peelDigit2 (w : N) : option N :=
  match w with
  | Npos (xO xH) => Some 0
  | Npos (xO (xI r)) => Some (Npos r)
  | _ => None
  end.

Lemma peelDigit1_sound {w r : N} (h : peelDigit1 w = Some r) :
  decBits w = bitsA ++ decBits r.
Proof.
  destruct w as [|[p|p|]]; try destruct p; cbn [peelDigit1] in h; try discriminate;
  inversion h; subst; cbn [decBits decBitsPos]; rewrite ?app_nil_r; reflexivity.
Qed.

Lemma peelDigit2_sound {w r : N} (h : peelDigit2 w = Some r) :
  decBits w = bitsB ++ decBits r.
Proof.
  destruct w as [|[p|p|]]; try destruct p; cbn [peelDigit2] in h; try discriminate;
  inversion h; subst; cbn [decBits decBitsPos]; rewrite ?app_nil_r; reflexivity.
Qed.

Definition blkKind (bt : bool) : SymKind := if bt then S_W5 else S_Q8.

Definition prependOneBlk (bt : bool) (q : N) : N :=
  if bt then
    mul4Add2 (mul4Add1 (mul4Add2 (mul4Add1 (mul4Add1 (mul4Add1 (mul4Add2 q))))))
  else
    mul4Add1 (mul4Add1 (mul4Add1 (mul4Add1 (mul4Add1 (mul4Add1 (mul4Add1 (mul4Add1 (mul4Add2 q)))))))).

Lemma decBits_prependOneBlk (bt : bool) (q : N) :
  decBits (prependOneBlk bt q) = blkBitsL (blkKind bt) ++ decBits q.
Proof.
  destruct bt; unfold prependOneBlk, blkKind, blkBitsL;
  repeat (rewrite decBits_mul4Add1 || rewrite decBits_mul4Add2);
  cbn [bitsARn bitsA bitsB app]; reflexivity.
Qed.

Fixpoint prependBlksNat (bt : bool) (k : nat) (w : N) : N :=
  match k with
  | 0%nat => w
  | S k' => prependOneBlk bt (prependBlksNat bt k' w)
  end.

Definition prependBlks (bt : bool) (k w : N) : N :=
  prependBlksNat bt (N.to_nat k) w.

Lemma decBits_prependBlks (bt : bool) (k w : N) :
  decBits (prependBlks bt k w) = powBitsN (blkBitsL (blkKind bt)) k ++ decBits w.
Proof.
  unfold prependBlks, powBitsN.
  induction (N.to_nat k) as [|m ih]; [reflexivity |].
  cbn [prependBlksNat powBits].
  rewrite decBits_prependOneBlk, ih, app_assoc; reflexivity.
Qed.

Definition bindOpt {A B : Type} (x : option A) (f : A -> option B) : option B :=
  match x with Some a => f a | None => None end.

Definition stripOneBlk (bt : bool) (w : N) : option N :=
  if bt then
    bindOpt (peelDigit2 w) (fun w1 =>
    bindOpt (peelDigit1 w1) (fun w2 =>
    bindOpt (peelDigit2 w2) (fun w3 =>
    bindOpt (peelDigit1 w3) (fun w4 =>
    bindOpt (peelDigit1 w4) (fun w5 =>
    bindOpt (peelDigit1 w5) peelDigit2)))))
  else
    bindOpt (peelDigit1 w) (fun w1 =>
    bindOpt (peelDigit1 w1) (fun w2 =>
    bindOpt (peelDigit1 w2) (fun w3 =>
    bindOpt (peelDigit1 w3) (fun w4 =>
    bindOpt (peelDigit1 w4) (fun w5 =>
    bindOpt (peelDigit1 w5) (fun w6 =>
    bindOpt (peelDigit1 w6) (fun w7 =>
    bindOpt (peelDigit1 w7) peelDigit2))))))).

Lemma stripOneBlk_sound {bt : bool} {w w' : N} (h : stripOneBlk bt w = Some w') :
  decBits w = blkBitsL (blkKind bt) ++ decBits w'.
Proof.
  destruct bt; unfold stripOneBlk, bindOpt in h.
  - destruct (peelDigit2 w) as [w1|] eqn:e1; try discriminate.
    destruct (peelDigit1 w1) as [w2|] eqn:e2; try discriminate.
    destruct (peelDigit2 w2) as [w3|] eqn:e3; try discriminate.
    destruct (peelDigit1 w3) as [w4|] eqn:e4; try discriminate.
    destruct (peelDigit1 w4) as [w5|] eqn:e5; try discriminate.
    destruct (peelDigit1 w5) as [w6|] eqn:e6; try discriminate.
    rewrite (peelDigit2_sound e1), (peelDigit1_sound e2), (peelDigit2_sound e3),
            (peelDigit1_sound e4), (peelDigit1_sound e5), (peelDigit1_sound e6),
            (peelDigit2_sound h).
    cbn [blkKind blkBitsL bitsARn bitsA bitsB app]; reflexivity.
  - destruct (peelDigit1 w) as [w1|] eqn:e1; try discriminate.
    destruct (peelDigit1 w1) as [w2|] eqn:e2; try discriminate.
    destruct (peelDigit1 w2) as [w3|] eqn:e3; try discriminate.
    destruct (peelDigit1 w3) as [w4|] eqn:e4; try discriminate.
    destruct (peelDigit1 w4) as [w5|] eqn:e5; try discriminate.
    destruct (peelDigit1 w5) as [w6|] eqn:e6; try discriminate.
    destruct (peelDigit1 w6) as [w7|] eqn:e7; try discriminate.
    destruct (peelDigit1 w7) as [w8|] eqn:e8; try discriminate.
    rewrite (peelDigit1_sound e1), (peelDigit1_sound e2), (peelDigit1_sound e3),
            (peelDigit1_sound e4), (peelDigit1_sound e5), (peelDigit1_sound e6),
            (peelDigit1_sound e7), (peelDigit1_sound e8), (peelDigit2_sound h).
    cbn [blkKind blkBitsL bitsARn bitsA bitsB app]; reflexivity.
Qed.

Fixpoint stripBlks (bt : bool) (f : nat) (acc w : N) : N * N :=
  match f with
  | 0%nat => (acc, w)
  | S f' =>
      match stripOneBlk bt w with
      | Some w1 => stripBlks bt f' (acc + 1) w1
      | None => (acc, w)
      end
  end.

Lemma stripBlks_sound (bt : bool) (f : nat) (acc w : N) :
  let res := stripBlks bt f acc w in
  decBits w = powBitsN (blkBitsL (blkKind bt)) (fst res - acc) ++ decBits (snd res) /\
  acc <= fst res.
Proof.
  revert acc w; induction f as [|f ih]; intros acc w.
  - cbn [stripBlks fst snd]; replace (acc - acc) with 0 by lia; split; [reflexivity | lia].
  - cbn [stripBlks].
    destruct (stripOneBlk bt w) as [w1|] eqn:hs.
    + specialize (ih (acc + 1) w1); destruct ih as [hdec hle].
      split; [| lia].
      rewrite (stripOneBlk_sound hs), hdec.
      replace (fst (stripBlks bt f (acc + 1) w1) - acc)
        with (1 + (fst (stripBlks bt f (acc + 1) w1) - (acc + 1))) by lia.
      rewrite powBitsN_add, powBitsN_one, app_assoc; reflexivity.
    + cbn [fst snd]; replace (acc - acc) with 0 by lia; split; [reflexivity | lia].
Qed.

Import FMapPositive.

(* Total tables; the checker tests the bounds and rule inputs separately. *)
Definition tab (A : Type) := (A * PositiveMap.t A)%type.
Definition atN {A} (a : tab A) i :=
  match PositiveMap.find (N.succ_pos i) (snd a) with Some x => x | None => fst a end.
Definition putN {A} (a : tab A) i x := (fst a, PositiveMap.add (N.succ_pos i) x (snd a)).
Definition fillN {A} (d : A) := (d, PositiveMap.empty A).

(* Re-encode a completed suffix, allowing a single trailing blank. *)
Fixpoint packBits (l : list bool) : option N :=
  match l with
  | [] | [false] => Some 0
  | false::true::true::true::t => option_map mul4Add2 (packBits t)
  | false::true::t => option_map mul4Add1 (packBits t)
  | false::false::true::true::true::t => option_map mul4Add3 (packBits t)
  | _ => None
  end.

Lemma packBits_ok l n : packBits l = Some n -> EqBits (decBits n) l.
Proof.
  remember (length l) as k. revert l n Heqk.
  induction k as [k IH] using lt_wf_ind. intros [|[|] [|[|] l]] n E H; try discriminate.
  1: injection H as <-; apply eqBits_refl.
  1: injection H as <-; exact (eqBits_symm eqBits_zero_nil).
  2: destruct l as [|[|] [|[|] [|[|] l]]]; try discriminate.
  1: destruct l as [|[|] [|[|] l]].
  all: lazymatch goal with
  | |- EqBits _ (false::true::true::true::?t) => change (option_map mul4Add2 (packBits t) = Some n) in H
  | |- EqBits _ (false::true::?t) => change (option_map mul4Add1 (packBits t) = Some n) in H
  | _ => change (option_map mul4Add3 (packBits l) = Some n) in H
  end.
  all: lazymatch type of H with
  | option_map _ (packBits ?xs) = _ =>
    destruct (packBits xs) as [q|] eqn:F; [|discriminate];
    injection H as <-; rewrite ?decBits_mul4Add1, ?decBits_mul4Add2, ?decBits_mul4Add3;
    repeat apply eqBits_cons; eapply IH; [|reflexivity|exact F]; cbn [length] in *; lia
  end.
Qed.

Definition directSuffix (target : N) : option N :=
  match suffixRun fuel_16384 (M_L LM_B,decBits target,[]) with
  | Some out => packBits out
  | None => None
  end.

Lemma directSuffix_valid :
  forall target osuf, directSuffix target = Some osuf -> forall prefAB : list ABWord,
    RPlus (M_L LM_B, true :: bitsC ++ evalABL prefAB ++ decBits target, [])
          (M_L LM_B, true :: bitsC ++ blkBitsL S_P ++ evalABL prefAB ++ decBits osuf, []).
Proof.
  intros target osuf E a; unfold directSuffix in E.
  destruct (suffixRun fuel_16384 (M_L LM_B,decBits target,[])) as [out|] eqn:H; [|discriminate].
  eapply rPlus_trans_star; [exact (step_1C_init _) |].
  eapply rStar_trans; [exact (sweepLB_AB a _ _) |].
  pose proof (suffixRun_ok _ _ a _ H) as P.
  unfold withPrefix, returned in P. cbn [extend app] in P.
  rewrite app_nil_r, evalABR_append in P.
  apply rPlus_to_star. eapply rPlus_congr_end; [|apply eqBits_refl|exact P].
  exact (eqBits_cons true (eqBits_append_left bitsC (eqBits_append_left (blkBitsL S_P)
    (eqBits_append_left (evalABL a) (packBits_ok _ _ E))))).
Qed.

Record Aff := mkAff { aff_need : N; aff_add : N }.

Definition affId : Aff := mkAff 0 0.

Definition affComp (f g : Aff) : Aff :=
  mkAff (f.(aff_need) + (g.(aff_need) - f.(aff_add)))
        (g.(aff_add) + (f.(aff_add) - g.(aff_need))).

Lemma affComp_spec (f g : Aff) (x : N) (h : (affComp f g).(aff_need) <= x) :
  f.(aff_need) <= x /\
  g.(aff_need) <= x - f.(aff_need) + f.(aff_add) /\
  (x - f.(aff_need) + f.(aff_add)) - g.(aff_need) + g.(aff_add) =
    x - (affComp f g).(aff_need) + (affComp f g).(aff_add).
Proof.
  destruct f as [n1 a1], g as [n2 a2]; cbn in *; lia.
Qed.

Definition blkLTok (k : SymKind) : list LTok :=
  match k with
  | S_P => [L_A 0; L_B; L_B]
  | S_Q3 => [L_A 2; L_B]
  | S_Q3_2 => [L_A 2; L_B; L_A 2; L_B]
  | S_R5 => [L_A 4; L_B; L_A 0; L_B]
  | S_W5 => [L_B; L_A 0; L_B; L_A 2; L_B]
  | S_Q8 => [L_A 7; L_B]
  end.

Definition blkRTok (k : SymKind) : list RTok :=
  match k with
  | S_P => [R_BR; R_BR; R_AR 0]
  | S_Q3 => [R_BR; R_AR 2]
  | S_Q3_2 => [R_BR; R_AR 2; R_BR; R_AR 2]
  | S_R5 => [R_BR; R_AR 0; R_BR; R_AR 4]
  | S_W5 => [R_BR; R_AR 2; R_BR; R_AR 0; R_BR]
  | S_Q8 => [R_BR; R_AR 7]
  end.

Definition blkAB (k : SymKind) : list ABWord :=
  match k with
  | S_P => [AB_A; AB_B; AB_B]
  | S_Q3 => [AB_A; AB_A; AB_A; AB_B]
  | S_Q3_2 => [AB_A; AB_A; AB_A; AB_B; AB_A; AB_A; AB_A; AB_B]
  | S_R5 => [AB_A; AB_A; AB_A; AB_A; AB_A; AB_B; AB_A; AB_B]
  | S_W5 => [AB_B; AB_A; AB_B; AB_A; AB_A; AB_A; AB_B]
  | S_Q8 => [AB_A; AB_A; AB_A; AB_A; AB_A; AB_A; AB_A; AB_A; AB_B]
  end.

Lemma evalL_blkLTok (n0 n1 : N) (k : SymKind) : evalL n0 n1 (blkLTok k) = blkBitsL k.
Proof. destruct k; reflexivity. Qed.

Lemma evalR_blkRTok (n0 n1 : N) (k : SymKind) : evalR n0 n1 (blkRTok k) = blkBitsR k.
Proof. destruct k; reflexivity. Qed.

Lemma evalABL_blkAB (k : SymKind) : evalABL (blkAB k) = blkBitsL k.
Proof. destruct k; reflexivity. Qed.

Lemma evalABR_blkAB_rev (k : SymKind) : evalABR (rev (blkAB k)) = blkBitsR k.
Proof. destruct k; reflexivity. Qed.

Fixpoint powList {A : Type} (b : list A) (n : nat) : list A :=
  match n with
  | 0%nat => []
  | S n' => b ++ powList b n'
  end.

Definition powListN {A : Type} (b : list A) (n : N) : list A := powList b (N.to_nat n).

Lemma evalABL_powListN (k : SymKind) (n : N) :
  evalABL (powListN (blkAB k) n) = powBitsN (blkBitsL k) n.
Proof.
  unfold powListN, powBitsN; induction (N.to_nat n) as [|m ih]; [reflexivity |].
  cbn [powList powBits]; rewrite evalABL_append, evalABL_blkAB, ih; reflexivity.
Qed.

Lemma evalABR_powListN_rev (k : SymKind) (n : N) :
  evalABR (rev (powListN (blkAB k) n)) = powBitsN (blkBitsR k) n.
Proof.
  unfold powListN, powBitsN; induction (N.to_nat n) as [|m ih]; [reflexivity |].
  cbn [powList powBits]. rewrite rev_app_distr, evalABR_append, evalABR_blkAB_rev, ih.
  symmetry. apply powBits_comm_one.
Qed.

Lemma sweepLB_powBlkN (k : SymKind) (n : N) (l r : list bool) :
  RStar (M_L LM_B, powBitsN (blkBitsL k) n ++ l, r) (M_L LM_B, l, powBitsN (blkBitsR k) n ++ r).
Proof. rewrite <- evalABL_powListN, <- evalABR_powListN_rev. apply sweepLB_AB. Qed.

Fixpoint noVarL (v : bool) (l : list LTok) : bool :=
  match l with
  | [] => true
  | L_sym _ v' :: xs => negb (Bool.eqb v v') && noVarL v xs
  | _ :: xs => noVarL v xs
  end.

Fixpoint noVarR (v : bool) (r : list RTok) : bool :=
  match r with
  | [] => true
  | R_sym _ v' :: xs => negb (Bool.eqb v v') && noVarR v xs
  | _ :: xs => noVarR v xs
  end.

Lemma evalL_same {v l} {x y u w : N} (h : noVarL v l = true)
  (same : if v then x=u else y=w) : evalL x y l = evalL u w l.
Proof.
  induction l as [|[| | | | |k b] l ih]; cbn [evalL noVarL] in *;
    try reflexivity; try now rewrite (ih h).
  destruct b, v; cbn in h, same; try discriminate; subst; now rewrite (ih h).
Qed.

Lemma evalL_peel {k : SymKind} {v : bool} {xs : list LTok} (h : noVarL v xs = true)
  (n0 n1 : N) (hge : if v then 1 <= n1 else 1 <= n0) :
  evalL n0 n1 (L_sym k v :: xs) =
    evalL (if v then n0 else n0 - 1) (if v then n1 - 1 else n1) (blkLTok k ++ L_sym k v :: xs).
Proof.
  rewrite evalL_append, evalL_blkLTok. cbn [evalL].
  destruct v; [replace n1 with ((n1-1)+1) at 1 by lia|replace n0 with ((n0-1)+1) at 1 by lia];
    rewrite powBitsN_succ, <- app_assoc; do 2 f_equal; exact (evalL_same h eq_refl).
Qed.

Lemma evalR_same {v l} {x y u w : N} (h : noVarR v l = true)
  (same : if v then x=u else y=w) : evalR x y l = evalR u w l.
Proof.
  induction l as [|[| | | |k b] l ih]; cbn [evalR noVarR] in *;
    try reflexivity; try now rewrite (ih h).
  destruct b, v; cbn in h, same; try discriminate; subst; now rewrite (ih h).
Qed.

Lemma evalR_peel {k : SymKind} {v : bool} {xs : list RTok} (h : noVarR v xs = true)
  (n0 n1 : N) (hge : if v then 1 <= n1 else 1 <= n0) :
  evalR n0 n1 (R_sym k v :: xs) =
    evalR (if v then n0 else n0 - 1) (if v then n1 - 1 else n1) (blkRTok k ++ R_sym k v :: xs).
Proof.
  rewrite evalR_append, evalR_blkRTok. cbn [evalR].
  destruct v; [replace n1 with ((n1-1)+1) at 1 by lia|replace n0 with ((n0-1)+1) at 1 by lia];
    rewrite powBitsN_succ, <- app_assoc; do 2 f_equal; exact (evalR_same h eq_refl).
Qed.

Fixpoint appendLTok (xs ys : list LTok) : list LTok :=
  match xs with
  | [] => ys
  | L_A k :: [] => pushLA k ys
  | x :: xs' => x :: appendLTok xs' ys
  end.

Lemma evalL_appendLTok (n0 n1 : N) (xs ys : list LTok) :
  evalL n0 n1 (appendLTok xs ys) = evalL n0 n1 xs ++ evalL n0 n1 ys.
Proof.
  induction xs as [|x xs ih]; [reflexivity |].
  destruct x as [| |k| | |kv vv];
    try (cbn [appendLTok evalL app]; rewrite ih, ?app_assoc; reflexivity).
  destruct xs as [|y zs].
  - cbn [appendLTok evalL]; rewrite evalL_pushLA, app_nil_r; reflexivity.
  - change (appendLTok (L_A k :: y :: zs) ys) with (L_A k :: appendLTok (y :: zs) ys).
    cbn [evalL]; rewrite ih, app_assoc; reflexivity.
Qed.

Definition pushR0C (r : list RTok) : list RTok :=
  match r with
  | [] => []
  | R_b0 :: R_b0 :: R_b1 :: xs => R_BR :: xs
  | R_b0 :: R_AR 0 :: xs => R_BR :: xs
  | R_b0 :: R_AR (S k) :: xs => R_BR :: R_AR k :: xs
  | R_b1 :: xs => pushRAR 0 xs
  | xs => R_b0 :: xs
  end.

Lemma evalR_pushR0C (n0 n1 : N) (r : list RTok) :
  EqBits (evalR n0 n1 (pushR0C r)) (false :: evalR n0 n1 r).
Proof.
  destruct r as [|[| |[|k]| |kv vv] r1]; [exact (eqBits_symm eqBits_zero_nil) | ..];
    try (cbn [pushR0C evalR]; apply eqBits_refl).
  - destruct r1 as [|[| |[|k]| |kv vv] r2]; try (cbn [pushR0C evalR]; apply eqBits_refl).
    destruct r2 as [|[| |k| |kv vv] r3]; cbn [pushR0C evalR bitsBR app]; apply eqBits_refl.
  - cbn [pushR0C]; rewrite evalR_pushRAR; apply eqBits_refl.
Qed.

Definition popL0C (l : list LTok) : option (list LTok) :=
  match l with
  | [] => Some []
  | L_b0 :: xs => Some xs
  | L_A 0 :: xs => Some (L_b1 :: xs)
  | L_A (S k) :: xs => Some (L_b1 :: L_A k :: xs)
  | L_B :: xs => Some (L_b1 :: L_b1 :: L_b1 :: xs)
  | L_C :: xs => Some (L_B :: xs)
  | _ => None
  end.

Lemma evalL_popL0C {n0 n1 : N} {l l' : list LTok} (h : popL0C l = Some l') :
  EqBits (evalL n0 n1 l) (false :: evalL n0 n1 l').
Proof.
  destruct l as [|[| |[|k]| | |kv vv] xs]; cbn [popL0C] in h; try discriminate;
  inversion h; subst l';
  [exact (eqBits_symm eqBits_zero_nil) | apply eqBits_refl ..].
Qed.

(* Section 4: Symbolic scans, hub returns and block conversions. *)
Inductive SymStep :=
  | SS_go (m : Mode) (l : list LTok) (r : list RTok) (p0 p1 : N)
  | SS_done (out : list LTok) (p0 p1 dM : N)
  | SS_fail.

Definition addPeel (v : bool) (st : SymStep) : SymStep :=
  match st with
  | SS_go m l r p0 p1 => if v then SS_go m l r p0 (p1 + 1) else SS_go m l r (p0 + 1) p1
  | SS_done out p0 p1 dM => if v then SS_done out p0 (p1 + 1) dM else SS_done out (p0 + 1) p1 dM
  | SS_fail => SS_fail
  end.

Definition SymStepValid (m : Mode) (l : list LTok) (r : list RTok) (st : SymStep) : Prop :=
  match st with
  | SS_go m' l' r' p0 p1 =>
      forall n0 n1 : N, p0 <= n0 -> p1 <= n1 ->
        RPlus (m, evalL n0 n1 l, evalR n0 n1 r)
              (m', evalL (n0 - p0) (n1 - p1) l', evalR (n0 - p0) (n1 - p1) r')
  | SS_done out p0 p1 dM =>
      forall n0 n1 : N, p0 <= n0 -> p1 <= n1 ->
        RPlus (m, evalL n0 n1 l, evalR n0 n1 r)
              (M_L LM_B, evalL (n0 - p0 + dM) (n1 - p1) out, [])
  | SS_fail => True
  end.

Lemma symStepValid_of_rPlus {m1 m2 : Mode} {l1 l2 : list LTok} {r1 r2 : list RTok} {st : SymStep}
  (h1 : forall n0 n1 : N, RPlus (m1, evalL n0 n1 l1, evalR n0 n1 r1) (m2, evalL n0 n1 l2, evalR n0 n1 r2))
  (h2 : SymStepValid m2 l2 r2 st) :
  SymStepValid m1 l1 r1 st.
Proof.
  destruct st; [.. | exact I]; intros n0 n1 h0 h1'; exact (rPlus_trans (h1 n0 n1) (h2 n0 n1 h0 h1')).
Qed.

Lemma symStepValid_of_rStar {m1 m2 : Mode} {l1 l2 : list LTok} {r1 r2 : list RTok} {st : SymStep}
  (h1 : forall n0 n1 : N, RStar (m1, evalL n0 n1 l1, evalR n0 n1 r1) (m2, evalL n0 n1 l2, evalR n0 n1 r2))
  (h2 : SymStepValid m2 l2 r2 st) :
  SymStepValid m1 l1 r1 st.
Proof.
  destruct st; [.. | exact I]; intros n0 n1 h0 h1'; exact (rStar_trans_plus (h1 n0 n1) (h2 n0 n1 h0 h1')).
Qed.

Lemma addPeel_valid {m : Mode} {l l' : list LTok} {r r' : list RTok} {v : bool} {st : SymStep}
  (hL : forall n0 n1 : N, (if v then 1 <= n1 else 1 <= n0) ->
    evalL n0 n1 l = evalL (if v then n0 else n0 - 1) (if v then n1 - 1 else n1) l')
  (hR : forall n0 n1 : N, (if v then 1 <= n1 else 1 <= n0) ->
    evalR n0 n1 r = evalR (if v then n0 else n0 - 1) (if v then n1 - 1 else n1) r')
  (h : SymStepValid m l' r' st) :
  SymStepValid m l r (addPeel v st).
Proof.
  destruct st as [u l2 r2 p q|o p q d|]; [..|exact I];
    destruct v; cbn [addPeel SymStepValid] in *; intros i j Hi Hj;
    rewrite (hL i j ltac:(lia)), (hR i j ltac:(lia)).
  all: first [replace (j-(q+1)) with (j-1-q) by lia; apply h; lia
             |replace (i-(p+1)) with (i-1-p) by lia; apply h; lia].
Qed.

Fixpoint isCleanBodyL (l : list LTok) : bool :=
  match l with
  | [] => true
  | L_A _ :: xs | L_B :: xs | L_C :: xs | L_sym _ _ :: xs => isCleanBodyL xs
  | _ => false
  end.

Definition isCleanHubL (l : list LTok) : bool :=
  match l with
  | L_b1 :: xs => isCleanBodyL xs
  | xs => isCleanBodyL xs
  end.

(* A successful copy must finish on A. Check this at the last token. *)
Fixpoint revRToSymLTok (r : list RTok) (acc : list LTok) : option (list LTok) :=
  match r with
  | R_AR k :: xs => match xs with
    | [] => Some (pushLA k acc)
    | _ => revRToSymLTok xs (pushLA k acc) end
  | R_BR :: xs => revRToSymLTok xs (L_B :: acc)
  | R_sym k v :: xs => revRToSymLTok xs (L_sym k v :: acc)
  | _ => None
  end.

Lemma revRToSymLTok_spec x y {r acc out} (h : revRToSymLTok r acc = Some out) :
  exists u, evalR x y r = evalABR (rev (AB_A :: u)) /\
            evalL x y out = evalABL (AB_A :: u) ++ evalL x y acc.
Proof.
  revert acc h. induction r as [|[| |k| |k v] xs ih]; intros acc h;
    cbn [revRToSymLTok] in h; try discriminate.
  - destruct xs as [|t xs].
    + injection h as <-. exists (repeat AB_A k). change (AB_A :: _) with (repeat AB_A (S k)).
      rewrite rev_repeat, evalABR_As, evalABL_As, evalL_pushLA. cbn [evalR]. now rewrite app_nil_r.
    + destruct (ih _ h) as (u & R & L). exists (u ++ repeat AB_A (S k)).
      change (AB_A :: u ++ _) with ((AB_A :: u) ++ repeat AB_A (S k)).
      rewrite rev_app_distr, rev_repeat, evalABR_append, evalABR_As, evalABL_append, evalABL_As.
      now rewrite L, <- R, evalL_pushLA, app_assoc.
  - destruct (ih _ h) as (u & R & L). exists (u ++ [AB_B]).
    change (AB_A :: u ++ _) with ((AB_A :: u) ++ [AB_B]).
    rewrite rev_app_distr, evalABR_append, evalABL_append, L, <- app_assoc.
    cbn [evalR]. now rewrite R.
  - destruct (ih _ h) as (u & R & L).
    set (p := powListN (blkAB k) (if v then y else x)). exists (u ++ p).
    change (AB_A :: u ++ p) with ((AB_A :: u) ++ p). unfold p.
    rewrite rev_app_distr, evalABR_append, evalABR_powListN_rev, evalABL_append, evalABL_powListN.
    cbn [evalR]. now rewrite L, R, <- app_assoc.
Qed.

Definition rTok_dec (x y : RTok) : {x=y}+{x<>y}.
Proof. decide equality; decide equality. Defined.

Definition unitBlock k := match k with S_Q3_2 => S_Q3 | _ => k end.

Lemma unit_comm k n :
  blkBitsR (unitBlock k) ++ powBitsN (blkBitsR k) n =
  powBitsN (blkBitsR k) n ++ blkBitsR (unitBlock k).
Proof.
  unfold powBitsN. destruct k; try apply powBits_comm_one.
  rewrite powBits_Q32_eq. apply powBits_comm_one.
Qed.

Fixpoint stripR (sym : SymKind) (fuel : nat) (r : list RTok)
    : option (bool * list RTok) :=
  match fuel with
  | O => None
  | S n =>
    let w := blkRTok (unitBlock sym) in
    if list_eq_dec rTok_dec (firstn (length w) r) w then
      match stripR sym n (skipn (length w) r) with
      | Some (v,rs) => Some (v, w ++ rs)
      | None => None end
    else match r with
         | R_sym k v :: rs => if symKind_eqb k sym then Some (v,rs) else None
         | _ => None end
  end.

Lemma stripR_spec x y {k f r v t} (h : stripR k f r = Some (v,t)) :
  evalR x y r = powBitsN (blkBitsR k) (if v then y else x) ++ evalR x y t.
Proof.
  revert r t h. induction f as [|f ih]; intros r t h; [discriminate|].
  cbn [stripR] in h. destruct (list_eq_dec rTok_dec _ _) as [p|_] in h.
  - destruct (stripR k f _) as [[v' u]|] eqn:e; [|discriminate].
    injection h as -> <-. rewrite <- (firstn_skipn (length (blkRTok (unitBlock k))) r) at 1.
    rewrite p, !evalR_append, evalR_blkRTok, (ih _ _ e), !app_assoc, unit_comm. reflexivity.
  - destruct r as [|[| |i| |j w] r]; try discriminate.
    destruct (symKind_eqb j k) eqn:e; [|discriminate].
    apply symKind_eqb_eq in e. inversion h; subst. reflexivity.
Qed.

(* Each conversion repeats at fixed left and right boundaries. *)
Inductive Flow := PQ | RW | QR | RQ.

Definition borders k :=
  let c n := [L_b1;L_C;L_A n;L_C] in
  match k with
  | PQ => (c 2%nat, [R_b0], S_P, S_Q3, 25%nat)
  | RW => (c 2%nat, [R_b0;R_AR 3], S_R5, S_W5, 60%nat)
  | QR => (c 4%nat ++ [L_A 0;L_B], [R_b0;R_AR 1], S_Q3_2, S_R5, 50%nat)
  | RQ => (c 7%nat, [R_b0;R_BR;R_AR 4], S_R5, S_Q8, 40%nat)
  end.

Lemma borders_ok x y k :
  let '(a,b,i,o,n) := borders k in
  let l := evalL x y a in let r := evalR x y b in
  runBits n (M_L LM_B,l,r ++ blkBitsR i) = Some (M_L LM_B,l ++ blkBitsL o,r).
Proof. destruct k; vm_compute; reflexivity. Qed.

Definition lTok_dec (x y : LTok) : {x=y}+{x<>y}.
Proof. decide equality; decide equality. Defined.

Definition attach b r :=
  match b with [R_b0] => pushR0C r | _ => b ++ r end.

Lemma attach_ok x y b r : EqBits (evalR x y (attach b r)) (evalR x y b ++ evalR x y r).
Proof.
  destruct b as [|[] [|u b]]; try (unfold attach; rewrite evalR_append; apply eqBits_refl).
  all: try apply eqBits_refl. apply evalR_pushR0C.
Qed.

Definition convert k l r :=
  let '(a,b,i,o,_) := borders k in
  if list_eq_dec lTok_dec (firstn (length a) l) a then
    if list_eq_dec rTok_dec (firstn (length b) r) b then
      let t := skipn (length b) r in
      match stripR i (length t) t with
      | Some (v,u) => Some (a ++ L_sym o v :: skipn (length a) l, attach b u)
      | None => None end
    else None
  else None.

Lemma convert_ok x y k l r l' r' : convert k l r = Some (l',r') ->
  RStar (M_L LM_B,evalL x y l,evalR x y r) (M_L LM_B,evalL x y l',evalR x y r').
Proof.
  pose proof (borders_ok x y k) as E. unfold convert.
  destruct (borders k) as [[[[a b] i] o] n].
  destruct (list_eq_dec lTok_dec _ _) as [A|]; [|discriminate].
  destruct (list_eq_dec rTok_dec _ _) as [B|]; [|discriminate].
  destruct (stripR i _ _) as [[v u]|] eqn:S; [|discriminate]. intros [= <- <-].
  rewrite <- (firstn_skipn (length a) l) at 1. rewrite <- (firstn_skipn (length b) r) at 1.
  rewrite A, B, !evalL_append, evalR_append, (stripR_spec x y S).
  eapply (rStar_congr (eqBits_refl _) (eqBits_refl _) (eqBits_refl _) (attach_ok _ _ _ _)).
  exact (pass_block_n (fun l r => runBlock n _ _ l r _ _ E)
           (N.to_nat (if v then y else x)) _ _).
Qed.

Fixpoint tryFlow ks l r :=
  match ks with
  | [] => None
  | k::rest => match convert k l r with
    | Some p => Some p | None => tryFlow rest l r end
  end.

Definition symApplyRuleOnce := tryFlow [PQ;RW;QR;RQ].

Lemma symApplyRuleOnce_sound x y {l l' r r'} (h : symApplyRuleOnce l r = Some (l',r')) :
  RStar (M_L LM_B,evalL x y l,evalR x y r) (M_L LM_B,evalL x y l',evalR x y r').
Proof.
  unfold symApplyRuleOnce in h. revert h. generalize [PQ;RW;QR;RQ].
  intro ks. induction ks as [|k ks ih]; [discriminate|]. cbn [tryFlow].
  destruct (convert k l r) eqn:C; [intros [= ->]; exact (convert_ok _ _ _ _ _ _ _ C)|exact ih].
Qed.

Fixpoint symApplyRulesLoop (k : nat) (l : list LTok) (r : list RTok) : list LTok * list RTok :=
  match k with
  | 0%nat => (l, r)
  | S k' =>
      match symApplyRuleOnce l r with
      | Some (l', r') => symApplyRulesLoop k' l' r'
      | None => (l, r)
      end
  end.

Lemma symApplyRulesLoop_sound (n0 n1 : N) (k : nat) (l : list LTok) (r : list RTok) :
  RStar (M_L LM_B, evalL n0 n1 l, evalR n0 n1 r)
        (M_L LM_B, evalL n0 n1 (fst (symApplyRulesLoop k l r)), evalR n0 n1 (snd (symApplyRulesLoop k l r))).
Proof.
  revert l r; induction k as [|k ih]; intros l r; [apply rStar_refl |].
  cbn [symApplyRulesLoop].
  destruct (symApplyRuleOnce l r) as [[l' r']|] eqn:hs.
  - exact (rStar_trans (symApplyRuleOnce_sound n0 n1 hs) (ih l' r')).
  - apply rStar_refl.
Qed.

Definition isEmpty {A : Type} (xs : list A) : bool :=
  match xs with [] => true | _ => false end.

Definition packP (b : bool) w :=
  let plain := (L_b1::L_C::w,0) in
  if b then
    match w with
    | L_A 0 :: L_B :: L_B :: L_sym S_P false :: rest =>
      if noVarL false rest then (L_b1::L_C::L_sym S_P false::rest,1) else plain
    | _ => plain end
  else plain.

Lemma packP_ok b w x y :
  let '(v,d) := packP b w in evalL (x+d) y v = true :: bitsC ++ evalL x y w.
Proof.
  unfold packP.
  destruct b; [|now rewrite N.add_0_r].
  destruct w as [|[| |[|]| | | ] w]; try now rewrite N.add_0_r.
  do 2 (destruct w as [|[| | | | | ] w]; try now rewrite N.add_0_r).
  destruct w as [|[| | | | |[| | | | | ] [|]] w]; try now rewrite N.add_0_r.
  destruct (noVarL false w) eqn:E; [|now rewrite N.add_0_r].
  cbn [evalL]. rewrite powBitsN_succ, (evalL_same (x:=x+1) (u:=x) (y:=y) (w:=y) E eq_refl).
  cbn [blkBitsL bitsARn bitsA app]; repeat rewrite <- app_assoc; reflexivity.
Qed.

Definition addAs k t := match k with O => t | S n => L_A n :: t end.

Definition copyEnd k u r :=
  if isCleanBodyL u then
    revRToSymLTok r (L_B :: addAs k (L_B::u))
  else None.

Definition copied l r :=
  match l,r with
  | L_b1::L_B::L_C::u, R_b0::t => copyEnd O u t
  | L_b1::L_B::L_A n::L_C::u, R_b0::t => copyEnd (S n) u t
  | _,_ => None end.

Lemma copyEnd_ok x y k u r out (H : copyEnd k u r = Some out) :
  RPlus (M_L LM_B, true :: bitsB ++ bitsARn k ++ bitsC ++ evalL x y u, false :: evalR x y r)
        (M_L LM_B, true :: bitsC ++ evalL x y out, []).
Proof.
  unfold copyEnd in H. destruct (isCleanBodyL u); [|discriminate].
  destruct (revRToSymLTok_spec x y H) as (w & R & L).
  rewrite R,L. pose proof (copy_run (rev w) O k (evalL x y u)) as P.
  cbn zeta in P. change (rev w ++ [AB_A]) with (rev (AB_A::w)) in P.
  rewrite rev_involutive in P.
  destruct k; cbn [evalL addAs bitsARn]; repeat rewrite <- app_assoc; exact P.
Qed.

Lemma copied_ok x y l r t (H : copied l r = Some t) :
  RPlus (M_L LM_B,evalL x y l,evalR x y r) (M_L LM_B,true::bitsC ++ evalL x y t,[]).
Proof.
  destruct l as [|[| | | | | ] [|[| | | | | ] [|[| |k| | | ] u]]]; try discriminate.
  - destruct u as [|[| | | | | ] u], r as [|[| | | | ] r]; try discriminate.
    exact (copyEnd_ok x y (S k) u r t H).
  - destruct r as [|[| | | | ] r]; try discriminate.
    exact (copyEnd_ok x y O u r t H).
Qed.

Definition symFinishLB b l r :=
  let '(u,v) := symApplyRulesLoop fuel_4 l r in
  if isEmpty v && isCleanHubL u then SS_done u 0 0 0
  else match copied u v with
  | Some w => let '(out,d) := packP b w in SS_done out 0 0 d
  | None => SS_go (M_L LM_B) u v 0 0 end.

Lemma symFinishLB_of_rPlus (absorbP0 : bool) {m : Mode} {l0 l : list LTok} {r0 r : list RTok}
  (h : forall n0 n1 : N, RPlus (m, evalL n0 n1 l0, evalR n0 n1 r0) (M_L LM_B, evalL n0 n1 l, evalR n0 n1 r)) :
  SymStepValid m l0 r0 (symFinishLB absorbP0 l r).
Proof.
  unfold symFinishLB.
  assert (S : forall x y,
    let '(u,v) := symApplyRulesLoop fuel_4 l r in
    RPlus (m,evalL x y l0,evalR x y r0) (M_L LM_B,evalL x y u,evalR x y v)).
  { intros x y. pose proof (rPlus_trans_star (h x y) (symApplyRulesLoop_sound x y fuel_4 l r)) as P.
    destruct (symApplyRulesLoop _ _ _); exact P. }
  destruct (symApplyRulesLoop _ _ _) as [u v].
  destruct (isEmpty v && isCleanHubL u) eqn:E.
  - apply Bool.andb_true_iff in E as [V _]. destruct v; [|discriminate].
    intros x y _ _. rewrite !N.sub_0_r, N.add_0_r. exact (S x y).
  - destruct (copied u v) as [t|] eqn:C.
    + pose proof (packP_ok absorbP0 t) as T. destruct (packP _ _) as [w d].
      intros x y _ _. rewrite !N.sub_0_r, (T x y).
      exact (rPlus_trans (S x y) (copied_ok x y _ _ _ C)).
    + intros x y _ _. rewrite !N.sub_0_r. exact (S x y).
Qed.

Fixpoint symSweepL (fuel : nat) (isC : bool) (l : list LTok) (r : list RTok) : SymStep :=
  match fuel with
  | 0%nat => SS_fail
  | S f =>
      if isC then
        match l with
        | [] => SS_go (M_R RM_D) [L_b1] r 0 0
        | L_b0 :: xs => SS_go (M_R RM_D) (L_b1 :: xs) r 0 0
        | L_b1 :: xs => symSweepL f false xs (pushR0C r)
        | L_A 0 :: xs => SS_go (M_R RM_D) (L_b1 :: L_b1 :: xs) r 0 0
        | L_A (S k) :: xs => SS_go (M_R RM_D) (L_b1 :: L_b1 :: L_A k :: xs) r 0 0
        | L_B :: xs => SS_go (M_R RM_D) (L_b1 :: L_b1 :: L_b1 :: L_b1 :: xs) r 0 0
        | L_C :: xs => SS_go (M_R RM_D) (L_b1 :: L_B :: xs) r 0 0
        | L_sym k v :: xs =>
            if noVarL v xs && noVarR v r then
              addPeel v (symSweepL f true (blkLTok k ++ L_sym k v :: xs) r)
            else SS_fail
        end
      else
        match l with
        | [] => SS_go (M_R RM_D) [L_b1] (R_b1 :: r) 0 0
        | L_A k :: xs => symSweepL f false xs (pushRAR k r)
        | L_B :: xs => symSweepL f false xs (R_BR :: r)
        | L_C :: xs => SS_go (M_R RM_D) (L_b1 :: L_b1 :: L_b1 :: L_b1 :: xs) (R_b1 :: r) 0 0
        | L_sym k v :: xs => symSweepL f false xs (R_sym k v :: r)
        | L_b1 :: xs => symSweepL f false xs (pushR0C r)
        | L_b0 :: xs => symSweepL f true xs (R_b1 :: r)
        end
  end.

Lemma peel_left {m : Mode} {ks : SymKind} {v : bool} {l1 : list LTok} {r : list RTok}
  {st : SymStep} (hnv : noVarL v l1 && noVarR v r = true)
  (h : SymStepValid m (blkLTok ks ++ L_sym ks v :: l1) r st) :
  SymStepValid m (L_sym ks v :: l1) r (addPeel v st).
Proof.
  apply Bool.andb_true_iff in hnv; destruct hnv as [hL hR].
  refine (addPeel_valid (fun n0 n1 hge => evalL_peel hL n0 n1 hge) (fun n0 n1 _ => _) h).
  apply (evalR_same hR); destruct v; reflexivity.
Qed.

Lemma symSweepL_sound (fuel : nat) (isC : bool) (l : list LTok) (r : list RTok) :
  SymStepValid (M_L (if isC then LM_C else LM_B)) l r (symSweepL fuel isC l r).
Proof.
  revert isC l r; induction fuel as [|f ih]; intros isC l r; [exact I |].
  destruct isC; cbn [symSweepL].
  - (* isC = true *)
    destruct l as [|[| |[|k]| | |k v] xs];
      try solve [intros i j _ _; rewrite !N.sub_0_r; cbn [evalL bitsARn bitsC bitsB app];
                 first [apply step_LC_nil | apply step_LC_0]].
    + refine (symStepValid_of_rPlus (fun n0 n1 => _) (ih false xs (pushR0C r))).
      exact (rPlus_congr_end (eqBits_refl _) (evalR_pushR0C n0 n1 r) (step_LC_1 _ _)).
    + destruct (noVarL v xs && noVarR v r) eqn:hnv; [| exact I].
      exact (peel_left hnv (ih true _ r)).
  - (* isC = false *)
    destruct l as [|[| |k| | |k v] xs].
    + intros i j _ _; rewrite !N.sub_0_r; apply step_LB_nil.
    + refine (symStepValid_of_rPlus (fun n0 n1 => _) (ih true xs (R_b1 :: r))).
      apply step_LB_0.
    + refine (symStepValid_of_rPlus (fun n0 n1 => _) (ih false xs (pushR0C r))).
      exact (rPlus_congr_end (eqBits_refl _) (evalR_pushR0C n0 n1 r) (step_LB_1 _ _)).
    + refine (symStepValid_of_rStar (fun n0 n1 => _) (ih false xs (pushRAR k r))).
      cbn [evalL]; rewrite evalR_pushRAR; apply sweepLB_ARn.
    + refine (symStepValid_of_rPlus (fun n0 n1 => _) (ih false xs (R_BR :: r))).
      cbn [evalL evalR]; apply sweepLB_B.
    + intros i j _ _; rewrite !N.sub_0_r; apply sweepLB_C.
    + refine (symStepValid_of_rStar (fun n0 n1 => _) (ih false xs (R_sym k v :: r))).
      cbn [evalL evalR]; apply sweepLB_powBlkN.
Qed.

(* Symbolic Right Sweep *)
Lemma peel_right {m : Mode} {k : SymKind} {v : bool} {l : list LTok} {pre r2 : list RTok}
  {st : SymStep} (hpre : noVarR v pre = true) (hnv : noVarL v l && noVarR v r2 = true)
  (h : SymStepValid m l (pre ++ blkRTok k ++ R_sym k v :: r2) st) :
  SymStepValid m l (pre ++ R_sym k v :: r2) (addPeel v st).
Proof.
  apply Bool.andb_true_iff in hnv; destruct hnv as [hL hR].
  refine (addPeel_valid (fun n0 n1 _ => _) (fun n0 n1 hge => _) h).
  - apply (evalL_same hL); destruct v; reflexivity.
  - rewrite !evalR_append, app_assoc.
    pose proof (evalR_peel (k := k) hR n0 n1 hge) as hp.
    rewrite evalR_append in hp; rewrite hp, <- app_assoc.
    f_equal; apply (evalR_same hpre); destruct v; reflexivity.
Qed.

(* The right sweep reads at most three bits. Expose the next token only
   if the prefix already read does not decide the transition. *)
Definition exposeR (go : list RTok -> SymStep) l pre r :=
  match r with
  | [] => go (pre ++ [R_b0])
  | R_AR k :: t => go (pre ++ R_b0 :: R_b1 ::
      match k with O => t | S j => R_AR j :: t end)
  | R_BR :: t => go (pre ++ R_b0 :: R_b0 :: pushRAR 0 t)
  | R_sym k v :: t =>
      if noVarL v l && noVarR v t then addPeel v (go (pre ++ blkRTok k ++ r))
      else SS_fail
  | _ => SS_fail
  end.

Lemma exposeR_sound m l (go : list RTok -> SymStep)
    (IH : forall r, SymStepValid m l r (go r))
    pre (Hp : forall v, noVarR v pre = true) r :
  SymStepValid m l (pre++r) (exposeR go l pre r).
Proof.
  assert (E : forall a b, (forall i j, EqBits (evalR i j a) (evalR i j b)) ->
    SymStepValid m l (pre++a) (go (pre++b))).
  { intros a b H. eapply symStepValid_of_rStar; [|apply IH].
    intros i j. rewrite !evalR_append.
    unfold RStar. rewrite (encode_congr (eqBits_refl _) (eqBits_append_left _ (H i j))).
    apply evstep_refl. }
  destruct r as [|[| |[|k]| |k v] t]; cbn [exposeR]; try exact I.
  - apply E. intros; exact (eqBits_symm eqBits_zero_nil).
  - apply E. intros; apply eqBits_refl.
  - apply E. intros; apply eqBits_refl.
  - apply E. intros; cbn [evalR]; rewrite evalR_pushRAR; apply eqBits_refl.
  - destruct (noVarL v l && noVarR v t) eqn:H; [|exact I].
    exact (peel_right (Hp v) H (IH _)).
Qed.

Definition rt (b : bool) := if b then R_b1 else R_b0.

Definition turnD (go : list LTok -> list RTok -> SymStep)
    (absorb a b : bool) (l : list LTok) (t : list RTok) : SymStep :=
  let r := rt a :: rt b :: t in
  match l with
  | L_sym k v :: l' =>
      if noVarL v l' && noVarR v r then addPeel v (go (blkLTok k ++ l) r)
      else SS_fail
  | L_b1 :: l' =>
      let p := L_b1 :: pushL0 l' in
      if a && b then symFinishLB absorb p (pushR0C t)
      else go (L_b1::p) t
  | _ =>
      match popL0C l with
      | Some l' => symFinishLB absorb l' (pushRAR 0 (if a && b then R_b1::t else pushR0C t))
      | None => SS_fail
      end
  end.

Lemma turnD_ok go absorb a b l t (H : a || b = true)
    (IH : forall l r, SymStepValid (M_R RM_D) l r (go l r)) :
  SymStepValid (M_R RM_D) l (rt a::rt b::t) (turnD go absorb a b l t).
Proof.
  assert (Z : forall l', popL0C l = Some l' ->
    SymStepValid (M_R RM_D) l (rt a::rt b::t)
      (symFinishLB absorb l' (pushRAR 0 (if a && b then R_b1::t else pushR0C t)))).
  { intros l' E. refine (symFinishLB_of_rPlus _ (fun i j => _)).
    rewrite evalR_pushRAR. destruct a,b; [| | |discriminate].
    - exact (rPlus_congr_L (evalL_popL0C E) (step_RD_11_0 _ (evalR i j t))).
    - exact (rPlus_congr_end (eqBits_refl _) (eqBits_cons false (eqBits_cons true (evalR_pushR0C i j t)))
        (rPlus_congr_L (evalL_popL0C E) (step_RD_10_0 _ _))).
    - exact (rPlus_congr_end (eqBits_refl _) (eqBits_cons false (eqBits_cons true (evalR_pushR0C i j t)))
        (rPlus_congr_L (evalL_popL0C E) (step_RD_01_0 _ _))). }
  destruct l as [|[| |[|k]| | |k v] l]; try solve [apply Z; reflexivity].
  - destruct a,b; [| | |discriminate]; cbn [turnD andb].
    + refine (symFinishLB_of_rPlus _ (fun i j => _)).
      exact (rPlus_congr_end (eqBits_cons true (evalL_pushL0 i j l))
        (evalR_pushR0C i j t) (step_RD_11_1 _ _)).
    + refine (symStepValid_of_rPlus (fun i j => _) (IH _ _)).
      exact (rPlus_congr_end (eqBits_cons true (eqBits_cons true (evalL_pushL0 i j l)))
        (eqBits_refl _) (step_RD_10_1 _ _)).
    + refine (symStepValid_of_rPlus (fun i j => _) (IH _ _)).
      exact (rPlus_congr_end (eqBits_cons true (eqBits_cons true (evalL_pushL0 i j l)))
        (eqBits_refl _) (step_RD_01_1 _ _)).
  - cbn [turnD]. destruct (noVarL v l && noVarR v (rt a :: rt b :: t)) eqn:E; [|exact I].
    exact (peel_left E (IH _ _)).
Qed.

Fixpoint symSweepR (absorb : bool) (fuel : nat) (a : bool) (l : list LTok) (r : list RTok) : SymStep :=
  match fuel with
  | O => SS_fail
  | S n =>
    let go := symSweepR absorb n in
    let pop := turnD (go false) absorb in
    let read := exposeR (go a l) l in
    match r with
    | R_b0 :: s =>
        match s with
        | R_b0 :: t =>
            if a then SS_go (M_L LM_C) (L_b1::l) (R_b1::t) 0 0 else go true (pushL0 (L_b1::l)) t
        | R_b1 :: t => if a then symFinishLB absorb (L_b1::l) (pushR0C t) else pop false true l t
        | _ => read [R_b0] s
        end
    | R_b1 :: s =>
        match s with
        | R_b0 :: t =>
            if a then
              match t with
              | R_b0 :: u => go false (L_b1::L_b1::pushL0 l) u
              | R_b1 :: u => symFinishLB absorb (L_b1::pushL0 l) (pushR0C u)
              | _ => read [R_b1;R_b0] t
              end
            else pop true false l t
        | R_b1 :: t => if a then SS_fail else pop true true l t
        | _ => read [R_b1] s
        end
    | _ => read [] r
    end
  end.

Lemma symSweepR_sound (absorb : bool) (fuel : nat) (a : bool) (l : list LTok) (r : list RTok) :
  SymStepValid (M_R (if a then RM_A else RM_D)) l r (symSweepR absorb fuel a l r).
Proof.
  revert a l r; induction fuel as [|n IH]; intros a l r; [exact I|].
  cbn [symSweepR].
  Ltac read_next xs IH :=
    destruct xs as [|[| | | |] xs];
      try solve [lazymatch goal with
      | |- SymStepValid _ _ _ (exposeR (_ ?a ?l) _ ?p ?r) =>
          exact (exposeR_sound _ _ _ (IH a l) p (fun _ => eq_refl) r)
      end].
  read_next r IH; read_next r IH; destruct a.
  - intros i j _ _. rewrite !N.sub_0_r. apply step_RA_00.
  - refine (symStepValid_of_rPlus (fun i j => _) (IH true _ _)).
    exact (rPlus_congr_end (evalL_pushL0 i j (L_b1::l)) (eqBits_refl _) (step_RD_00 _ _)).
  - refine (symFinishLB_of_rPlus _ (fun i j => _)).
    exact (rPlus_congr_end (eqBits_refl _) (evalR_pushR0C i j r) (step_RA_01 _ _)).
  - exact (turnD_ok _ _ false true _ _ eq_refl (IH false)).
  - read_next r IH.
    + refine (symStepValid_of_rPlus (fun i j => _) (IH false _ _)).
      exact (rPlus_congr_end (eqBits_cons true (eqBits_cons true (evalL_pushL0 i j l)))
        (eqBits_refl _) (step_RA_100 _ _)).
    + refine (symFinishLB_of_rPlus _ (fun i j => _)).
      exact (rPlus_congr_end (eqBits_cons true (evalL_pushL0 i j l))
        (evalR_pushR0C i j r) (step_RA_101 _ _)).
  - exact (turnD_ok _ _ true false _ _ eq_refl (IH false)).
  - exact I.
  - exact (turnD_ok _ _ true true _ _ eq_refl (IH false)).
Qed.

Definition sweep absorb m l r :=
  match m with
  | M_L q => symSweepL fuel_16384 (match q with LM_C => true | _ => false end) l r
  | M_R q => symSweepR absorb fuel_16384 (match q with RM_A => true | _ => false end) l r
  end.

Lemma sweep_ok b m l r : SymStepValid m l r (sweep b m l r).
Proof.
  destruct m as [[|]|[|]].
  - exact (symSweepR_sound b _ true l r).
  - exact (symSweepR_sound b _ false l r).
  - exact (symSweepL_sound _ false l r).
  - exact (symSweepL_sound _ true l r).
Qed.

(* Only a completed round can increase the counter. Before that,
   successive sweeps just add their two consumption counts. *)
Fixpoint symRunLoop b (n : nat) st : option (list LTok * Aff * N) :=
  match n,st with
  | S _, SS_done out p q d => Some (out,mkAff p d,q)
  | S f, SS_go m l r p q =>
    match symRunLoop b f (sweep b m l r) with
    | Some (out,a,t) => Some (out,mkAff (p+a.(aff_need)) a.(aff_add),q+t)
    | None => None end
  | _,_ => None end.

Lemma symRunLoop_sound {absorbP0 : bool} {n : nat} {m : Mode} {l : list LTok} {r : list RTok}
  {st : SymStep} {out : list LTok} {aff : Aff} {p1 : N}
  (hV : SymStepValid m l r st)
  (h : symRunLoop absorbP0 n st = Some (out, aff, p1)) :
  forall n0 n1 : N, aff.(aff_need) <= n0 -> p1 <= n1 ->
    RPlus (m, evalL n0 n1 l, evalR n0 n1 r)
          (M_L LM_B, evalL (n0 - aff.(aff_need) + aff.(aff_add)) (n1 - p1) out, []).
Proof.
  revert m l r st out aff p1 hV h.
  induction n as [|n ih]; intros m l r st out a t H E; [discriminate|].
  destruct st as [u l' r' p q|o p q d|]; cbn [symRunLoop] in E; try discriminate.
  - destruct (symRunLoop _ n _) as [[[z [i d]] j]|] eqn:F; [|discriminate].
    injection E as <- <- <-. cbn [aff_need aff_add]. intros x y X Y.
    eapply rPlus_trans; [exact (H x y ltac:(lia) ltac:(lia))|].
    rewrite !N.sub_add_distr.
    exact (ih _ _ _ _ _ _ _ (sweep_ok _ _ _ _) F (x-p) (y-q) ltac:(cbn; lia) ltac:(lia)).
  - injection E as <- <- <-. exact H.
Qed.

(* Only the concrete suffix after the final symbolic block may go to
   directSuffix. A cut is always at a token boundary, even for A runs. *)
Fixpoint cutLength (w : list LTok) : nat :=
  match w with
  | L_sym _ _ :: r => S (cutLength r)
  | L_A _ :: r | L_B :: r => match cutLength r with O => O | S n => S (S n) end
  | _ => O
  end.

Lemma cut_ok x y w :
  exists a, evalL x y (firstn (cutLength w) w) = evalABL a.
Proof.
  induction w as [|[| |k| | |k v] w [a E]]; try solve [exists (@nil ABWord); reflexivity].
  - cbn [cutLength]. destruct (cutLength w); [exists (@nil ABWord); reflexivity|].
    exists (repeat AB_A (S k) ++ a). now rewrite evalABL_append, evalABL_As, <- E.
  - cbn [cutLength]. destruct (cutLength w); [exists (@nil ABWord); reflexivity|].
    exists (AB_B :: a). cbn [evalABL]. now rewrite <- E.
  - exists (powListN (blkAB k) (if v then y else x) ++ a).
    now rewrite evalABL_append, evalABL_powListN, <- E.
Qed.

Definition symCut (absorbP0 : bool) (w : list LTok) :
  option (list LTok * Aff * N) :=
  match w with
  | L_b1 :: L_C :: body =>
      let n := cutLength body in
      let pref := firstn n body in
      match encLTok (skipn n body) with
      | Some sufCode =>
          match directSuffix sufCode with
          | Some osuf =>
              let outBody := appendLTok pref (decLTok osuf) in
              let '(v,a) := packP absorbP0 (L_A 0::L_B::L_B::outBody) in
              Some (v,mkAff 0 a,0)
          | None => None
          end
      | None => None
      end
  | _ => None
  end.

Lemma symCut_sound
  {absorbP0 : bool} {w out : list LTok} {aff : Aff} {p1 : N}
  (h : symCut absorbP0 w = Some (out, aff, p1)) :
  forall n0 n1 : N, aff.(aff_need) <= n0 -> p1 <= n1 ->
  RPlus (M_L LM_B, evalL n0 n1 w, [])
        (M_L LM_B, evalL (n0 - aff.(aff_need) + aff.(aff_add)) (n1 - p1) out, []).
Proof.
  unfold symCut in h.
  destruct w as [|[| | | | | ] [|[| | | | | ] body]]; try discriminate.
  set (u := firstn (cutLength body) body) in *.
  set (v := skipn (cutLength body) body) in *.
  destruct (encLTok v) as [c|] eqn:C; [|discriminate].
  destruct (directSuffix c) as [t|] eqn:T; [|discriminate].
  intros x y _ _.
  pose proof (packP_ok absorbP0 (L_A 0::L_B::L_B::appendLTok u (decLTok t)) x y) as P.
  destruct (packP _ _) as [w d]. inversion h; subst.
  cbn [aff_need aff_add]. rewrite !N.sub_0_r, P.
  destruct (cut_ok x y body) as [a A]. fold u in A.
  assert (B : evalL x y body = evalL x y u ++ evalL x y v) by
    (rewrite <- evalL_append; unfold u, v; now rewrite firstn_skipn).
  cbn [evalL]. rewrite B, (encLTok_evalL x y C), evalL_appendLTok, evalL_decLTok, A.
  pose proof (directSuffix_valid _ _ T a) as R.
  cbn [blkBitsL bitsARn bitsA app] in R |- *. repeat rewrite <- app_assoc in R.
  repeat rewrite <- app_assoc. exact R.
Qed.

Definition symHubStep (absorb : bool) (w : list LTok) :=
  match symCut absorb w with
  | Some x => Some x
  | None => symRunLoop absorb fuel_4096 (symSweepL fuel_16384 false w [])
  end.

Lemma symHubStep_sound
  {absorbP0 : bool} {w out : list LTok} {aff : Aff} {p1 : N}
  (h : symHubStep absorbP0 w = Some (out, aff, p1)) :
  forall n0 n1 : N, aff.(aff_need) <= n0 -> p1 <= n1 ->
    RPlus (M_L LM_B, evalL n0 n1 w, [])
          (M_L LM_B, evalL (n0 - aff.(aff_need) + aff.(aff_add)) (n1 - p1) out, []).
Proof.
  unfold symHubStep in h.
  destruct (symCut absorbP0 w) as [x|] eqn:e.
  - injection h as ->; exact (symCut_sound e).
  - exact (symRunLoop_sound (symSweepL_sound fuel_16384 false w []) h).
Qed.

(* keep counts the initial steps that absorb P. *)
Fixpoint runSymSeq (keep : nat)
  (hs : nat) (w : list LTok) : option (list LTok * Aff * N) :=
  match hs with
  | O => Some (w, affId, 0)
  | S rest =>
      match symHubStep (negb (Nat.eqb keep 0)) w with
      | Some (w1, aff1, p1) =>
          match runSymSeq (Nat.pred keep) rest w1 with
          | Some (w2, aff2, p2) => Some (w2, affComp aff1 aff2, p1 + p2)
          | None => None
          end
      | None => None
      end
  end.

Lemma runSymSeq_sound
  {keep : nat} {hs : nat} {w out : list LTok} {aff : Aff} {p1 : N}
  (h : runSymSeq keep hs w = Some (out, aff, p1)) :
  forall n0 n1 : N, aff.(aff_need) <= n0 -> p1 <= n1 ->
    RStar (M_L LM_B, evalL n0 n1 w, [])
          (M_L LM_B, evalL (n0 - aff.(aff_need) + aff.(aff_add)) (n1 - p1) out, []) /\
    (hs <> O ->
      RPlus (M_L LM_B, evalL n0 n1 w, [])
            (M_L LM_B, evalL (n0 - aff.(aff_need) + aff.(aff_add)) (n1 - p1) out, [])).
Proof.
  revert keep w out aff p1 h; induction hs as [|tl ih]; intros keep w out aff p1 h.
  - inversion h; subst; intros n0 n1 _ _; cbn [affId aff_need aff_add].
    replace (n0 - 0 + 0) with n0 by lia; replace (n1 - 0) with n1 by lia.
    split; [apply rStar_refl | intro hc; congruence].
  - cbn [runSymSeq] in h.
    destruct (symHubStep (negb (Nat.eqb keep 0)) w) as [[[w1 aff1] p1a]|] eqn:h1; try discriminate.
    destruct (runSymSeq (Nat.pred keep) tl w1) as [[[w2 aff2] p1b]|] eqn:h2; try discriminate.
    inversion h; subst out aff p1.
    intros n0 n1 h0 h1p.
    destruct (affComp_spec aff1 aff2 n0 h0) as [hn1 [hn2 hEq0]].
    pose proof (symHubStep_sound h1 n0 n1 hn1 ltac:(lia)) as hs1.
    destruct (ih _ _ _ _ _ h2 (n0 - aff1.(aff_need) + aff1.(aff_add)) (n1 - p1a) hn2 ltac:(lia)) as [hs2 _].
    replace (n1 - p1a - p1b) with (n1 - (p1a + p1b)) in hs2 by lia.
    rewrite hEq0 in hs2.
    pose proof (rPlus_trans_star hs1 hs2) as hplus.
    split; [exact (rPlus_to_star hplus) | intros _; exact hplus].
Qed.

(* Fast 2-bit constructors for P, Q3, AAB, AAAAB, AABB *)
Definition q3Code : N := 149.
Definition aaaabCode : N := 597.
Definition prependOneP (q : N) : N := mul4Add1 (mul4Add2 (mul4Add2 q)).
Definition prependOneQ3 (q : N) : N := mul4Add1 (mul4Add1 (mul4Add1 (mul4Add2 q))).
Definition prependAAB (q : N) : N := mul4Add1 (mul4Add1 (mul4Add2 q)).
Definition prependAAAAB (q : N) : N := mul4Add1 (mul4Add1 (mul4Add1 (mul4Add1 (mul4Add2 q)))).

Lemma decBits_prependOneP (q : N) : decBits (prependOneP q) = blkBitsL S_P ++ decBits q.
Proof. unfold prependOneP, blkBitsL; rewrite !decBits_mul4Add1, !decBits_mul4Add2; cbn [bitsARn bitsA bitsB app]; reflexivity. Qed.

Lemma decBits_prependOneQ3 (q : N) : decBits (prependOneQ3 q) = blkBitsL S_Q3 ++ decBits q.
Proof. unfold prependOneQ3, blkBitsL; rewrite !decBits_mul4Add1, !decBits_mul4Add2; cbn [bitsARn bitsA bitsB app]; reflexivity. Qed.

Lemma decBits_prependAAB (q : N) : decBits (prependAAB q) = bitsA ++ bitsA ++ bitsB ++ decBits q.
Proof. unfold prependAAB; rewrite !decBits_mul4Add1, !decBits_mul4Add2; reflexivity. Qed.

Lemma decBits_prependAAAAB (q : N) : decBits (prependAAAAB q) = bitsARn 4 ++ bitsB ++ decBits q.
Proof. unfold prependAAAAB; rewrite !decBits_mul4Add1, !decBits_mul4Add2; cbn [bitsARn bitsA bitsB app]; reflexivity. Qed.

Lemma decBits_aaaabCode : decBits aaaabCode = bitsARn 4 ++ bitsB.
Proof. reflexivity. Qed.

Fixpoint prependPNat (k : nat) (w : N) : N :=
  match k with
  | 0%nat => w
  | S k' => prependOneP (prependPNat k' w)
  end.

Definition prependP (k w : N) : N := prependPNat (N.to_nat k) w.

Lemma decBits_prependP (k w : N) :
  decBits (prependP k w) = powBitsN (blkBitsL S_P) k ++ decBits w.
Proof.
  unfold prependP, powBitsN; induction (N.to_nat k) as [|m ih]; [reflexivity |].
  cbn [prependPNat powBits]; rewrite decBits_prependOneP, ih, app_assoc; reflexivity.
Qed.

Fixpoint prependQ3Nat (k : nat) (w : N) : N :=
  match k with
  | 0%nat => w
  | S k' => prependOneQ3 (prependQ3Nat k' w)
  end.

Definition prependQ3 (k w : N) : N := prependQ3Nat (N.to_nat k) w.

Lemma decBits_prependQ3 (k w : N) :
  decBits (prependQ3 k w) = powBitsN (blkBitsL S_Q3) k ++ decBits w.
Proof.
  unfold prependQ3, powBitsN; induction (N.to_nat k) as [|m ih]; [reflexivity |].
  cbn [prependQ3Nat powBits]; rewrite decBits_prependOneQ3, ih, app_assoc; reflexivity.
Qed.

Fixpoint splitAtSym (k : SymKind) (v : bool) (l : list LTok) : option (list LTok * list LTok) :=
  match l with
  | [] => None
  | L_sym k' v' :: xs =>
      if symKind_eqb k k' && Bool.eqb v v' then Some ([], xs) else None
  | x :: xs =>
      match splitAtSym k v xs with
      | Some (a, b) => Some (x :: a, b)
      | None => None
      end
  end.

Lemma splitAtSym_spec (n0 n1 : N) {k : SymKind} {v : bool} {l a b : list LTok}
  (h : splitAtSym k v l = Some (a, b)) :
  evalL n0 n1 l = evalL n0 n1 a ++ powBitsN (blkBitsL k) (if v then n1 else n0) ++ evalL n0 n1 b.
Proof.
  revert a b h; induction l as [|x xs ih]; intros a b h; [discriminate |].
  destruct x as [| |ka| | |k' v']; cbn [splitAtSym] in h;
    try (destruct (splitAtSym k v xs) as [[a1 b1]|] eqn:hs; try discriminate;
         inversion h; subst a b; cbn [evalL app]; rewrite (ih _ _ eq_refl); repeat rewrite <- app_assoc; reflexivity).
  destruct (symKind_eqb k k' && Bool.eqb v v') eqn:heq; [| discriminate].
  apply Bool.andb_true_iff in heq; destruct heq as [hk hv].
  apply symKind_eqb_eq in hk; apply Bool.eqb_prop in hv; subst k' v'.
  inversion h; subst a b; reflexivity.
Qed.

Fixpoint prependBlksLTokNat (bt : bool) (k : nat) (xs : list LTok) : list LTok :=
  match k with
  | 0%nat => xs
  | S k' => appendLTok (blkLTok (blkKind bt)) (prependBlksLTokNat bt k' xs)
  end.

Definition prependBlksLTok (bt : bool) (k : N) (xs : list LTok) : list LTok :=
  prependBlksLTokNat bt (N.to_nat k) xs.

Lemma evalL_prependBlksLTok (n0 n1 : N) (bt : bool) (k : N) (xs : list LTok) :
  evalL n0 n1 (prependBlksLTok bt k xs) = powBitsN (blkBitsL (blkKind bt)) k ++ evalL n0 n1 xs.
Proof.
  unfold prependBlksLTok, powBitsN; induction (N.to_nat k) as [|m ih]; [reflexivity |].
  cbn [prependBlksLTokNat powBits]; rewrite evalL_appendLTok, evalL_blkLTok, ih, app_assoc; reflexivity.
Qed.

(* The three kinds of rule have the same shape: a positive symbolic
   run ending in literals separated by powers of one or two variables. *)
Inductive Pattern :=
| Lit (last : N)
| Power (pre : N) (k : SymKind) (second : bool) (rest : Pattern).

Fixpoint expand (x y : N) (e : Pattern) : list bool :=
  match e with
  | Lit n => decBits n
  | Power a k b p =>
    decBits a ++ powBitsN (blkBitsL k) (if b then y else x) ++ expand x y p
  end.

Definition literal w n :=
  match encLTok w with Some m => m =? n | None => false end.

Fixpoint fits (e : Pattern) w : bool :=
  match e with
  | Lit n => literal w n
  | Power a k b p =>
    match splitAtSym k b w with
    | Some (u,v) => literal u a && fits p v
    | None => false end
  end.

Lemma literal_ok x y w n : literal w n = true -> evalL x y w = decBits n.
Proof.
  unfold literal. destruct (encLTok w) eqn:E; [|discriminate].
  intro H. apply N.eqb_eq in H; subst. now apply encLTok_evalL.
Qed.

Lemma fits_ok x y e w : fits e w = true -> evalL x y w = expand x y e.
Proof.
  revert w. induction e as [n|a k b p IH]; intro w; cbn [fits expand].
  - apply literal_ok.
  - destruct (splitAtSym k b w) as [[u v]|] eqn:E; [|discriminate].
    intro H. apply Bool.andb_true_iff in H as [U V].
    now rewrite (splitAtSym_spec x y E), (literal_ok x y _ _ U), (IH _ V).
Qed.

Definition play keep total w e need add peel extra :=
  match runSymSeq keep total (L_b1::L_C::w) with
  | Some (L_b1::L_C::v, f, p) =>
      negb (Nat.eqb total 0) && (f.(aff_need) =? need) &&
      (f.(aff_add)+extra =? add) && (p =? peel) && fits e v
  | _ => false end.

Definition hub u : StateX := (M_L LM_B, true :: bitsC ++ u, []).

Lemma play_ok {keep total w e need add peel extra}
    (H : play keep total w e need add peel extra = true) x y
    (X : need <= x) (Y : peel <= y) :
  RPlus (hub (evalL x y w)) (hub (expand (x-need+(add-extra)) (y-peel) e)) /\
  extra <= add.
Proof.
  unfold play in H.
  destruct (runSymSeq _ _ _) as [[[v f] p]|] eqn:E; [|discriminate].
  destruct v as [|[| | | | | ] [|[| | | | | ] v]]; try discriminate.
  rewrite !Bool.andb_true_iff, Bool.negb_true_iff, Nat.eqb_neq, !N.eqb_eq in H.
  destruct H as [[[[T <-] <-] <-] H].
  rewrite N.add_sub. split; [|lia].
  rewrite <- (fits_ok _ _ _ _ H). exact (proj2 (runSymSeq_sound E x y X Y) T).
Qed.

Record Rule1Blk := mkR1 {
  r1_bt : bool;
  r1_midCode : N;
  r1_kr : N;
  r1_tlCode : N;
  r1_outRestCode : N;
  r1_need0 : N;
  r1_add0 : N
}.

Definition skInput b m k t := L_sym S_P false ::
  appendLTok (decLTok m) (prependBlksLTok b k (decLTok t)).

Definition check1Blk (r : Rule1Blk) a b n :=
  let form := Power (prependAs 2 (mul4Add3 (prependQ3 a 0))) S_Q3 false
                    (Lit (prependQ3 b r.(r1_outRestCode))) in
  play n n (skInput r.(r1_bt) r.(r1_midCode) r.(r1_kr) r.(r1_tlCode)) form
    r.(r1_need0) r.(r1_add0) 0 (a+b).

Lemma check1Blk_sound
  {r : Rule1Blk} {preQ postQ : N} {steps : nat}
  (h : check1Blk r preQ postQ steps = true) :
  forall M : N, r.(r1_need0) <= M ->
    RPlus (M_L LM_B, true :: bitsC ++ powBitsN (blkBitsL S_P) M ++ decBits r.(r1_midCode) ++
                     powBitsN (blkBitsL (blkKind r.(r1_bt))) r.(r1_kr) ++ decBits r.(r1_tlCode), [])
          (M_L LM_B, true :: bitsC ++ bitsARn 3 ++ bitsC ++
                     powBitsN (blkBitsL S_Q3) (M - r.(r1_need0) + r.(r1_add0)) ++ decBits r.(r1_outRestCode), []).
Proof.
  intros M X. unfold check1Blk in h.
  destruct (play_ok h M 0 X (N.le_refl 0)) as [E B].
  cbn [skInput evalL expand] in E.
  rewrite evalL_appendLTok, evalL_prependBlksLTok, !evalL_decLTok,
    decBits_prependAs, decBits_mul4Add3, !decBits_prependQ3, decBits_zero, app_nil_r in E.
  replace (M-r.(r1_need0)+r.(r1_add0)) with
    (preQ+(M-r.(r1_need0)+(r.(r1_add0)-(preQ+postQ)))+postQ) by lia.
  rewrite !powBitsN_add in E. rewrite !powBitsN_add. repeat rewrite <- app_assoc in *. exact E.
Qed.

Definition pairs (par var : bool) t :=
  (if par then [L_A 2; L_B] else []) ++ L_sym S_Q3_2 var :: t.

Lemma eval_pairs x y p b t :
  evalL x y (pairs p b t) =
    powBitsN (blkBitsL S_Q3) (2*(if b then y else x) + if p then 1 else 0) ++ evalL x y t.
Proof.
  destruct p; cbn [pairs app evalL]; rewrite powBitsN_Q32_L_eq.
  - rewrite powBitsN_succ; cbn [blkBitsL]; repeat rewrite <- app_assoc; reflexivity.
  - now rewrite N.add_0_r.
Qed.

Record RulePF := mkRPF {
  rpf_restCode : N;
  rpf_par : bool;
  rpf_bt : bool;
  rpf_mdCode : N;
  rpf_pc : N;
  rpf_need0 : N;
  rpf_addK : N;
  rpf_t1Code : N
}.

Definition pfInput p t := L_A 2 :: L_C :: pairs p false (decLTok t).

Definition checkPF (r : RulePF) a b n :=
  let bt := r.(rpf_bt) in
  let before := prependP r.(rpf_pc) (prependCode r.(rpf_mdCode) (prependBlks bt a 0)) in
  let form := Power before (blkKind bt) false (Lit (prependBlks bt b r.(rpf_t1Code))) in
  isABCode r.(rpf_mdCode) &&
  play O n (pfInput r.(rpf_par) r.(rpf_restCode)) form r.(rpf_need0) r.(rpf_addK) 0 (a+b).

Lemma checkPF_sound
  {r : RulePF} {preB postB : N} {steps : nat}
  (h : checkPF r preB postB steps = true) :
  (exists mdAB : list ABWord, decBits r.(rpf_mdCode) = evalABL mdAB) /\
  forall Nv : N, r.(rpf_need0) <= Nv ->
    RPlus (M_L LM_B, true :: bitsC ++ bitsARn 3 ++ bitsC ++
                     powBitsN (blkBitsL S_Q3) (2 * Nv + if r.(rpf_par) then 1 else 0) ++ decBits r.(rpf_restCode), [])
          (M_L LM_B, true :: bitsC ++ powBitsN (blkBitsL S_P) r.(rpf_pc) ++ decBits r.(rpf_mdCode) ++
                     powBitsN (blkBitsL (blkKind r.(rpf_bt))) (Nv - r.(rpf_need0) + r.(rpf_addK)) ++ decBits r.(rpf_t1Code), []).
Proof.
  unfold checkPF in h. apply Bool.andb_true_iff in h as [A H].
  split; [exists (decAB r.(rpf_mdCode)); symmetry; now apply evalABL_decAB|].
  intros x X. destruct (play_ok H x 0 X (N.le_refl 0)) as [E B].
  cbn [pfInput evalL expand] in E.
  rewrite eval_pairs, evalL_decLTok, decBits_prependP, (decBits_prependCode_ab _ _ A),
    (evalABL_decAB _ A), !decBits_prependBlks, decBits_zero, app_nil_r in E.
  replace (x-r.(rpf_need0)+r.(rpf_addK)) with
    (preB+(x-r.(rpf_need0)+(r.(rpf_addK)-(preB+postB)))+postB) by lia.
  rewrite !powBitsN_add in E. rewrite !powBitsN_add. repeat rewrite <- app_assoc in *. exact E.
Qed.

Record Rule2Blk := mkR2 {
  r2_x2 : bool;
  r2_kr : N;
  r2_tlCode : N;
  r2_isKind2 : bool;
  r2_bt : bool;
  r2_mdCode : N;
  r2_pc : N;
  r2_need0 : N;
  r2_add0 : N;
  r2_need1 : N;
  r2_addK : N;
  r2_t1Code : N
}.

Definition twoInput p k t := L_sym S_P false :: L_A 1 :: L_B ::
  pairs p true (L_A 3 :: L_B :: prependBlksLTok true k (decLTok t)).

Definition check2Blk (r : Rule2Blk) a b c d n m :=
  let bt := r.(r2_bt) in
  let tail := Lit (prependBlks bt d r.(r2_t1Code)) in
  let blocks := prependBlks bt c 0 in
  let form := if r.(r2_isKind2) then
    Power (prependP r.(r2_pc) (prependAAB (prependQ3 a 0))) S_Q3 false
      (Power (prependQ3 b (prependAAAAB blocks)) S_W5 true tail)
  else
    Power (prependP a 0) S_P false
      (Power (prependP b (prependCode r.(r2_mdCode) blocks)) (blkKind bt) true tail) in
  (if r.(r2_isKind2) then bt else isABCode r.(r2_mdCode)) &&
  (c+d =? r.(r2_addK)) &&
  play n (n+m)%nat (twoInput r.(r2_x2) r.(r2_kr) r.(r2_tlCode)) form
    r.(r2_need0) r.(r2_add0) r.(r2_need1) (a+b).

Definition tailTape (prefAB : list ABWord) (M : N) (bt : bool) (K tl : N) : StateX :=
  (M_L LM_B, true :: bitsC ++ powBitsN (blkBitsL S_P) M ++ evalABL prefAB ++
             powBitsN (blkBitsL (blkKind bt)) K ++ decBits tl, []).

Definition nk3MidAB (X : N) : list ABWord :=
  [AB_A; AB_A; AB_B] ++ powListN (blkAB S_Q3) X ++ [AB_A; AB_A; AB_A; AB_A; AB_B].

Lemma evalABL_nk3MidAB (X : N) :
  evalABL (nk3MidAB X) = bitsA ++ bitsA ++ bitsB ++ powBitsN (blkBitsL S_Q3) X ++ bitsARn 4 ++ bitsB.
Proof.
  unfold nk3MidAB; rewrite !evalABL_append, evalABL_powListN.
  cbn [evalABL bitsARn bitsA bitsB app]; repeat rewrite <- app_assoc; reflexivity.
Qed.

Lemma check2Blk_sound
  {r : Rule2Blk} {c1 c2 c3 c4 : N} {steps1 steps2 : nat}
  (h : check2Blk r c1 c2 c3 c4 steps1 steps2 = true) :
  (r.(r2_isKind2) = false -> exists mdAB : list ABWord, decBits r.(r2_mdCode) = evalABL mdAB) /\
  (r.(r2_isKind2) = true -> r.(r2_bt) = true) /\
  forall M Nv : N, r.(r2_need0) <= M -> r.(r2_need1) <= Nv ->
    let s := tailTape (nk3MidAB (2*Nv + if r.(r2_x2) then 1 else 0)) M true r.(r2_kr) r.(r2_tlCode) in
    let x := M - r.(r2_need0) + r.(r2_add0) in
    let k := Nv - r.(r2_need1) + r.(r2_addK) in
    RPlus s (if r.(r2_isKind2)
             then tailTape (nk3MidAB x) r.(r2_pc) true k r.(r2_t1Code)
             else hub (powBitsN (blkBitsL S_P) x ++ decBits r.(r2_mdCode) ++
                       powBitsN (blkBitsL (blkKind r.(r2_bt))) k ++ decBits r.(r2_t1Code))).
Proof.
  unfold check2Blk in h. rewrite !Bool.andb_true_iff, N.eqb_eq in h.
  destruct h as [[A K] H]. split.
  { intro F. rewrite F in A. eexists; symmetry; now apply evalABL_decAB. }
  split; [intro F; now rewrite F in A|].
  intros x y X Y. cbn zeta. unfold tailTape, hub. rewrite !evalABL_nk3MidAB.
  destruct (play_ok H x y X Y) as [E B].
  cbn [twoInput evalL] in E.
  rewrite eval_pairs in E. cbn [evalL] in E.
  rewrite evalL_prependBlksLTok, evalL_decLTok in E.
  replace (x-r.(r2_need0)+r.(r2_add0)) with
    (c1+(x-r.(r2_need0)+(r.(r2_add0)-(c1+c2)))+c2) by lia.
  replace (y-r.(r2_need1)+r.(r2_addK)) with (c3+(y-r.(r2_need1))+c4) by lia.
  destruct r.(r2_isKind2); cbn [expand] in E.
  - rewrite A, decBits_prependP, decBits_prependAAB, !decBits_prependQ3,
      decBits_prependAAAAB, !decBits_prependBlks, decBits_zero, app_nil_r in E.
    rewrite !powBitsN_add in E. rewrite !powBitsN_add. repeat rewrite <- app_assoc in *. exact E.
  - rewrite !decBits_prependP, (decBits_prependCode_ab _ _ A),
      (evalABL_decAB _ A), !decBits_prependBlks, decBits_zero, !app_nil_r in E.
    rewrite !powBitsN_add in E. rewrite !powBitsN_add. repeat rewrite <- app_assoc in *. exact E.
Qed.

Local Opaque atN
  check1Blk checkPF check2Blk symRunLoop symSweepR symSweepL runSymSeq.

Ltac fast_lia :=
  repeat match goal with
  | x := _ |- _ => clearbody x
  end;
  repeat match goal with
  | H : ?T |- _ =>
      lazymatch T with
      | (_ <= _)%N => fail
      | (_ < _)%N => fail
      | (_ <= _)%nat => fail
      | (_ < _)%nat => fail
      | @eq N _ _ => fail
      | @eq nat _ _ => fail
      | not (@eq N _ _) => fail
      | not (@eq nat _ _) => fail
      | False => fail
      | _ => clear H
      end
  end;
  lia.

Ltac split_andb :=
  repeat match goal with
  | H : andb _ _ = true |- _ => apply Bool.andb_true_iff in H; destruct H
  end;
  repeat match goal with
  | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
  | H : N.leb _ _ = true |- _ => apply N.leb_le in H
  | H : N.ltb _ _ = true |- _ => apply N.ltb_lt in H
  | H : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in H
  end.

Lemma div2_decomp (x : N) :
  2 * (x / 2) + (if N.eqb (x mod 2) 1 then 1 else 0) = x.
Proof.
  pose proof (N.div_mod x 2 ltac:(lia)) as hdm.
  pose proof (N.mod_lt x 2 ltac:(lia)) as hlt.
  destruct (N.eqb (x mod 2) 1) eqn:heq;
    [apply N.eqb_eq in heq | apply N.eqb_neq in heq]; lia.
Qed.

(* ========================================================================= *)
(* Section 5: Tail Engine — borrowStep, waySeg, wayHops, TC & Drain         *)
(* ========================================================================= *)

(* Look for a sufficient number of blocks to lend to the concrete suffix.
   The returned affine map records the amount borrowed and the amount repaid. *)
Fixpoint borrowStep b t k fuel :=
  match fuel with
  | O => None
  | S f => match directSuffix (prependBlks b k t) with
    | Some w => let '(a,u) := stripBlks b fuel_32 0 w in Some (mkAff k a,u)
    | None => borrowStep b t (k+1) f
    end
  end.

Lemma borrowStep_sound {b t k f g u} (h : borrowStep b t k f = Some (g,u))
    pref M K : g.(aff_need) <= K ->
    RPlus (tailTape pref M b K t) (tailTape pref (M+1) b (K-g.(aff_need)+g.(aff_add)) u).
Proof.
  revert k h; induction f as [|f ih]; intros k h; [discriminate|].
  cbn [borrowStep] in h.
  destruct (directSuffix (prependBlks b k t)) as [w|] eqn:hw; [|exact (ih _ h)].
  pose proof (stripBlks_sound b fuel_32 0 w) as hs; cbn zeta in hs.
  destruct (stripBlks b fuel_32 0 w) as [a v].
  inversion h; subst g v; cbn [aff_need aff_add]; intro hk.
  destruct hs as [hs _]; cbn [fst snd] in hs; rewrite N.sub_0_r in hs.
  pose proof (directSuffix_valid _ _ hw
    (powListN (blkAB S_P) M ++ pref ++ powListN (blkAB (blkKind b)) (K-k))) as step.
  rewrite !evalABL_append, !evalABL_powListN, decBits_prependBlks, hs in step.
  unfold tailTape; rewrite powBitsN_succ, powBitsN_add.
  replace K with (K-k+k) at 1 by lia; rewrite powBitsN_add.
  repeat rewrite <- app_assoc in *; exact step.
Qed.

(* Compose the effects while checking the path; no trace of borrow hints. *)
Fixpoint waySeg b n t : option (N * Aff) :=
  match n with
  | O => Some (t,affId)
  | S n' =>
      match borrowStep b t 0 8 with
      | Some (g,v) =>
          match waySeg b n' v with
          | Some (u,h) => Some (u,affComp g h)
          | None => None end
      | None => None end
  end.

Lemma waySeg_sound {b n t u a} (e : waySeg b n t = Some (u,a))
    pref M K (hk : a.(aff_need) <= K) :
  let s := tailTape pref M b K t in
  let s' := tailTape pref (M+N.of_nat n) b (K-a.(aff_need)+a.(aff_add)) u in
  RStar s s' /\ (0 < N.of_nat n -> RPlus s s').
Proof.
  revert t a M K e hk; induction n as [|n ih]; intros t a M K e hk.
  - inversion e; subst; cbn [affId aff_need aff_add N.of_nat].
    rewrite N.sub_0_r, !N.add_0_r; split; [apply rStar_refl|lia].
  - cbn [waySeg] in e.
    destruct (borrowStep b t 0 8) as [[g v]|] eqn:h; [|discriminate].
    destruct (waySeg b n v) as [[w r]|] eqn:d; [|discriminate].
    inversion e; subst a w.
    destruct (affComp_spec g r K hk) as [h1 [h2 E]].
    pose proof (rPlus_trans_star (borrowStep_sound h pref M K h1)
      (proj1 (ih _ _ (M+1) _ d h2))) as hp.
    rewrite E in hp; replace (M+1+N.of_nat n) with (M+N.of_nat (S n)) in hp by lia.
    split; [exact (rPlus_to_star hp) | intros _; exact hp].
Qed.

Lemma checkWaySeg_sound {b t u a} (n : N) (pos : 0 < n)
    (e : waySeg b (N.to_nat n) t = Some (u,a)) pref M K (hk : a.(aff_need) <= K) :
    RPlus (tailTape pref M b K t) (tailTape pref (M+n) b (K-a.(aff_need)+a.(aff_add)) u).
Proof.
  pose proof (proj2 (waySeg_sound e pref M K hk)) as h.
  rewrite N2Nat.id in h; apply h; exact pos.
Qed.

Record WayEntry := mkWay {
  we_bt : bool;
  we_tl : N;
  we_isAnc : bool;
  we_tcId : N;
  we_nextWid : N;
  we_steps : N;
  we_need : N;
  we_add : N
}.

Definition ValidWayEntry (wayTbl : tab WayEntry) (numWays wid : N) : Prop :=
  let w := atN wayTbl wid in
  let w' := atN wayTbl w.(we_nextWid) in
  w.(we_nextWid) < numWays /\
  w'.(we_bt) = w.(we_bt) /\
  0 < w.(we_steps) /\
  forall (prefAB : list ABWord) (M K : N), w.(we_need) <= K ->
    RPlus (tailTape prefAB M w.(we_bt) K w.(we_tl))
          (tailTape prefAB (M + w.(we_steps)) w.(we_bt) (K - w.(we_need) + w.(we_add)) w'.(we_tl)).

Definition ValidWayTbl (wayTbl : tab WayEntry) (numWays : N) : Prop :=
  forall wid : N, wid < numWays -> ValidWayEntry wayTbl numWays wid.

Definition checkWayEntry (wayTbl : tab WayEntry) (numWays wid : N) : bool :=
  let w := atN wayTbl wid in
  let w' := atN wayTbl w.(we_nextWid) in
  (w.(we_nextWid) <? numWays) && Bool.eqb w'.(we_bt) w.(we_bt) &&
  (0 <? w.(we_steps)) &&
  match waySeg w.(we_bt) (N.to_nat w.(we_steps)) w.(we_tl) with
  | Some (u,g) =>
      N.eqb u w'.(we_tl) && N.eqb g.(aff_need) w.(we_need) && N.eqb g.(aff_add) w.(we_add)
  | None => false end.

Lemma checkWayEntry_sound {wayTbl numWays wid}
  (h : checkWayEntry wayTbl numWays wid = true) : ValidWayEntry wayTbl numWays wid.
Proof.
  unfold checkWayEntry, ValidWayEntry in *.
  set (w := atN wayTbl wid) in *.
  set (w' := atN wayTbl w.(we_nextWid)) in *.
  apply Bool.andb_true_iff in h as [h e].
  destruct (waySeg w.(we_bt) (N.to_nat w.(we_steps)) w.(we_tl)) as [[u g]|] eqn:d; [|discriminate].
  split_andb.
  repeat split; try assumption.
  intros pref M K hk.
  pose proof (checkWaySeg_sound _ ltac:(eassumption) d pref M K ltac:(lia)) as hp.
  replace (K-w.(we_need)+w.(we_add)) with (K-g.(aff_need)+g.(aff_add)) by lia.
  replace w'.(we_tl) with u by lia; exact hp.
Qed.

Fixpoint wayHopsAux (tbl : tab WayEntry) (n : nat) (i : N) : N * N * Aff :=
  match n with
  | O => (i,0,affId)
  | S n' =>
    let w := atN tbl i in
    let '(j,m,g) := wayHopsAux tbl n' w.(we_nextWid) in
    (j, w.(we_steps)+m, affComp (mkAff w.(we_need) w.(we_add)) g)
  end.

Definition wayHops (wayTbl : tab WayEntry) (h wid : N) :=
  wayHopsAux wayTbl (N.to_nat h) wid.

Lemma wayHops_sound {wayTbl : tab WayEntry} {numWays : N} (hV : ValidWayTbl wayTbl numWays)
  {h wid : N} (hw : wid < numWays) :
  let res := wayHops wayTbl h wid in
  forall (prefAB : list ABWord) (M K : N), (snd res).(aff_need) <= K ->
    RStar (tailTape prefAB M (atN wayTbl wid).(we_bt) K (atN wayTbl wid).(we_tl))
          (tailTape prefAB (M + snd (fst res)) (atN wayTbl wid).(we_bt)
            (K - (snd res).(aff_need) + (snd res).(aff_add)) (atN wayTbl (fst (fst res))).(we_tl)).
Proof.
  unfold wayHops. revert wid hw. induction (N.to_nat h) as [|n ih]; intros wid hw.
  - cbn [wayHopsAux fst snd affId aff_need aff_add].
    intros pref M K _. rewrite N.sub_0_r, !N.add_0_r; apply rStar_refl.
  - cbn [wayHopsAux]. set (w := atN wayTbl wid).
    destruct (hV wid hw) as [hn [hb [_ step]]]; fold w in hn, hb, step.
    specialize (ih _ hn).
    destruct (wayHopsAux wayTbl n w.(we_nextWid)) as [[j m] g].
    cbn [fst snd] in ih |- *. rename ih into run.
    intros pref M K hk.
    destruct (affComp_spec _ _ _ hk) as [h1 [h2 E]].
    specialize (run pref (M+w.(we_steps)) _ h2).
    rewrite hb, E, <- N.add_assoc in run.
    exact (rPlus_to_star (rPlus_trans_star (step pref M K h1) run)).
Qed.

Record TCEntry := mkTC {
  tc_bt : bool;
  tc_ancWid : N;
  tc_perHops : N;
  tc_per : N;
  tc_decK : N;
  tc_minK : N;
  tc_exitBase : N;
  tc_nk3Base : N
}.

Definition checkTC (wayTbl : tab WayEntry) (numWays : N) (tc : TCEntry) : bool :=
  let res := wayHops wayTbl tc.(tc_perHops) tc.(tc_ancWid) in
  N.ltb tc.(tc_ancWid) numWays &&
  N.ltb 0 tc.(tc_decK) &&
  Bool.eqb (atN wayTbl tc.(tc_ancWid)).(we_bt) tc.(tc_bt) &&
  N.eqb (fst (fst res)) tc.(tc_ancWid) &&
  N.eqb (snd (fst res)) tc.(tc_per) &&
  N.eqb (snd res).(aff_need) ((snd res).(aff_add) + tc.(tc_decK)) &&
  N.leb (snd res).(aff_need) (tc.(tc_minK) + tc.(tc_decK)) &&
  N.leb (12 * tc.(tc_decK)) tc.(tc_per).

Record TCExitEntry := mkTCEx {
  tce_hops : N;
  tce_steps : N;
  tce_kr : N;
  tce_exitWid : N
}.

Definition checkTCExit (wayTbl : tab WayEntry) (tc : TCEntry) (ex : TCExitEntry) (r : N) : bool :=
  let res := wayHops wayTbl ex.(tce_hops) tc.(tc_ancWid) in
  let K0 := tc.(tc_minK) + r in
  N.eqb (fst (fst res)) ex.(tce_exitWid) &&
  N.eqb (snd (fst res)) ex.(tce_steps) &&
  N.leb (snd res).(aff_need) K0 &&
  N.eqb (K0 - (snd res).(aff_need) + (snd res).(aff_add)) ex.(tce_kr).

Fixpoint walk (ways : tab WayEntry) (fuel : nat) (wid st K : N) : option (N * N * N) :=
  match fuel with
  | 0%nat => None
  | S f =>
      let w := atN ways wid in
      if K <? w.(we_need) then Some (wid, st, K)
      else walk ways f w.(we_nextWid) (st + w.(we_steps)) (K - w.(we_need) + w.(we_add))
  end.

Lemma walk_sound {ways n} (hV : ValidWayTbl ways n)
  {fuel wid st0 k dst st ko} (hw : wid < n)
  (h : walk ways fuel wid st0 k = Some (dst, st, ko)) :
  forall pref M, RStar (tailTape pref (M + st0) (atN ways wid).(we_bt) k (atN ways wid).(we_tl))
    (tailTape pref (M + st) (atN ways wid).(we_bt) ko (atN ways dst).(we_tl)).
Proof.
  revert wid st0 k hw h; induction fuel as [|f ih]; intros wid st0 k hw h; [discriminate |].
  cbn [walk] in h. set (w := atN ways wid) in *.
  destruct (k <? w.(we_need)) eqn:stop.
  - inversion h; subst; intros; apply rStar_refl.
  - apply N.ltb_ge in stop. destruct (hV wid hw) as [hn [hb [_ step]]].
    fold w in hn, hb, step. intros pref M.
    specialize (ih _ _ _ hn h pref M). rewrite hb, N.add_assoc in ih.
    exact (rPlus_to_star (rPlus_trans_star (step pref _ k stop) ih)).
Qed.

(* ========================================================================= *)
(* Section 6: Global Invariant (`InInv`), Graph Closure, Stage A & `nonhalt` *)
(* ========================================================================= *)

Definition mkNK3MidCode (X : N) : N :=
  prependAAB (prependQ3 X aaaabCode).

Lemma decBits_mkNK3MidCode (X : N) :
  decBits (mkNK3MidCode X) = evalABL (nk3MidAB X).
Proof.
  unfold mkNK3MidCode; rewrite decBits_prependAAB, decBits_prependQ3, decBits_aaaabCode, evalABL_nk3MidAB.
  repeat rewrite <- app_assoc; reflexivity.
Qed.

Record SKEntry := mkSK {
  ske_rule : Rule1Blk;
  ske_pfEvenIdx : N;
  ske_pfOddIdx : N
}.

Record PFEntry := mkPF {
  pfe_rule : RulePF;
  pfe_t1Wid : N;
  pfe_wayHopsCnt : N;
  pfe_dstTcId : N;
  pfe_isNK3 : bool;
  pfe_nk3X : N;
  pfe_dstMidId : N
}.

Record Rule2Entry := mkR2E {
  r2e_rule : Rule2Blk;
  r2e_t1Wid : N;
  r2e_wayHopsCnt : N;
  r2e_dstTcId : N;
  r2e_dstMidId : N
}.

Record ProofTables := mkPT {
  pt_numWays : N;
  pt_numMids : N;
  pt_numSK : N;
  pt_numPF : N;
  pt_numFmd : N;
  pt_wayTbl : tab WayEntry;
  pt_tcTbl : tab TCEntry;
  pt_tcExitTbl : tab TCExitEntry;
  pt_midTbl : tab N;
  pt_midTCBits : tab bool;
  pt_skTbl : tab SKEntry;
  pt_skIdx : tab N;
  pt_pfTbl : tab PFEntry;
  pt_fmdTbl : tab Rule2Entry;
  pt_fmdIdx : tab N;
  pt_nk3ATbl : tab Rule2Entry
}.

Definition invB : N := 4500.
Definition xMin : N := 728.

Definition hasMidTC (td : ProofTables) (midId tcId : N) : bool :=
  N.ltb midId td.(pt_numMids) && N.ltb tcId 6 &&
  atN td.(pt_midTCBits) (8 * midId + tcId).

(* X is bounded below, not tabulated. xMin is only the point at which
   we switch from checking each value to checking its parity. *)
Definition hasNK3 (tcId X : N) : bool :=
  (N.eqb tcId 1 || N.eqb tcId 4) && N.leb (if N.eqb tcId 1 then 3 else 12) X.

Lemma hasNK3_tc i x : hasNK3 i x = true -> i = 1 \/ i = 4.
Proof. unfold hasNK3. rewrite Bool.andb_true_iff, Bool.orb_true_iff, !N.eqb_eq. tauto. Qed.

Lemma hasNK3_mono i x y : hasNK3 i x = true -> x <= y -> hasNK3 i y = true.
Proof. unfold hasNK3. rewrite !Bool.andb_true_iff, !N.leb_le. intros [H L] E; split; [exact H|lia]. Qed.

Definition ValidSKEntry (e : SKEntry) : Prop :=
  exists preQ postQ steps, check1Blk e.(ske_rule) preQ postQ steps = true.

Definition ValidPFEntry (e : PFEntry) : Prop :=
  exists preB postB steps, checkPF e.(pfe_rule) preB postB steps = true.

Definition ValidRule2Entry (e : Rule2Entry) : Prop :=
  exists c1 c2 c3 c4 steps1 steps2, check2Blk e.(r2e_rule) c1 c2 c3 c4 steps1 steps2 = true.

Record ValidTables (td : ProofTables) : Prop := mkVT {
  vt_way : ValidWayTbl td.(pt_wayTbl) td.(pt_numWays);
  vt_tc : forall i : N, i < 6 -> checkTC td.(pt_wayTbl) td.(pt_numWays) (atN td.(pt_tcTbl) i) = true;
  vt_tcExit : forall i : N, i < 6 -> forall r : N, r < (atN td.(pt_tcTbl) i).(tc_decK) ->
    checkTCExit td.(pt_wayTbl) (atN td.(pt_tcTbl) i)
      (atN td.(pt_tcExitTbl) ((atN td.(pt_tcTbl) i).(tc_exitBase) + r)) r = true;
  vt_mid : forall i : N, i < td.(pt_numMids) -> isABCode (atN td.(pt_midTbl) i) = true;
  vt_sk : forall i : N, i < td.(pt_numSK) -> ValidSKEntry (atN td.(pt_skTbl) i);
  vt_pf : forall i : N, i < td.(pt_numPF) -> ValidPFEntry (atN td.(pt_pfTbl) i);
  vt_fmd : forall i : N, i < td.(pt_numFmd) -> ValidRule2Entry (atN td.(pt_fmdTbl) i);
  vt_nk3A : forall i : N, i < 100 -> ValidRule2Entry (atN td.(pt_nk3ATbl) i)
}.
Arguments vt_way {td} _.
Arguments vt_tc {td} _.
Arguments vt_tcExit {td} _.
Arguments vt_mid {td} _.
Arguments vt_sk {td} _.
Arguments vt_pf {td} _.
Arguments vt_fmd {td} _.
Arguments vt_nk3A {td} _.

Fixpoint checkAllFuel (p : N -> bool) (lo : N) (c : nat) : bool :=
  match c with
  | 0%nat => true
  | S c' => p lo && checkAllFuel p (lo + 1) c'
  end.

Lemma checkAllFuel_sound {p : N -> bool} {lo : N} {c : nat} (h : checkAllFuel p lo c = true) :
  forall i : N, lo <= i -> i < lo + N.of_nat c -> p i = true.
Proof.
  revert lo h; induction c as [|c ih]; intros lo h i h1 h2; [lia |].
  cbn [checkAllFuel] in h; apply Bool.andb_true_iff in h; destruct h as [h0 hr].
  destruct (N.eq_dec i lo) as [-> | hne]; [exact h0 | apply (ih (lo + 1) hr i); lia].
Qed.

Definition checkAllN (p : N -> bool) (lo cnt : N) : bool :=
  checkAllFuel p lo (N.to_nat cnt).

Lemma checkAllN_sound {p : N -> bool} {lo cnt : N} (h : checkAllN p lo cnt = true) :
  forall i : N, lo <= i -> i < lo + cnt -> p i = true.
Proof.
  intros i h1 h2; apply (checkAllFuel_sound h i h1); rewrite N2Nat.id; exact h2.
Qed.

Definition checkTCTblAndExits (td : ProofTables) : bool :=
  checkAllN (fun i =>
    let tc := atN td.(pt_tcTbl) i in
    checkTC td.(pt_wayTbl) td.(pt_numWays) tc &&
    checkAllN (fun r =>
      checkTCExit td.(pt_wayTbl) tc (atN td.(pt_tcExitTbl) (tc.(tc_exitBase) + r)) r) 0 tc.(tc_decK)) 0 6 &&
  checkAllN (fun i => isABCode (atN td.(pt_midTbl) i)) 0 td.(pt_numMids).

Inductive InInv (td : ProofTables) : StateX -> Prop :=
  | InInv_midTC (midId tcId M K : N)
      (hMem : hasMidTC td midId tcId = true)
      (hK : (atN td.(pt_tcTbl) tcId).(tc_minK) <= K)
      (hPhi : invB <= M + 12 * K) :
      InInv td (tailTape (decAB (atN td.(pt_midTbl) midId)) M
        (atN td.(pt_tcTbl) tcId).(tc_bt) K
        (atN td.(pt_wayTbl) (atN td.(pt_tcTbl) tcId).(tc_ancWid)).(we_tl))
  | InInv_NK3 (tcId X M K : N)
      (hMem : hasNK3 tcId X = true)
      (hK : (atN td.(pt_tcTbl) tcId).(tc_minK) <= K)
      (hPhi : invB <= M + 12 * K) :
      InInv td (tailTape (nk3MidAB X) M true K
        (atN td.(pt_wayTbl) (atN td.(pt_tcTbl) tcId).(tc_ancWid)).(we_tl)).

(* Prefix one positive key with another. Each digit is tagged with 1,
   then 0 ends the prefix. These keys only select candidate rules. *)
Fixpoint tag (p t : positive) : positive :=
  match p with
  | xH => xO t
  | xO r => xI (xO (tag r t))
  | xI r => xI (xI (tag r t))
  end.
Definition key (b:bool) k t :=
  let p := tag (N.succ_pos k) (N.succ_pos t) in
  if b then xI p else xO p.
Definition skKey b m k t := Npos (tag (N.succ_pos m) (key b k t)).
Definition fmdKey b k t := Npos (key b k t).

(* Both kinds of symbolic rule, and the approach from the blank tape,
   end with the same affine run to a tail-cycle anchor. *)
Definition arrive td wid hops cid bt tl m k (nk : bool) mid md x :=
  let w := atN td.(pt_wayTbl) wid in
  let a := wayHops td.(pt_wayTbl) hops wid in
  let tc := atN td.(pt_tcTbl) cid in
  let k' := k - (snd a).(aff_need) + (snd a).(aff_add) in
  (wid <? td.(pt_numWays)) && (w.(we_tl) =? tl) && Bool.eqb w.(we_bt) bt &&
  (cid <? 6) && (fst (fst a) =? tc.(tc_ancWid)) && Bool.eqb tc.(tc_bt) bt &&
  ((snd a).(aff_need) <=? k) && (tc.(tc_minK) <=? k') &&
  (invB <=? m + snd (fst a) + 12*k') &&
  if nk then bt && hasNK3 cid x
  else hasMidTC td mid cid && (atN td.(pt_midTbl) mid =? md).

Lemma arrive_ok {td} (V : ValidTables td) {wid hops cid bt tl m k nk mid md x}
    (H : arrive td wid hops cid bt tl m k nk mid md x = true)
    M K X (Hm : m <= M) (Hk : k <= K) (Hx : x <= X) :
  exists s, RStar (hub (powBitsN (blkBitsL S_P) M ++
    (if nk then evalABL (nk3MidAB X) else decBits md) ++
    powBitsN (blkBitsL (blkKind bt)) K ++ decBits tl)) s /\ InInv td s.
Proof.
  unfold arrive in H. apply Bool.andb_true_iff in H as [H dest]. split_andb.
  set (a := wayHops td.(pt_wayTbl) hops wid) in *.
  set (tc := atN td.(pt_tcTbl) cid) in *.
  pose proof (wayHops_sound V.(vt_way) (h:=hops) (wid:=wid) ltac:(assumption)) as run. cbn zeta in run.
  fold a in run.
  replace (atN td.(pt_wayTbl) wid).(we_bt) with bt in run by congruence.
  replace (atN td.(pt_wayTbl) wid).(we_tl) with tl in run by congruence.
  replace (fst (fst a)) with tc.(tc_ancWid) in run by congruence.
  destruct nk; apply Bool.andb_true_iff in dest as [A B].
  - rewrite A in run |- *. eexists. split; [exact (run (nk3MidAB X) M K ltac:(fast_lia))|].
    refine (InInv_NK3 td cid X _ _ (hasNK3_mono _ _ _ B Hx) _ _); fold tc; fast_lia.
  - apply N.eqb_eq in B. subst md.
    assert (L : mid < td.(pt_numMids)) by (unfold hasMidTC in A; split_andb; assumption).
    rewrite <- (evalABL_decAB _ (V.(vt_mid) _ L)).
    replace bt with tc.(tc_bt) in run |- * by congruence.
    eexists. split; [exact (run (decAB (atN td.(pt_midTbl) mid)) M K ltac:(fast_lia))|].
    refine (InInv_midTC td mid cid _ _ A _ _); fold tc; fast_lia.
Qed.

Definition checkPFChain td restCode par pfI minN :=
  let e := atN td.(pt_pfTbl) pfI in let r := e.(pfe_rule) in
  (pfI <? td.(pt_numPF)) && (r.(rpf_restCode) =? restCode) &&
  Bool.eqb r.(rpf_par) par && (r.(rpf_need0) <=? minN) &&
  (if e.(pfe_isNK3) then r.(rpf_mdCode) =? mkNK3MidCode e.(pfe_nk3X) else true) &&
  arrive td e.(pfe_t1Wid) e.(pfe_wayHopsCnt) e.(pfe_dstTcId) r.(rpf_bt) r.(rpf_t1Code)
    r.(rpf_pc) (minN-r.(rpf_need0)+r.(rpf_addK))
    e.(pfe_isNK3) e.(pfe_dstMidId) r.(rpf_mdCode) e.(pfe_nk3X).

Lemma checkPFChain_sound {td : ProofTables} (hV : ValidTables td)
  {restCode : N} {par : bool} {pfI minN : N}
  (h : checkPFChain td restCode par pfI minN = true) :
  forall Nv : N, minN <= Nv ->
    exists s' : StateX,
      RPlus (M_L LM_B, true :: bitsC ++ bitsARn 3 ++ bitsC ++
                       powBitsN (blkBitsL S_Q3) (2 * Nv + if par then 1 else 0) ++ decBits restCode, [])
            s' /\
      InInv td s'.
Proof.
  intros N HN. unfold checkPFChain in h.
  apply Bool.andb_true_iff in h as [h finish].
  apply Bool.andb_true_iff in h as [h code]. split_andb.
  set (e := atN td.(pt_pfTbl) pfI) in *.
  destruct (hV.(vt_pf) pfI ltac:(assumption)) as (a & b & n & run).
  fold e in run. pose proof (proj2 (checkPF_sound run) N ltac:(fast_lia)) as move.
  subst restCode par.
  destruct (arrive_ok hV finish _ (N-e.(pfe_rule).(rpf_need0)+e.(pfe_rule).(rpf_addK))
    _ (N.le_refl _) ltac:(fast_lia) (N.le_refl _)) as (s & hop & inv).
  exists s. split; [|exact inv].
  destruct e.(pfe_isNK3).
  - apply N.eqb_eq in code. rewrite code, decBits_mkNK3MidCode in move.
    exact (rPlus_trans_star move hop).
  - exact (rPlus_trans_star move hop).
Qed.

Definition bothBits (f : bool -> bool) := f false && f true.

Lemma bothBits_sound {f} (h : bothBits f = true) b : f b = true.
Proof. unfold bothBits in h. apply Bool.andb_true_iff in h. destruct b; tauto. Qed.

Definition checkRule1Chain (td : ProofTables) (bt : bool) (mdCode kr tlCode minM : N) : bool :=
  let i := atN td.(pt_skIdx) (skKey bt mdCode kr tlCode) in
  let sk := atN td.(pt_skTbl) i in
  let r := sk.(ske_rule) in
  let minN := (minM - r.(r1_need0) + r.(r1_add0)) / 2 in
  (i <? td.(pt_numSK)) && Bool.eqb r.(r1_bt) bt &&
  (r.(r1_midCode) =? mdCode) && (r.(r1_kr) =? kr) && (r.(r1_tlCode) =? tlCode) &&
  (r.(r1_need0) <=? minM) &&
  bothBits (fun p => checkPFChain td r.(r1_outRestCode) p
    (if p then sk.(ske_pfOddIdx) else sk.(ske_pfEvenIdx)) minN).

Lemma checkRule1Chain_sound {td : ProofTables} (hV : ValidTables td)
  {bt : bool} {mdCode kr tlCode minM : N}
  (h : checkRule1Chain td bt mdCode kr tlCode minM = true)
  (prefAB : list ABWord) (hAB : evalABL prefAB = decBits mdCode) :
  forall M : N, minM <= M ->
    exists s' : StateX, RPlus (tailTape prefAB M bt kr tlCode) s' /\ InInv td s'.
Proof.
  unfold checkRule1Chain in h.
  set (skI := atN td.(pt_skIdx) (skKey bt mdCode kr tlCode)) in *.
  apply Bool.andb_true_iff in h as [h parity]. split_andb.
  set (sk := atN td.(pt_skTbl) skI) in *.
  assert (hskLt : skI < td.(pt_numSK)) by assumption.
  destruct (hV.(vt_sk) skI hskLt) as [preQ [postQ [steps hchk1]]]; fold sk in hchk1.
  intros M hM.
  pose proof (check1Blk_sound hchk1 M ltac:(fast_lia)) as h1; clear preQ postQ steps hchk1.
  replace (sk.(ske_rule).(r1_bt)) with bt in h1 by congruence.
  replace (sk.(ske_rule).(r1_midCode)) with mdCode in h1 by congruence.
  replace (sk.(ske_rule).(r1_kr)) with kr in h1 by congruence.
  replace (sk.(ske_rule).(r1_tlCode)) with tlCode in h1 by congruence.
  rewrite <- hAB in h1.
  set (Qv := M - sk.(ske_rule).(r1_need0) + sk.(ske_rule).(r1_add0)) in *.
  pose proof (bothBits_sound parity (Qv mod 2 =? 1)) as pf.
  destruct (checkPFChain_sound hV pf (Qv / 2)
    ltac:(apply N.Div0.div_le_mono; unfold Qv; fast_lia)) as (s & h2 & inv).
  rewrite div2_decomp in h2. exists s; split; [exact (rPlus_trans h1 h2)|exact inv].
Qed.

Definition checkRule2Chain td e m n :=
  let r := e.(r2e_rule) in let x := m - r.(r2_need0) + r.(r2_add0) in
  (r.(r2_need0) <=? m) && (r.(r2_need1) <=? n) &&
  arrive td e.(r2e_t1Wid) e.(r2e_wayHopsCnt) e.(r2e_dstTcId) r.(r2_bt) r.(r2_t1Code)
    (if r.(r2_isKind2) then r.(r2_pc) else x) (n-r.(r2_need1)+r.(r2_addK))
    r.(r2_isKind2) e.(r2e_dstMidId) r.(r2_mdCode) x.

Lemma checkRule2Chain_sound {td : ProofTables} (hV : ValidTables td)
  {r2 : Rule2Entry} (hR2 : ValidRule2Entry r2)
  {minM minN : N}
  (h : checkRule2Chain td r2 minM minN = true) :
  forall M Nv : N, minM <= M -> minN <= Nv ->
    exists s' : StateX,
      RPlus (tailTape (nk3MidAB (2 * Nv + if r2.(r2e_rule).(r2_x2) then 1 else 0))
              M true r2.(r2e_rule).(r2_kr) r2.(r2e_rule).(r2_tlCode)) s' /\
      InInv td s'.
Proof.
  intros M N Hm Hn. unfold checkRule2Chain in h.
  apply Bool.andb_true_iff in h as [h finish]. split_andb.
  destruct hR2 as (a & b & c & d & n & m & run).
  destruct (check2Blk_sound run) as [_ [T move]].
  set (r := r2.(r2e_rule)) in *.
  specialize (move M N ltac:(fast_lia) ltac:(fast_lia)). cbn zeta in move.
  set (X := M-r.(r2_need0)+r.(r2_add0)) in *.
  destruct (arrive_ok hV finish (if r.(r2_isKind2) then r.(r2_pc) else X)
    (N-r.(r2_need1)+r.(r2_addK)) X
    ltac:(destruct r.(r2_isKind2); unfold X; fast_lia)
    ltac:(fast_lia) ltac:(unfold X; fast_lia)) as (s & hop & inv).
  exists s. split; [|exact inv].
  destruct r.(r2_isKind2).
  - rewrite (T eq_refl) in hop. exact (rPlus_trans_star move hop).
  - exact (rPlus_trans_star move hop).
Qed.

Definition matches2 r (p : bool) k t :=
  Bool.eqb r.(r2_x2) p && (r.(r2_kr) =? k) && (r.(r2_tlCode) =? t).

Lemma input2 {r k t} X M (H : matches2 r (X mod 2 =? 1) k t = true) :
  tailTape (nk3MidAB X) M true k t =
  tailTape (nk3MidAB (2 * (X/2) + if r.(r2_x2) then 1 else 0)) M true r.(r2_kr) r.(r2_tlCode).
Proof.
  unfold matches2 in H. rewrite !Bool.andb_true_iff, !N.eqb_eq in H.
  destruct H as [[P <-] <-]. rewrite (Bool.eqb_prop _ _ P), div2_decomp; reflexivity.
Qed.

Definition checkFmdOne (td : ProofTables) (x2 : bool) (M_fmd kr tlCode minN : N) : bool :=
  let i := atN td.(pt_fmdIdx) (fmdKey x2 kr tlCode) in
  let e := atN td.(pt_fmdTbl) i in let r := e.(r2e_rule) in
  (i <? td.(pt_numFmd)) && matches2 r x2 kr tlCode &&
  checkRule2Chain td e M_fmd minN.

Definition checkFmdBoth td m k t n := bothBits (fun p => checkFmdOne td p m k t n).

Lemma checkFmdBoth_sound {td : ProofTables} (hV : ValidTables td)
  {M_fmd kr tlCode minN : N}
  (h : checkFmdBoth td M_fmd kr tlCode minN = true) :
  forall X_a : N, minN <= X_a / 2 ->
    exists s' : StateX, RPlus (tailTape (nk3MidAB X_a) M_fmd true kr tlCode) s' /\ InInv td s'.
Proof.
  intros X L. pose proof (bothBits_sound h (X mod 2 =? 1)) as C.
  cbn beta in C. unfold checkFmdOne in C.
  rewrite !Bool.andb_true_iff, N.ltb_lt in C.
  destruct C as [[bound fields] chain].
  rewrite (input2 X M_fmd fields).
  exact (checkRule2Chain_sound hV (hV.(vt_fmd) _ bound) chain M_fmd (X/2) (N.le_refl _) L).
Qed.

Definition checkMidTCR (td : ProofTables) (midId tcId r : N) : bool :=
  let m := atN td.(pt_midTbl) midId in
  let tc := atN td.(pt_tcTbl) tcId in
  let ex := atN td.(pt_tcExitTbl) (tc.(tc_exitBase) + r) in
  let ew := atN td.(pt_wayTbl) ex.(tce_exitWid) in
  let cost := 12 * (tc.(tc_minK) + r) in
  checkRule1Chain td tc.(tc_bt) m ex.(tce_kr) ew.(we_tl) ((invB - cost) + ex.(tce_steps)).

Definition checkMidTCGraph (td : ProofTables) : bool :=
  checkAllN (fun midId =>
    checkAllN (fun tcId =>
      if hasMidTC td midId tcId then
        checkAllN (checkMidTCR td midId tcId) 0 (atN td.(pt_tcTbl) tcId).(tc_decK)
      else true) 0 6) 0 td.(pt_numMids).

(* Beyond xMin only parity selects a rule; its two counters are certified
   for every value above their respective lower bounds. *)
Definition checkNK3One td i X :=
  let tc := atN td.(pt_tcTbl) i in
  tc.(tc_bt) &&
  checkAllN (fun r =>
    let ex := atN td.(pt_tcExitTbl) (tc.(tc_exitBase) + r) in
    let tl := (atN td.(pt_wayTbl) ex.(tce_exitWid)).(we_tl) in
    let m := invB - 12*(tc.(tc_minK)+r) + ex.(tce_steps) in
    if X <? 18 then checkRule1Chain td true (mkNK3MidCode X) ex.(tce_kr) tl m else
    let p := X mod 2 =? 1 in
    let idx := tc.(tc_nk3Base) + (2*r + if p then 1 else 0) in
    let e := atN td.(pt_nk3ATbl) idx in let a := e.(r2e_rule) in
    (idx <? 100) && matches2 a p ex.(tce_kr) tl &&
    if X <? xMin then
      let k := X/2 - a.(r2_need1) + a.(r2_addK) in
      let w := atN td.(pt_wayTbl) e.(r2e_t1Wid) in
      (a.(r2_need0) <=? m) && (a.(r2_need1) <=? X/2) &&
      (e.(r2e_t1Wid) <? td.(pt_numWays)) && (w.(we_tl) =? a.(r2_t1Code)) &&
      Bool.eqb w.(we_bt) a.(r2_bt) &&
      match walk td.(pt_wayTbl) fuel_4096 e.(r2e_t1Wid) 0 k with
      | None => false
      | Some (dst, st, ko) =>
          let m' := m - a.(r2_need0) + a.(r2_add0) in
          let t := (atN td.(pt_wayTbl) dst).(we_tl) in
          if a.(r2_isKind2) then checkFmdBoth td (a.(r2_pc)+st) ko t (m'/2)
          else checkRule1Chain td a.(r2_bt) a.(r2_mdCode) ko t (m'+st)
      end
    else checkRule2Chain td e m (xMin/2)) 0 tc.(tc_decK).

Definition checkNK3 td i :=
  checkAllN (fun x => if hasNK3 i x then checkNK3One td i x else true) 0 (xMin+2).

Lemma checkNK3_sound {td i} (h : checkNK3 td i = true) x (g : hasNK3 i x = true) :
  checkNK3One td i x = true.
Proof.
  assert (ok : forall y, y < xMin+2 -> hasNK3 i y = true -> checkNK3One td i y = true).
  { intros y l G. pose proof (checkAllN_sound h y (N.le_0_l _) l) as H.
    cbn beta in H. now rewrite G in H. }
  destruct (x <? xMin) eqn:E; [apply ok; [apply N.ltb_lt in E; lia|assumption]|].
  assert (L : (x <? 18) = false) by (apply N.ltb_ge; apply N.ltb_ge in E; unfold xMin in E; lia).
  pose proof (N.mod_lt x 2 ltac:(lia)) as u.
  assert (b : x mod 2 = 0 \/ x mod 2 = 1) by lia.
  unfold checkNK3One. rewrite L, E.
  destruct b as [-> | ->]; [apply (ok xMin)|apply (ok (xMin+1))];
    destruct (hasNK3_tc _ _ g) as [-> | ->]; reflexivity.
Qed.

Lemma drain_bound {td : ProofTables} (hV : ValidTables td) tcId (htcLt : tcId < 6)
    (pref : list ABWord) M K :
  let tc := atN td.(pt_tcTbl) tcId in
  tc.(tc_minK) <= K -> invB <= M + 12*K ->
  exists r m, let ex := atN td.(pt_tcExitTbl) (tc.(tc_exitBase)+r) in
    r < tc.(tc_decK) /\ invB - 12*(tc.(tc_minK)+r) + ex.(tce_steps) <= m /\
    RStar (tailTape pref M tc.(tc_bt) K (atN td.(pt_wayTbl) tc.(tc_ancWid)).(we_tl))
          (tailTape pref m tc.(tc_bt) ex.(tce_kr) (atN td.(pt_wayTbl) ex.(tce_exitWid)).(we_tl)).
Proof.
  intros tc. pose proof (hV.(vt_tc) tcId htcLt) as H. fold tc in H.
  unfold checkTC in H. split_andb.
  assert (A : tc.(tc_ancWid) < td.(pt_numWays)) by assumption.
  assert (B : (atN td.(pt_wayTbl) tc.(tc_ancWid)).(we_bt) = tc.(tc_bt)) by assumption.
  revert M. induction K as [K IH] using (well_founded_induction N.lt_wf_0).
  intros M G P. destruct (N.lt_ge_cases K (tc.(tc_minK)+tc.(tc_decK))) as [last|more].
  - assert (L : K - tc.(tc_minK) < tc.(tc_decK)) by fast_lia.
    pose proof (hV.(vt_tcExit) tcId htcLt _ L) as E. fold tc in E.
    set (e := atN td.(pt_tcExitTbl) (tc.(tc_exitBase)+(K-tc.(tc_minK)))) in *.
    unfold checkTCExit in E. split_andb.
    pose proof (wayHops_sound hV.(vt_way) (h:=e.(tce_hops)) A) as run. cbn zeta in run.
    set (a := wayHops td.(pt_wayTbl) e.(tce_hops) tc.(tc_ancWid)) in *.
    specialize (run pref M K ltac:(fast_lia)). rewrite B in run.
    exists (K-tc.(tc_minK)), (M+e.(tce_steps)). cbn zeta. fold e.
    split; [exact L|split; [fast_lia|]].
    replace (fst (fst a)) with e.(tce_exitWid) in run by congruence.
    replace (snd (fst a)) with e.(tce_steps) in run by congruence.
    replace (K-(snd a).(aff_need)+(snd a).(aff_add)) with e.(tce_kr) in run by fast_lia.
    exact run.
  - pose proof (wayHops_sound hV.(vt_way) (h:=tc.(tc_perHops)) A) as run. cbn zeta in run.
    set (a := wayHops td.(pt_wayTbl) tc.(tc_perHops) tc.(tc_ancWid)) in *.
    specialize (run pref M K ltac:(fast_lia)). rewrite B in run.
    replace (fst (fst a)) with tc.(tc_ancWid) in run by congruence.
    destruct (IH (K-(snd a).(aff_need)+(snd a).(aff_add)) ltac:(fast_lia)
      (M+snd (fst a)) ltac:(fast_lia) ltac:(fast_lia)) as (r & m & l & p & tail).
    exists r, m. split; [exact l|split; [exact p|exact (rStar_trans run tail)]].
Qed.

Definition closedGraph td := checkMidTCGraph td && checkNK3 td 1 && checkNK3 td 4.

Lemma after_drain {td a b} (H : RStar a b)
    (G : exists t, RPlus b t /\ InInv td t) :
    exists t, RPlus a t /\ InInv td t.
Proof. destruct G as (t & P & I). exists t. exact (conj (rStar_trans_plus H P) I). Qed.

Lemma inInv_progress {td} (hV : ValidTables td) (closed : closedGraph td = true) :
  forall s, InInv td s -> exists t, RPlus s t /\ InInv td t.
Proof.
  unfold closedGraph in closed. apply Bool.andb_true_iff in closed as [G four].
  apply Bool.andb_true_iff in G as [mid one].
  intros s hs; destruct hs as [midId tcId M K hMem hK hPhi | tcId X M K hMem hK hPhi].
  - (* midTC *)
    pose proof hMem as hmt; unfold hasMidTC in hmt; split_andb.
    assert (hmidLt : midId < td.(pt_numMids)) by assumption.
    assert (htcLt : tcId < 6) by assumption.
    set (m := atN td.(pt_midTbl) midId) in *.
    set (tc := atN td.(pt_tcTbl) tcId) in *.
    destruct (drain_bound hV tcId htcLt (decAB m) M K hK hPhi) as (r & Mex & hrLt & hMge & hDrainStar).
    fold tc in hrLt, hMge, hDrainStar.
    pose proof (checkAllN_sound mid midId (N.le_0_l _) hmidLt) as E.
    pose proof (checkAllN_sound E tcId (N.le_0_l _) htcLt) as R.
    cbn beta in R. rewrite hMem in R.
    pose proof (checkAllN_sound R r (N.le_0_l _) hrLt) as hR1.
    unfold checkMidTCR in hR1; fold m tc in hR1.
    pose proof (hV.(vt_mid) midId hmidLt) as hmidV; fold m in hmidV.
    pose proof (evalABL_decAB m hmidV) as hmAB.
    apply (after_drain hDrainStar).
    exact (checkRule1Chain_sound hV hR1 (decAB m) hmAB Mex hMge).
  - pose proof (hasNK3_tc _ _ hMem) as hTC14.
    assert (htcLt : tcId < 6) by (destruct hTC14; fast_lia).
    set (tc := atN td.(pt_tcTbl) tcId) in *.
    destruct (drain_bound hV tcId htcLt (nk3MidAB X) M K hK hPhi) as (r & Mex & hrLt & hMge & hDrainStar).
    fold tc in hrLt, hMge, hDrainStar.
    set (ex := atN td.(pt_tcExitTbl) (tc.(tc_exitBase) + r)) in *.
    assert (H : checkNK3One td tcId X = true).
    { apply checkNK3_sound; [destruct hTC14 as [-> | ->]; assumption|exact hMem]. }
    unfold checkNK3One in H.
    apply Bool.andb_true_iff in H as [B C]. fold tc in B, C. rewrite B in hDrainStar.
    apply (after_drain hDrainStar).
    pose proof (checkAllN_sound C r (N.le_0_l _) hrLt) as hGr; cbn beta zeta in hGr; fold ex in hGr.
    destruct (X <? 18) eqn:L.
    + exact (checkRule1Chain_sound hV hGr (nk3MidAB X) (eq_sym (decBits_mkNK3MidCode X)) Mex hMge).
    + set (Nv := X / 2) in *.
      set (x2 := N.eqb (X mod 2) 1) in *.
      set (idx := tc.(tc_nk3Base) + (2 * r + if x2 then 1 else 0)) in *.
      set (r2 := atN td.(pt_nk3ATbl) idx) in *.
      set (minM := (invB - 12 * (tc.(tc_minK) + r)) + ex.(tce_steps)) in *; fold minM in hMge.
      rewrite !Bool.andb_true_iff, N.ltb_lt in hGr.
      destruct hGr as [[hidxLt fields] chain].
      rewrite (input2 X Mex fields).
      destruct (X <? xMin) eqn:E.
      2: { apply N.ltb_ge in E.
        exact (checkRule2Chain_sound hV (hV.(vt_nk3A) idx hidxLt) chain Mex Nv hMge
          (N.Div0.div_le_mono _ _ _ E)). }
      set (K1 := (Nv - r2.(r2e_rule).(r2_need1)) + r2.(r2e_rule).(r2_addK)) in *.
      apply Bool.andb_true_iff in chain as [base hWayRun]. split_andb.
      assert (ht1Lt : r2.(r2e_t1Wid) < td.(pt_numWays)) by assumption.
      destruct (hV.(vt_nk3A) idx hidxLt) as [c1 [c2 [c3 [c4 [h1s [h2s hchk2]]]]]]; fold r2 in hchk2.
      destruct (check2Blk_sound hchk2) as [hNotK2AB [hk2Bt hstep2]]; clear c1 c2 c3 c4 h1s h2s hchk2.
      pose proof (hstep2 Mex Nv ltac:(fast_lia) ltac:(fast_lia)) as h1; cbn zeta in h1; fold K1 in h1.
      destruct (walk td.(pt_wayTbl) fuel_4096 r2.(r2e_t1Wid) 0 K1)
        as [[[dst st] ko]|] eqn:hWR; [| discriminate].
      pose proof (walk_sound hV.(vt_way) ht1Lt hWR) as hway2.
      replace ((atN td.(pt_wayTbl) r2.(r2e_t1Wid)).(we_bt)) with r2.(r2e_rule).(r2_bt)
        in hway2 by congruence.
      replace ((atN td.(pt_wayTbl) r2.(r2e_t1Wid)).(we_tl)) with r2.(r2e_rule).(r2_t1Code)
        in hway2 by congruence.
      set (minM1 := (minM - r2.(r2e_rule).(r2_need0)) + r2.(r2e_rule).(r2_add0)) in *.
      set (Xa := Mex - r2.(r2e_rule).(r2_need0) + r2.(r2e_rule).(r2_add0)) in *.
      assert (hXage : minM1 <= Xa) by (unfold minM1, Xa; fast_lia).
      destruct r2.(r2e_rule).(r2_isKind2).
      * rewrite (hk2Bt eq_refl) in hway2.
        pose proof (hway2 (nk3MidAB Xa) r2.(r2e_rule).(r2_pc)) as h2. rewrite N.add_0_r in h2.
        destruct (checkFmdBoth_sound hV hWayRun Xa (N.Div0.div_le_mono _ _ _ hXage)) as [s' [h3 hInv]].
        exists s'; split; [exact (rPlus_trans (rPlus_trans_star h1 h2) h3) | exact hInv].
      * destruct (hNotK2AB eq_refl) as [mdAB hmdAB].
        pose proof (hway2 mdAB Xa) as h2. rewrite N.add_0_r in h2.
        rewrite hmdAB in h1.
        destruct (checkRule1Chain_sound hV hWayRun mdAB (eq_sym hmdAB) (Xa + st) ltac:(fast_lia))
          as [s' [h3 hInv]].
        exists s'; split; [exact (rPlus_trans (rPlus_trans_star h1 h2) h3) | exact hInv].
Qed.

(* A concrete prefix from blank tape. The numerical cut used to find
   the tail is a guess: check the entire reconstructed word below. *)
Definition initialWord n :=
  match symRunLoop false fuel_2048 (symSweepR false fuel_16384 true [] []) with
  | Some (w,mkAff 0 0,0) =>
    match runSymSeq O n w with
    | Some (v,mkAff 0 0,0) =>
      match v with L_b1::L_C::body => encLTok body | _ => None end
    | _ => None end
  | _ => None end.

Lemma initialWord_ok n c :
  initialWord n = Some c -> RStar (M_R RM_A,[],[]) (hub (decBits c)).
Proof.
  unfold initialWord.
  destruct (symRunLoop _ _ _) as [[[w [[|] [|]]] [|]]|] eqn:I; try discriminate.
  destruct (runSymSeq _ _ _) as [[[v [[|] [|]]] [|]]|] eqn:E; try discriminate.
  destruct v as [|[| | | | | ] [|[| | | | | ] v]]; try discriminate.
  intro H. rewrite <- (encLTok_sound H).
  pose proof (symRunLoop_sound (symSweepR_sound false fuel_16384 true [] []) I 0 0
    (N.le_refl 0) (N.le_refl 0)) as S.
  exact (rPlus_to_star (rPlus_trans_star S (proj1 (runSymSeq_sound E 0 0
    (N.le_refl 0) (N.le_refl 0))))).
Qed.

Definition entryCheck td wid hops n t m k :=
  match initialWord n with
  | Some c => (c =? prependP m (prependOneQ3 (prependBlks false k t))) &&
              arrive td wid hops 0 false t m k false 0 q3Code 0
  | None => false end.

Lemma entry_ok {td} (V : ValidTables td) {wid hops n t m k}
    (H : entryCheck td wid hops n t m k = true) :
  exists s, RStar (M_R RM_A, [], []) s /\ InInv td s.
Proof.
  unfold entryCheck in H.
  destruct (initialWord n) as [c|] eqn:I; [|discriminate].
  apply Bool.andb_true_iff in H as [C A]. apply N.eqb_eq in C. subst c.
  pose proof (initialWord_ok _ _ I) as E.
  rewrite decBits_prependP, decBits_prependOneQ3, decBits_prependBlks in E.
  destruct (arrive_ok V A _ _ _ (N.le_refl _) (N.le_refl _) (N.le_refl _))
    as (s & hop & inv).
  exists s. split; [exact (rStar_trans E hop)|exact inv].
Qed.

(* ========================================================================= *)

(* Reconstruct the finite proof graph. *)
Local Transparent atN check1Blk checkPF check2Blk symRunLoop symSweepR symSweepL runSymSeq.

(* During exploration retain the first accepted endpoint and compose
   its counter update on the way back. Replay needs only the length. *)
Fixpoint until_sym {T : Type} (accept : list LTok -> option T)
    (absorb : bool) (fuel : nat) (w : list LTok) : option (nat * list LTok * Aff * N * T) :=
  match fuel with
  | O => None
  | S n =>
    match symHubStep absorb w with
    | Some (v,g,p) => match accept v with
      | Some x => Some (1%nat,v,g,p,x)
      | None => option_map (fun '(m,u,f,q,x) => (S m,u,affComp g f,p+q,x))
                           (until_sym accept absorb n v)
      end
    | None => None
    end
  end.

Definition out_sk (w : list LTok) : option (N*N) :=
  match w with
  | L_b1 :: L_C :: L_A 2 :: L_C :: body =>
    match splitAtSym S_Q3 false body with
    | Some (leftPart,rightPart) =>
      match encLTok leftPart, encLTok rightPart with
      | Some a, Some t => if a =? q3Code then Some (1,t)
                         else if a =? prependOneQ3 q3Code then Some (2,t) else None
      | _,_ => None
      end
    | _ => None
    end
  | _ => None
  end.
Fixpoint countP (w : list LTok) (n : N) : N * list LTok :=
  match w with
  | L_A 0 :: L_B :: L_B :: l => countP l (n+1)
  | _ => (n,w)
  end.
Definition splitB (v : bool) (body : list LTok) : option (bool * N * N * N * N) :=
  let one := fun b =>
    match splitAtSym (blkKind b) v body with
    | Some (mid,post) =>
      match encLTok mid, encLTok post with
      | Some c, Some e =>
        let '(d,t) := stripBlks b fuel_8 0 e in
        let cut := fun k =>
          let m := N.modulo c (2^(N.size c - (if b then 14 else 18)*k)) in
          if (c =? prependCode m (prependBlks b k 0)) then Some (b,m,k,d,t) else None in
        match cut 5 with Some x => Some x | _ =>
        match cut 4 with Some x => Some x | _ => cut 3 end end
      | _,_ => None
      end
    | None => None
    end in
  match one true with Some res => Some res | None => one false end.

Definition isNK m := let n := (N.size m - 16)/8 in
  (m =? 149) || (m =? 9786789) || (m =? 409) ||
  ((n <? 512) && (m =? mkNK3MidCode n)).
Definition out_pf (w : list LTok) :=
  match w with
  | L_b1 :: L_C :: body =>
    let '(pc,rest) := countP body 0 in
    match splitB false rest with
    | Some (b,m,k,d,t) => if isNK m then Some (pc,(b,m,k,d,t)) else None
    | None => None
    end
  | _ => None
  end.
Definition out_r2 (w : list LTok) : option (bool * bool * N * N * N * N * N) :=
  match w with
  | L_b1 :: L_C :: L_sym S_P false :: body =>
    let '(d,rest) := countP body 0 in
    match splitB true rest with
    | Some (b,m,k,a,t) => if (m =? 149) || (m =? 9786789) || (m =? 409)
        then Some (false,b,m,d,k,a,t) else None
    | _ => None end
  | L_b1 :: L_C :: L_A 2 :: L_C :: _ => Some (true,true,0,0,0,0,0)
  | _ => None end.

Definition skStep b m k t :=
  let w := L_b1 :: L_C :: skInput b m k t in
  match until_sym out_sk true fuel_512 w with
  | Some (n,_,g,_,(a,u)) => Some (mkR1 b m k t u g.(aff_need) (g.(aff_add)+a),a,n)
  | None => None end.

Definition pfStep t (p:bool) :=
  let w := L_b1 :: L_C :: pfInput p t in
  match until_sym out_pf false fuel_512 w with
  | Some (n,_,g,_,(pc,(b,m,k,d,u))) =>
      Some (mkRPF t p b m pc g.(aff_need) (g.(aff_add)+k+d) u,k,d,n)
  | None => None end.

Definition r2Step (p:bool) k t :=
  let w := L_b1 :: L_C :: twoInput p k t in
  match until_sym out_r2 true fuel_512 w with
  | Some (n,w1,g,r,(second,b,m,d,x,y,u)) =>
      if second then
        match runSymSeq O 10 w1 with
        | Some (w2,g2,r') =>
          match splitAtSym S_Q3 false w2 with
          | Some (_,rest) =>
            match splitAtSym S_W5 true rest with
            | Some (_,post) =>
              match encLTok post with
              | Some c =>
                let '(a,v) := stripBlks true fuel_8 0 c in
                let f := affComp g g2 in
                Some (mkR2 p k t true true 0 9 f.(aff_need) (f.(aff_add)+2) (r+r') (3+a) v,
                      2,0,3,a,n,10%nat)
              | None => None end
            | None => None end
          | None => None end
        | None => None end
      else Some (mkR2 p k t false b m 0 g.(aff_need) (g.(aff_add)+d) r (x+y) u,
                 0,d,x,y,n,O)
  | None => None end.

(* Intern a tail at its first occurrence.  The List.map, cut heuristic and the
   exploration bounds below are not trusted: the checker replays every
   path and checks the arithmetic at every exit. *)
Record Net := net {
  sizeN : N;
  indexN : PositiveMap.t N;
  ways : tab WayEntry
}.
Definition initialNet :=
  net 0 (PositiveMap.empty N) (fillN (mkWay false 0 false 0 0 0 0 0)).
Definition tailKey b t :=
  let p := N.succ_pos t in if (b:bool) then xI p else xO p.
Definition locate (s : Net) b t := PositiveMap.find (tailKey b t) s.(indexN).
Definition node (s : Net) b t :=
  match locate s b t with Some i => i | None => s.(sizeN) end.

Fixpoint chain (s : Net) (fine b : bool) t (n : N) aff fuel :=
  let stop := (t,n,aff) in
  match fuel with
  | O => stop
  | S f => match borrowStep b t 0 8 with
    | Some (g,u) =>
      if fine && (0 <? n) && (aff.(aff_add) <? g.(aff_need)) then stop
      else let a := affComp aff g in
        match locate s b u with
        | Some _ => (u,n+1,a)
        | None => chain s fine b u (n+1) a f
        end
    | None => stop end
  end.

Fixpoint insertPath (fine : bool) (fuel : nat) (s : Net) (anchor : option N) b t : Net :=
  match fuel, locate s b t with
  | S n, None =>
    let i := s.(sizeN) in
    let dict := PositiveMap.add (tailKey b t) i s.(indexN) in
    let s' := net (i+1) dict s.(ways) in
    let '(u,d,a) := chain s' fine b t 0 affId 256 in
    let '(flag,id) := match anchor with Some j => (true,j) | None => (false,0) end in
    let w := mkWay b t flag id (node s' b u) d a.(aff_need) a.(aff_add) in
    insertPath fine n (net (i+1) dict (putN s.(ways) i w)) None b u
  | _,_ => s
  end.

Fixpoint toAnchor (s : Net) (fuel : nat) (i cnt : N) :=
  let w := atN s.(ways) i in
  match fuel with
  | O => (cnt, 6)
  | S f => if w.(we_isAnc) then (cnt,w.(we_tcId))
           else toAnchor s f w.(we_nextWid) (cnt+1)
  end.

(* Block kind, tail code, cycle ID, minimum K, offsets for exits and paired rules. *)
Definition anchors := [
  (false,8226306664251137753363360598545749,0,1,0,0);
  (true,2056576661533740986637070820006550,1,0,100,0);
  (false,31230879997918957351294293,2,1,140,0);
  (false,9752891228287111558518680385862849877,3,1,143,0);
  (true,523967220727351815112295731255958,4,0,275,80);
  (false,9078548450686398177231852885,5,1,285,0) ].
Definition cycles := fold_left (fun s '(b,t,j,_,_,_) =>
  insertPath true fuel_2048 s (Some j) b t) anchors initialNet.

Definition period (s : Net) (a : bool*N*N*N*N*N) :=
  let '(b,t,j,k,base,offset) := a in
  let i := node s b t in
  let next := we_nextWid (atN s.(ways) i) in
  let h := 1 + fst (toAnchor s fuel_2048 next 0) in
  let '(_,d,f) := wayHops s.(ways) h i in
  mkTC b i h d (f.(aff_need) - f.(aff_add)) k base offset.

Fixpoint writeList {T : Type} (xs : list T) i (a : tab T) :=
  match xs with
  | [] => a
  | x :: ys => writeList ys (i+1) (putN a i x)
  end.
Definition toTab {T : Type} (d : T) (xs : list T) :=
  writeList xs 0 (fillN d).
Definition enum (n : N) := List.map N.of_nat (List.seq 0 (N.to_nat n)).

Fixpoint exitAt (s : Net) fuel i st k hops : TCExitEntry :=
  let w := atN s.(ways) i in
  let done := mkTCEx hops st k i in
  match fuel with
  | O => done
  | S f => if k <? w.(we_need) then done
           else exitAt s f w.(we_nextWid) (st+w.(we_steps))
             (k-w.(we_need)+w.(we_add)) (hops+1)
  end.
Definition tcList := List.map (period cycles) anchors.
Definition tcTable := toTab (mkTC false 0 0 0 0 0 0 0) tcList.
Definition exits tc := List.map (fun r =>
  exitAt cycles fuel_1024 tc.(tc_ancWid) 0 (tc.(tc_minK)+r) 0) (enum tc.(tc_decK)).
Definition exitTable := toTab (mkTCEx 0 0 0 0) (flat_map exits tcList).
Definition midTable := toTab 0 [q3Code; 9786789; 409].
Definition setOf is := fold_left (fun a i => putN a i true) is (fillN false).
(* Index 8*m+i encodes middle m paired with cycle i. *)
Definition midPairs := setOf [0;2;3;5;8;10;11;13;17;20].

Definition both {T : Type} (f : bool -> T) := [f false; f true].
Definition primary := flat_map (fun i => flat_map (fun ex =>
  let w := atN cycles.(ways) ex.(tce_exitWid) in
  both (fun p => r2Step p ex.(tce_kr) w.(we_tl))) (exits (atN tcTable i))) [1;4].
Definition withPath (fine b : bool) t s := insertPath fine fuel_2048 s None b t.
Definition addR2 fine s (r : Rule2Blk) := withPath fine r.(r2_bt) r.(r2_t1Code) s.
Definition mainNet := fold_left (fun s row =>
  match row with Some (r,_,_,_,_,_,_) => addR2 true s r | None => s end) primary cycles.

(* Enumerate the requests made by the closure checks.  K is allowed
   to run out before reaching the designated cycle. *)
Definition baseR2 := toTab (mkR2 false 0 0 false false 0 0 0 0 0 0 0)
  (List.map (fun x => match x with Some (r,_,_,_,_,_,_) => r
     | None => mkR2 false 0 0 false false 0 0 0 0 0 0 0 end) primary).
Definition exitKey ex := (ex.(tce_kr),we_tl (atN cycles.(ways) ex.(tce_exitWid))).
Inductive Request :=
| Single (b : bool) (m k t : N)
| Double (k t : N).
Definition askNext (s : Net)
    (a : Rule2Blk) (x : N) : list Request :=
    let k1 := x/2 - a.(r2_need1) + a.(r2_addK) in
    let id := node s a.(r2_bt) a.(r2_t1Code) in
    match walk s.(ways) fuel_4096 id 0 k1 with
    | Some (j,_,k2) =>
        let u := we_tl (atN s.(ways) j) in
        if a.(r2_isKind2) then [Double k2 u] else [Single a.(r2_bt) a.(r2_mdCode) k2 u]
    | None => [] end.

Definition requestAt (i x r : N) : list Request :=
  let tc := atN tcTable i in
  let kt := exitKey (atN exitTable (tc.(tc_exitBase)+r)) in
  if x <? 18 then [Single true (mkNK3MidCode x) (fst kt) (snd kt)] else
  let row := atN baseR2 (tc.(tc_nk3Base)+2*r+x mod 2) in
  askNext mainNet row x.

Definition requests :=
  flat_map (fun m => flat_map (fun i =>
    let tc := atN tcTable i in
    if atN midPairs (8*m+i) then
      List.map (fun ex => let '(k,t) := exitKey ex in Single tc.(tc_bt) (atN midTable m) k t)
          (exits tc)
    else []) (enum 6)) (enum 3) ++
  flat_map (fun i => flat_map (fun x =>
    if hasNK3 i x
    then flat_map (requestAt i x) (enum (tc_decK (atN tcTable i)))
    else []) (enum xMin)) [1;4].

Definition requestKey r := match r with
  | Single b m k t => N.double (skKey b m k t)
  | Double k t => N.succ_double (fmdKey false k t) end.
Definition distinct := snd (fold_left (fun '(seen,acc) r =>
  let i := requestKey r in
  if (atN seen i : bool) then (seen,acc) else (putN seen i true,r::acc)) requests (fillN false,[])).
Definition oneRules := flat_map (fun req => match req with
  | Single b m k t => [skStep b m k t] | _ => [] end) distinct.
Definition twoRules := flat_map (fun req => match req with
  | Double k t => both (fun p => r2Step p k t) | _ => [] end) distinct.

Definition allPF := flat_map (fun row => match row with
  | Some (a,_,_) => both (pfStep a.(r1_outRestCode)) | _ => [None;None] end) oneRules.
Definition initialTail :=
  match initialWord 921 with
  | Some c => N.shiftr c (130*6 + 8 + 334*18)
  | None => 0 end.

Definition fullNet :=
  let s0 := withPath false false initialTail mainNet in
  let s1 := fold_left (fun s row => match row with
    | Some (r,_,_,_,_,_,_) => addR2 false s r | None => s end) twoRules s0 in
  fold_left (fun s row => match row with
    | Some (r,_,_,_) => withPath false r.(rpf_bt) r.(rpf_t1Code) s
    | None => s end) allPF s1.
Definition route (s : Net) b t :=
  let i := node s b t in
  let '(n,j) := toAnchor s fuel_2048 i 0 in (i,n,j).
Definition middleId m := if m =? q3Code then 0 else if m =? 9786789 then 1 else 2.
Definition linkPF s (r : RulePF) :=
  let '(i,n,j) := route s r.(rpf_bt) r.(rpf_t1Code) in
  let m := r.(rpf_mdCode) in let x := (N.size m - 16)/8 in
  let ordinary := (m =? 149) || (m =? 9786789) || (m =? 409) in
  mkPF r i n j (negb ordinary) x (middleId m).
Definition linkR2 s (r : Rule2Blk) :=
  let '(i,n,j) := route s r.(r2_bt) r.(r2_t1Code) in
  mkR2E r i n j (middleId r.(r2_mdCode)).

Definition emptySK := mkSK (mkR1 false 0 0 0 0 0 0) 0 0.
Definition emptyPF := mkPF (mkRPF 0 false false 0 0 0 0 0) 0 0 0 false 0 0.
Definition emptyR2 := mkR2E (mkR2 false 0 0 false false 0 0 0 0 0 0 0) 0 0 0 0.
Definition mkR2Tab (s : Net) (rows : list (option (Rule2Blk*N*N*N*N*nat*nat))) :=
  toTab emptyR2 (List.map (fun row => match row with
  | Some (r,_,_,_,_,_,_) => linkR2 s r | _ => emptyR2 end) rows).
Definition indexes {T : Type} (key : T -> N) (a : tab T) (n : N) :=
  fold_left (fun t i => let j := key (atN a i) in putN t j i)
    (enum n) (fillN 0).
Definition makeTables (s : Net) :=
  let n := N.of_nat (List.length oneRules) in
  let nf := N.of_nat (List.length twoRules) in
  let pf := toTab emptyPF (List.map (fun row => match row with
    | Some (r,_,_,_) => linkPF s r | _ => emptyPF end) allPF) in
  let sk := toTab emptySK (List.map (fun '(i,row) => match row with
    | Some (r,_,_) => mkSK r (2*i) (2*i+1) | _ => emptySK end) (combine (enum n) oneRules)) in
  let fmd := mkR2Tab s twoRules in
  let skIndex := indexes (fun e => let r := e.(ske_rule) in
    skKey r.(r1_bt) r.(r1_midCode) r.(r1_kr) r.(r1_tlCode)) sk n in
  let fmdIndex := indexes (fun e => let r := e.(r2e_rule) in
    fmdKey r.(r2_x2) r.(r2_kr) r.(r2_tlCode)) fmd nf in
  mkPT s.(sizeN) 3 n (2*n) nf s.(ways) tcTable exitTable midTable midPairs
    sk skIndex pf fmd fmdIndex (mkR2Tab s primary).
Definition generated := makeTables fullNet.

(* The generator only proposes a graph and witnesses.  Replay each
   proposed rule against the exact symbolic semantics. *)
Definition hSK := toTab (0,O) (List.map (fun x => match x with
  | Some (_,a,h) => (a,h) | _ => (0,O) end) oneRules).
Definition hPF := toTab (0,0,O) (List.map (fun x => match x with
  | Some (_,c,d,h) => (c,d,h) | _ => (0,0,O) end) allPF).
Definition replay2 (rows : list (option (Rule2Blk*N*N*N*N*nat*nat))) :=
  toTab (0,0,0,0,O,O) (List.map (fun x => match x with
  | Some (_,a,b,c,d,h,g) => (a,b,c,d,h,g) | _ => (0,0,0,0,O,O) end) rows).
Definition hFmd := replay2 twoRules.
Definition hMain := replay2 primary.
Definition verifySK e (w : N*nat) :=
  let '(a,h) := w in check1Blk e.(ske_rule) a 0 h.
Definition verifyPF e (w : N*N*nat) :=
  let '(a,b,h) := w in checkPF e.(pfe_rule) a b h.
Definition verify2 e (w : N*N*N*N*nat*nat) :=
  let '(a,b,c,d,h,g) := w in check2Blk e.(r2e_rule) a b c d h g.
Lemma verifySK_sound e w : verifySK e w = true -> ValidSKEntry e.
Proof. destruct w as [a h]; now exists a,0,h. Qed.
Lemma verifyPF_sound e w : verifyPF e w = true -> ValidPFEntry e.
Proof. destruct w as [[a b] h]; now exists a,b,h. Qed.
Lemma verify2_sound e w : verify2 e w = true -> ValidRule2Entry e.
Proof. destruct w as [[[[[a b] c] d] h] g]; now exists a,b,c,d,h,g. Qed.

Definition validCheck td :=
  checkTCTblAndExits td &&
  checkAllN (checkWayEntry td.(pt_wayTbl) td.(pt_numWays)) 0 td.(pt_numWays) &&
  checkAllN (fun i => verifySK (atN td.(pt_skTbl) i) (atN hSK i)) 0 td.(pt_numSK) &&
  checkAllN (fun i => verifyPF (atN td.(pt_pfTbl) i) (atN hPF i)) 0 td.(pt_numPF) &&
  checkAllN (fun i => verify2 (atN td.(pt_fmdTbl) i) (atN hFmd i)) 0 td.(pt_numFmd) &&
  checkAllN (fun i => verify2 (atN td.(pt_nk3ATbl) i) (atN hMain i)) 0 100.

Lemma validCheck_sound td : validCheck td = true -> ValidTables td.
Proof.
  unfold validCheck, checkTCTblAndExits. intro H.
  apply Bool.andb_true_iff in H as [H ha].
  apply Bool.andb_true_iff in H as [H hf].
  apply Bool.andb_true_iff in H as [H hp].
  apply Bool.andb_true_iff in H as [H hr].
  apply Bool.andb_true_iff in H as [H hw].
  apply Bool.andb_true_iff in H as [hc hm].
  constructor; intros i hi.
  - exact (checkWayEntry_sound (checkAllN_sound hw i (N.le_0_l _) hi)).
  - pose proof (checkAllN_sound hc i (N.le_0_l _) hi) as B.
    apply Bool.andb_true_iff in B. exact (proj1 B).
  - pose proof (checkAllN_sound hc i (N.le_0_l _) hi) as B.
    apply Bool.andb_true_iff in B. intros r l. exact (checkAllN_sound (proj2 B) r (N.le_0_l _) l).
  - exact (checkAllN_sound hm i (N.le_0_l _) hi).
  - exact (verifySK_sound _ _ (checkAllN_sound hr i (N.le_0_l _) hi)).
  - exact (verifyPF_sound _ _ (checkAllN_sound hp i (N.le_0_l _) hi)).
  - exact (verify2_sound _ _ (checkAllN_sound hf i (N.le_0_l _) hi)).
  - exact (verify2_sound _ _ (checkAllN_sound ha i (N.le_0_l _) hi)).
Qed.

Lemma checkProof_sound td start hops t :
  validCheck td = true -> closedGraph td = true ->
  entryCheck td start hops 921 t 130 334 = true -> ~halts tm c0.
Proof.
  intros valid closed init. pose proof (validCheck_sound td valid) as v.
  destruct (entry_ok v init) as (s & H & I). rewrite <- encode_init.
  refine (multistep_nonhalt tm _ (encode s) H _).
  exact (progress_nonhalt_cond tm StateX s encode (InInv td)
    (inInv_progress v closed) I).
Qed.

Definition startRoute := route fullNet false initialTail.

Theorem nonhalt: ~halts tm c0.
Proof.
  refine (checkProof_sound generated (fst (fst startRoute)) (snd (fst startRoute))
    initialTail _ _ _); Helper.native_check_eq.
Qed.

End TM1.
