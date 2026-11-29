From Coq Require Import List String PeanoNat.
From BusyCoq Require Import Helper Enumerate33 Enumerate33Proof
  EnumerateQueue Enumerate33Reduction Enumerate33Certificates.
Import ListNotations Enumerate33Proof.Enumerate33Proof.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Close Scope sym_scope.
Set Default Goal Selector "!".

(* BEGIN SHARDS *)
Lemma block_0 : unresolved certificates (holdout_i 0 2500) =
  [].
Proof. native_check_eq. Qed.

Lemma block_1 : unresolved certificates (holdout_i 2500 2500) =
  ["1RB2LC1RC_2LC---2RB_2LA0LB0RA"; "1RB2RA1LC_2LC1RB2RB_---2LA1LA"].
Proof. native_check_eq. Qed.

Lemma block_2 : unresolved certificates (holdout_i 5000 2500) =
  ["1RB0LB0RC_2LC2LA1RA_1RA1LC---"].
Proof. native_check_eq. Qed.

Lemma block_3 : unresolved certificates (holdout_i 7500 2500) =
  [].
Proof. native_check_eq. Qed.

Lemma block_4 : unresolved certificates (holdout_i 10000 2500) =
  [].
Proof. native_check_eq. Qed.

Lemma block_5 : unresolved certificates (holdout_i 12500 2500) =
  [].
Proof. native_check_eq. Qed.

Lemma block_6 : unresolved certificates (holdout_i 15000 2500) =
  [].
Proof. native_check_eq. Qed.

Lemma block_7 : unresolved certificates (holdout_i 17500 2500) =
  [].
Proof. native_check_eq. Qed.

Lemma block_8 : unresolved certificates (holdout_i 20000 2500) =
  ["1RB2LA1LA_2LA0RA2RC_---0LC2RA"; "1RB2LA1LA_2LA0RA2RC_---1RB2RA"].
Proof. native_check_eq. Qed.

Lemma block_9 : unresolved certificates (holdout_i 22500 2500) =
  [].
Proof. native_check_eq. Qed.

Lemma block_10 : unresolved certificates (holdout_i 25000 2500) =
  ["1RB1LB2LC_1LA2RB1RB_---0LA2LA"].
Proof. native_check_eq. Qed.

Lemma block_11 : unresolved certificates (holdout_i 27500 2500) =
  [].
Proof. native_check_eq. Qed.
(* END SHARDS *)

Local Definition batch_sizes : list nat := List.repeat 2500 12.

Local Lemma frontier_fits :
  List.length (fst q_0) <= fold_right Nat.add 0 batch_sizes.
Proof. apply Nat.leb_le. native_check_eq. Qed.

Local Lemma batch_positions : intervals 0 batch_sizes =
  [(0,2500); (2500,2500); (5000,2500); (7500,2500); (10000,2500); (12500,2500);
   (15000,2500); (17500,2500); (20000,2500); (22500,2500); (25000,2500); (27500,2500)].
Proof. native_check_eq. Qed.

Local Lemma unresolved_app certs l r :
  unresolved certs (l ++ r) = unresolved certs l ++ unresolved certs r.
Proof. apply filter_app. Qed.

Local Lemma unresolved_nil certs : unresolved certs [] = [].
Proof. reflexivity. Qed.

Local Opaque holdout_i unresolved certificates.

Lemma unresolved_exact : unresolved certificates holdout_list = holdouts.
Proof.
  rewrite (holdout_chunks _ frontier_fits), batch_positions.
  cbn [List.map List.rev List.concat List.app].
  rewrite !unresolved_app.
  rewrite block_11, block_10, block_9, block_8, block_7, block_6,
    block_5, block_4, block_3, block_2, block_1, block_0.
  now rewrite unresolved_nil.
Qed.

From BusyCoq Require Import Individual33.
From BusyCoq Require BB33HoldoutPairs.

Theorem bb33_from_six_holdouts :
  Forall (fun s => I.halts (TM_from_str s) I.c0 \/ ~ I.halts (TM_from_str s) I.c0) holdouts ->
  forall tm, I.halts tm I.c0 \/ ~ I.halts tm I.c0.
Proof. exact (reduce_to_six certificates unresolved_exact). Qed.

Definition four_holdouts : list string :=
  ["1RB1LB2LC_1LA2RB1RB_---0LA2LA";
   "1RB2LA1LA_2LA0RA2RC_---0LC2RA";
   "1RB0LB0RC_2LC2LA1RA_1RA1LC---";
   "1RB2RA1LC_2LC1RB2RB_---2LA1LA"].

Local Lemma decided_eqv u v : (I.halts u I.c0 <-> I.halts v I.c0) -> decided u -> decided v.
Proof. unfold decided; tauto. Qed.

Theorem bb33_from_four_holdouts :
  Forall (fun s => decided (TM_from_str s)) four_holdouts ->
  forall tm, I.halts tm I.c0 \/ ~ I.halts tm I.c0.
Proof.
  intro H. apply bb33_from_six_holdouts.
  change (Forall (fun s => decided (TM_from_str s)) holdouts).
  unfold four_holdouts in H. unfold holdouts.
  rewrite !Forall_cons_iff in H. rewrite !Forall_cons_iff.
  destruct H as (D397 & D531 & D153 & D829 & _).
  assert (D532 := decided_eqv _ _ BB33HoldoutPairs.WilyCoyote.eqv D531).
  assert (D758 := decided_eqv _ _ BB33HoldoutPairs.RelabelledPair.eqv D153).
  refine (conj D397 (conj D531 (conj D532 (conj D153 (conj D758 (conj D829 _)))))).
  constructor.
Qed.

Print Assumptions bb33_from_four_holdouts.
