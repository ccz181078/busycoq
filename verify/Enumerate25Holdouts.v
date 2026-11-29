From Coq Require Import List String PeanoNat.
From BusyCoq Require Import Helper Individual25 Enumerate25 Enumerate25Proof
  EnumerateQueue Enumerate25Reduction Enumerate25Certificates.
Import ListNotations Enumerate25Proof.Enumerate25Proof.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Close Scope sym_scope.

Definition holdouts37 : list string :=
  ["1RB2LA4RA1LA3LA_0LA3RB3LB2RB---";
   "1RB2LA1LA4RA2LA_0LA3RB3LB2RB---";
   "1RB2LA3LA4RA1LA_0LA3LB3RB1RB---";
   "1RB2LA4RA1LA3LA_0LA2RB3RB2LB---";
   "1RB2LA0RB4LB1RA_1LA3RA1RA---0LA";
   "1RB3RB1LB2RA---_2LA2RB1LA4LB0RA";
   "1RB3RB---4RA2RA_2LA2RA3LB4LB1LB";
   "1RB3RB---3LA1RA_2LA3RA4LB0LB1LB";
   "1RB3RB---3LA1RA_2LA3RA4LB0LB0LA";
   "1RB3LB4LA0LB---_2LA0LA1RB0RA3RA";
   "1RB3LB---4LA1RB_2LA4LA4LB3RB1RA";
   "1RB2RB4LA2RA1LA_2LA4RA3LA---3RA";
   "1RB2LB3LA0RA1LB_2LA4RA3RB3LA---";
   "1RB3LA3LB0RB0LA_2LA4RB1LB1RA---";
   "1RB3LA1LA2RB2RA_2LA4RA3LB1RA---";
   "1RB2RA3LA---2LB_2LA4RA4RB0RB0LA";
   "1RB2RA3LA4LA2RB_2LA---3LB1RA3RA";
   "1RB2RA3LA4LA2RB_2LA3RB---0RA1LA";
   "1RB2RA3LA4LA2RB_2LA3RA---0RA1LA";
   "1RB2RA3LB---2LB_2LA0LA4RB0RB1LA";
   "1RB2RA3LB4LA---_2LA0RB1LA2RB0RA";
   "1RB2LA0RB0LB3LB_2LA4RB3RA0RA---";
   "1RB3RB1LA2LA3RA_1LB2RA4RB0LA---";
   "1RB3RA3RB4LA1LA_1LB2LA1LA---1RB";
   "1RB2RA4LA1RB4RB_1LB2LA3RA---0LB";
   "1RB4RB4RA1LA3LA_1LB2LA3RB2RB---";
   "1RB2LA4LA1RA1LA_2LB3RB4RB---2RA";
   "1RB2RB3LA4LA1LA_2LB3RA---4RA1RB";
   "1RB---4RB2RB4LA_2LB3LA3LB0RA0RB";
   "1RB---3LB4RB0LA_2LB3LA3RB4RA0RA";
   "1RB---3RA2LA2RB_2LB3LA4LB4RA0RA";
   "1RB4LA1RA1RB1LA_2LB3LA---4RA2RB";
   "1RB3LA1LA1RA3RA_2LB2RA---4RB1LB";
   "1RB3LA1LA1RA1RA_2LB2RA---4RB1LB";
   "1RB---4LB1RA4RA_2LB2LA3RA4LB0RB";
   "1RB---4LB0LA4RA_2LB2LA3RA4LB0RB";
   "1RB---0RB0LA2RA_2LB2LA3RA4LB0LB"].

Local Lemma one_hole_each : Forall (fun s => missing (TM_from_str s) = 1) holdouts37.
Proof. repeat constructor. Qed.

Local Definition batch_sizes : list nat := List.repeat 104 64.

Local Lemma frontier_fits :
  List.length (fst q_0) <= fold_right Nat.add 0 batch_sizes.
Proof. apply Nat.leb_le. native_check_eq. Qed.

Lemma unresolved_exact : unresolved certificates holdout_list = holdouts37.
Proof.
  rewrite (holdout_chunks _ frontier_fits).
  native_check_eq.
Qed.

Theorem bb25_from_37_holdouts :
  Forall (fun s => decided (TM_from_str s)) holdouts37 ->
  forall tm, I.halts tm I.c0 \/ ~ I.halts tm I.c0.
Proof. exact (reduce_to_holdouts certificates holdouts37 unresolved_exact one_hole_each). Qed.

Print Assumptions bb25_from_37_holdouts.
