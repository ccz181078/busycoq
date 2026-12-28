Require Import List.
From BusyCoq Require Import Individual62.
Require Import NArith.
From BusyCoq Require Import TC62.

Definition TC_param (T:N) := [([T],O)].

Ltac solve_TC T :=
  apply (decide_TC_spec _ (TC_param T));
  native_cast_no_check (eq_refl true).












































Lemma tm55: ~halts (TM_from_str "1RB0RD_1LC0LD_0RA1LD_1LB1LE_1RF0RC_---1RE") c0.
Proof. solve_TC 4923778803%N. Time Qed.










