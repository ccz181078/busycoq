Require Import List.
From BusyCoq Require Import Individual62.
Require Import NArith.
From BusyCoq Require Import TC62.

Definition TC_param (T:N) := [([T],O)].

Ltac solve_TC T :=
  apply (decide_TC_spec _ (TC_param T));
  native_cast_no_check (eq_refl true).














Lemma tm16: ~halts (TM_from_str "1RB0LE_1LB0RC_0RF1RD_1LA1RD_1LA1LE_---0RB") c0.
Proof. solve_TC 2711621004%N. Time Qed.

Lemma tm18: ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0RC_1RE1RC_0LF1RB_---1LE") c0.
Proof. solve_TC 1629017566%N. Time Qed.







































