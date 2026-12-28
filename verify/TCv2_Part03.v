Require Import List.
From BusyCoq Require Import Individual62.
Require Import NArith.
From BusyCoq Require Import TC62.

Definition TC_param (T:N) := [([T],O)].

Ltac solve_TC T :=
  apply (decide_TC_spec _ (TC_param T));
  native_cast_no_check (eq_refl true).
















Lemma tm19: ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0LD_1LA1LC_0RB0LF_1RE---") c0.
Proof. solve_TC 2580144533%N. Time Qed.

Lemma tm20: ~halts (TM_from_str "1RB0LE_0RC1RA_1RD0RF_1LA0LE_0LD0LC_0RA---") c0.
Proof. solve_TC 1403289720%N. Time Qed.



Lemma tm23: ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RA_0LA0RF_0RC0RD_0RA---") c0.
Proof. solve_TC 981368237%N. Time Qed.


































