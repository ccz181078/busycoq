Require Import List.
From BusyCoq Require Import Individual62.
Require Import NArith.
From BusyCoq Require Import TC62.

Definition TC_param (T:N) := [([T],O)].

Ltac solve_TC T :=
  apply (decide_TC_spec _ (TC_param T));
  native_cast_no_check (eq_refl true).




































Lemma tm47: ~halts (TM_from_str "1RB1RE_1LC1RD_1LE0LD_0LC0RF_1RA0RA_1LD---") c0.
Proof. solve_TC 2580144110%N. Time Qed.


Lemma tm49: ~halts (TM_from_str "1RB0LF_0LC0RF_0LA1RD_0RE---_1LC1RA_0RE0RC") c0.
Proof. solve_TC 1159143601%N. Time Qed.

Lemma tm50: ~halts (TM_from_str "1RB0LA_1RC1LA_1RD1RF_1LB0RE_---0RF_0RB1RB") c0.
Proof. solve_TC 923150391%N. Time Qed.

Lemma tm51: ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LE_0LA0LB_0LC---") c0.
Proof. solve_TC 981368293%N. Time Qed.














