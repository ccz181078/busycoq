Require Import List.
From BusyCoq Require Import Individual62.
Require Import NArith.
From BusyCoq Require Import TC62.

Definition TC_param (T:N) := [([T],O)].

Ltac solve_TC T :=
  apply (decide_TC_spec _ (TC_param T));
  native_cast_no_check (eq_refl true).

Lemma tm1: ~halts (TM_from_str "1RB---_1RC0RE_1LD1RF_0LE0LD_1RE0RC_1RA0RC") c0.
Proof. solve_TC 196238247%N. Time Qed.

Lemma tm2: ~halts (TM_from_str "1RB0RA_1LC0RB_1LF0LD_1LE---_1RA1LE_0LC0RF") c0.
Proof. solve_TC 202726523%N. Time Qed.

Lemma tm3: ~halts (TM_from_str "1RB1LF_0RC0RB_1LC0LD_1LE1LA_1LA---_1LD1LC") c0.
Proof. solve_TC 655286981%N. Time Qed.



Lemma tm6: ~halts (TM_from_str "1RB0RC_1RC0RE_1LD1RA_0LE0LD_1RF0RC_1RE---") c0.
Proof. solve_TC 359205467%N. Time Qed.


Lemma tm8: ~halts (TM_from_str "1RB1LF_1LC0RE_---1LD_1LE0LA_1LA1RE_0LD0LB") c0.
Proof. solve_TC 448799935%N. Time Qed.


Lemma tm11: ~halts (TM_from_str "1RB---_0RC0LA_1RD0RB_1LE0LE_1LF1LD_1RC1LB") c0.
Proof. solve_TC 2580145814%N. Time Qed.












































