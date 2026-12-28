From BusyCoq Require Import Individual62.
Require Import Lia.
Require Import ZArith.
Require Import String.
From BusyCoq Require Import Inductive.

Module Inductive62 := Inductive BB62.
Import Inductive62.

Ltac solve_hlin_nonhalt_T T :=
  apply (decide_hlin_nonhalt_spec config_limited_repeater_size T);
  [ apply Config_WF_simple; reflexivity
  | vm_cast_no_check (eq_refl true)].

Ltac solve_hlin_nonhalt :=
  match goal with
  | |- ~halts (TM_from_str ?x) c0 =>
    idtac x;
    (solve_hlin_nonhalt_T 1000000%N)
  end.















Lemma nonhalt17: ~halts (TM_from_str "1RB0RA_1LC0RF_0RD0LB_0RF0LE_0LD---_1RA0LA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt18: ~halts (TM_from_str "1RB---_1RC1RB_0LD1LC_1RF1LE_1LA0LD_0RF0RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt20: ~halts (TM_from_str "1RB0RE_1RC0RD_1LD1LF_0LE1LA_0RA0LC_---0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt21: ~halts (TM_from_str "1RB1RD_1LC0RD_---1LA_1LE1RA_0LE0LF_0RC1LF") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt23: ~halts (TM_from_str "1RB1RF_0LC0RC_1LE0RD_1LB---_1RA0RF_0RE0LB") c0.
Proof. solve_hlin_nonhalt. Time Qed.






Lemma nonhalt29: ~halts (TM_from_str "1RB0LE_0LC0RA_0LE0RD_0RC---_1LF0RF_1LA0LF") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt32: ~halts (TM_from_str "1RB0LF_1LC0LD_1LE1LD_0LB0RE_0RA0LA_1RE---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt33: ~halts (TM_from_str "1RB0RA_1LC1RB_1RF0LD_1LA1LE_0LB1LD_---0RC") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt34: ~halts (TM_from_str "1RB1LC_0RC1RE_1LD1LF_1LE0RA_0LA0LD_0RB---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt35: ~halts (TM_from_str "1RB1RE_1RC1LC_1LD0RE_0LE0LB_1RF0LC_1RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt40: ~halts (TM_from_str "1RB0RF_0RC0RF_0LD0RA_1LE---_1LA0LD_1LD1RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt41: ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LA0LE_1LF1LD_---0LD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt42: ~halts (TM_from_str "1RB1LF_1LC0RD_0LE1RD_0RB1RD_---0LA_0LA1LA") c0.
Proof. solve_hlin_nonhalt. Time Qed.















