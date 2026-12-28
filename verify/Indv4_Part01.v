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

Lemma nonhalt1: ~halts (TM_from_str "1RB1RF_0RC1RD_0LD0RA_1LE0LC_1LA0LB_---0LC") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt3: ~halts (TM_from_str "1RB0LC_1LC---_1LD1LC_0RE1RD_1LF1RF_0LA0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt4: ~halts (TM_from_str "1RB1LE_0RC1RD_1RD---_0LA0LF_1LF1RD_0LD0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt5: ~halts (TM_from_str "1RB1LF_1LC0RC_0LE1RD_0RB1RD_---0LA_0LA1LA") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt9: ~halts (TM_from_str "1RB---_0RC0LE_1RD1RC_1LB1RA_0LF1LB_1RF0RC") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt11: ~halts (TM_from_str "1RB1LA_1LC0RE_1LF1LD_0LE0LC_1RA1RE_---0LD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt12: ~halts (TM_from_str "1RB1LD_1RC0RC_1LD0RE_0LB1RB_1LF0LA_0LE---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt14: ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB1LB_0RA---_0LF0RC") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt15: ~halts (TM_from_str "1RB0RD_1RC0RC_1LD0RF_---0LE_1LB1LE_0RA0LA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt16: ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RA_0LA---_0RC0RF_0LA1RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.








































