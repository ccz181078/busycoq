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











































Lemma nonhalt47: ~halts (TM_from_str "1RB1RF_1RC0LD_0RD0RB_1LE1RA_0LA1LC_0LE---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt48: ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1RC_0RD0RF_0RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt51: ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_1RE1RD_1LF0RE_0LC---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt52: ~halts (TM_from_str "1RB---_1RC0RA_1LD0LE_0LF0LE_1RA1LD_0RA0LC") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt54: ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE0LF_0LB0RC_0RA1RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt56: ~halts (TM_from_str "1RB1LA_1RC0RD_1LC0LA_1RE1RD_1LF0RE_0LC---") c0.
Proof. solve_hlin_nonhalt. Time Qed.



