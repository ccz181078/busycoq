From BusyCoq Require Import Individual62.
Require Import Lia.
Require Import ZArith.
Require Import String.
From BusyCoq Require Import Inductive.

Module Inductive62 := Inductive BB62.
Import Inductive62.

Ltac solve_hlin_nonhalt_T T :=
  apply (decide_hlin_nonhalt_spec default_config T);
  [ apply Config_WF_simple; reflexivity
  | native_cast_no_check (eq_refl true)].

Ltac solve_hlin_nonhalt :=
  match goal with
  | |- ~halts (TM_from_str ?x) c0 =>
    idtac x;
    (solve_hlin_nonhalt_T 10000000%N)
  end.




























Lemma nonhalt38: ~halts (TM_from_str "1RB0LC_1RC1LD_1LD0LC_1RE1LB_0RF0RE_1RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt39: ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LA_0RE0RC_1RA0RF_1RE---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt40: ~halts (TM_from_str "1RB0LD_0RC0RA_1RD0RF_1RE0LA_1LD1RA_1RC---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt41: ~halts (TM_from_str "1RB---_1RC0LD_1RD1LE_1LE0LD_1RF1LC_0RA0RF") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt42: ~halts (TM_from_str "1RB0RD_1RC1RA_1LD0RE_1RF0LE_1LA1LC_---0RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt43: ~halts (TM_from_str "1RB1LC_1LA0RC_1LD0RB_0LE0LC_1LB0LF_1LE---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt44: ~halts (TM_from_str "1RB1LC_1LA1RD_1LA1LD_1RE0LA_1RC0RF_---0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt47: ~halts (TM_from_str "1RB0LF_0RC1RA_1LD0RB_1LE---_0LD0LA_1LF0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.
