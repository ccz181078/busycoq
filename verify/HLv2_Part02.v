From BusyCoq Require Import Individual62.
Require Import Lia.
Require Import ZArith.
Require Import String.
From BusyCoq Require Import Inductive.

Module Inductive62 := Inductive BB62.
Import Inductive62.

Ltac solve_hlin_nonhalt_T T T0 bsz :=
  apply (decide_hlin_nonhalt_spec (config_arithseq_fixed_block_size T0 bsz 0) T);
  [ apply Config_WF_simple; reflexivity
  | vm_cast_no_check (eq_refl true)].

Ltac solve_hlin_nonhalt bsz :=
  match goal with
  | |- ~halts (TM_from_str ?x) c0 =>
    idtac x;
    (solve_hlin_nonhalt_T 500000%N 0%N bsz)
  end.




























Lemma nonhalt57: ~halts (TM_from_str "1RB1LA_1LC0RA_0LF0LD_1LE1LA_1RB1LC_---0LE") c0.
Proof. solve_hlin_nonhalt 3. Time Qed.


Lemma nonhalt59: ~halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_1LA1LA_1RB1LA_---0LA") c0.
Proof. solve_hlin_nonhalt 3. Time Qed.

Lemma nonhalt60: ~halts (TM_from_str "1RB1LE_1LC0RA_0LF0LD_1LE1LA_1RB1LC_---0LE") c0.
Proof. solve_hlin_nonhalt 3. Time Qed.



Lemma nonhalt65: ~halts (TM_from_str "1RB0RF_0LC1LF_---1LD_0LE0LF_0LF0LF_1RA0LB") c0.
Proof. solve_hlin_nonhalt 5. Time Qed.

Lemma nonhalt66: ~halts (TM_from_str "1RB---_1RC1RF_1LD0RA_1RF0LE_1RA0LC_1LD0RD") c0.
Proof. solve_hlin_nonhalt 3. Time Qed.

Lemma nonhalt67: ~halts (TM_from_str "1RB1LF_1LC1RA_1LE0LD_1LC0RE_1RF1RD_---0RB") c0.
Proof. solve_hlin_nonhalt 2. Time Qed.




Lemma nonhalt72: ~halts (TM_from_str "1RB1LA_1RC1RB_1LD1RF_---0LE_0RF0LB_1RA0RC") c0.
Proof. solve_hlin_nonhalt 2. Time Qed.

Lemma nonhalt73: ~halts (TM_from_str "1RB0RE_1LC1RD_1LA1LB_---1RA_1RC1LF_0LF1LC") c0.
Proof. solve_hlin_nonhalt 3. Time Qed.


