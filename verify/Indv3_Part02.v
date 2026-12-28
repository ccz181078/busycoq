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
  | vm_cast_no_check (eq_refl true)].

Ltac solve_hlin_nonhalt :=
  match goal with
  | |- ~halts (TM_from_str ?x) c0 =>
    idtac x;
    (solve_hlin_nonhalt_T 1000000%N)
  end.































































































Lemma nonhalt318: ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LA_0LA1RA_0RD0RF_---0LD") c0.
Proof. solve_hlin_nonhalt. Time Qed.





Lemma nonhalt346: ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LF_0RD0LC_1RA---_1LA0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt352: ~halts (TM_from_str "1RB0RF_0RC0LE_1LC0LD_1RA1LD_0RB1LB_---0RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt366: ~halts (TM_from_str "1RB1LF_0RC0RA_1LD0RA_0RD1LE_1LF---_0LA0LC") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt368: ~halts (TM_from_str "1RB1RA_1LC1LE_1RE1LD_0LB0LF_---0RA_0RD1LF") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt372: ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_0LE1LB_0RA0LC_1RA1LD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt375: ~halts (TM_from_str "1RB1LE_0LC0RF_---1LD_0RA1RE_1LA0LB_1RD1RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt376: ~halts (TM_from_str "1RB0LC_1LA1LC_1LA1RD_0LB1RE_0RF1RA_---1RC") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt380: ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_0RE0RA_1LF1RD_0LA0LE") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt388: ~halts (TM_from_str "1RB---_1LC0RC_1RF1RD_0RB1LE_1LB0LE_1RA1RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt392: ~halts (TM_from_str "1RB1RF_0RC0LB_1LD0RA_1LE1RE_1RC1RB_0RD---") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt405: ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LA_0LA1RA_0RD0RF_---1RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt408: ~halts (TM_from_str "1RB0RF_1RC0LD_0LD0RE_1LA1LB_0RA---_0RC1LD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt411: ~halts (TM_from_str "1RB1RC_1LB0RA_1LD1RA_---0LE_1LF0LC_0LA0LF") c0.
Proof. solve_hlin_nonhalt. Time Qed.











Lemma nonhalt463: ~halts (TM_from_str "1RB1RD_0RC0LF_1LD0RF_0LE1LC_1RA0LD_---1RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt467: ~halts (TM_from_str "1RB0LD_1LC0RF_1LE1LD_1LB---_1RB0RA_1RB0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt472: ~halts (TM_from_str "1RB0RC_0LC1RA_0LD1LC_1LE0LF_1LA0RF_---0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt486: ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LB_1RF0RE_0RC---_0RB0LC") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt490: ~halts (TM_from_str "1RB---_1RC1RD_1LD0RF_1RB0LE_0LC1LC_0RA0LC") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt494: ~halts (TM_from_str "1RB1RE_0RC0RA_0LD0RD_1LE---_0LB0LF_1LA1LF") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt506: ~halts (TM_from_str "1RB1LD_1RC0LA_0RD1RF_1LE0RE_0LB0LA_---1RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt524: ~halts (TM_from_str "1RB0RC_0LC1LE_0RD1LB_1RA1RC_0LF---_1RF0LA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt533: ~halts (TM_from_str "1RB0RE_0RC1RE_1LB1LD_0LE0LD_1RF0LC_0RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt542: ~halts (TM_from_str "1RB1LD_1RC0LA_0RD1RF_1LE0RE_0LB0LA_---0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt548: ~halts (TM_from_str "1RB0LE_1LC0LD_0LE1LD_0LB0RF_1RF---_0RA0LA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt555: ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LE---_1RA1LF_0LB0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt559: ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RB1RE_0RF0RC_0LB---") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt566: ~halts (TM_from_str "1RB0LD_1LC0RF_1LE1LD_1LB---_1RB0RA_1LD0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt573: ~halts (TM_from_str "1RB0RE_1LC1RA_1LA0LD_1LB0RF_0RD0RA_0RC---") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt581: ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB1LE_0RA---_0LF0RC") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt584: ~halts (TM_from_str "1RB0RA_1LC0LD_1RA0LB_0LE0RC_0RF0LF_1LB---") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt602: ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LA_0LB0LF_0LB---") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt612: ~halts (TM_from_str "1RB0RD_1LC0RA_1LA0LC_0RE0LB_0LF0RF_1RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt618: ~halts (TM_from_str "1RB0LE_1LC0RD_0LD0LC_1LA0RE_1RF0LE_1RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.






























































































































































































































































