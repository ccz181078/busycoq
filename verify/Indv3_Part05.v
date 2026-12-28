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






































































































































































































































































































































































Lemma nonhalt1333: ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RC_0RD0RF_0RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1336: ~halts (TM_from_str "1RB0RE_0LC0RD_0LD1LC_1RA0LA_1RF1LD_0RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.





Lemma nonhalt1357: ~halts (TM_from_str "1RB0LA_1RC---_1RD0LA_1LE0RF_0LF0LE_1LC0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1362: ~halts (TM_from_str "1RB0RC_1LC0LE_1RA0LD_1RC0LB_1LF0RD_---0LD") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt1381: ~halts (TM_from_str "1RB1LE_0RC1LA_1RD1RA_0LA0LF_1LB0LD_---0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1389: ~halts (TM_from_str "1RB1LB_0RC0LA_1LD1RE_1RB0LF_1RC1RF_---0LA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1392: ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1LC0LB_1RC---_1LC0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1395: ~halts (TM_from_str "1RB0LB_0RC0LF_1LD0RE_0LA1LC_1RC1LD_---0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt1402: ~halts (TM_from_str "1RB1RF_1RC1LB_0LC0LD_---1LE_0RE1LF_1RA0RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1408: ~halts (TM_from_str "1RB1RF_1LC0LE_1RA0LD_1RD0LB_1LC0RF_1RC---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1410: ~halts (TM_from_str "1RB0LD_1LC0RF_1LE1LD_1LB---_1RB0RA_1RC0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1423: ~halts (TM_from_str "1RB0LD_1LC0RF_1LE1LD_1LB---_1RB0RA_0LB0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt1437: ~halts (TM_from_str "1RB0RF_0RC0LD_1LD0RA_1LE0LC_1RC1RB_0RD---") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt1450: ~halts (TM_from_str "1RB1RC_0LC0LF_1RE1LD_1LE0LB_0RA1LC_---0RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt1463: ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_1LB1LD_1RF1RF_0RD0RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt1465: ~halts (TM_from_str "1RB1RF_0RC0RA_1RD---_1LE1LF_1RF1LD_1RA0LD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1475: ~halts (TM_from_str "1RB0RA_1LC0LD_1RA0LB_0LE0RC_1LB1LF_0LC---") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt1489: ~halts (TM_from_str "1RB0RE_1LC0RD_1LF1LD_1RA0LC_0RB1LD_0LA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1490: ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LF_1RD0LC_1RA---_1LA0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt1497: ~halts (TM_from_str "1RB---_1RC0RA_1RD0LE_1LC0RB_0RC0LF_1LE0LF") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt1504: ~halts (TM_from_str "1RB1RF_1LC1LF_0RE0RD_---1LE_1LB1RC_1RA0LB") c0.
Proof. solve_hlin_nonhalt. Time Qed.





Lemma nonhalt1522: ~halts (TM_from_str "1RB0LF_1LC0RF_1LE0LD_1LC---_1RB0RA_1LB0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.







Lemma nonhalt1554: ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LF_1LA0LC_1RA---_1LA0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1567: ~halts (TM_from_str "1RB1RC_0RC1RA_1LD0RA_1LE1LC_0LF0LD_1RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt1583: ~halts (TM_from_str "1RB0LD_1RC1LC_1LA1LF_1LF1LE_0LB---_0LA0RF") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt1591: ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1LB_1RC1RE_1RC1RF_1RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1598: ~halts (TM_from_str "1RB1RF_0RC0LA_1RD0RE_1LE1RC_---0LF_1LF0LB") c0.
Proof. solve_hlin_nonhalt. Time Qed.

