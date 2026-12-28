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












































































































































































Lemma nonhalt631: ~halts (TM_from_str "1RB0RC_1LC1LF_1RD0LB_---0RE_1RB1RA_1LB0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt645: ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0RB0LE_1LD0LE_1RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt653: ~halts (TM_from_str "1RB0LD_1RC0LA_1RD0RF_1LB0LE_1LB0RA_1RC---") c0.
Proof. solve_hlin_nonhalt. Time Qed.








Lemma nonhalt690: ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1RA0LC_---0LD_0LD0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt694: ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0RF_1LE0RE_0LB0LA_---1RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt699: ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LF_0RA0LC_1RA---_1LA0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt701: ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1LF_1LF0LE_0LB---_0LA0RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt705: ~halts (TM_from_str "1RB0RA_0LC0LE_0RD1LB_1RA---_0LF0RD_1LC1LE") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt706: ~halts (TM_from_str "1RB0LA_1RC0RF_1RD0LA_1LE---_0LF0LE_1LA0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt718: ~halts (TM_from_str "1RB1LC_1LC0RA_0LD1LB_1RE0LE_0RB0LF_---1RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt723: ~halts (TM_from_str "1RB0LE_1LC0RA_0LD1LB_1RE0LE_0RB0LF_---0RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt729: ~halts (TM_from_str "1RB0LD_1LC0RF_1LE1RD_0RB0LC_0LA1LB_---0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt737: ~halts (TM_from_str "1RB0RE_0RC0RF_1RD0LE_1RE0RA_1LC0LE_0RC---") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt741: ~halts (TM_from_str "1RB0LF_1LB0RC_1RA0LD_1LE---_0LC1LF_0LA0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt745: ~halts (TM_from_str "1RB1LC_0LA0RD_0LD1LF_1RE---_1RB0LF_0LE0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.






Lemma nonhalt768: ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RB_1LE0RA_1LC1LF_1LD---") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt772: ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1LD_1RF1LE_0LD0LC_0RB---") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt775: ~halts (TM_from_str "1RB0LE_1LC1RE_0RD1RC_1LE0RF_0LA1LD_---1RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.





Lemma nonhalt799: ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1LE0LA_1RA0RF_1RA0LC") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt804: ~halts (TM_from_str "1RB0LE_1LC---_0LD0LC_1LE0RE_1RF0LE_1RA0RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt808: ~halts (TM_from_str "1RB1RD_0LC1RA_1RA1LB_1LD0RE_---1RF_1LF0LB") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt819: ~halts (TM_from_str "1RB0LF_0LC0RD_1LE1RD_0RC1LB_0LA0LC_1LA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt824: ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RB1RF_1LB0RC_---1LC") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt835: ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB1LF_0RA---_0LF0RC") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt837: ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1RB_0LB0RC_0RA1RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt845: ~halts (TM_from_str "1RB---_1LC0RC_1RA1LD_0LE1LB_0RA0LF_1RE1LD") c0.
Proof. solve_hlin_nonhalt. Time Qed.





Lemma nonhalt868: ~halts (TM_from_str "1RB1RD_1RC1LF_0RD0RB_1LE1RA_1LF---_0LB0LC") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt873: ~halts (TM_from_str "1RB1LE_0RC1RD_1RD---_0LA0LF_1LF0LB_0LD0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt882: ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1RA0LC_---0LD_1RA0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt884: ~halts (TM_from_str "1RB0LF_1RC1LE_0RD1RA_1LA0RE_0LA0RB_---0LD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt885: ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1LF_1RF0LA_1LC---_1LC0RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt891: ~halts (TM_from_str "1RB1LE_0RC0LA_1RD---_1LA0RF_0LB1LD_1RC1LE") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt902: ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1RC0LB_1RC---_1LC0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt912: ~halts (TM_from_str "1RB1RE_1LB0LC_1LA1RD_1RC0RA_---0LF_---1LC") c0.
Proof. solve_hlin_nonhalt. Time Qed.






Lemma nonhalt924: ~halts (TM_from_str "1RB0RB_0LC0LE_0RA1LD_1LC---_1LF1RC_1LA0LB") c0.
Proof. solve_hlin_nonhalt. Time Qed.






Lemma nonhalt946: ~halts (TM_from_str "1RB0LE_1LC0RA_0LD0LC_1RE0LE_0RB0LF_---0RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.







































































































































































