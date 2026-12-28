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
    solve_hlin_nonhalt_T 100000%N
  end.





Lemma nonhalt264: ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LE0RB_0LF1RA_0RA1LD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt313: ~halts (TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA---_1RA1RF_1LF0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.







Lemma nonhalt628: ~halts (TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA---_0RE1RF_1LF0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt647: ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RE_---1LA_1LF1RE_1RC0LB") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt753: ~halts (TM_from_str "1RB0RD_1LC0LF_0RA0LB_1RE---_1RA1RD_0RC0LA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt823: ~halts (TM_from_str "1RB1RE_1LC0LD_1RD0LB_0RF0RE_1RA1RC_0LB---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt853: ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1RE_0LA1LF_1RC1RB_---1LD") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt891: ~halts (TM_from_str "1RB1LD_0LC0RE_0RD0LD_1LA1RE_1LC1RF_---0LB") c0.
Proof. solve_hlin_nonhalt. Time Qed.






Lemma nonhalt962: ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LB_0RE1LD_---1RF_1RC0LA") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt1096: ~halts (TM_from_str "1RB0RF_0LC0RA_1LA0LD_1LE---_1LC1LD_0LB0RC") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt1348: ~halts (TM_from_str "1RB1LE_1LC1RA_---0LD_1LA1LD_1RF0RC_0RB0RF") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt1537: ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1LA0LB_1RF0LF_1LD1RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt2000: ~halts (TM_from_str "1RB1RF_1LC0RD_---1LD_1RE0LE_1LF0LA_1RA0LC") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt2111: ~halts (TM_from_str "1RB0RA_0LC1RE_1LA1LD_0LB1LE_1LB1LF_---1RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt2310: ~halts (TM_from_str "1RB1LE_0LC1RD_1RF1LD_0RA0LE_1LC0RA_---0RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.









Lemma nonhalt3060: ~halts (TM_from_str "1RB1RE_1LC0RA_---0LD_1LA0RB_1RB0LF_---1LD") c0.
Proof. solve_hlin_nonhalt. Time Qed.
