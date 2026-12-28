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

Lemma nonhalt5: ~halts (TM_from_str "1RB0LC_0RC1RE_0LD1RB_1LA1LC_0RF---_1LF0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt22: ~halts (TM_from_str "1RB1RF_0LC1RE_0RD0LB_1RA---_1LC0RC_0RB1RF") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt26: ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RA_0LA1RF_0RC0RD_0RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt35: ~halts (TM_from_str "1RB0RC_1RC1RA_1RD1LC_1LD0LE_---1LF_0RF1LA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt37: ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0LF_0RE0RC_1LE0LA_---1RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt48: ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0LB_1LE0LD_1RC1RA_0RE---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt53: ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_1LC---_1LA0LB_1LA0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt61: ~halts (TM_from_str "1RB1LB_0RC0LA_1LD1RE_0LA0LF_1RC1RF_---0LA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt62: ~halts (TM_from_str "1RB0LF_0LC0RE_0LA1LD_1RB1LB_1RD0RD_0LE---") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt79: ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RE_0LC1LC_0RA0RF_1LE---") c0.
Proof. solve_hlin_nonhalt. Time Qed.







Lemma nonhalt104: ~halts (TM_from_str "1RB1LF_0RC0LA_1RD---_1LE0RE_1RC1LF_0LB1LD") c0.
Proof. solve_hlin_nonhalt. Time Qed.





Lemma nonhalt111: ~halts (TM_from_str "1RB0LB_0RC0RF_0LD0RF_1LE---_0LA1LC_0RA0RC") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt113: ~halts (TM_from_str "1RB1RC_0LA1LD_0RD0RC_1LE0RA_0LF---_1LB0LD") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt117: ~halts (TM_from_str "1RB1RA_0RC---_1RD0LC_0RE0RD_1LF0RA_1LF1LC") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt119: ~halts (TM_from_str "1RB0RA_0LC0LA_0LD1LB_1RE1LF_1RE1LA_---1LC") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt121: ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0LE_1RA0LC_1RC0LB_1RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt122: ~halts (TM_from_str "1RB1LA_1LC0RE_0LE1RD_0LA1RC_---0RF_1LF0LA") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt131: ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RE1RE_1RF0RB_1RA0RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt138: ~halts (TM_from_str "1RB0LD_1LC0RF_1LE1LD_1LB---_1RB0RA_0RD0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt140: ~halts (TM_from_str "1RB1LE_1RC0RA_0LD1LD_1RF1LE_0LD0LC_0RB---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt142: ~halts (TM_from_str "1RB0RF_1RC1LF_0LD1LC_1RF0LE_---1LB_0RA1RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt145: ~halts (TM_from_str "1RB1RC_1LC1LE_1LA0LD_0LC0LB_---1RF_0RA0RF") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt167: ~halts (TM_from_str "1RB0RC_1LC1LE_1RD0LB_---0RA_1LF0RF_1LF1RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt177: ~halts (TM_from_str "1RB1RF_0RC0RB_1RD0LE_1RE0RA_1LC0LE_0RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt180: ~halts (TM_from_str "1RB0LF_1LC1RD_0LE0RB_0RC1RA_1LA---_1LE1RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt181: ~halts (TM_from_str "1RB0RD_0RC0RE_1LD1RB_0LE1RF_1RA0LC_---1LE") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt189: ~halts (TM_from_str "1RB1RF_1LC0LE_1RA0LD_1LA0LB_1LC0RF_1RC---") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt199: ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RB1RF_1LB0RC_---1RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt202: ~halts (TM_from_str "1RB0LE_1RC0LC_1LD1LE_---0LA_0LB1RF_1RB0RF") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt203: ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RB0RF_1LB0RC_---1LC") c0.
Proof. solve_hlin_nonhalt. Time Qed.






Lemma nonhalt223: ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RD_0LA0RF_1LA0RD_---0LC") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt239: ~halts (TM_from_str "1RB---_1RC0LE_1RD1RA_1LB0LF_0RB0LD_1LB0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt240: ~halts (TM_from_str "1RB0LF_1LC0RF_1LE1LD_1LB---_1RB0RA_1LB0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt259: ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1LA1LB_0RE1RF_1RD0LE") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt264: ~halts (TM_from_str "1RB0RE_1RC0LF_1LD---_0LE0LD_1LF0RF_1RA0LF") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt265: ~halts (TM_from_str "1RB0LC_0RC0RB_1RD0LE_1LA0RE_1LF0RE_1LD---") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt281: ~halts (TM_from_str "1RB0RC_1LC1LE_1RE0LD_1RA0LF_1LB0RA_1LB---") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt285: ~halts (TM_from_str "1RB0RD_1LC0RA_1LA1LB_---1RE_1LF0RF_1RB0LB") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt295: ~halts (TM_from_str "1RB1RF_1LC0LD_1LA0LC_0RB1RE_0RA---_1RD0LB") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt296: ~halts (TM_from_str "1RB---_1RC0RD_1LD0LE_1RF0LC_1LD0RA_0RA0RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.















































































































































































































































































































































