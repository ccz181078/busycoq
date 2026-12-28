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



































































































































































































































































Lemma nonhalt956: ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0RF_1LE1LF_0LA1LC_---0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt965: ~halts (TM_from_str "1RB1LE_0RC0RA_1LD0RF_0RA0LE_0LA1RD_1RC---") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt974: ~halts (TM_from_str "1RB1LF_0RC---_1RD0RE_0LE1LA_1RC1LF_0LA0LD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt975: ~halts (TM_from_str "1RB0RC_1LC0LC_0RE0RD_1RA1LE_0LB1RF_1RE---") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt978: ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RD_0LA0RF_1LA1RB_---1LE") c0.
Proof. solve_hlin_nonhalt. Time Qed.







Lemma nonhalt992: ~halts (TM_from_str "1RB0LB_0LC1RE_1LA1LD_0LC1LC_0RB0RF_---0RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt994: ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1LE0LF_1RA0LB_0LE---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt997: ~halts (TM_from_str "1RB---_0RC0LC_1RD0LA_1LE0LF_0LA1LF_0LD0RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt999: ~halts (TM_from_str "1RB0LB_0LC1RA_1RE1RD_0LE1RF_1LA1LD_---0RC") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt1017: ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RB_1LE---_1LF1LB_0RF0LC") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1018: ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LA0LB_1LD0RF_1RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt1039: ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_0LE0LB_1RC---_1LC0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.






Lemma nonhalt1051: ~halts (TM_from_str "1RB0LF_1LC0LA_1RD0LB_1RF1RE_1RD---_1RB0RC") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1058: ~halts (TM_from_str "1RB1LF_1RC0RD_1LD0LE_0LA0LC_1LC0RA_0LE---") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt1070: ~halts (TM_from_str "1RB1LF_1RC0RD_1LD0LE_0LA0LC_1LC0RA_0RC---") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt1081: ~halts (TM_from_str "1RB---_1RC1RF_1LD0LE_1RE0LC_1LD0RA_0LC1RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1082: ~halts (TM_from_str "1RB1RA_1RC0RD_1LD0LE_1LF0LC_1LD0RA_1RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1093: ~halts (TM_from_str "1RB0LC_0LC1RF_1LE1RD_0RC0LF_0LA1LA_---1RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt1101: ~halts (TM_from_str "1RB0RB_1RC1RA_0RD1LE_1RE1RF_1LC0LC_---0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt1112: ~halts (TM_from_str "1RB1LC_0LA1LD_1RD1RF_1LE0RC_---1LB_1RD1LE") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt1120: ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RA_1LE0LB_0LA0LC_---1RC") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt1142: ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE---_1RC1RF_0LC1RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.





Lemma nonhalt1158: ~halts (TM_from_str "1RB0RB_1RC1LC_0LD0RA_0LE1LB_1RC0LF_0LA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma nonhalt1170: ~halts (TM_from_str "1RB---_1LC0RF_1LF0LD_1LE0LA_0LB0LE_1RB0RF") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt1182: ~halts (TM_from_str "1RB1LB_0RC0LA_1LD1RF_0RE0LB_---1LA_1RC0RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1187: ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1LE_1RC0LB_---1LA_1RA0LC") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1188: ~halts (TM_from_str "1RB0RC_0LC1LB_1RE0LD_1LB0RC_0RF---_1RB1RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt1218: ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1LB_0RC0RF_1LE---") c0.
Proof. solve_hlin_nonhalt. Time Qed.







Lemma nonhalt1249: ~halts (TM_from_str "1RB0RF_1LC0RD_1LD0LC_1RE0LC_1RA0RE_0RB---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1250: ~halts (TM_from_str "1RB0LF_1LC0LD_0RD1LB_0RE1RD_1RA0RF_---0LB") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt1261: ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1LB_0RF0LB_1RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1263: ~halts (TM_from_str "1RB---_1RC0LE_1RD1RA_1LB0LF_1RA0LD_1LB0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt1281: ~halts (TM_from_str "1RB1LD_1RC0LA_0RD1RF_1LE0RB_0LB0LA_---1RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt1299: ~halts (TM_from_str "1RB0RB_0LC0RE_1RA1LD_1LC0LF_1LB1RB_---1RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1303: ~halts (TM_from_str "1RB---_0RC1RE_1LD0RD_0LE0LF_0RA0LF_0LC0LE") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma nonhalt1307: ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_1LE1LF_1RB0RA_0RE1LB") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma nonhalt1321: ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0RE_1LE0LD_1RA0LD_0RC---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma nonhalt1326: ~halts (TM_from_str "1RB0LC_1LA0RD_0RA0LE_1RA0RF_1LC0LE_1RD---") c0.
Proof. solve_hlin_nonhalt. Time Qed.


































































