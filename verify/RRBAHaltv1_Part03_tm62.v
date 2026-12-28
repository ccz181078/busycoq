From BusyCoq Require Import Individual62.
From BusyCoq Require Import RRBA.
Module RRBA62 := RRBA BB62.
Export RRBA62.
Require Import NArith.
Require Import String.


Ltac solve_halt' T1 T2 :=
  match goal with
  | |- halts_at_trans (TM_from_str ?x) c0 ?tr =>
    idtac x;
    apply (decide_halt_spec' _ T1 T2 tr);
    native_cast_no_check (eq_refl (Some tr))
  end.

Ltac solve_halt :=
  solve_halt' 50000%N 10000%N.

Notation "'F'" := BB62.F.




Lemma tm5: halts_at_trans (TM_from_str "1RB0LE_0LC0RE_1LA0RD_1LB0RB_0RD1LF_0LD---") c0 (F,1).
Proof. solve_halt. Time Qed.





Lemma tm13: halts_at_trans (TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_0RF1RC_1LD---") c0 (F,1).
Proof. solve_halt. Time Qed.

























Lemma tm43: halts_at_trans (TM_from_str "1RB1LB_1RC0RD_0LD1RB_0RA1RE_1LF---_1LC0LF") c0 (E,1).
Proof. solve_halt. Time Qed.








Lemma tm52: halts_at_trans (TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_1RF1RC_1LA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm62: halts_at_trans (TM_from_str "1RB---_1LC0RF_1RE0LD_0LC1RB_1RA0RC_0RB0RD") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm63: halts_at_trans (TM_from_str "1RB0RD_1RC1RF_0LD---_1RE1LE_1LA0LE_1RA0RB") c0 (C,1).
Proof. solve_halt. Time Qed.


Lemma tm65: halts_at_trans (TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_0RF1RC_1RD---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm66: halts_at_trans (TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1RF1RA_1LA1LF") c0 (D,1).
Proof. solve_halt. Time Qed.


Lemma tm69: halts_at_trans (TM_from_str "1RB0RA_0RC0LD_1LD1RF_1LE1LD_1LB1RE_---1RA") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm70: halts_at_trans (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_0RF1RA_0RA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm71: halts_at_trans (TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_0RF1RC_0LB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm3: halts_at_trans (TM_from_str "1RB---_1LC1RE_1LD0LC_1RE1LD_1RA1RF_1RD0RE") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm7: halts_at_trans (TM_from_str "1RB---_1RC1LB_1LD1RE_1LB0LD_1RA1RF_1LF0RC") c0 (A,1).
Proof. solve_halt. Time Qed.


Lemma tm10: halts_at_trans (TM_from_str "1RB0LD_1LC0RD_0LD1LB_1RE0LF_1LB0RE_1LA---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm32: halts_at_trans (TM_from_str "1RB0RA_0LC0RF_0LD1LD_1LE1LD_1RF0LC_---1RA") c0 (F,0).
Proof. solve_halt. Time Qed.
