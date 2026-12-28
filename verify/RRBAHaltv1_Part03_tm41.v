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

Lemma tm41: halts_at_trans (TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LA1RF_1RA0RB_0RD---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm49: halts_at_trans (TM_from_str "1RB1LA_1RC1RD_1LA---_1RF0LE_0LD1LE_0RF1RB") c0 (C,1).
Proof. solve_halt. Time Qed.


Lemma tm25: halts_at_trans (TM_from_str "1RB0RB_1RC1RF_1LD0RA_1LA1LE_1LC0LE_---1RA") c0 (F,0).
Proof. solve_halt' 500000%N 10000%N. Time Qed.

Lemma tm72: halts_at_trans (TM_from_str "1RB1RE_1LC1LB_1LD1RC_0RA0LB_---1RF_1RD0RF") c0 (E,0).
Proof. solve_halt. Time Qed.
