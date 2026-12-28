From BusyCoq Require Import Individual62.
From BusyCoq Require Import RRBA.
Module RRBA62 := RRBA BB62.
Export RRBA62.
Require Import NArith.
Require Import String.


Ltac solve_loop2'' min_b n_skip k T :=
  match goal with
  | |- ~halts (TM_from_str ?x) c0 =>
    idtac x;
    apply (decide_loop2_spec' _ (min_b,16%nat) n_skip k T);
    native_cast_no_check (eq_refl true)
  end.
Ltac solve_loop2''' min_b min_d n_skip k T :=
  match goal with
  | |- ~halts (TM_from_str ?x) c0 =>
    idtac x;
    apply (decide_loop2_spec' _ (min_b,min_d) n_skip k T);
    native_cast_no_check (eq_refl true)
  end.
Ltac solve_loop2' n_skip k T := solve_loop2'' O n_skip k T.
Ltac solve_loop2 k T := solve_loop2' O k T.

Close Scope sym.


























































Lemma tm144: ~halts (TM_from_str "1RB0LA_1RC0RB_0RD1RF_1LE0LD_1LA0RF_---1RA") c0.
Proof. solve_loop2' 1 6 20000%N. Time Qed.

Lemma tm145: ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RF_1LA0LE_0LC1LD_0RB---") c0.
Proof. solve_loop2' 2 6 40000%N. Time Qed.

Lemma tm147: ~halts (TM_from_str "1RB---_1RC0RE_1LD0LE_1RF0LC_0RF0RD_0LC0RA") c0.
Proof. solve_loop2' 2 6 40000%N. Time Qed.

Lemma tm148: ~halts (TM_from_str "1RB0RA_0RC1RF_1LD0LC_1LE0RF_1RA0LE_---1RE") c0.
Proof. solve_loop2' 1 6 20000%N. Time Qed.


Lemma tm150: ~halts (TM_from_str "1RB0LA_1RC1RA_0RD0RE_1LE1RC_0LF---_0RC1LA") c0.
Proof. solve_loop2' 1 6 20000%N. Time Qed.

Lemma tm151: ~halts (TM_from_str "1RB0LA_1RC1RA_0RD0RF_1LE1RC_0LE1LA_0RD---") c0.
Proof. solve_loop2' 1 6 20000%N. Time Qed.

Lemma tm152: ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_1RA1LA_0LC1RF_0LD---") c0.
Proof. solve_loop2' 1 6 40000%N. Time Qed.




Lemma tm156: ~halts (TM_from_str "1RB0RF_0RC0LD_1RD0LE_1LB1LC_1RF1RA_1RA---") c0.
Proof. solve_loop2'' 7 1 8 40000%N. Time Qed.

Lemma tm157: ~halts (TM_from_str "1RB1RC_1RC---_1RD0RB_0RE0LF_1RF0LA_1LD1LE") c0.
Proof. solve_loop2'' 7 1 8 40000%N. Time Qed.


Lemma tm159: ~halts (TM_from_str "1RB0LD_1LC1LA_0RA0LB_1RE1RF_1RF---_1RC0RE") c0.
Proof. solve_loop2'' 7 1 8 40000%N. Time Qed.

Lemma tm160: ~halts (TM_from_str "1RB1RD_0RC1LF_0RD1RF_1LE1RA_1RB0LE_---1LD") c0.
Proof. solve_loop2'' 6 1 8 40000%N. Time Qed.

Lemma tm161: ~halts (TM_from_str "1RB0LE_0RC0RA_0LD1RD_1RE---_0LF1LA_1RA1LF") c0.
Proof. solve_loop2' 2 7 20000%N. Time Qed.

Lemma tm162: ~halts (TM_from_str "1RB1LD_0RC---_0LD1RE_0LA0LB_1LF0RE_1LD1LE") c0.
Proof. solve_loop2' 1 5 40000%N. Time Qed.

Lemma tm163: ~halts (TM_from_str "1RB1RF_0RC0RB_1LD1RB_0LE---_1LC1LF_1RA0LF") c0.
Proof. solve_loop2' 1 5 40000%N. Time Qed.

Lemma tm164: ~halts (TM_from_str "1RB0LA_1RC1LB_1RD1LA_0RE1RF_1LA---_1RE0RD") c0.
Proof. solve_loop2''' 8 8 1 5 10000%N. Time Qed.


Lemma tm166: ~halts (TM_from_str "1RB1RE_1LC0RA_0LF0LD_1LE1LC_1RA0RC_0LD---") c0.
Proof. solve_loop2''' 8 8 1 5 20000%N. Time Qed.

Lemma tm167: ~halts (TM_from_str "1RB0LF_0RC0RD_0RD---_1RE1RB_1LF0LB_1LA1LE") c0.
Proof. solve_loop2''' 8 8 1 5 20000%N. Time Qed.
