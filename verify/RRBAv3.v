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
    apply (decide_loop2_spec' _ min_b n_skip k T);
    native_cast_no_check (eq_refl true)
  end.
Ltac solve_loop2' n_skip k T := solve_loop2'' (O,O) n_skip k T.
Ltac solve_loop2 k T := solve_loop2' O k T.

Close Scope sym.

(* previously solved by fold tape CTL, but now we use RRBA(loop2) to solve them *)

Lemma tm176: ~halts (TM_from_str "1RB1LB_0RC---_0RD1LE_0RE0RF_1LF0LF_0LA0LF") c0.
Proof. solve_loop2' 1 6 10000%N. Time Qed.



Lemma tm227: ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA1RF_0RC0LD_0RC---") c0.
Proof. solve_loop2' 1 6 10000%N. Time Qed.



Lemma tm248: ~halts (TM_from_str "1RB0LD_0LC0RD_1LA1LC_1RB0RE_0RB1RF_0LA---") c0.
Proof. solve_loop2' 1 6 10000%N. Time Qed.


Lemma tm256: ~halts (TM_from_str "1RB---_1RC0RF_0RD1LE_1LE0RB_1LB0LF_0LA0LD") c0.
Proof. solve_loop2' 1 6 10000%N. Time Qed.

Lemma tm258: ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE1LA_1RD0LF_0LC1RB") c0.
Proof. solve_loop2' 1 6 10000%N. Time Qed.

Lemma tm285: ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0RE_1LC0LB_---0RF_1RA0RB") c0.
Proof. solve_loop2' 1 6 10000%N. Time Qed.

Lemma tm318: ~halts (TM_from_str "1RB0LD_0LC0RD_0LA1RD_0RE0RF_1LC1RA_0LB---") c0.
Proof. solve_loop2' 1 6 10000%N. Time Qed.


Lemma tm409: ~halts (TM_from_str "1RB1LF_1RC1RB_1LD0RE_1LA1LC_0RB0LC_---0RE") c0.
Proof. solve_loop2' 1 6 40000%N. Time Qed.


Lemma tm419: ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LF_1LA1RA_0RD1RE_0LB---") c0.
Proof. solve_loop2' 1 6 10000%N. Time Qed.

Lemma tm437: ~halts (TM_from_str "1RB0RA_1RC1RF_1LD0LC_1RF1LE_1RB0LA_---1RA") c0.
Proof. solve_loop2' 1 6 20000%N. Time Qed.

Lemma tm440: ~halts (TM_from_str "1RB1RE_0LC0RD_1RA0LD_1LC1LB_0RA0RF_1LB---") c0.
Proof. solve_loop2' 1 6 80000%N. Time Qed.

Lemma tm445: ~halts (TM_from_str "1RB1LD_1RC1RE_0LA0RF_0LC1LA_0RB0RE_1LD---") c0.
Proof. solve_loop2' 1 6 10000%N. Time Qed.

Lemma tm447: ~halts (TM_from_str "1RB0LD_1LC1RD_0RD0LC_1RE1LE_1LF0RB_---0LA") c0.
Proof. solve_loop2' 1 6 10000%N. Time Qed.


Lemma tm451: ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1LE1LC_1LA0LD_---1RA") c0.
Proof. solve_loop2' 1 6 10000%N. Time Qed.

Lemma tm454: ~halts (TM_from_str "1RB---_1RC0RA_1LD1RF_1LE0LD_1LB0LF_0LB0LB") c0.
Proof. solve_loop2' 1 6 20000%N. Time Qed.

Lemma tm455: ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RF_0LD---") c0.
Proof. solve_loop2' 1 6 40000%N. Time Qed.

Lemma tm461: ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RC_0LA1LA_1LD0LB_---0LA") c0.
Proof. solve_loop2' 1 6 10000%N. Time Qed.

Lemma tm471: ~halts (TM_from_str "1RB---_1RC1LE_0RD0LF_1LA0RF_0LC0LB_0LB0LA") c0.
Proof. solve_loop2' 2 7 40000%N. Time Qed.




Lemma tm478: ~halts (TM_from_str "1RB1RA_1LC0RE_1LD1LB_1RA1LF_0RA0LB_---0RE") c0.
Proof. solve_loop2' 1 6 40000%N. Time Qed.

Lemma tm479: ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RF_0RB1LA_1LC---_0LD1LB") c0.
Proof. solve_loop2' 1 6 40000%N. Time Qed.



Lemma tm482: ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RF_1LA1LD_0LD0RA_---0LE") c0.
Proof. solve_loop2' 1 6 40000%N. Time Qed.

Lemma tm483: ~halts (TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LC1LE_0RF0RC_---0LB") c0.
Proof. solve_loop2' 1 6 40000%N. Time Qed.

Lemma tm484: ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LA1LE_0RF0RA_---0LC") c0.
Proof. solve_loop2' 1 6 40000%N. Time Qed.
