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

Lemma tm42: ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LE0LD_1RF1LD_1RA0RF") c0.
Proof. solve_loop2' 1 8 8000%N. Time Qed.

Lemma tm67: ~halts (TM_from_str "1RB0RA_1RC0RD_1RD---_1LE0LF_1RA0RF_1LD1LF") c0.
Proof. solve_loop2 4 8000%N. Time Qed.

Lemma tm68: ~halts (TM_from_str "1RB0RF_1LC0LF_1LD0LC_1LE0LA_1LA---_1RA1RF") c0.
Proof. solve_loop2 4 8000%N. Time Qed.




Lemma tm72: ~halts (TM_from_str "1RB0RC_1RC---_1LD0LE_1RF1LC_1LC1LE_1RA0RF") c0.
Proof. solve_loop2 4 8000%N. Time Qed.

Lemma tm76: ~halts (TM_from_str "1RB---_1RC1LB_0RD1RF_1LE0RD_0LE0LB_1RA0RC") c0.
Proof. solve_loop2 4 6000%N. Time Qed.

Lemma tm77: ~halts (TM_from_str "1RB0RD_1RC---_1RD1LC_0RE1RA_1LF0RE_0LF0LC") c0.
Proof. solve_loop2 4 6000%N. Time Qed.

Lemma tm78: ~halts (TM_from_str "1RB1RC_1LC0RF_---1LD_1LE0LD_0RF0RB_1RA1RF") c0.
Proof. solve_loop2 5 10000%N. Time Qed.

Lemma tm79: ~halts (TM_from_str "1RB1RA_1RC1RD_1LD0RA_---1LE_1LF0LE_0RA0RC") c0.
Proof. solve_loop2 5 10000%N. Time Qed.

Lemma tm80: ~halts (TM_from_str "1RB0LB_0RC0RF_1RD1RC_1LE0RF_0LA0LE_0RD---") c0.
Proof. solve_loop2 5 8000%N. Time Qed.

Lemma tm81: ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RD_0LE0LF_1LA1LE_0LA---") c0.
Proof. solve_loop2 5 6000%N. Time Qed.


Lemma tm83: ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE---_1LF1LE_0RB1LF") c0.
Proof. solve_loop2' 1 5 10000%N. Time Qed.

Lemma tm84: ~halts (TM_from_str "1RB---_1RC0LB_1RD0RC_0LE1RC_1LB1LF_1LA1LE") c0.
Proof. solve_loop2 5 12000%N. Time Qed.

Lemma tm86: ~halts (TM_from_str "1RB1RF_1LC---_1LD0RC_1LE0LD_0RF1LD_1RC1RA") c0.
Proof. solve_loop2 4 20000%N. Time Qed.

Lemma tm87: ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_0LE0RA_1LF1LC_1RD0LF") c0.
Proof. solve_loop2' 1 6 20000%N. Time Qed.


Lemma tm89: ~halts (TM_from_str "1RB0RA_0LC1RA_1LF1LD_0LE1LC_0LF---_1RA0LF") c0.
Proof. solve_loop2 6 20000%N. Time Qed.


Lemma tm91: ~halts (TM_from_str "1RB0LA_1RC1LE_0RD0RC_0LE0RD_1LF---_0LA1LB") c0.
Proof. solve_loop2' 1 5 12000%N. Time Qed.

Lemma tm92: ~halts (TM_from_str "1RB---_0RC1RD_1LD0RC_1LE1RA_0LF0LE_0RA0LF") c0.
Proof. solve_loop2' 1 5 20000%N. Time Qed.

Lemma tm93: ~halts (TM_from_str "1RB0LE_1LC1RA_0LF0LD_0RD1LA_1RD0LC_0LE---") c0.
Proof. solve_loop2' 1 6 12000%N. Time Qed.

Lemma tm94: ~halts (TM_from_str "1RB1LF_0RC0RE_0RD---_1LE0RB_0LE1RF_1LA0RD") c0.
Proof. solve_loop2 5 12000%N. Time Qed.

Lemma tm95: ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0LC1RB_1RA0RC_1LC0RD") c0.
Proof. solve_loop2' 1 6 6000%N. Time Qed.

Lemma tm96: ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LE_1RE1RB_1LC0LF_---0RD") c0.
Proof. solve_loop2' 1 6 10000%N. Time Qed.

Lemma tm97: ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LF_1RE1RB_1LC0LB_1LC---") c0.
Proof. solve_loop2' 1 6 10000%N. Time Qed.

Lemma tm99: ~halts (TM_from_str "1RB0LD_0LC0RE_---1RD_1LA1LF_1RF1RB_1LD0LB") c0.
Proof. solve_loop2' 1 6 10000%N. Time Qed.



Lemma tm110: ~halts (TM_from_str "1RB1RE_1LC0LE_1LD1LB_1RE0LC_1LF0RA_---0LC") c0.
Proof. solve_loop2' 1 6 10000%N. Time Qed.


Lemma tm114: ~halts (TM_from_str "1RB1RF_1LC0LE_1LD1LB_1RE0LC_---0RA_1LD0RA") c0.
Proof. solve_loop2' 1 6 10000%N. Time Qed.

Lemma tm115: ~halts (TM_from_str "1RB1RF_1LC0LF_1LE1LD_1LC---_1RF0LC_1LE0RA") c0.
Proof. solve_loop2' 1 6 10000%N. Time Qed.

Lemma tm120: ~halts (TM_from_str "1RB---_1LC0LD_1RE0RD_1LB1LD_1RF0RE_1RA0RB") c0.
Proof. solve_loop2 4 10000%N. Time Qed.


Lemma tm123: ~halts (TM_from_str "1RB0RD_1RC1RA_1LD0RB_0LF0LE_1LA1LD_0LE---") c0.
Proof. solve_loop2' 1 5 12000%N. Time Qed.

Lemma tm125: ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0RC_1LE0LD_0LA1LF_---1LC") c0.
Proof. solve_loop2' 1 5 20000%N. Time Qed.




Lemma tm129: ~halts (TM_from_str "1RB---_1RC0RE_1LD1LB_1RF0LC_0RF0LE_0LC0RA") c0.
Proof. solve_loop2' 2 6 60000%N. Time Qed.





Lemma tm134: ~halts (TM_from_str "1RB0LA_0LC1RA_0LF1RD_1LC1RE_0RD0RE_---1LA") c0.
Proof. solve_loop2' 1 6 20000%N. Time Qed.


Lemma tm136: ~halts (TM_from_str "1RB---_1RC0RE_1LD0LE_1RF0LC_0RF1LC_0LC0RA") c0.
Proof. solve_loop2' 2 6 60000%N. Time Qed.

Lemma tm137: ~halts (TM_from_str "1RB---_1RC0RE_1LD0LE_1RF0LC_0RF0RF_0LC0RA") c0.
Proof. solve_loop2' 2 6 60000%N. Time Qed.

Lemma tm138: ~halts (TM_from_str "1RB---_1RC0RE_1LD0LE_1RF0LC_0RF1LD_0LC0RA") c0.
Proof. solve_loop2' 2 6 60000%N. Time Qed.

Lemma tm139: ~halts (TM_from_str "1RB0LD_1RC0RB_1RD1RF_1LA0LE_0LC1LD_1LB---") c0.
Proof. solve_loop2' 1 6 40000%N. Time Qed.

Lemma tm140: ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RB_0LD1LE_1RA0LE_0RC---") c0.
Proof. solve_loop2' 1 6 20000%N. Time Qed.



Lemma tm143: ~halts (TM_from_str "1RB---_0RC0RF_1RD0LF_0LE0RA_1LC1LE_0RD0LF") c0.
Proof. solve_loop2' 1 6 60000%N. Time Qed.























