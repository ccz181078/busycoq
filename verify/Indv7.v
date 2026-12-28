From BusyCoq Require Import Inductive62.

Ltac solve_hlin_nonhalt_T T :=
  apply (decide_hlin_nonhalt_spec default_config T);
  [ apply Config_WF_simple; reflexivity
  | native_cast_no_check (eq_refl true)].

Ltac solve_hlin_nonhalt :=
  match goal with
  | |- ~halts (TM_from_str ?x) c0 =>
    idtac x;
    solve_hlin_nonhalt_T 1000000%N
  end.

Lemma tm1: ~halts (TM_from_str "1RB0LD_1RC0LF_1RD0LC_1RE---_1RF0RA_1LB0RE") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm4: ~halts (TM_from_str "1RB0RE_0RC1LC_0LD1LE_1LE0LF_1RA0LB_1RE---") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma tm8: ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_1RA0LE_1RA0RF_1RD---") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma tm21: ~halts (TM_from_str "1RB---_1RC0LF_1RD0LE_1LC0RF_0LB0LD_1RC0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma tm32: ~halts (TM_from_str "1RB1RF_0RC0RD_1LD0RA_0LE0RE_1RF0LC_1RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma tm52: ~halts (TM_from_str "1RB0LE_1RC0LD_1LB0RE_0LA0LC_1RB0RF_1RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma tm55: ~halts (TM_from_str "1RB---_1RC0LD_1RD0RB_0RE1LE_0LF1LB_1LB0LA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm70: ~halts (TM_from_str "1RB1RF_0RC1RE_1LD0RA_0LE0RE_1RA0LC_0LB---") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma tm93: ~halts (TM_from_str "1RB---_1RC0LA_1RD0RB_1LE0RC_0LF0LD_0LB1RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm96: ~halts (TM_from_str "1RB1LE_1LC1RD_1LD0LC_0RB0RE_---1RF_1RF1RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm99: ~halts (TM_from_str "1RB0RA_0LC0LD_1RA1LB_---1LE_1LE1RF_1LC1LF") c0.
Proof. solve_hlin_nonhalt. Time Qed.




Lemma tm113: ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_0LB---_1LF1LB_0RB0LE") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma tm128: ~halts (TM_from_str "1RB1RF_0RC1RF_1LD0RA_0LE0RE_1RF0LC_1RA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm133: ~halts (TM_from_str "1RB0LD_1RC0LC_1LA1RF_0LA0RE_1LD---_0RA0RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm134: ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RF_0LA0RE_1LD---_0RA0RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma tm137: ~halts (TM_from_str "1RB1RF_0RC1RE_1LD0RA_0LE0RE_1RA0LC_0RD---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm138: ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_0RE0RA_1LB0RC_1LE---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm140: ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LB_0LE1RB_1RA0LF_1RE---") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma tm144: ~halts (TM_from_str "1RB---_0RC0LA_1LD0RB_1LE0RF_1RC1LF_0LC0LB") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm145: ~halts (TM_from_str "1RB0LF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm147: ~halts (TM_from_str "1RB1RE_1LC0RA_0LD0LB_1RD1LA_0LE0RF_1RC---") c0.
Proof. solve_hlin_nonhalt. Time Qed.
