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

Lemma tm15: ~halts (TM_from_str "1RB0LE_1RC0LB_1RD---_1RE0RF_1LA0RD_1RA0LC") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm36: ~halts (TM_from_str "1RB---_0RC0RB_1LD0RD_1RC0LE_1LE1LF_1RB0LA") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma tm50: ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0LE_---1LC_1RE1LA_1RC1LE") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma tm82: ~halts (TM_from_str "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LE---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm95: ~halts (TM_from_str "1RB1RF_0LC1RB_1LE1LD_1LC1LF_0RB---_0LA0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm135: ~halts (TM_from_str "1RB1RF_1LC0RA_0RD0LB_1RA1LE_0LC1RD_0RE---") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma tm193: ~halts (TM_from_str "1RB0RF_1LC1LB_1RE0LD_1RC0LC_1RA1RE_0RD---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm206: ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LA1LC_0RF---_0RA1RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm210: ~halts (TM_from_str "1RB1LD_1LC1RA_0RF1LA_0RE0LC_---0LB_0RE1RC") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma tm242: ~halts (TM_from_str "1RB1RF_0RC1RA_1LD---_1LE1LF_0RB1LE_0RD0LD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm295: ~halts (TM_from_str "1RB0RF_1LC0RA_1RD0LB_1RE0LD_1RA---_1RC0LE") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm324: ~halts (TM_from_str "1RB---_1LC1LF_0LA1RD_1LB1RE_0LB0RC_1LE0LD") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma tm331: ~halts (TM_from_str "1RB0LE_1LC0RA_1LD0RC_1LE---_1LA0LF_1LB0RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm345: ~halts (TM_from_str "1RB---_1RC1RA_0LD0RB_1LA1LE_0LF0LC_0RE1LC") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm359: ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RB_1LA1LB_0RA1LF_---0RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm366: ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1RA_1LE1LF_1RB0RA_1LA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm378: ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_1LC0LB_1RD1RA_0RE1LB") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm381: ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RD---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm383: ~halts (TM_from_str "1RB1RE_1RC1RA_1LD---_0RB1LD_0RF0LF_1LD1LE") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm386: ~halts (TM_from_str "1RB1RF_0LC1RB_0LE1LD_1LC1LF_0RA---_0LA0RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm387: ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0RD_1RC0LE_1LE1LA_0LA---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm406: ~halts (TM_from_str "1RB---_1LC1RE_1LF1LD_1LE0LB_0LC0RF_1LA1RB") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma tm432: ~halts (TM_from_str "1RB0RF_1LC1LB_1RE0LD_0RB0LC_1RA1RE_0RD---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm436: ~halts (TM_from_str "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LB---") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm438: ~halts (TM_from_str "1RB1RD_0LC---_0RA1LC_1RA1RE_0RF0LF_1RB1LE") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm457: ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1RE0LC_1RA0LE_1RD0LA") c0.
Proof. solve_hlin_nonhalt. Time Qed.


Lemma tm468: ~halts (TM_from_str "1RB---_0RC1RE_0LD1LB_1LE0LB_0RF0LD_1RD1RA") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm469: ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0RA0LE_0LD0RB_1RE1RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.



Lemma tm474: ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0RA0LE_0LD0RB_0LE1RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm475: ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0RA0LE_0LD0RB_0LD1RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm477: ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0RA0LE_0LD0RB_0RA1RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.

Lemma tm480: ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0RA0LE_0LD0RB_0RE1RD") c0.
Proof. solve_hlin_nonhalt. Time Qed.
