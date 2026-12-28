From BusyCoq Require Import RWLAcc62_BigUint.


Lemma tm226: halts_at_trans (TM_from_str "1RB1LF_1RC1LE_0RD0RE_1LE0RD_0LA0LB_---0LE") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm227: halts_at_trans (TM_from_str "1RB0RE_1LC0RA_0LD0LB_0LE1LD_1RA0LF_1LA---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm230: halts_at_trans (TM_from_str "1RB1RF_1LC0LE_1RD0LB_0RE0RC_0LA0RA_0RE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm231: halts_at_trans (TM_from_str "1RB0RC_1LC1LD_1RA0LB_1LE0RD_1LB0LF_1LB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm232: halts_at_trans (TM_from_str "1RB1RD_1LC0RA_1LA0LB_1RE0LD_1RA0RF_1RA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm233: halts_at_trans (TM_from_str "1RB1LB_1LC---_1LE1LD_0RA0RE_1RD0RF_0LC0LB") c0 (B,1).
Proof. solve_halt. Time Qed.

Lemma tm234: halts_at_trans (TM_from_str "1RB0LE_0RC0RA_0RD0RF_1LE0RF_1LA0LD_1RE---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm237: halts_at_trans (TM_from_str "1RB1RC_1LC0LF_0LD0LB_1LE1RE_1RA---_0RA0RE") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm238: halts_at_trans (TM_from_str "1RB0LE_0RC0RA_0LD0RD_1RE1RF_1LA0LC_1RE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm239: halts_at_trans (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE---_0LF1LD_1LB1LE") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm240: halts_at_trans (TM_from_str "1RB---_0RC0RB_1LD0RA_1LE0LC_1RF0LD_0RB0RE") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm241: halts_at_trans (TM_from_str "1RB0LC_1LC0LB_1RE0LD_1LB0LF_0RA0RC_0LC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm242: halts_at_trans (TM_from_str "1RB0LE_0RC0RA_0LD0RD_1RE0RF_1LA0LC_0LA---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm245: halts_at_trans (TM_from_str "1RB0LC_1RC0RA_1LA1LD_1LE0RD_1LC0LF_1LC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm246: halts_at_trans (TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RA0RF_0RA0RC_1RE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm247: halts_at_trans (TM_from_str "1RB0RE_1LC0RA_1LA1LD_1LC0LF_0LC0LB_1LE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm248: halts_at_trans (TM_from_str "1RB0RD_1LC0RA_0LD0LB_0RE0LE_1LA1LF_1LA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm249: halts_at_trans (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB0RF_1RD---") c0 (F,1).
Proof. solve_halt. Time Qed.








