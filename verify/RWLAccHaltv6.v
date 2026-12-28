From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm1: halts_at_trans (TM_from_str "1RB1RE_0LC1RA_---1LD_0LE1RE_0RA1LF_1LC0LA") c0 (C,0).
Proof. solve_halt. Time Qed.


Lemma tm7: halts_at_trans (TM_from_str "1RB0LE_1RC0LD_1RD1RE_0LA0RF_1LA0LC_1RA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm11: halts_at_trans (TM_from_str "1RB1RC_1LC1RB_1LD0RA_1LE0LC_1LA0LF_0LD---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm14: halts_at_trans (TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RB0RE_1RF0RC_---0LA") c0 (F,0).
Proof. solve_halt. Time Qed.



Lemma tm21: halts_at_trans (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1RE0LE_1RC0RF_1LB---") c0 (F,1).
Proof. solve_halt. Time Qed.





Lemma tm39: halts_at_trans (TM_from_str "1RB0LA_0LB1RC_1RD---_1RE0RA_1LF0RD_1RA0LE") c0 (C,1).
Proof. solve_halt. Time Qed.

Lemma tm41: halts_at_trans (TM_from_str "1RB0RE_1RC0RF_1LD1LE_1RE1LD_1RA0LC_0RA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm42: halts_at_trans (TM_from_str "1RB0LE_1RC0LD_0LB1RE_1LB1LD_---1RF_1RA0RF") c0 (E,0).
Proof. solve_halt. Time Qed.


Lemma tm51: halts_at_trans (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_1LB---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm60: halts_at_trans (TM_from_str "1RB---_1RC0RE_1LD0RB_1RE0LC_1RF0LE_1RB1RA") c0 (A,1).
Proof. solve_halt. Time Qed.




Lemma tm72: halts_at_trans (TM_from_str "1RB0RE_1LC0RD_0LD1LB_0RA0LE_1RD0LF_1LC---") c0 (F,1).
Proof. solve_halt'' 12 true. Time Qed.

Lemma tm76: halts_at_trans (TM_from_str "1RB0RC_1LC0RA_0LD0LB_1RE0LD_1RF---_1RB0RE") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm79: halts_at_trans (TM_from_str "1RB0LE_1LC0RA_1LD0RC_1LE0LF_1LA1LC_1LE---") c0 (F,1).
Proof. solve_halt. Time Qed.




Lemma tm83: halts_at_trans (TM_from_str "1RB0LE_1LC0RA_1LD0RC_1LE1LD_1LA0LF_1LD---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm88: halts_at_trans (TM_from_str "1RB0LD_1RC0RA_1RD0RF_1LE1LA_1RA1LE_0RB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm93: halts_at_trans (TM_from_str "1RB---_0LC0LB_1LE0RD_1LB0RE_1RD0RF_0RD1RA") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm94: halts_at_trans (TM_from_str "1RB0RF_0LC1LF_---1LD_0LE0LB_1RE0RF_1LD1RA") c0 (C,0).
Proof. solve_halt' 60 20000 true 2%N (10^8)%N. Time Qed.


Lemma tm100: halts_at_trans (TM_from_str "1RB1RE_1RC1LB_1LD0RA_0LE0LD_1RF0LB_1RA---") c0 (F,1).
Proof. solve_halt'' 6 true. Time Qed.


Lemma tm103: halts_at_trans (TM_from_str "1RB0LB_1RC0RF_1RD0LA_1RE0RC_1LC1RB_1LE---") c0 (F,1).
Proof. solve_halt'' 30 true. Time Qed.

Lemma tm105: halts_at_trans (TM_from_str "1RB0RF_1LC0RA_---1LD_1LE0LA_1LA0LE_0LB1RA") c0 (C,0).
Proof. solve_halt. Time Qed.

Lemma tm107: halts_at_trans (TM_from_str "1RB0RE_1LC0RA_0LD0LC_1LA0RB_0RB1RF_1RC---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm110: halts_at_trans (TM_from_str "1RB0LF_1RC0RB_1LD0RA_0LE0LC_1RA1LF_1LC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm111: halts_at_trans (TM_from_str "1RB1RD_1LC1RF_1RA0LD_1RC0LE_0RB1LC_0RE---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm124: halts_at_trans (TM_from_str "1RB1RA_1LC0RE_0LF1LD_1LA1LC_1RA1RB_---0LD") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm125: halts_at_trans (TM_from_str "1RB1LC_1LA1RC_1RD0LA_0RF0RE_0RB1LF_1LB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm126: halts_at_trans (TM_from_str "1RB0RA_1LC0LC_0LF0RD_1RA1LE_0LB---_1LD1RB") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm127: halts_at_trans (TM_from_str "1RB0RA_1RC0RB_1LD0RA_1LE0LC_0LA0LF_1LC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm128: halts_at_trans (TM_from_str "1RB0RC_1LC0RA_0LE1LD_1LE0LF_0RD0LB_1LA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm129: halts_at_trans (TM_from_str "1RB1RF_0LC---_1LD0RD_1LE0LB_0RA1LC_0RC0RA") c0 (B,1).
Proof. solve_halt. Time Qed.


Lemma tm131: halts_at_trans (TM_from_str "1RB1LF_0RC0RB_1LC0LD_1LE0RA_1LA0LD_1LC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm132: halts_at_trans (TM_from_str "1RB1RE_1LC1LB_1RE0LD_1LB1LC_0RF1RA_---0RA") c0 (F,0).
Proof. solve_halt'' 6 true. Time Qed.

Lemma tm134: halts_at_trans (TM_from_str "1RB0LE_0RC---_0LD0RF_1LA0LF_1LF1LD_0LA1LF") c0 (B,1).
Proof. solve_halt. Time Qed.

Lemma tm135: halts_at_trans (TM_from_str "1RB1RF_1RC1RB_1LD0RA_1RC1LE_0LC1LC_---0LD") c0 (F,0).
Proof. solve_halt'' 21 true. Time Qed.

Lemma tm136: halts_at_trans (TM_from_str "1RB0LC_1LA1RE_1LD1LF_1LA1LD_0RA1RA_---0RB") c0 (F,0).
Proof. solve_halt'' 21 true. Time Qed.

Lemma tm137: halts_at_trans (TM_from_str "1RB1RA_1LC0RE_1RB1LD_0LB1LB_1RA1RF_---0LC") c0 (F,0).
Proof. solve_halt'' 21 true. Time Qed.

Lemma tm138: halts_at_trans (TM_from_str "1RB0LB_1RC0LA_0RD---_1LE0RF_1LA1LA_0RA1RD") c0 (C,1).
Proof. solve_halt'' 36 true. Time Qed.


Lemma tm140: halts_at_trans (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_---0RA") c0 (F,0).
Proof. solve_halt. Time Qed.



Lemma tm143: halts_at_trans (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF1RB_---0RA") c0 (F,0).
Proof. solve_halt. Time Qed.


Lemma tm145: halts_at_trans (TM_from_str "1RB0RD_1RC1RA_1LD1LA_0RE0LC_0LF1RF_0RB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm146: halts_at_trans (TM_from_str "1RB0RE_1LC0RA_0LD0LB_0LE1LF_1RA1LB_0RC---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm148: halts_at_trans (TM_from_str "1RB0LD_0RC0RB_1RD0LA_1LA0LE_1LB1LF_1LB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm149: halts_at_trans (TM_from_str "1RB0RD_1RC0RA_1LC1LD_1LA0LE_1LA1LF_0LC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm150: halts_at_trans (TM_from_str "1RB0RE_1LC0RA_0LD0LC_1LA0RB_1RC1RF_1RC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm151: halts_at_trans (TM_from_str "1RB1RA_0RC1RF_1RD1RA_1LE0LD_1LB0RF_---1LD") c0 (F,0).
Proof. solve_halt. Time Qed.


Lemma tm153: halts_at_trans (TM_from_str "1RB0LC_0RC1RE_1LD0RF_1LA0RB_1RD1RA_0RA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm154: halts_at_trans (TM_from_str "1RB1LA_1LC0RC_1LD1RC_1LD1LE_0LF0LA_---0RA") c0 (F,0).
Proof. solve_halt. Time Qed.









Lemma tm163: halts_at_trans (TM_from_str "1RB1RE_1LC0RC_0RA0LD_1LB1LF_0LE1RF_0RC---") c0 (F,1).
Proof. solve_halt' 48 20000 true 2%N (10^8)%N. Time Qed.



Lemma tm166: halts_at_trans (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RA0LB_---0RF_0RD1RF") c0 (E,0).
Proof. solve_halt' 60 20000 true 2%N (10^8)%N. Time Qed.
