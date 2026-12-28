From BusyCoq Require Import RWLAcc62_BigUint.



Lemma tm5: halts_at_trans (TM_from_str "1RB0LB_0RC0RD_0LD1RC_1LE0RA_1LA1LF_1RA---") c0 (F,1).
Proof. solve_halt. Time Qed.








Lemma tm29: halts_at_trans (TM_from_str "1RB1LA_1LC1RE_1LD0LD_1RA0LF_0RB0RC_---0LA") c0 (F,0).
Proof. solve_halt'' 15 true. Time Qed.

Lemma tm177: halts_at_trans (TM_from_str "1RB0LE_0RC0RF_1LD---_1LE1RA_1RD1LA_0RD1LC") c0 (C,1).
Proof. solve_halt. Time Qed.




Lemma tm256: halts_at_trans (TM_from_str "1RB1LD_1RC---_1LD0RE_0LA0LE_0LA0RF_1RE0RB") c0 (B,1).
Proof. solve_halt. Time Qed.

Lemma tm288: halts_at_trans (TM_from_str "1RB1RE_0LC0RF_1RA0LD_1LC1LB_0RA---_0LC0RD") c0 (E,1).
Proof. solve_halt. Time Qed.


Lemma tm293: halts_at_trans (TM_from_str "1RB1LC_1LA1RC_1LD0RB_0LE0LF_1RA---_0LA1RE") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm304: halts_at_trans (TM_from_str "1RB0RC_0LC0LE_1RD1LC_0RA1RE_1RA1LF_---1LB") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm305: halts_at_trans (TM_from_str "1RB1RF_1RC0RB_0LD0RA_1LE1RD_0LA0LC_1RA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm306: halts_at_trans (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE1LF_1LC0LE_1LD---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm307: halts_at_trans (TM_from_str "1RB0RA_1LC0RD_1LD0LB_1RA1RE_1RD0RF_---0LB") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm308: halts_at_trans (TM_from_str "1RB0RF_1RC1RA_1RD0RC_1LE0RB_1LB0LD_---0LD") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm309: halts_at_trans (TM_from_str "1RB0LE_1RC0LB_1RD0LA_1RE0RF_1LA0RD_0RC---") c0 (F,1).
Proof. solve_halt. Time Qed.






Lemma tm321: halts_at_trans (TM_from_str "1RB0LF_1LC0RA_1LD1RC_1LF1LE_---1LA_1LA0LD") c0 (E,0).
Proof. solve_halt. Time Qed.




Lemma tm325: halts_at_trans (TM_from_str "1RB1RB_1LC0RA_1LE0RD_0LD1RC_1RB1LF_0LB---") c0 (F,1).
Proof. solve_halt. Time Qed.





Lemma tm332: halts_at_trans (TM_from_str "1RB1RF_1RC0RA_1LD0RB_1RE0LC_1RA1LE_---1RC") c0 (F,0).
Proof. solve_halt. Time Qed.




Lemma tm336: halts_at_trans (TM_from_str "1RB0LF_0RC1RE_1RD1RA_1LE1RA_---1LF_1LB0LA") c0 (E,0).
Proof. solve_halt. Time Qed.

Lemma tm337: halts_at_trans (TM_from_str "1RB1LF_0LC1RD_---1LA_1RE0RF_0LA1LB_1LE0RD") c0 (C,0).
Proof. solve_halt. Time Qed.

Lemma tm338: halts_at_trans (TM_from_str "1RB---_0RC1RD_0LD0LA_1LE0RB_0LF1LD_1RA0LA") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm339: halts_at_trans (TM_from_str "1RB0LC_1RC0RA_1LA0LD_1LE0RB_0LC1LF_1LC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm340: halts_at_trans (TM_from_str "1RB0LF_1RC0RA_0LC0RD_0RE---_1LF1RF_1LA0LE") c0 (D,1).
Proof. solve_halt. Time Qed.









Lemma tm349: halts_at_trans (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB0RF_1RD1RC_0RE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm350: halts_at_trans (TM_from_str "1RB1LD_1RC0RB_0LA0RA_0LE1LA_1LC0RF_1RE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm351: halts_at_trans (TM_from_str "1RB1LD_1RC---_1RD0RF_1LE0LF_0LA0LD_0LA0RB") c0 (B,1).
Proof. solve_halt. Time Qed.

Lemma tm352: halts_at_trans (TM_from_str "1RB0LC_1RC1RA_0RD0LE_1LE1RF_1LB1LC_0RA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm353: halts_at_trans (TM_from_str "1RB0RF_1LC0RA_1RD0LB_1RE0LD_1RA0LC_0RE---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm355: halts_at_trans (TM_from_str "1RB0RB_1LC1RE_0LD1LB_1LA0LF_0RA0RB_0RC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm356: halts_at_trans (TM_from_str "1RB0RB_1LC1RE_0LD1LB_1LA0LF_0RA0RB_1LE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm357: halts_at_trans (TM_from_str "1RB1RF_1RC0RA_1LD0RB_0LE0LC_0LA1LE_1RA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm358: halts_at_trans (TM_from_str "1RB0LC_1LC1RF_1LE0LD_1LC0RE_1RD0RA_1RE---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm360: halts_at_trans (TM_from_str "1RB0LE_0RC0RF_1RD0LD_1LA0RB_1LC1LC_1RB---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm362: halts_at_trans (TM_from_str "1RB0LB_0LC0RD_1LA1LD_1RE0LF_0RB0LB_0LE---") c0 (F,1).
Proof. solve_halt. Time Qed.




Lemma tm366: halts_at_trans (TM_from_str "1RB0LC_0LA1RE_0RD1LC_1RA1LB_1RF0LE_1RC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm367: halts_at_trans (TM_from_str "1RB0LF_0RC0LC_1LD1RE_1LB0LD_0RA1RC_1LA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm368: halts_at_trans (TM_from_str "1RB0RF_1LC0RA_1LD0LB_0RD0LE_0LF---_1RA1LA") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm369: halts_at_trans (TM_from_str "1RB0LE_0RC0RA_0RD0RE_1LE0RF_1LA0LD_1RA---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm371: halts_at_trans (TM_from_str "1RB---_1LC0LF_1RD0LB_0RE0RC_1RF0RA_1LB0RF") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm372: halts_at_trans (TM_from_str "1RB0LE_1RC0LB_1RD0RF_1RE1RB_1LA0RD_1RD---") c0 (F,1).
Proof. solve_halt. Time Qed.




Lemma tm376: halts_at_trans (TM_from_str "1RB0RD_1LC0RA_1RD0LB_1RE0LD_0LE1RF_1RA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm377: halts_at_trans (TM_from_str "1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_1RD---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm379: halts_at_trans (TM_from_str "1RB0RA_0LC0RC_1RA1LD_0LE1LC_1LB0RF_1RE---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm381: halts_at_trans (TM_from_str "1RB---_1RC0RA_1LD0RE_0LF0LC_1RC0RD_1RA0LF") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm382: halts_at_trans (TM_from_str "1RB0RF_0RC0RA_1LD1RA_1LE---_1LA0LF_0RC0LD") c0 (D,1).
Proof. solve_halt. Time Qed.


Lemma tm384: halts_at_trans (TM_from_str "1RB0LA_1RC---_1RD0RB_1LE0RF_0LA0LD_1RD0RE") c0 (B,1).
Proof. solve_halt. Time Qed.

Lemma tm385: halts_at_trans (TM_from_str "1RB1LF_1RC0RD_1LD0LE_1RB0LC_1LA0RB_1LC---") c0 (F,1).
Proof. solve_halt. Time Qed.








Lemma tm393: halts_at_trans (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RA_0RE1LF_1LB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm394: halts_at_trans (TM_from_str "1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LB_1LC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm395: halts_at_trans (TM_from_str "1RB0RD_1LC0RA_1LA0LB_1RE0LC_0RA1RF_1RA---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm397: halts_at_trans (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RA_0RA1LF_1LB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm398: halts_at_trans (TM_from_str "1RB0LE_0RC1LD_1RD1RF_0LB1RA_1LA1LB_0RA---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm400: halts_at_trans (TM_from_str "1RB1RE_1RC0LD_1LB---_0LE1LD_1RF0RA_1RA1RF") c0 (C,1).
Proof. solve_halt. Time Qed.


Lemma tm402: halts_at_trans (TM_from_str "1RB---_1LC0LE_1RD0LB_0RE0RC_0LF0RF_1RB1RA") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm403: halts_at_trans (TM_from_str "1RB---_1RC0RE_1LD0LE_0LF0LC_0LF0RA_1RA1LC") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm404: halts_at_trans (TM_from_str "1RB0LA_1RC---_0RD1LC_1RE1LF_1RF0LC_0LE1RA") c0 (B,1).
Proof. solve_halt. Time Qed.


Lemma tm406: halts_at_trans (TM_from_str "1RB0RC_1RC0LC_1RD1RA_1RE0LF_1LD---_0LA1LF") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm407: halts_at_trans (TM_from_str "1RB1LF_1LC0RD_1LA1LD_1LB0RE_0LA1RB_0LE---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm409: halts_at_trans (TM_from_str "1RB0LA_1RC---_1RD0RB_1LE0RC_1LF0LD_0RF1RA") c0 (B,1).
Proof. solve_halt. Time Qed.

Lemma tm410: halts_at_trans (TM_from_str "1RB0LF_0RC0RD_1LD1RE_0LE0LD_0RA1RC_1LA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm411: halts_at_trans (TM_from_str "1RB0RF_0LB1LC_1LD0RC_1LE---_1LF0LD_1RA0LE") c0 (D,1).
Proof. solve_halt. Time Qed.


Lemma tm413: halts_at_trans (TM_from_str "1RB0LB_0RC1LB_1RD0LA_1LE1LF_1LA0LD_---1LE") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm414: halts_at_trans (TM_from_str "1RB0LF_1LC0RA_0RD1LB_1RF1RE_---1RF_1LA0RD") c0 (E,0).
Proof. solve_halt. Time Qed.

Lemma tm415: halts_at_trans (TM_from_str "1RB0LA_1RC1LE_1LD0RF_---1LE_1LB0LB_0RD0RA") c0 (D,0).
Proof. solve_halt. Time Qed.




