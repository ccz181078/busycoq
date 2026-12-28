From BusyCoq Require Import CTL62.


































































































































































































































































































































































Lemma nonhalt507: ~halts (TM_from_str "1RB0LA_0LC0RD_1LA1LC_---0RE_0RF0LA_1RA0RC") c0.
Proof. solve_cert (NG 0 1000000 1000000 2 28 0 0 true). Time Qed.


Lemma nonhalt509: ~halts (TM_from_str "1RB0LA_0LC0RD_1LA1LC_---0RE_0RF0LA_1RA1LA") c0.
Proof. solve_cert (NG 0 1000000 1000000 2 28 0 0 true). Time Qed.


Lemma nonhalt511: ~halts (TM_from_str "1RB0RF_0LC0LC_1RF1LD_1RE1LB_---0LD_1RA1RD") c0.
Proof. solve_cert (NG 0 1000000 1000000 4 28 0 0 true). Time Qed.

Lemma nonhalt512: ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RB_1LF1LB_0RE0LA_---1LA") c0.
Proof. solve_cert (NG 0 1000000 1000000 5 28 0 0 true). Time Qed.

Lemma nonhalt513: ~halts (TM_from_str "1RB0LA_1LC1RE_0RB0LD_1LB1LA_0RD1RF_0RC---") c0.
Proof. solve_cert (NG 0 1000000 1000000 14 28 0 0 true). Time Qed.

Lemma nonhalt514: ~halts (TM_from_str "1RB0RA_0RC1RE_1LD0RA_1LE0LF_0LA0LC_0LE---") c0.
Proof. solve_cert (NG 0 3000000 3000000 4 16 0 0 true). Time Qed.

Lemma nonhalt515: ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_1RE1RF_---1RC_1RF0RC") c0.
Proof. solve_cert (NG 0 3000000 3000000 15 16 0 0 true). Time Qed.

Lemma nonhalt516: ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RF0LE_1LC0RB_---1RD") c0.
Proof. solve_cert (NG 0 3000000 3000000 11 28 0 0 true). Time Qed.

Lemma nonhalt517: ~halts (TM_from_str "1RB---_1RC1LB_0RD0LE_1LA0RF_1LA1LC_1RF0RB") c0.
Proof. solve_cert (NG 0 100000 100000 7 60 0 0 true). Time Qed.

Lemma nonhalt518: ~halts (TM_from_str "1RB1LA_1RC0LD_1RD0RA_1LE1LB_0RF0LA_---1RE") c0.
Proof. solve_cert (NG 0 100000 100000 7 60 0 0 true). Time Qed.


Lemma nonhalt520: ~halts (TM_from_str "1RB1LB_1RC0LB_0LD0RF_1LE1LD_0RA0LB_---0RE") c0.
Proof. solve_cert (NG 0 100000 100000 2 36 0 0 true). Time Qed.

Lemma nonhalt521: ~halts (TM_from_str "1RB1RF_1LC0RB_1LD0LC_1LE1LB_1LF---_0RA0LA") c0.
Proof. solve_cert (NG 0 100000 100000 4 60 0 0 true). Time Qed.


Lemma nonhalt523: ~halts (TM_from_str "1RB0RA_1LC0RF_---0LD_1LE1LF_1LA1LB_0LA1RA") c0.
Proof. solve_cert (NG 0 300000 300000 2 48 0 0 true). Time Qed.

Lemma nonhalt524: ~halts (TM_from_str "1RB1RC_1LC0LB_1RE0LD_0RB1LB_---0RF_1RA1RD") c0.
Proof. solve_cert (NG 0 300000 300000 2 48 0 0 true). Time Qed.

Lemma nonhalt525: ~halts (TM_from_str "1RB1RE_1RC1RD_1LD0LC_1RF0LE_0RC1LC_---0RA") c0.
Proof. solve_cert (NG 0 300000 300000 2 48 0 0 true). Time Qed.

Lemma nonhalt526: ~halts (TM_from_str "1RB0LF_0LB1RC_1RD0RE_0LC0RA_1RF---_1LA0LB") c0.
Proof. solve_cert (NG 0 300000 300000 12 36 0 0 true). Time Qed.

Lemma nonhalt527: ~halts (TM_from_str "1RB---_1LC0RA_1LD0LB_0RE0LC_1RF1LE_1RC0RD") c0.
Proof. solve_cert (NG 0 300000 300000 16 60 0 0 true). Time Qed.



Lemma nonhalt530: ~halts (TM_from_str "1RB0RB_1LB0LC_1RD1LC_0RB0RE_0RF0LB_---0RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 5 48 0 0 true). Time Qed.

Lemma nonhalt531: ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RA_0LA0LC_0RE1LF_0LD---") c0.
Proof. solve_cert (NG 0 1000000 1000000 5 48 0 0 true). Time Qed.


Lemma nonhalt533: ~halts (TM_from_str "1RB0RF_1LB0LC_1RD1LC_0RB0RE_0RA0LB_---0RB") c0.
Proof. solve_cert (NG 0 1000000 1000000 5 48 0 0 true). Time Qed.

Lemma nonhalt534: ~halts (TM_from_str "1RB0LF_0LC0LE_1RC0RD_1LB1RD_0LA0RC_---0LC") c0.
Proof. solve_cert (NG 0 1000000 1000000 5 48 0 0 true). Time Qed.

Lemma nonhalt535: ~halts (TM_from_str "1RB1RE_1RC0RB_1LD0RA_0LA0LC_0LF---_0LD1LF") c0.
Proof. solve_cert (NG 0 1000000 1000000 5 48 0 0 true). Time Qed.

Lemma nonhalt536: ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RA_0LA0LC_0LD1LF_1LA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 5 48 0 0 true). Time Qed.






Lemma nonhalt542: ~halts (TM_from_str "1RB0RE_1LC0RC_1RF1LD_1RE1LC_1LD1RA_---0LC") c0.
Proof. solve_cert (NG 0 1000000 1000000 4 36 0 0 true). Time Qed.


Lemma nonhalt544: ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RE_1LE1RF_1RA0LD_0RE---") c0.
Proof. solve_cert (NG 0 1000000 1000000 14 48 0 0 true). Time Qed.






Lemma nonhalt550: ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1RA_1LD1LE_1RA0LA_0RA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 3 48 0 0 true). Time Qed.

Lemma nonhalt551: ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RF_1RE1RB_1LE1LA_0RB---") c0.
Proof. solve_cert (NG 0 1000000 1000000 3 48 0 0 true). Time Qed.

Lemma nonhalt552: ~halts (TM_from_str "1RB0LB_1RC0RC_0RD0LA_0LE1LA_1LF---_1LC0LD") c0.
Proof. solve_cert (NG 0 300000 300000 6 100 0 0 true). Time Qed.

Lemma nonhalt553: ~halts (TM_from_str "1RB0RC_0LC0RD_0RF1RD_1LE0RE_1LB0LB_1RA---") c0.
Proof. solve_cert (NG 0 300000 300000 6 100 0 0 true). Time Qed.

Lemma nonhalt555: ~halts (TM_from_str "1RB---_1RC0RD_0LD0RE_0RA1RE_1LF0RF_1LC0LC") c0.
Proof. solve_cert (NG 0 300000 300000 6 100 0 0 true). Time Qed.

Lemma nonhalt556: ~halts (TM_from_str "1RB0RB_1RC1RA_0LD0RF_1LE1LD_0RA1LC_---1LC") c0.
Proof. solve_cert (NG 0 1000000 1000000 5 80 0 0 true). Time Qed.

Lemma nonhalt557: ~halts (TM_from_str "1RB1RA_0LC1RE_1LD0LD_1LE1LC_0RA0LF_---1RE") c0.
Proof. solve_cert (NG 0 1000000 1000000 6 80 0 0 true). Time Qed.

Lemma nonhalt558: ~halts (TM_from_str "1RB1RA_0LC1RE_---0LD_1LE1LF_0RA0LB_1LD0LD") c0.
Proof. solve_cert (NG 0 1000000 1000000 6 80 0 0 true). Time Qed.

Lemma nonhalt559: ~halts (TM_from_str "1RB0RB_1RC1RA_0LD0RE_1LE1LD_0RF1LC_---0RB") c0.
Proof. solve_cert (NG 0 1000000 1000000 6 80 0 0 true). Time Qed.

Lemma nonhalt560: ~halts (TM_from_str "1RB0RE_1RC---_1RD0LF_0RE0RC_1RF0RB_1LC0LA") c0.
Proof. solve_cert (NG 0 1000000 1000000 16 8 0 0 true). Time Qed.

Lemma nonhalt561: ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LF_1LA0RD_1LC1RE_---0LA") c0.
Proof. solve_cert (NG 0 1000000 1000000 8 12 0 0 true). Time Qed.

Lemma nonhalt562: ~halts (TM_from_str "1RB0LA_1LC1RD_0LE1LA_1RE1LD_1RA0RF_---0RB") c0.
Proof. solve_cert (NG 0 1000000 1000000 8 12 0 0 true). Time Qed.

Lemma nonhalt563: ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LD_1RE0LB_0RC0RF_1RC---") c0.
Proof. solve_cert (NG 0 1000000 1000000 8 12 0 0 true). Time Qed.

Lemma nonhalt564: ~halts (TM_from_str "1RB1RE_1LC1LC_1RF0LD_1LE1LB_1RA0RC_---0RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 8 0 0 true). Time Qed.

Lemma nonhalt565: ~halts (TM_from_str "1RB---_1RC0LE_0RD0RB_1RE0RA_1LB0LF_1RA0RD") c0.
Proof. solve_cert (NG 0 1000000 1000000 8 12 0 0 true). Time Qed.

Lemma nonhalt567: ~halts (TM_from_str "1RB0LC_1LA1RD_0RB0LA_0RE0RC_0LB0RF_1LE---") c0.
Proof. solve_cert (NG 0 1000000 1000000 15 48 0 0 true). Time Qed.

Lemma nonhalt568: ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RA_1LE0RF_1LA0LD_0RE---") c0.
Proof. solve_cert (NG 0 1000000 1000000 16 60 0 0 true). Time Qed.





























































































