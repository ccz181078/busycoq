From BusyCoq Require Import CTL62.

Lemma nonhalt129: ~halts (TM_from_str "1LB0RF_1RB0RC_1LD1RA_0LD1LE_0LF---_0RA0LD") c0.
Proof. solve_cert (RWL_mod_FAR 2000 1000 1 3200 2 3 4 0). Time Qed.

Lemma nonhalt130: ~halts (TM_from_str "1RB1LA_1RC0RD_1LD0LB_0LA1RE_1RF0RC_---1RB") c0.
Proof. solve_cert (RWL_mod_FAR 2000 1000 1 3200 2 3 4 0). Time Qed.

Lemma nonhalt132: ~halts (TM_from_str "1RB0RC_1LC0LA_0LE1RD_1RF0RB_1RA1LE_---1RA") c0.
Proof. solve_cert (RWL_mod_FAR 2000 1000 1 3200 2 3 4 0). Time Qed.

Lemma nonhalt140: ~halts (TM_from_str "1LB0RF_1RB0RC_1LD1RA_0LD1LE_0LF---_0RA0RD") c0.
Proof. solve_cert (RWL_mod_FAR 2000 1000 1 3200 2 3 4 0). Time Qed.

Lemma nonhalt163: ~halts (TM_from_str "1LB0RA_1RC1LF_0RC0RD_0RE1LE_1RA---_0LF0LB") c0.
Proof. solve_cert (RWL_mod_FAR 2000 1000 1 3200 2 4 3 0). Time Qed.

Lemma nonhalt167: ~halts (TM_from_str "1RB0LE_1LC1RF_1RE0LD_0LE1LD_1RC0RA_---0LE") c0.
Proof. solve_cert (RWL_mod_FAR 2000 1000 1 3200 2 4 4 0). Time Qed.


Lemma nonhalt170: ~halts (TM_from_str "1LB0LD_1LC0RD_0LD1LF_1RE0RA_0RF---_0LB0RB") c0.
Proof. solve_cert (RWL_mod_FAR 2000 1000 1 3200 2 4 4 0). Time Qed.

Lemma nonhalt179: ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RA_1LA---_0RC0LF_0LD1LE") c0.
Proof. solve_cert (CPS_LRU_FAR 6000 3000 2 3200 0 2 2 0). Time Qed.

Lemma nonhalt183: ~halts (TM_from_str "1RB1LC_0LC0RD_1LA0LC_1RB0RE_---1RF_1LC0LB") c0.
Proof. solve_cert (RWL_mod_FAR 6000 3000 1 3200 2 4 3 0). Time Qed.



Lemma nonhalt186: ~halts (TM_from_str "1RB0LF_1RC---_0RD0RF_1LE1RC_1LA0RA_0LE0LA") c0.
Proof. solve_cert (RWL_mod_FAR 6000 3000 1 3200 2 4 3 0). Time Qed.




Lemma nonhalt190: ~halts (TM_from_str "1RB0LD_0LC0RD_1RA1LC_0LB0RE_1LB0RF_---1RA") c0.
Proof. solve_cert (RWL_mod_FAR 6000 3000 1 3200 2 4 2 0). Time Qed.


Lemma nonhalt192: ~halts (TM_from_str "1RB0RF_0RC0RC_0LD0RA_0LE1LD_1RA1LD_---0RD") c0.
Proof. solve_cert (RWL_mod_FAR 6000 3000 1 3200 2 4 2 0). Time Qed.


Lemma nonhalt194: ~halts (TM_from_str "1LB0RF_0RC1LA_1RD1LD_0LB0RE_0LD0RA_---0RC") c0.
Proof. solve_cert (RWL_mod_FAR 6000 3000 1 3200 2 4 2 0). Time Qed.


Lemma nonhalt204: ~halts (TM_from_str "1LB0RA_1RC1LE_0RC0RD_1RA1LD_0LF---_0LF0LB") c0.
Proof. solve_cert (RWL_mod_FAR 6000 3000 1 3200 2 6 2 0). Time Qed.


Lemma nonhalt208: ~halts (TM_from_str "1LB0LD_1RC1RB_0RE1LA_0RC0LA_1RF1RD_1LD---") c0.
Proof. solve_cert (RWL_mod_FAR 20000 10000 3 3200 2 4 2 0). Time Qed.

Lemma nonhalt209: ~halts (TM_from_str "1LB---_0RC0LD_0RF1LD_1LE0LB_1RC1RE_1RA1RB") c0.
Proof. solve_cert (RWL_mod_FAR 20000 10000 3 3200 2 4 2 0). Time Qed.

Lemma nonhalt210: ~halts (TM_from_str "1RB1RD_1RC0LA_1LD0RA_0LE1LB_---1LF_1RF0LD") c0.
Proof. solve_cert (CPS_LRU_FAR 20000 10000 3 3200 1 2 0 0). Time Qed.

Lemma nonhalt212: ~halts (TM_from_str "1LB---_1RC0RD_1LB0RB_1RB0LE_1LD1LF_0LD1LA") c0.
Proof. solve_cert (CPS_LRU_FAR 20000 10000 4 3200 2 2 2 0). Time Qed.


Lemma nonhalt214: ~halts (TM_from_str "1RB1LF_0LC0RD_---0RD_1LE0RE_1LA1RA_1LB0LD") c0.
Proof. solve_cert (RWL_mod_FAR 60000 30000 2 3200 2 2 3 0). Time Qed.




Lemma nonhalt218: ~halts (TM_from_str "1LB1LA_1RC1RD_0LA0RD_0LB0RE_1RF1LC_---0RA") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 0 0 0 1 4 2 12 2). Time Qed.

Lemma nonhalt219: ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1LC_1RF1RE_1RB1LA_---1LB") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 0 0 0 1 2 2 12 2). Time Qed.

Lemma nonhalt220: ~halts (TM_from_str "1LB1RC_1RC0LD_1RA0RC_1LE1LF_1RA1LB_---0RB") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 0 0 0 1 2 3 24 1). Time Qed.

Lemma nonhalt221: ~halts (TM_from_str "1LB0RE_1LC1RB_0RD1LD_0LF1RA_1LD1RE_---0LB") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 0 0 0 1 2 2 24 1). Time Qed.


Lemma nonhalt223: ~halts (TM_from_str "1RB1LA_0RC1LD_1LD0RE_1RD0LA_1RF1LE_---1RB") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 0 0 0 1 2 2 24 1). Time Qed.





Lemma nonhalt229: ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RF_1RE1RB_---0LA_1RD1LF") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 0 0 0 1 2 2 24 1). Time Qed.


Lemma nonhalt231: ~halts (TM_from_str "1LB0RE_1LC1RB_0RD0LE_0LF1RA_1LD1RE_---0LB") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 0 0 0 1 2 2 24 1). Time Qed.


Lemma nonhalt233: ~halts (TM_from_str "1RB0LA_0RC1LE_1RD0RD_0LE1RF_---1LA_1RC1RA") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 0 0 0 1 4 3 12 1). Time Qed.







Lemma nonhalt241: ~halts (TM_from_str "1RB0LA_0RC0RE_0LD1RE_1LA0RF_1RD0RD_1RE---") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 0 0 0 1 2 2 24 1). Time Qed.



Lemma nonhalt244: ~halts (TM_from_str "1RB1LF_1RC1RA_1RD0LA_0LE0RC_---1LA_0LD1LC") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 0 0 0 1 2 2 24 1). Time Qed.

Lemma nonhalt245: ~halts (TM_from_str "1LB0RF_1RC0LB_0RE0RD_1RA0RA_0LA1RD_1RD---") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 0 0 0 1 2 2 24 1). Time Qed.

Lemma nonhalt246: ~halts (TM_from_str "1LB---_0RC0RD_0LE1RD_1RE0RE_1LF0RA_1RB0LF") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 0 0 0 1 2 2 24 1). Time Qed.


Lemma nonhalt248: ~halts (TM_from_str "1LB0LD_1RC0LA_1RA0RB_1LA0RE_1RF---_0RC0RE") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 0 0 0 1 4 5 24 0). Time Qed.

Lemma nonhalt249: ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0LD_1LC0RE_1RF---_0RB0RE") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 0 0 0 1 2 5 24 2). Time Qed.

Lemma nonhalt250: ~halts (TM_from_str "1LB0LD_0LC0LF_0RD1LF_0LE1RC_1LC---_1LA0RF") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 2 0 0 1 2 1 24 0). Time Qed.

Lemma nonhalt251: ~halts (TM_from_str "1LB0RE_1LC0LA_1RD0LB_1RB0RC_1RF---_0RD0RE") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 0 0 0 1 2 6 24 0). Time Qed.
