From BusyCoq Require Import CTL62.

Lemma nonhalt2: ~halts (TM_from_str "1LB0RC_1LC0RD_1RA0LB_0LA0RE_1LA1RF_1RA---") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0). Time Qed.


Lemma nonhalt5: ~halts (TM_from_str "1RB---_1LC0RF_1LF0RD_0LB0RE_1LB1RA_1RB0LC") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 24 0). Time Qed.

Lemma nonhalt7: ~halts (TM_from_str "1LB1RD_1RC0LA_1LE1RD_0RE---_1RF0LB_1LE0RC") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2). Time Qed.








Lemma nonhalt19: ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RB_1RA0LE_1LD1RF_0RA---") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2). Time Qed.






Lemma nonhalt28: ~halts (TM_from_str "1RB1LA_1LC0RE_0LD1LC_0RA0LE_1LD1RF_0RC---") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2). Time Qed.



Lemma nonhalt34: ~halts (TM_from_str "1LB0RE_1RC0LA_---1RD_1LD0LA_1RA0RF_0LD1RB") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2). Time Qed.


Lemma nonhalt38: ~halts (TM_from_str "1LB0RF_1RC0RA_1RE1RD_0RB1LE_1LD0LE_0RC---") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2). Time Qed.

Lemma nonhalt43: ~halts (TM_from_str "1RB---_1LC1RD_1LD0LC_0RE1LC_1RA0RF_1LA0RB") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2). Time Qed.

Lemma nonhalt44: ~halts (TM_from_str "1RB1LC_1LA0RE_0LD---_0RA0LF_0RE1RD_1LD---") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2). Time Qed.






Lemma nonhalt55: ~halts (TM_from_str "1LB1RD_1LC1LF_0RA0LF_0RD0RE_1RC---_0LB1RB") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2). Time Qed.

Lemma nonhalt65: ~halts (TM_from_str "1RB0LF_0RC---_1RD1LF_0LE1RC_0LA1LD_0LB0RF") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 2 24 2). Time Qed.

Lemma nonhalt69: ~halts (TM_from_str "1RB---_1RC0LF_0RD1RB_0RE0LB_1LF0RC_1LA1LB") c0.
Proof. solve_cert (RWL_mod_FAR 20000 10000 8 3200 2 4 8 0). Time Qed.

Lemma nonhalt78: ~halts (TM_from_str "1LB0RD_1RC0LA_1LA0RB_0LC0RE_1LC1RF_1RC---") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0). Time Qed.

Lemma nonhalt80: ~halts (TM_from_str "1RB---_1RC1LD_0LB0RE_0LA1RE_0RD0LF_1LC1LE") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 100000 10000 0 0 0 1 2 6 24 0). Time Qed.

Lemma nonhalt81: ~halts (TM_from_str "1LB1LF_0LC0RF_1RB1LD_0LE1RF_1RC---_0RD0LA") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 2 6 24 0). Time Qed.

Lemma nonhalt84: ~halts (TM_from_str "1LB1RA_0LC0RF_1RC1RD_0LE1RB_1LB1LE_---0RA") c0.
Proof. solve_cert (CPS_LRU_FAR 20000 10000 4 3200 0 16 0 0). Time Qed.

Lemma nonhalt86: ~halts (TM_from_str "1LB1LD_1RC0RE_0LA1RB_1RF0LE_0LD1LC_0RC---") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 40000 10000 0 0 0 1 2 4 12 2). Time Qed.

Lemma nonhalt87: ~halts (TM_from_str "1RB0LE_0LC0RF_---1RD_1LA1RE_1LA1LB_1RD0RD") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 0 0 0 1 3 4 24 2). Time Qed.

Lemma nonhalt88: ~halts (TM_from_str "1LB0RD_0RC0LE_---1RD_1RA0RD_1RB1LF_0LE0LF") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 0 0 0 1 4 2 12 1). Time Qed.




Lemma nonhalt92: ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_---0RE_0RF0LF_1LA1RB") c0.
Proof. solve_cert (RNGS_mod_QSym_FAR 200000 100000 0 0 0 1 2 12 12 0). Time Qed.

Lemma nonhalt93: ~halts (TM_from_str "1RB1LB_1LC1LF_1RD1LC_0LA1RE_1RC0RD_---0LD") c0.
Proof. solve_cert (RWL_mod_FAR 200000 100000 8 3200 2 5 3 0). Time Qed.



Lemma nonhalt96: ~halts (TM_from_str "1RB0RA_1LC---_0LC0LD_1RE0RB_0RE0RF_1RA1LF") c0.
Proof. solve_cert (RWL_mod_FAR 20000 10000 2 3200 2 5 3 0). Time Qed.

Lemma nonhalt97: ~halts (TM_from_str "1RB1LC_1LA0RD_0LB0LF_1RE0RE_1RB0RB_1LC---") c0.
Proof. solve_cert (RWL_mod_FAR 200000 100000 18 3200 2 6 16 0). Time Qed.
