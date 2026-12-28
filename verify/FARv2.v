From BusyCoq Require Import CTL62.

Ltac solve_cert ::= Nsolve_cert.

Lemma nonhalt1: ~halts (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_0LD1LF_0LC---") c0.
Proof. solve_cert (CPS_LRU_FAR 200000 100000 24 3200 0 4 0 0). Time Qed.

Lemma nonhalt2: ~halts (TM_from_str "1RB1RA_1LC0RF_---0LD_0LE1LC_1LA0RA_0RA1LD") c0.
Proof. solve_cert (CPS_LRU_FAR 2000000 1000000 15 3200 2 13 1 0). Time Qed.

Lemma nonhalt8: ~halts (TM_from_str "1RB0LE_0LC0RE_1LA1LD_0LE1LF_1RA0RE_0LB---") c0.
Proof. solve_cert (CPS_LRU_FAR 200000 100000 12 3200 0 12 0 0). Time Qed.

Lemma nonhalt10: ~halts (TM_from_str "1RB---_1RC1LD_1LD1RF_0LE0LD_1RE0RC_1RA0RC") c0.
Proof. solve_cert (CPS_LRU_FAR 2000000 1000000 8 3200 2 5 1 0). Time Qed.


Lemma nonhalt14: ~halts (TM_from_str "1RB1RE_1LC0RD_1RB1LA_0RC1RA_1RF0LE_1LC---") c0.
Proof. solve_cert (CPS_LRU_FAR 600000 300000 4 3200 2 2 2 0). Time Qed.

Lemma nonhalt15: ~halts (TM_from_str "1LB0LB_1RC0LA_0RD1LA_0RF0RE_1RF---_0RA1RE") c0.
Proof. solve_cert (RWL_mod_FAR 2000000 1000000 3 3200 2 6 3 0). Time Qed.

Lemma nonhalt18: ~halts (TM_from_str "1LB0RC_1RA1LD_0RB1RD_1RA1RE_0RF0LE_0LD---") c0.
Proof. solve_cert (CPS_LRU_FAR 600000 300000 4 3200 2 2 2 0). Time Qed.

Lemma nonhalt19: ~halts (TM_from_str "1LB0RF_0LC---_0LD0RA_1LE0LC_0RA0LA_1RE1RF") c0.
Proof. solve_cert (RWL_mod_FAR 60000 30000 2 3200 2 3 8 0). Time Qed.



Lemma nonhalt22: ~halts (TM_from_str "1RB1RA_0RC0LC_1LD0RA_0LE---_0LF0RC_1LB0LE") c0.
Proof. solve_cert (RWL_mod_FAR 200000 100000 2 3200 2 2 12 0). Time Qed.

Lemma nonhalt23: ~halts (TM_from_str "1RB0RE_1LC0RB_0LA0LD_1RA1LC_0RF0RC_---0RD") c0.
Proof. solve_cert (CPS_LRU_FAR 4000000 1000000 3 3200 2 2 0 0). Time Qed.

Lemma nonhalt24: ~halts (TM_from_str "1LB1RA_1LC0LE_1RD1LB_0LB0RA_1LF0RB_---0LD") c0.
Proof. solve_cert (RWL_mod_FAR 60000 30000 7 3200 2 6 4 0). Time Qed.

Lemma nonhalt25: ~halts (TM_from_str "1RB0LD_1LC1RE_1LA1RC_1LB1LD_---1RF_0RA0RF") c0.
Proof. solve_cert (RWL_mod_FAR 600000 300000 24 3200 2 6 16 0). Time Qed.

Lemma nonhalt26: ~halts (TM_from_str "1RB1LF_0RC1RC_0RD1RB_1RE0RE_1LA---_0LA0LF") c0.
Proof. solve_cert (RWL_mod_FAR 2000000 1000000 3 3200 2 6 4 0). Time Qed.


Lemma nonhalt28: ~halts (TM_from_str "1LB0RA_1RC0LD_1LA0RD_0LE0LB_0RC1LF_0LC---") c0.
Proof. solve_cert (RWL_mod_FAR 600000 300000 6 3200 2 6 3 0). Time Qed.

Lemma nonhalt29: ~halts (TM_from_str "1LB0RD_1LC0RB_1RA0LD_0LE0LC_0RA1LF_0LA---") c0.
Proof. solve_cert (RWL_mod_FAR 600000 300000 6 3200 2 6 3 0). Time Qed.

Lemma nonhalt30: ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0RC_0LE0RC_0RB1LF_0LB---") c0.
Proof. solve_cert (RWL_mod_FAR 600000 300000 6 3200 2 6 3 0). Time Qed.

Lemma nonhalt31: ~halts (TM_from_str "1LB0RD_1LC0RB_1RA0LD_0LE0RB_0RA1LF_0LA---") c0.
Proof. solve_cert (RWL_mod_FAR 600000 300000 6 3200 2 6 3 0). Time Qed.


Lemma nonhalt34: ~halts (TM_from_str "1RB0LA_0RC1RE_1LD0RC_1LA0RF_---1RD_0RA1LF") c0.
Proof. solve_cert (RWL_mod_FAR 2000000 1000000 23 3200 2 6 1 0). Time Qed.


Lemma nonhalt36: ~halts (TM_from_str "1LB0RA_1LC0RF_1RD0LC_0RA1RE_---1RB_0RC1LF") c0.
Proof. solve_cert (RWL_mod_FAR 2000000 1000000 23 3200 2 6 1 0). Time Qed.
