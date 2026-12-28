From BusyCoq Require Import CTL62.

Lemma nonhalt585: ~halts (TM_from_str "1RB1RA_0LC0RA_---1LD_1LE0LF_1LA0LB_0LA1LF") c0.
Proof. solve_cert (CPS_LRU 10000021 3000000 3000000 30 3200 2 0 0 0). Time Qed.

Lemma nonhalt586: ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LC_1RA0LE_1RF0LD_1RD---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 15 3200 2 4 16 0). Time Qed.

Lemma nonhalt588: ~halts (TM_from_str "1RB1RF_1RC1LE_1RD0RF_0LB---_1LB0LE_0RA1RF") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 100000 100000 0 0 0 1 2 8 6 0). Time Qed.

Lemma nonhalt590: ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_0LE1RF_1LA1LF_0RA0LB") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 100000 100000 0 0 0 2 2 4 12 0). Time Qed.

Lemma nonhalt591: ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RB_0LE1LA_---1LF_0RA0LF") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 100000 100000 0 0 0 1 2 6 12 0). Time Qed.

Lemma nonhalt592: ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LB_0RA0LE_0LF0RC_---1LB") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 100000 100000 0 0 0 1 2 7 16 0). Time Qed.

Lemma nonhalt593: ~halts (TM_from_str "1RB0RA_1RC1LE_0LD1LE_0LF1LC_1LD1RA_1LB---") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 300000 300000 0 0 0 1 2 3 12 0). Time Qed.

Lemma nonhalt594: ~halts (TM_from_str "1RB---_1LC1RD_0RF1RD_1RF1LE_1LB0LE_0RA1RC") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 300000 300000 0 0 0 1 2 3 12 0). Time Qed.

Lemma nonhalt595: ~halts (TM_from_str "1RB1RC_1LC1RF_0RA0LD_0LE0RC_1LA0LB_1LE---") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 300000 300000 0 0 0 1 2 12 24 0). Time Qed.

Lemma nonhalt596: ~halts (TM_from_str "1RB1LF_0RC0RF_1RD1RA_1LE1RA_---1LC_0LD0LA") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 300000 300000 0 0 0 1 2 6 12 0). Time Qed.

Lemma nonhalt597: ~halts (TM_from_str "1RB0LA_1RC1LF_0LD0RF_---1LE_1RA1LB_0RD0RE") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 1000000 1000000 0 0 0 1 2 7 32 0). Time Qed.

Lemma nonhalt598: ~halts (TM_from_str "1RB1LC_0RC0RE_1LD1RC_0LA0RB_1LF0LA_0LE---") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 1000000 1000000 0 0 0 2 2 12 12 0). Time Qed.

Lemma nonhalt601: ~halts (TM_from_str "1RB1LA_0RC0LD_1LD1RA_0LA0LE_1RF0RC_0RE---") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 1000000 1000000 0 0 0 2 2 12 12 0). Time Qed.

Lemma nonhalt602: ~halts (TM_from_str "1RB1RF_0RC0LA_1RD0RE_1LE0RA_---1LF_0LB0RB") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 1000000 1000000 0 0 0 1 2 8 32 0). Time Qed.

Lemma nonhalt603: ~halts (TM_from_str "1RB0RC_1LC0RF_---1LD_0LE0RE_0RA0LF_1RE1RD") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 1000000 1000000 0 0 0 1 2 8 32 0). Time Qed.
