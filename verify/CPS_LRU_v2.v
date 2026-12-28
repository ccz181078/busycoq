From BusyCoq Require Import CTL62.

Lemma nonhalt24445: ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1LC_0LE---_0RB1LA_0RE0RF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 4 3200 1 2 1 0). Time Qed.

Lemma nonhalt25156: ~halts (TM_from_str "1RB0RF_0RC1RE_1LD1LA_0LE1LE_1RA0LD_0RC---") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 4 3200 1 2 1 0). Time Qed.

Lemma nonhalt25239: ~halts (TM_from_str "1RB1RD_1LC0RF_0LD0LC_1LE0LE_0RA1RE_0RE---") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 4 3200 1 2 1 0). Time Qed.

Lemma nonhalt29180: ~halts (TM_from_str "1RB1RD_0RC1RC_1LD0RB_1LE0LF_0LA1LC_0LA---") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 4 3200 1 2 1 0). Time Qed.

Lemma nonhalt36509: ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1LA1LF_0RA1RA_---0LC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 3 3200 1 2 1 0). Time Qed.


Lemma nonhalt37921: ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1RB_0LA0LE_---1LC_0RC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 3 3200 1 2 0 0). Time Qed.


Lemma nonhalt38627: ~halts (TM_from_str "1RB0RF_1LC1RF_---1LD_0LE0LB_1LF0LD_1LA1RA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 3 3200 1 2 0 0). Time Qed.

Lemma nonhalt38650: ~halts (TM_from_str "1RB0RF_1LC1LD_1RD0LD_1RE0LB_1RA1RE_0RE---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 3 3200 1 2 0 0). Time Qed.

Lemma nonhalt39628: ~halts (TM_from_str "1RB0LC_1LA1RC_0RD1LE_1LB1RD_0LF0LB_---0LD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 3 3200 1 2 0 0). Time Qed.
