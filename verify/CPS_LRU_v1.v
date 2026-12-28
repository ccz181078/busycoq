From BusyCoq Require Import CTL62.

Lemma nonhalt9909: ~halts (TM_from_str "1RB1RF_0RC---_1LD0LD_1RE0LD_1RF1LC_1LE0RA") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 4 3200 1 2 1 0). Time Qed.

Lemma nonhalt11173: ~halts (TM_from_str "1RB1LD_1LC0RD_1LD1LB_1RE1RF_---0RA_0RC0LC") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 4 3200 1 2 1 0). Time Qed.

Lemma nonhalt12676: ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RA_1LE1LB_0LA1LA_0RD---") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 4 3200 1 2 1 0). Time Qed.

Lemma nonhalt16061: ~halts (TM_from_str "1RB1RE_1LC1LF_---0LD_1LE1RB_1RA0LB_0LA0RA") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 4 3200 1 2 1 0). Time Qed.

