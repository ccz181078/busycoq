From BusyCoq Require Import CTL62.

Lemma nonhalt401: ~halts (TM_from_str "1RB0LF_1RC---_1LD1RE_1LE1LD_1LF0RE_1RA0LF") c0.
Proof. solve_cert (CPS_LRU 10000001 3000000 3000000 49 3200 2 0 0 0). Time Qed.

Lemma nonhalt402: ~halts (TM_from_str "1RB1RD_0LC1RC_1LF1LD_1LE0LB_1RF0LD_---0RA") c0.
Proof. solve_cert (CPS_LRU 10000001 3000000 3000000 35 3200 2 0 0 0). Time Qed.
