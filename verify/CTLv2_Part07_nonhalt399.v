From BusyCoq Require Import CTL62.

Lemma nonhalt399: ~halts (TM_from_str "1RB1LB_1LC1LE_0LA0LD_1LA0LA_0RC1RF_---0RE") c0.
Proof. solve_cert (CPS_LRU 10000001 3000000 3000000 50 3200 2 0 0 0). Time Qed.

Lemma nonhalt400: ~halts (TM_from_str "1RB1RE_0RC0RD_1LA1RA_1RC0RC_0LB1LF_---0LE") c0.
Proof. solve_cert (CPS_LRU 10000001 3000000 3000000 50 3200 2 0 0 0). Time Qed.
