From BusyCoq Require Import CTL62.

Lemma nonhalt395: ~halts (TM_from_str "1RB1LA_1LC1RD_0LE1RA_1RF0RB_---0LC_0RA0RD") c0.
Proof. solve_cert (CPS_LRU 10000001 3000000 3000000 50 3200 2 0 0 0). Time Qed.
