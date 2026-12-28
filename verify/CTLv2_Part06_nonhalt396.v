From BusyCoq Require Import CTL62.

Lemma nonhalt396: ~halts (TM_from_str "1RB0LF_1LC0RE_---1LD_1LE1LB_1RA0RC_0LA1LA") c0.
Proof. solve_cert (CPS_LRU 10000001 3000000 3000000 13 3200 2 0 0 0). Time Qed.
