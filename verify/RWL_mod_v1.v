From BusyCoq Require Import CTL62.


Lemma nonhalt12269: ~halts (TM_from_str "1RB1RE_1LB0RC_0RA1LD_0LE---_1LF0RD_0LC0LD") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 3 320 2 2 3 0). Time Qed.
