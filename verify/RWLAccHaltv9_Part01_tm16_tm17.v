From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm17: halts_at_trans (TM_from_str "1RB1RE_1RC0RF_1LD1RA_1LB1LD_0RC0RC_---0LD") c0 (F,0).
Proof. solve_halt. Time Qed.
