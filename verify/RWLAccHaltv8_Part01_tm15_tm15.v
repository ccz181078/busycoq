From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm15: halts_at_trans (TM_from_str "1RB---_1LC0LF_1RD0LB_0RE0RC_0RF1LE_1LB0RA") c0 (A,1).
Proof. solve_halt. Time Qed.
