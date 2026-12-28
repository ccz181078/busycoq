From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm8: halts_at_trans (TM_from_str "1RB0RF_0RC---_1LD1RD_0LE0LD_1RA1LE_0RD1RD") c0 (B,1).
Proof. solve_halt. Time Qed.
