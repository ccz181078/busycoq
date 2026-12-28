From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm5: halts_at_trans (TM_from_str "1RB0RF_0RC0RA_1RD1LD_1LE---_1LA1LB_0LE0LD") c0 (D,1).
Proof. solve_halt. Time Qed.
