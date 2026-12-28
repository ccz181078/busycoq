From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm26: halts_at_trans (TM_from_str "1RB1RF_1RC0LE_0RD0RA_1LE---_1LF0LC_1RA1LB") c0 (D,1).
Proof. solve_halt. Time Qed.
