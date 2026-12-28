From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm21: halts_at_trans (TM_from_str "1RB1RA_1RC0RF_1LD0RB_0LE0LC_1LA0LE_1RA---") c0 (F,1).
Proof. solve_halt. Time Qed.
