From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm10: halts_at_trans (TM_from_str "1RB---_0RC0RD_1LD1RB_0LE0LC_1RA1LF_0RD1LE") c0 (A,1).
Proof. solve_halt. Time Qed.
