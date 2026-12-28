From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm9: halts_at_trans (TM_from_str "1RB---_0RC1LF_0RD1LE_1LD0LA_1RF0LE_0LC0RB") c0 (A,1).
Proof. solve_halt. Time Qed.
