From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm39: halts_at_trans (TM_from_str "1RB0RB_0RC---_1LD0RD_1LE0LA_1LF0LE_0LA0LB") c0 (B,1).
Proof. solve_halt. Time Qed.
