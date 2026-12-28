From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm1: halts_at_trans (TM_from_str "1RB1RD_1RC0RA_1LD0RB_0LE0LC_0LA0LF_1LB---") c0 (F,1).
Proof. solve_halt. Time Qed.
