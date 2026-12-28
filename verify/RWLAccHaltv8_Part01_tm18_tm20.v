From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm20: halts_at_trans (TM_from_str "1RB0RE_1LC0RA_0LD0LB_0LE0LD_1RA0LF_1LD---") c0 (F,1).
Proof. solve_halt. Time Qed.
