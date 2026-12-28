From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm28: halts_at_trans (TM_from_str "1RB0LB_1LC0LD_1RD1LC_1LF0RE_1RC1RE_---0LA") c0 (F,0).
Proof. solve_halt. Time Qed.
