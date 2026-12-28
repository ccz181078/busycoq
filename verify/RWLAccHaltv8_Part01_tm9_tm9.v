From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm9: halts_at_trans (TM_from_str "1LB0LF_1LC1RE_1LD0LB_1RB1RA_0RB0RC_---1LA") c0 (F,0).
Proof. solve_halt. Time Qed.
