From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm13: halts_at_trans (TM_from_str "1RB---_0RC1RA_1RD1RB_1RE0LF_1LD0RA_1LD0LE") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm14: halts_at_trans (TM_from_str "1RB---_1LC0LF_1RD0LB_0RE0RC_0RF1RE_1LB0RA") c0 (A,1).
Proof. solve_halt. Time Qed.
