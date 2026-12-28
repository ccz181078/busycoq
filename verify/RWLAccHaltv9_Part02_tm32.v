From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm32: halts_at_trans (TM_from_str "1RB0LF_0LC0RE_1LD1RC_1LA0LC_0RB0RA_0LA---") c0 (F,1).
Proof. solve_halt. Time Qed.
