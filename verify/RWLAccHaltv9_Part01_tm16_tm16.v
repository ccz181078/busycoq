From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm16: halts_at_trans (TM_from_str "1RB0RE_0LC1LA_1LD1RC_1RA0LE_1RF0LB_0RD---") c0 (F,1).
Proof. solve_halt. Time Qed.
