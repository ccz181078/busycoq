From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm24: halts_at_trans (TM_from_str "1RB1LB_1LC0RC_1RE0LD_0RE0LA_1RA1RF_---1RC") c0 (F,0).
Proof. solve_halt'' 16 true. Time Qed.
