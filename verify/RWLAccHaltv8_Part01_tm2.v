From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm2: halts_at_trans (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE---_0RF1RD_1RA1RE") c0 (D,1).
Proof. solve_halt. Time Qed.
