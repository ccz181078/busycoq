From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm3: halts_at_trans (TM_from_str "1RB0RA_1LC1LB_1LE0LD_1LB---_1RF0LC_0RA0RE") c0 (D,1).
Proof. solve_halt. Time Qed.
