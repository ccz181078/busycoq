From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm7: halts_at_trans (TM_from_str "1RB---_1LC0RE_0LD1LB_1LA1LC_1RF1RB_0LD1RF") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm8: halts_at_trans (TM_from_str "1RB---_1LC1LF_0RD1LC_1RA1RE_0RD1RF_1RE0LB") c0 (A,1).
Proof. solve_halt. Time Qed.
