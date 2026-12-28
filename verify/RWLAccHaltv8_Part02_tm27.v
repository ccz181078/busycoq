From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm27: halts_at_trans (TM_from_str "1RB0RA_1LC0RE_1RD0LB_1LA0LD_1RC0RF_0LB---") c0 (F,1).
Proof. solve_halt' 19 10000 false 2%N (10^10)%N. Time Qed.
