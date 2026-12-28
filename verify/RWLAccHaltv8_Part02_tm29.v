From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm29: halts_at_trans (TM_from_str "1RB1RE_1LC1LE_0RD0LB_1RF1RA_0RC0RE_0RA---") c0 (F,1).
Proof. solve_halt' 42 10000 false 2%N (10^10)%N. Time Qed.
