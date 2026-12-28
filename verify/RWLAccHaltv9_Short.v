From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm5: halts_at_trans (TM_from_str "1RB0LF_0LC0RD_1LE1RD_1LE0RE_1LA0RE_0LB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm29: halts_at_trans (TM_from_str "1RB---_1RC1RE_0RD1LD_0LD1LE_1RF0LE_0RC0RA") c0 (A,1).
Proof. solve_halt' 48 20000 false 2%N (10^12)%N. Time Qed.
