From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm6: halts_at_trans (TM_from_str "1RB0RC_1LC1RE_1RA1LD_0LC0LA_0RF1RD_---0RC") c0 (F,0).
Proof. solve_halt. Time Qed.
