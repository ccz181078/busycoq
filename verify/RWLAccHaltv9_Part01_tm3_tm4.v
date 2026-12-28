From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm4: halts_at_trans (TM_from_str "1RB0RE_1RC1RE_1LD0LC_0RA1LC_0LF1RA_1RD---") c0 (F,1).
Proof. solve_halt. Time Qed.
