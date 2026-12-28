From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm31: halts_at_trans (TM_from_str "1RB1LA_1RC0RA_1LD0RF_0RA0LE_0LD0LC_0RC---") c0 (F,1).
Proof. solve_halt. Time Qed.
