From BusyCoq Require Import RWLAcc62_BigUint.

Lemma tm4: halts_at_trans (TM_from_str "1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC0RA") c0 (A,1).
Proof. solve_halt. Time Qed.
