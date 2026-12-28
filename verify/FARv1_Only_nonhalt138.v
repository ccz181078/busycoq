From BusyCoq Require Import CTL62.

Ltac solve_cert ::= Nsolve_cert.

Lemma nonhalt138: ~halts (TM_from_str "1LB0RF_1RC0LB_0RD1RA_0LA1RE_0RA1RC_1RA---") c0.
Proof. solve_cert (RWL_mod_FAR 20000000 10000000 22 3200 2 4 3 0). Time Qed.
