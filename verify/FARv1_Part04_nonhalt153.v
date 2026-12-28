From BusyCoq Require Import CTL62.

Ltac solve_cert ::= Nsolve_cert.

Lemma nonhalt153: ~halts (TM_from_str "1LB---_1RC1LD_1RD1RC_1RE0LD_1LF0RE_1LA0RE") c0.
Proof. solve_cert (RWL_mod_FAR 60000000 30000000 21 3200 4 1 6 0). Time Qed.
