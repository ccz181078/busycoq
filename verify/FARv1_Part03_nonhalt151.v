From BusyCoq Require Import CTL62.

Ltac solve_cert ::= Nsolve_cert.

Lemma nonhalt151: ~halts (TM_from_str "1LB0RA_1LC0LE_0LD---_1RA1RF_1RD1LF_1LA1RB") c0.
Proof. solve_cert (RWL_mod_FAR 6000000 3000000 8 3200 2 24 8 0). Time Qed.

Lemma nonhalt152: ~halts (TM_from_str "1LB0RA_1LC0RA_1LD---_1RE1LF_1RF1RE_1RA0LF") c0.
Proof. solve_cert (RWL_mod_FAR 60000000 30000000 21 3200 4 1 6 0). Time Qed.
