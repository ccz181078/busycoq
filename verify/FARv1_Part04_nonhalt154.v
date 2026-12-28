From BusyCoq Require Import CTL62.

Ltac solve_cert ::= Nsolve_cert.

Lemma nonhalt154: ~halts (TM_from_str "1RB0RF_0RC---_0LD1RA_1RE1LF_1RC0RE_1LD0LF") c0.
Proof. solve_cert (CPS_LRU_FAR 40000000 20000000 1 3200 29 0 0 0). Time Qed.

Lemma nonhalt155: ~halts (TM_from_str "1RB---_1RC1LE_1RD0RC_0LB1RF_1LB0LE_1RA0RE") c0.
Proof. solve_cert (CPS_LRU_FAR 12000000 6000000 2 3200 10 4 12 0). Time Qed.

Lemma nonhalt156: ~halts (TM_from_str "1LB1RD_0LC1LE_1RD0LA_0RE0LF_1LA0RC_---1LD") c0.
Proof. solve_cert (RWL_mod_FAR 2000000 1000000 12 3200 100 1 8 0). Time Qed.

Lemma nonhalt157: ~halts (TM_from_str "1LB0RD_1LC1RE_0LD1LA_1RE0LB_0RA0LF_---1LE") c0.
Proof. solve_cert (RWL_mod_FAR 2000000 1000000 12 3200 100 1 8 0). Time Qed.

Lemma nonhalt158: ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RA_1LE1RB_0LA1LC_---1LB") c0.
Proof. solve_cert (RWL_mod_FAR 2000000 1000000 12 3200 100 1 8 0). Time Qed.

Lemma nonhalt159: ~halts (TM_from_str "1LB0RD_1LC1LF_0LD1LA_1RE0LB_0RA0LA_1RE---") c0.
Proof. solve_cert (RWL_mod_FAR 2000000 1000000 12 3200 100 1 8 0). Time Qed.

Lemma nonhalt160: ~halts (TM_from_str "1LB1LF_0LC1LE_1RD0LA_0RE0LE_1LA0RC_1RD---") c0.
Proof. solve_cert (RWL_mod_FAR 2000000 1000000 12 3200 100 1 8 0). Time Qed.

Lemma nonhalt161: ~halts (TM_from_str "1RB0LD_0RC0LC_1LD0RA_1LE0LF_0LA1LC_0RA---") c0.
Proof. solve_cert (RWL_mod_FAR 2000000 1000000 12 3200 100 1 8 0). Time Qed.
