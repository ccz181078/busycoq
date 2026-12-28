From BusyCoq Require Import CTL62.

Ltac solve_cert ::= Nsolve_cert.

Lemma nonhalt139: ~halts (TM_from_str "1RB0LA_0RC---_1RD1RE_1LA1LD_1RD0RF_0RC1RC") c0.
Proof. solve_cert (RWL_mod_FAR 20000000 10000000 6 3200 2 3 8 0). Time Qed.

Lemma nonhalt140: ~halts (TM_from_str "1RB1RF_1LC1LB_---0LD_1RE0LD_0RA1RA_0LE0RE") c0.
Proof. solve_cert (RWL_mod_FAR 20000000 10000000 6 3200 2 3 8 0). Time Qed.

Lemma nonhalt141: ~halts (TM_from_str "1RB1RD_0RC1RE_1LD0RE_1LB---_0RA1LF_0LE0LF") c0.
Proof. solve_cert (CPS_LRU_FAR 2000000 1000000 12 3200 1 2 15 0). Time Qed.

Lemma nonhalt142: ~halts (TM_from_str "1RB1RE_1LC0RF_1RE0LD_1LC0LB_1RA0RE_1RC---") c0.
Proof. solve_cert (CPS_LRU_FAR 2000000 1000000 24 3200 4 7 11 0). Time Qed.

Lemma nonhalt143: ~halts (TM_from_str "1LB1RA_1LC0LA_1LD0LF_0RE1LB_1RC1RE_---0RE") c0.
Proof. solve_cert (RWL_mod_FAR 20000000 10000000 6 3200 2 3 6 0). Time Qed.

Lemma nonhalt144: ~halts (TM_from_str "1RB0RE_1LC1RA_0LA1LD_1RE1LC_0RF1RB_---0LC") c0.
Proof. solve_cert (CPS_LRU_FAR 2000000 1000000 3 3200 4 0 13 0). Time Qed.

Lemma nonhalt145: ~halts (TM_from_str "1LB0RC_1LC1LD_1RD1LF_0LB0RE_1RA0LE_0LD---") c0.
Proof. solve_cert (RWL_mod_FAR 20000000 10000000 24 3200 2 1 11 0). Time Qed.

Lemma nonhalt146: ~halts (TM_from_str "1LB---_0LC0LB_0RD1LB_1RE1RA_0RF1RC_1LA0RC") c0.
Proof. solve_cert (CPS_LRU_FAR 2000000 1000000 12 3200 1 2 15 0). Time Qed.

Lemma nonhalt147: ~halts (TM_from_str "1LB0RD_1LC---_0LD0LC_0RE1LC_1RF1RB_0RA1RD") c0.
Proof. solve_cert (CPS_LRU_FAR 2000000 1000000 12 3200 1 2 15 0). Time Qed.

Lemma nonhalt148: ~halts (TM_from_str "1LB0LE_0LC---_1RD0RE_1LA0RD_1RC1LF_1LD1RA") c0.
Proof. solve_cert (RWL_mod_FAR 2000000 1000000 8 3200 2 24 8 0). Time Qed.

Lemma nonhalt149: ~halts (TM_from_str "1LB1RC_1LC0RB_1LD0LF_0LE---_1RB0RF_1RE1LA") c0.
Proof. solve_cert (RWL_mod_FAR 2000000 1000000 8 3200 2 24 8 0). Time Qed.

Lemma nonhalt150: ~halts (TM_from_str "1LB0RA_1LC0LE_0LD---_1RA0RD_1RD1LF_1LA1RB") c0.
Proof. solve_cert (RWL_mod_FAR 6000000 3000000 8 3200 2 24 8 0). Time Qed.
