From BusyCoq Require Import CTL62.

Lemma nonhalt604: ~halts (TM_from_str "1RB0LB_1RC0RE_1LD1LA_1RF0LC_0RC0RD_---0RB") c0.
Proof. solve_cert (RNGS_mod 1000001 3000000 3000000 2 3200 1 2 4 14 0). Time Qed.

Lemma nonhalt605: ~halts (TM_from_str "1RB1RE_1LC0RA_---0LD_1LA0LF_1LD0RD_0LA0LB") c0.
Proof. solve_cert (RNGS_mod 1000001 3000000 3000000 2 3200 1 2 4 12 0). Time Qed.

Lemma nonhalt606: ~halts (TM_from_str "1RB1RC_0LC1RC_0RD1LD_1LE0RA_0LF---_1LC0LF") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 300000 300000 0 0 0 1 3 3 24 0). Time Qed.

Lemma nonhalt607: ~halts (TM_from_str "1RB0LE_0RC---_1RD0RC_0LA1RA_1LF1LD_0RD1LD") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 300000 300000 0 0 0 1 3 3 24 0). Time Qed.

Lemma nonhalt610: ~halts (TM_from_str "1RB0RA_0LC1RF_0LE1LD_1LC0LC_1RA0LF_---0RA") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 1000000 1000000 0 0 0 1 3 12 12 0). Time Qed.

Lemma nonhalt612: ~halts (TM_from_str "1RB0LF_0RC---_1LD1RC_1LE0RF_0LA1LD_0LB0RC") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 3000000 3000000 0 0 0 1 4 4 24 0). Time Qed.

Lemma nonhalt614: ~halts (TM_from_str "1RB1LC_1LA1RD_1RD0LF_1LE0RB_---1LA_0LC0LE") c0.
Proof. solve_cert (RNGS_mod 1000001 100000 100000 4 3200 2 2 1 6 0). Time Qed.

Lemma nonhalt615: ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1LD_1LC0RA_1RB0RF_---1RA") c0.
Proof. solve_cert (RNGS_mod 1000001 100000 100000 4 3200 2 2 1 6 0). Time Qed.

Lemma nonhalt616: ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1LE0LB_1RF1RE_---0RB") c0.
Proof. solve_cert (RNGS_mod 1000001 300000 300000 4 3200 2 2 1 8 0). Time Qed.

Lemma nonhalt618: ~halts (TM_from_str "1RB1RA_1LC0RF_0RD0LB_---1RE_0RA1RD_1LB1LE") c0.
Proof. solve_cert (RNGS_mod 1000001 1000000 1000000 4 3200 2 2 1 8 0). Time Qed.

Lemma nonhalt619: ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RF_1LE---_0LA1LD_1RB0LD") c0.
Proof. solve_cert (RNGS_mod_QSym 0 10000 10000 2 0 0 1 2 1 24 1). Time Qed.

Lemma nonhalt620: ~halts (TM_from_str "1RB1LE_0LC0RF_1LD1LC_1RA0LA_1RF0LD_---0RA") c0.
Proof. solve_cert (RNGS_mod_QSym 0 10000 10000 1 0 0 1 2 1 24 1). Time Qed.

Lemma nonhalt621: ~halts (TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RA---_1LF0RD_0LB0LF") c0.
Proof. solve_cert (RNGS_mod_QSym 0 30000 30000 4 0 0 1 2 1 24 1). Time Qed.

Lemma nonhalt622: ~halts (TM_from_str "1RB0RE_1LC0RB_1RD0LD_1LA1RB_---0LF_0LE1LB") c0.
Proof. solve_cert (RNGS_mod_QSym 0 300000 300000 5 0 0 1 2 1 24 0). Time Qed.

Lemma nonhalt624: ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RE_0LA0RB_1LA0RF_---1LD") c0.
Proof. solve_cert (RNGS_mod_QSym 0 30000 30000 2 0 0 1 2 1 24 0). Time Qed.

Lemma nonhalt628: ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RE_0LA1LB_1RC0LF_---0RD") c0.
Proof. solve_cert (RNGS_mod_QSym 0 30000 30000 2 0 0 1 2 1 24 0). Time Qed.

Lemma nonhalt629: ~halts (TM_from_str "1RB0RF_1RC0RB_0RD0LC_1LE1RF_1LC---_1LE1RA") c0.
Proof. solve_cert (RNGS_mod_QSym 0 100000 100000 2 0 0 1 2 1 24 1). Time Qed.

Lemma nonhalt630: ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1RE_1LB---_1LD1RF_1RA0RE") c0.
Proof. solve_cert (RNGS_mod_QSym 0 100000 100000 2 0 0 1 2 1 24 1). Time Qed.

Lemma nonhalt632: ~halts (TM_from_str "1RB1RC_1LB0RC_1RA0LD_1LC0LE_1LF1LA_---1LD") c0.
Proof. solve_cert (RNGS_mod_QSym 0 1000000 1000000 3 0 0 1 4 1 24 1). Time Qed.

Lemma nonhalt633: ~halts (TM_from_str "1RB0LA_1RC0RF_1LD1RE_0LD1LA_0RE0RC_0RD---") c0.
Proof. solve_cert (RNGS_mod_QSym 0 3000000 3000000 2 0 0 1 2 1 24 1). Time Qed.

Lemma nonhalt634: ~halts (TM_from_str "1RB0RA_0RC0RA_0LD1RD_1LD0LE_1LF---_1LA0LC") c0.
Proof. solve_cert (RNGS_mod_QSym 0 3000000 3000000 2 0 0 1 3 1 24 0). Time Qed.

Lemma nonhalt637: ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_1RF---_0RD0RD") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 100000 100000 0 0 0 1 3 6 24 2). Time Qed.

Lemma nonhalt641: ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_1LE0LF_1RA0LD_1LA0LD") c0.
Proof. solve_cert (RNGS_mod_QSym 1000001 100000 100000 0 0 0 1 2 8 24 0). Time Qed.

Lemma nonhalt643: ~halts (TM_from_str "1RB0RA_1LC0LC_1RD0LB_0RF1RE_0RD1RA_1RA---") c0.
Proof. solve_cert (CPS_LRU 100001 100000 100000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt644: ~halts (TM_from_str "1RB0RA_1LC0LC_1RD0LB_0RF1RE_0RD1RF_1RA---") c0.
Proof. solve_cert (CPS_LRU 100001 100000 100000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt645: ~halts (TM_from_str "1RB0RA_1LC0LC_1RD0LB_0RF1RE_0RD0RC_1RA---") c0.
Proof. solve_cert (CPS_LRU 100001 100000 100000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt646: ~halts (TM_from_str "1RB0RA_1LC0LC_1RD0LB_0RF1RE_0RD0RF_1RA---") c0.
Proof. solve_cert (CPS_LRU 100001 100000 100000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt647: ~halts (TM_from_str "1RB0RA_1LC0LC_1RD0LB_0RF1RE_0RD1RE_1RA---") c0.
Proof. solve_cert (CPS_LRU 100001 100000 100000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt648: ~halts (TM_from_str "1RB1LC_0LA1LF_1LD0LC_1RE0RE_1LB0RD_0LB---") c0.
Proof. solve_cert (CPS_LRU 100001 100000 100000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt649: ~halts (TM_from_str "1RB0RA_1LC0LC_1RD0LB_0RF1RE_0RD0RA_1RA---") c0.
Proof. solve_cert (CPS_LRU 100001 100000 100000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt650: ~halts (TM_from_str "1RB0RA_1LC0LC_1RD0LB_0RF1RE_0RD1LC_1RA---") c0.
Proof. solve_cert (CPS_LRU 100001 100000 100000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt651: ~halts (TM_from_str "1RB0RA_1LC0LC_1RD0LB_0RF1RE_0RD0LC_1RA---") c0.
Proof. solve_cert (CPS_LRU 100001 100000 100000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt652: ~halts (TM_from_str "1RB---_1RC0RB_1LD0LD_1RE0LC_0RA1RF_0RE---") c0.
Proof. solve_cert (CPS_LRU 100001 100000 100000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt653: ~halts (TM_from_str "1RB---_1RC0RB_1LD0LD_1RE0LC_0RA1RF_1LE0RE") c0.
Proof. solve_cert (CPS_LRU 100001 100000 100000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt654: ~halts (TM_from_str "1RB0RA_1LC0LC_1RD0LB_0RF1RE_0RD1RB_1RA---") c0.
Proof. solve_cert (CPS_LRU 100001 100000 100000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt655: ~halts (TM_from_str "1RB0RA_1LC0LC_1RD0LB_0RF1RE_0RD0LE_1RA---") c0.
Proof. solve_cert (CPS_LRU 100001 100000 100000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt656: ~halts (TM_from_str "1RB0RE_1LC0LB_1RF0LD_1RE1LB_1RA1RC_---0RA") c0.
Proof. solve_cert (NG_cr 0 100000 100000 6 8 [2]%nat 0 3). Time Qed.

Lemma nonhalt657: ~halts (TM_from_str "1RB1RD_1RC0RA_1LD0LC_1RF0LE_1RA1LC_---0RB") c0.
Proof. solve_cert (NG_cr 0 100000 100000 11 8 [2]%nat 0 3). Time Qed.

Lemma nonhalt658: ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RA0LB_0RF1RA_---0RB") c0.
Proof. solve_cert (NG_cr 0 100000 100000 3 8 [2;3;4]%nat 0 2). Time Qed.

Lemma nonhalt659: ~halts (TM_from_str "1RB0RA_1LC0RE_---0LD_1LA0LF_1LF1RA_1LD1LB") c0.
Proof. solve_cert (NG_cr 0 300000 300000 15 20 [2]%nat 1 3). Time Qed.

Lemma nonhalt660: ~halts (TM_from_str "1RB---_0RC0RE_1LD0RA_1LE0LC_1RF0LD_1RD0RE") c0.
Proof. solve_cert (NG_cr 0 300000 300000 3 30 [2]%nat 1 6). Time Qed.

Lemma nonhalt661: ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RB_1LB0LC_1LF---_0LA0LC") c0.
Proof. solve_cert (NG_cr 0 300000 300000 3 30 [2]%nat 1 6). Time Qed.

Lemma nonhalt662: ~halts (TM_from_str "1RB0RD_1LC0RA_1LA0LB_1RA0LE_1LF---_0LD0LB") c0.
Proof. solve_cert (NG_cr 0 300000 300000 3 30 [2]%nat 1 6). Time Qed.

Lemma nonhalt663: ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LE_0RF1RB_1LA0RB_---1RD") c0.
Proof. solve_cert (NG_cr 0 3000000 3000000 2 30 [1]%nat 1 3). Time Qed.

Lemma nonhalt664: ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1RA_1LF0LA_1LC1LA_0RB---") c0.
Proof. solve_cert (NG_cr 0 3000000 3000000 16 60 [1]%nat 1 3). Time Qed.

Lemma nonhalt665: ~halts (TM_from_str "1RB0RA_1LC1RD_1LF0LD_1RA0LE_1LB1LD_0RA---") c0.
Proof. solve_cert (NG_cr 0 3000000 3000000 16 60 [1]%nat 1 3). Time Qed.

Lemma nonhalt666: ~halts (TM_from_str "1RB0RE_1RC0RE_1LD1LC_---0LE_1RA0LF_1LE0LC") c0.
Proof. solve_cert (CPS_LRU_BD 10001 100000 100000 4 3200 1 7). Time Qed.
