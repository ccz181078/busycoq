From BusyCoq Require Import CTL62.

Ltac solve_cert := Nsolve_cert.

Lemma nonhalt75740: ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RE_---0LB_1LA1LF_0LE1RC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 23 320 3 1 4 0). Time Qed.

Lemma nonhalt75741: ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1LF_---0LE_1RA1RB_1LE0LC") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 21 320 3 1 8 0). Time Qed.

Lemma nonhalt75742: ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_0RC1RE_1LD1RF_---0LB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 2 12 0). Time Qed.

Lemma nonhalt75750: ~halts (TM_from_str "1RB0LB_0LC0RE_1LA1RD_1LA---_1RF1RC_1RB0RF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 17 320 3 2 12 0). Time Qed.

Lemma nonhalt75769: ~halts (TM_from_str "1RB1RC_1LC1RB_1LD0RA_1LE0LB_0LA1LF_0LC---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 1 320 3 2 8 0). Time Qed.

Lemma nonhalt75799: ~halts (TM_from_str "1RB---_1LC1RB_1LE0RD_1LA1RC_1LF0LB_0LD0RC") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 1 320 3 2 8 0). Time Qed.

Lemma nonhalt75807: ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_1LD0RB_0LA---_1LF0LD") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 1 320 3 2 8 0). Time Qed.

Lemma nonhalt75819: ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RD_0RE0LE_1LA0RF_0LA---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 1 320 3 2 8 0). Time Qed.

Lemma nonhalt75836: ~halts (TM_from_str "1RB1LE_0RC1RA_1RD1RF_1LB0RA_1LD0LE_---0RB") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 20 320 3 2 4 0). Time Qed.

Lemma nonhalt75837: ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RF_0LE0RD_1LB0LE_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 21 320 3 1 6 0). Time Qed.

Lemma nonhalt75841: ~halts (TM_from_str "1RB1RC_1LC1LB_1RD0LB_---1LE_0RE1RF_0RA1RE") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 3 320 3 2 2 0). Time Qed.

Lemma nonhalt75847: ~halts (TM_from_str "1RB0LF_0LC0LB_1RC0RD_1RE---_1LA0RA_0LE1RF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 10 320 3 2 6 0). Time Qed.

Lemma nonhalt75849: ~halts (TM_from_str "1RB---_0RC1RF_1LD0RD_0LE1RD_0RA0LC_1RA1RE") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 3 320 3 2 4 0). Time Qed.

Lemma nonhalt75850: ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_1LB0LF_1RD1RF_0RA0RF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 20 320 3 2 4 0). Time Qed.

Lemma nonhalt75854: ~halts (TM_from_str "1RB0RE_1LC0RB_0LD0LB_1RE1RB_1RF1RB_---1RA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 22 320 3 1 6 0). Time Qed.

Lemma nonhalt75857: ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LE_1RA0RE_0LB0LE_0RD---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 20 320 3 2 4 0). Time Qed.

Lemma nonhalt75860: ~halts (TM_from_str "1RB0LE_0LC1RE_1LD1RC_---1LA_0RF1RE_1LB0RA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 7 320 3 1 12 0). Time Qed.

Lemma nonhalt75861: ~halts (TM_from_str "1RB1RE_0LC0RC_1RA1RD_1LE---_1RA0LF_1LA1LB") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 320 3 1 12 0). Time Qed.

Lemma nonhalt75862: ~halts (TM_from_str "1RB---_1LC0LE_1RD0LD_0LE0RF_1LB1LC_1RC0RA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 19 320 3 1 8 0). Time Qed.

Lemma nonhalt75868: ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE---_1LA0RF_0RB0RB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 3 320 3 2 4 0). Time Qed.

Lemma nonhalt75869: ~halts (TM_from_str "1RB1RC_1RC0RB_0LD0RA_1LE1RD_1LF0LC_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 22 320 3 1 6 0). Time Qed.

Lemma nonhalt75870: ~halts (TM_from_str "1RB1LC_1LC0LB_0LE1LD_1RB---_1LF0RF_1RE0RA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 17 320 3 2 12 0). Time Qed.

Lemma nonhalt75877: ~halts (TM_from_str "1RB0RD_1LC0RB_0LD1LD_0LE0LF_0RA1LB_1RE---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 320 3 2 8 0). Time Qed.

Lemma nonhalt75880: ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1RC_1LE0LB_1RF---_1RA1RB") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 21 320 3 1 6 0). Time Qed.

Lemma nonhalt75882: ~halts (TM_from_str "1RB0LB_1LC0LE_0LA1RD_1LB0RE_1LF0RA_0LD---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 17 320 3 2 12 0). Time Qed.

Lemma nonhalt75884: ~halts (TM_from_str "1RB1RE_0LC0LD_1LE1LD_0LE1LB_1RA1LF_---0RA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 18 320 3 1 8 0). Time Qed.

Lemma nonhalt75902: ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LD_1RA0RE_1RF0LB_---0RB") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 15 320 3 2 16 0). Time Qed.

Lemma nonhalt75910: ~halts (TM_from_str "1RB0RC_1RC1RD_1LD0RA_0LF0LE_---1LC_1LB1RA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 320 3 1 6 0). Time Qed.

Lemma nonhalt75911: ~halts (TM_from_str "1RB---_0RC0LD_1LB1RD_0LE0RA_0LF1RC_1RA0LE") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 15 320 3 1 8 0). Time Qed.

Lemma nonhalt75913: ~halts (TM_from_str "1RB0RF_1LC0LE_1RD0LB_0RB1RA_1LB0RA_0RD---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 320 3 2 8 0). Time Qed.

Lemma nonhalt75922: ~halts (TM_from_str "1RB0RD_1LC0LC_1RE1LD_0LB0LF_0RA0RC_0LE---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt75924: ~halts (TM_from_str "1RB0LB_1LC0LC_0RD1RC_1LE1RE_1LF0RA_---0LA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 21 320 3 2 8 0). Time Qed.

Lemma nonhalt75925: ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE---_0RE0LB_1LA1RE") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt75928: ~halts (TM_from_str "1RB1LB_0LC0RE_1LE0LD_1LC---_1RF0LE_1LA0RF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 3 320 3 2 4 0). Time Qed.

Lemma nonhalt75933: ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1RC_0LE0LB_0RA---_1RA1RC") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt75935: ~halts (TM_from_str "1RB1LD_1RC0LB_0LA---_0LE1LA_1LF0RF_1RE0RA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 23 320 3 2 6 0). Time Qed.

Lemma nonhalt75938: ~halts (TM_from_str "1RB0RA_0RC1RE_1LD1RF_0RE1LC_---1RC_1RA0LF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 14 320 3 1 4 0). Time Qed.

Lemma nonhalt75942: ~halts (TM_from_str "1RB0LF_1LC0RB_1RD1LB_1RE1RC_1LF---_1RD0LA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 20 320 3 2 4 0). Time Qed.

Lemma nonhalt75949: ~halts (TM_from_str "1RB1RC_1RC0RA_1LD0RD_0RA0LE_1LC0LF_1LB---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 320 3 1 3 0). Time Qed.

Lemma nonhalt75955: ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1RC_1LE0LB_0RF---_1RA1RB") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt75957: ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LF_0RB---_1RA0RC_0LC1LF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt75962: ~halts (TM_from_str "1RB0RD_1RC1RE_0RD1RF_0LE0RA_1LF---_1RA0LF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt75966: ~halts (TM_from_str "1RB0LC_1LA1LE_1LD---_1LB0RF_0LD1RD_0RE1RB") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 320 3 2 8 0). Time Qed.

Lemma nonhalt75968: ~halts (TM_from_str "1RB0RD_0LC1RE_1LF1RD_1LB1RF_---0RC_0LA0RA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 320 3 1 3 0). Time Qed.

Lemma nonhalt75976: ~halts (TM_from_str "1RB1LC_0RC1RD_1LD0LF_1LE0RB_1LA0LD_1LC---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 15 320 3 2 16 0). Time Qed.

Lemma nonhalt75984: ~halts (TM_from_str "1RB---_1RC1RD_1RD0RC_0LE0RB_1LF1RE_1LA0LD") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt75991: ~halts (TM_from_str "1RB1RD_1RC0RB_0LD0RA_1LF1RE_1LF---_1RC0LC") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt75993: ~halts (TM_from_str "1RB---_1RC0RB_0LD0RF_1LE1RD_0LA0LC_1RB1RD") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt75995: ~halts (TM_from_str "1RB1RD_0LC1LB_1LD1LC_1RE0LB_---0RF_1RA0RC") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt76000: ~halts (TM_from_str "1RB---_0LC0RE_0LF1LD_1RB1LB_1RD0RD_1LD0LA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 320 3 2 8 0). Time Qed.

Lemma nonhalt76003: ~halts (TM_from_str "1RB0RC_1LC1LF_1RD0LB_---0RE_1RB1RA_1LC0LA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 320 3 1 3 0). Time Qed.

Lemma nonhalt76004: ~halts (TM_from_str "1RB1RD_1RC0RB_0LD0RA_1LF1RE_1LF---_0LA0LC") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt76005: ~halts (TM_from_str "1RB1LE_0LC0RA_1RD1LC_1RE1RA_0RF0LA_---0RB") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt76007: ~halts (TM_from_str "1RB---_1RC0RB_0LD0RF_1LE1RD_0LA0LC_1RB1RC") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt76010: ~halts (TM_from_str "1RB0LD_1RC0RA_0LA0RE_1LA1RE_1LF---_0RB0LB") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt76014: ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LD_0LF0RE_0RD1RE_0LA---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt76023: ~halts (TM_from_str "1RB0RD_1RC0LD_1LB1RA_0RF0LE_0LD1LE_0RC---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt76031: ~halts (TM_from_str "1RB1RD_1RC0RB_0LD0RA_1LE1RD_0LF0LC_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt76033: ~halts (TM_from_str "1RB0RB_1LC1RE_0LD0LB_1LA0LE_0RA0RF_0RC---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt76036: ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_1RB0LE_1LF1LE_0LD0RF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 320 3 1 8 0). Time Qed.

Lemma nonhalt76040: ~halts (TM_from_str "1RB1LD_0RC0LF_1RD0RC_1LE0LB_0LA0LE_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 24 320 3 1 8 0). Time Qed.

Lemma nonhalt76044: ~halts (TM_from_str "1RB0RA_1LC1RA_0LA0LD_1LE0LB_0RB0LF_---0LA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 12 320 3 2 8 0). Time Qed.

Lemma nonhalt76045: ~halts (TM_from_str "1RB1RF_1RC---_0RD1RA_1LE0RE_0LF1RE_0RB0LD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 3 320 3 2 4 0). Time Qed.

Lemma nonhalt76047: ~halts (TM_from_str "1RB0RE_0RC---_1LD0LC_1RA0LE_1RF0RD_1LC1RE") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76048: ~halts (TM_from_str "1RB0RB_1RC1RE_1LD1RC_0RB0LC_1RF0RA_---1RA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 320 3 2 8 0). Time Qed.

Lemma nonhalt76049: ~halts (TM_from_str "1RB0RA_0LC0RE_1LD1RC_0LE0LB_1RA1RF_1RD---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 20 320 3 1 8 0). Time Qed.

Lemma nonhalt76052: ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE---_1LF0LE_1RB0LE") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 320 3 1 3 0). Time Qed.

Lemma nonhalt76069: ~halts (TM_from_str "1RB0LA_0RC0RB_1RD1LD_0RE0LD_1LF1RA_1LE---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 3 320 3 2 4 0). Time Qed.

Lemma nonhalt76089: ~halts (TM_from_str "1RB1RC_0RC0LC_1RD1RE_1LE0RF_0LB1LD_---0RA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 320 3 1 3 0). Time Qed.

Lemma nonhalt76091: ~halts (TM_from_str "1RB1LB_1LC0RE_1RD1LC_1LA0LD_1RF0RE_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 320 3 1 3 0). Time Qed.

Lemma nonhalt76093: ~halts (TM_from_str "1RB---_1RC0LF_1RD0RB_0RE0LC_1RF0RA_1LB0LF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 320 3 1 3 0). Time Qed.

Lemma nonhalt76094: ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_0LE---_1LC1RF_1LA1LE") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 320 3 1 3 0). Time Qed.

Lemma nonhalt76103: ~halts (TM_from_str "1RB1LF_1RC1RE_0RD1RF_0LE0RA_1LF---_1RA0LF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 20 320 3 2 4 0). Time Qed.

Lemma nonhalt76105: ~halts (TM_from_str "1RB1LC_0LA0RB_1RD1LE_1LA0RD_1RF0LC_---1RE") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 320 3 2 8 0). Time Qed.

Lemma nonhalt76106: ~halts (TM_from_str "1RB0LA_0RC---_0RD0RF_1LE1RE_0LE1LF_0LA1RA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 320 3 1 3 0). Time Qed.

Lemma nonhalt76109: ~halts (TM_from_str "1RB1RA_1LC0RF_1RD0LB_---1RE_0RA1LB_1LB0RC") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 320 3 1 6 0). Time Qed.

Lemma nonhalt76110: ~halts (TM_from_str "1RB0LC_1LC0RB_0LD0LB_1RA1LE_1RF1LA_---1RE") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 320 3 2 16 0). Time Qed.

Lemma nonhalt76113: ~halts (TM_from_str "1RB0LC_0RC0RC_1LD0RE_1LE---_1RA1LF_1LA0LF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 320 3 1 3 0). Time Qed.

Lemma nonhalt76117: ~halts (TM_from_str "1RB0RA_0RC0RA_1RD0RF_1LE1RF_0LA0LD_0RE---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 320 3 1 3 0). Time Qed.

Lemma nonhalt76122: ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0RD_1LA0LD_0RF---_1RA1RF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 320 3 1 3 0). Time Qed.

Lemma nonhalt76126: ~halts (TM_from_str "1RB0LA_1RC0RD_0LB1RE_1LD0LA_---1RF_0RB0RF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 3 320 3 2 4 0). Time Qed.

Lemma nonhalt76131: ~halts (TM_from_str "1RB0RA_0LC0RF_1LE1RD_1LE---_0LF0LB_1RA0RC") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 8 320 3 1 8 0). Time Qed.

Lemma nonhalt76135: ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE0RF_1LA0LE_0LC---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 320 3 1 3 0). Time Qed.

Lemma nonhalt76154: ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_0LC0LD_1RF0RD_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 2 12 0). Time Qed.

Lemma nonhalt76173: ~halts (TM_from_str "1RB1LC_0LC1LB_1RD0LB_1LA0RE_---0RF_0RD0RB") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 320 3 2 8 0). Time Qed.

Lemma nonhalt76178: ~halts (TM_from_str "1RB0RC_1LA0LD_1RF1LB_1RE1LD_1LB0RA_---0RE") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 320 3 2 8 0). Time Qed.

Lemma nonhalt76179: ~halts (TM_from_str "1RB---_1LC1RF_1LE0RD_1RA0LB_0LD0LD_1RC0RF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 320 3 1 3 0). Time Qed.

Lemma nonhalt76183: ~halts (TM_from_str "1RB1LF_0RC---_1RD0RC_1LE0RC_0LA0LE_1LE0LB") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 320 3 1 3 0). Time Qed.

Lemma nonhalt76192: ~halts (TM_from_str "1RB0RF_1RC0LB_0RD0RE_1LD1LB_---1RA_1RD1RB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 21 320 3 2 4 0). Time Qed.

Lemma nonhalt76195: ~halts (TM_from_str "1RB0LE_0RC0RE_0LD1LF_1LA1LB_1RA0LC_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 18 320 3 1 8 0). Time Qed.

Lemma nonhalt76198: ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0LC1RA_0RA0RF_0RD---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 20 320 3 2 6 0). Time Qed.

Lemma nonhalt76199: ~halts (TM_from_str "1RB0RF_0LB1LC_1RD0LA_1LB0RE_0RF---_1RA0RD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 20 320 3 2 6 0). Time Qed.

Lemma nonhalt76207: ~halts (TM_from_str "1RB0RD_1RC0RB_0LD0RA_1LF1RE_1LF---_0LA0LC") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 320 3 2 8 0). Time Qed.

Lemma nonhalt76209: ~halts (TM_from_str "1RB0LC_0RC1RD_1LA0LE_1RC0RF_1LC0RD_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 320 3 2 8 0). Time Qed.

Lemma nonhalt76213: ~halts (TM_from_str "1RB1LA_1RC0RC_1RD0RD_1LE0LA_0LF1LD_---0LB") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 320 3 2 8 0). Time Qed.

Lemma nonhalt76216: ~halts (TM_from_str "1RB1RD_1LC1RB_0RA0LB_1RE0RF_---1RF_1RA0RA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 320 3 2 8 0). Time Qed.

Lemma nonhalt76222: ~halts (TM_from_str "1RB0RE_1LC0RA_0LA1LD_1LA0LF_1RA0LD_0LC---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 320 3 2 8 0). Time Qed.

Lemma nonhalt76234: ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0RF_1LB0RB_1LA0LD_0RC---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 320 3 2 8 0). Time Qed.

Lemma nonhalt76239: ~halts (TM_from_str "1RB0LC_1LA0RD_1LD---_1LE0RA_0LF0LF_1LB0RC") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 21 320 3 2 8 0). Time Qed.

Lemma nonhalt76241: ~halts (TM_from_str "1RB1RF_1LC---_1RA0LD_1RE0LC_1LF0RE_1RA1LE") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 16 320 3 1 8 0). Time Qed.

Lemma nonhalt76252: ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LB_1LC1RB_1LC0LF_0LC---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 320 3 2 6 0). Time Qed.

Lemma nonhalt76264: ~halts (TM_from_str "1RB0RA_1LC0RE_0LD0LB_0LE1LD_1RA0LF_0LC---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 4 320 3 2 8 0). Time Qed.

Lemma nonhalt76267: ~halts (TM_from_str "1RB0LB_1LC1LB_1RE1LD_1LA1RD_---0RF_1RE0RD") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 4 320 3 2 8 0). Time Qed.

Lemma nonhalt76268: ~halts (TM_from_str "1RB1RC_1LC1LE_1RE0LD_1LB0LF_1LB0RA_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 320 3 1 12 0). Time Qed.

Lemma nonhalt76269: ~halts (TM_from_str "1RB0RE_1RC0LD_1RD0LA_1LB0LB_1RF---_0RA1RF") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 15 320 3 2 16 0). Time Qed.

Lemma nonhalt76271: ~halts (TM_from_str "1RB1RD_1LC1LB_0RA0LB_0RE0LE_---0RF_1RA0LF") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 8 320 3 1 8 0). Time Qed.

Lemma nonhalt76276: ~halts (TM_from_str "1RB1RD_1LC0LF_1LD0LB_1RA0RE_0RC0RA_---1LE") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 4 320 3 2 8 0). Time Qed.

Lemma nonhalt76277: ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_1LE1RA_---0LF_1LE0LA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 4 320 3 2 8 0). Time Qed.

Lemma nonhalt76278: ~halts (TM_from_str "1RB1LB_0RC0RB_1RD1LD_1LE---_0LF0LE_1RF1RA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 14 320 3 2 3 0). Time Qed.

Lemma nonhalt76281: ~halts (TM_from_str "1RB0LC_1LA1RB_0LD1LC_1RE1LF_0RE0RB_---1RE") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 4 320 3 2 8 0). Time Qed.

Lemma nonhalt76282: ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LB_1LE0LF_1RA0LD_0LC---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 4 320 3 2 8 0). Time Qed.

Lemma nonhalt76287: ~halts (TM_from_str "1RB0LB_1RC1LC_1LD0RC_1LE1RB_0LA1LF_---1LD") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 20 320 3 1 8 0). Time Qed.

Lemma nonhalt76296: ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RA_1LE---_0LF1LA_0LA1LF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 20 320 3 2 4 0). Time Qed.

Lemma nonhalt76302: ~halts (TM_from_str "1RB0RC_1LA---_1RE1LD_0LC1LF_1RA0RE_1LC0LF") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76304: ~halts (TM_from_str "1RB0LB_0RC0RE_1LD0RA_0LA1LC_1RC1RF_---0LB") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 20 320 3 1 8 0). Time Qed.

Lemma nonhalt76305: ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1RD_0LA---_1RF0LE_0RA0RF") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76308: ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0RB_1LB1RA_1RF0LF_0LC---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 10 320 3 1 4 0). Time Qed.

Lemma nonhalt76312: ~halts (TM_from_str "1RB0LE_1RC1LC_1RD0LF_1LA0RB_---0LD_1RF0RD") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76314: ~halts (TM_from_str "1RB1LF_1RC1RA_1LC0RD_---0RE_0RC1LF_1RA0LF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 10 320 3 1 4 0). Time Qed.

Lemma nonhalt76316: ~halts (TM_from_str "1RB1LF_1LC0LB_0LD1LA_1LE0RE_1RD0RA_0LD---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76317: ~halts (TM_from_str "1RB0LC_0RC1RD_1LD0RB_1LE0RB_1LA0LF_1LC---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76318: ~halts (TM_from_str "1RB1LE_0LC0RF_---1RD_1LA1LB_1LA0LD_1RE1RF") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76321: ~halts (TM_from_str "1RB0RE_0RC1RF_1LD---_0LE1LF_0LF1LE_1RA0LD") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 20 320 3 2 4 0). Time Qed.

Lemma nonhalt76324: ~halts (TM_from_str "1RB0RF_1LC1RA_---1LD_0LE1LC_1LF0LA_1RB1RB") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76335: ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RA_1RC---_1RD0LF_0LA1RD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 4 320 3 2 4 0). Time Qed.

Lemma nonhalt76336: ~halts (TM_from_str "1RB1RC_0LC0RF_1RD0LB_1LE0RA_1LC0LE_0RD---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 20 320 3 1 8 0). Time Qed.

Lemma nonhalt76338: ~halts (TM_from_str "1RB0LE_1RC---_1LD0RD_1RF0LA_0LD1RB_0RC1RB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 4 320 3 2 4 0). Time Qed.

Lemma nonhalt76344: ~halts (TM_from_str "1RB0RA_1RC1LE_1LD1LA_0LA1LE_0LC1LF_0LE---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 4 320 3 2 4 0). Time Qed.

Lemma nonhalt76348: ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1RA0LF_0RB1RA_0LC1RA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 4 320 3 2 4 0). Time Qed.

Lemma nonhalt76349: ~halts (TM_from_str "1RB1LB_0LC0RE_1LE1LD_1LC---_1LF0RA_1RB0RB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 4 320 3 2 4 0). Time Qed.

Lemma nonhalt76355: ~halts (TM_from_str "1RB0LA_1LC0RF_1LE0LD_1LC---_0RE1LA_0LA0RB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 4 320 3 2 4 0). Time Qed.

Lemma nonhalt76360: ~halts (TM_from_str "1RB0LA_1RC0RE_1LD1RE_1LD1LA_0RF0RD_1RB---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 4 320 3 2 4 0). Time Qed.

Lemma nonhalt76367: ~halts (TM_from_str "1RB1RE_0RC0LF_1LD0RA_0LA1LB_1RB---_1LE1LD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 4 320 3 2 4 0). Time Qed.

Lemma nonhalt76368: ~halts (TM_from_str "1RB0LC_0RC1RD_1LD1LE_0LA0RF_1LD---_1RE1RB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 4 320 3 2 4 0). Time Qed.

Lemma nonhalt76380: ~halts (TM_from_str "1RB---_1LC0LA_1LE1RD_0RE0RC_1LF0RD_0LA0LB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 4 320 3 2 4 0). Time Qed.

Lemma nonhalt76404: ~halts (TM_from_str "1RB0LB_1LC0RE_0LA1LD_1LA---_1LD0RF_0RB1LD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 4 320 3 2 4 0). Time Qed.

Lemma nonhalt76412: ~halts (TM_from_str "1RB0LA_1RC0RF_1LD1RE_1LD1LA_---0RD_0RA0RD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 4 320 3 2 4 0). Time Qed.

Lemma nonhalt76435: ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_1LE1LC_0RC0LF_0LA---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 20 320 3 1 8 0). Time Qed.

Lemma nonhalt76444: ~halts (TM_from_str "1RB0LC_1LC0RB_0LD0LB_0RA1LE_1LA0LF_1RD---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76452: ~halts (TM_from_str "1RB0RA_1LC0LB_1RE0LD_1LE1LF_1LA0RC_0RE---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76463: ~halts (TM_from_str "1RB0LA_0RC0RA_0LD1RE_1LA0RB_1RD0RF_1LC---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76465: ~halts (TM_from_str "1RB1RC_1LA0RF_0RD1LD_1RA0LE_0LC1LA_1RD---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76467: ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0RD_0RE0LE_1LA1RC_1RE---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76468: ~halts (TM_from_str "1RB0RA_1LC0RD_1LF0LD_1LE0LB_1RA1LD_0LA---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76469: ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LF_0RD0LB_1RB1RA_0LD---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 14 320 3 2 12 0). Time Qed.

Lemma nonhalt76481: ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_1LA0RF_1RE1RA_1RD---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76494: ~halts (TM_from_str "1RB0LD_0LC0RB_1RE1RD_1LA0LB_0RF---_1RA0RE") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76495: ~halts (TM_from_str "1RB0RF_1LC0LF_0LE0LD_0RE0LB_1RF---_1RA0RC") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76497: ~halts (TM_from_str "1RB1RC_1LC0LF_0RA1LD_1LB0LE_1RA---_0LC0RC") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76498: ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RA_0LA0LE_---1LC_1LB0LB") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76503: ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_1LE---_0LA1LB_1LE0LC") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76504: ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0LE_0LA---_1RF1LC_1RB0RB") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76507: ~halts (TM_from_str "1RB1LF_1LC0RA_1LA0LD_1LE1RA_0LB0LE_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76511: ~halts (TM_from_str "1RB0LD_1RC0RF_1RD1LD_1LE1LC_1LA1RE_---0RA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76513: ~halts (TM_from_str "1RB1RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_0LB---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76515: ~halts (TM_from_str "1RB0RD_1RC0RA_1LD0LA_0LF0LE_0RF0LC_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 18 320 3 1 6 0). Time Qed.

Lemma nonhalt76516: ~halts (TM_from_str "1RB---_0LC0RD_0LF0LD_0RE0LB_1LB0RA_1RF0RA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 16 320 3 2 12 0). Time Qed.

Lemma nonhalt76518: ~halts (TM_from_str "1RB1RE_0LC1LB_1RE0LD_0RE1RF_1LA0RD_---0RA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 12 320 3 2 8 0). Time Qed.

Lemma nonhalt76520: ~halts (TM_from_str "1RB0LE_1LC0RE_1LA0LD_1RA0LC_1RA1RF_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 12 320 3 2 8 0). Time Qed.

Lemma nonhalt76524: ~halts (TM_from_str "1RB0LA_0RC0RF_0LD1RE_1LA0RB_1RB1RD_0RE---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 12 320 3 2 8 0). Time Qed.

Lemma nonhalt76526: ~halts (TM_from_str "1RB---_0RC1RB_1LD1RC_1LE0LE_0LF0LC_1RA0RF") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 12 320 3 2 8 0). Time Qed.

Lemma nonhalt76532: ~halts (TM_from_str "1RB1RD_1LC0RC_1RE0LD_0LC0RF_0RB1RA_0LB---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 2 12 0). Time Qed.

Lemma nonhalt76534: ~halts (TM_from_str "1RB---_0RC0LE_1RD0LC_1LB0RF_1LC1LF_0LA0RB") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 8 320 3 2 12 0). Time Qed.

Lemma nonhalt76536: ~halts (TM_from_str "1RB0LC_0LC0RD_1RD1LD_1RE0LA_0RA1RF_1LD---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 8 320 3 2 12 0). Time Qed.

Lemma nonhalt76539: ~halts (TM_from_str "1RB1RE_1LC1LF_1RD0LB_---1RE_0RA0RF_1LC0RC") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 16 320 3 1 8 0). Time Qed.

Lemma nonhalt76543: ~halts (TM_from_str "1RB0LB_1LC1RF_---0LD_0LE0RA_1LA1LE_0LD1RB") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 24 320 3 2 8 0). Time Qed.

Lemma nonhalt76554: ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_1LD---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 2 4 0). Time Qed.

Lemma nonhalt76558: ~halts (TM_from_str "1RB0LF_1LC1RF_---1LD_1LE0LA_0RA0LC_1RE1LD") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 24 320 3 2 8 0). Time Qed.

Lemma nonhalt76563: ~halts (TM_from_str "1RB1LF_0LC0LE_1LA0RD_0RE---_1LB1RA_1LC0RB") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 8 320 3 1 8 0). Time Qed.

Lemma nonhalt76570: ~halts (TM_from_str "1RB0LC_0RC1RF_1RD0LE_0LE0RA_1RA1LA_1LA---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 8 320 3 2 12 0). Time Qed.

Lemma nonhalt76576: ~halts (TM_from_str "1RB0RF_0LC0RD_1LD1LC_0RE0LC_---1RA_0RC1RF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 2 4 0). Time Qed.

Lemma nonhalt76586: ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RA_1LA1LB_1LC0LF_---0LD") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 8 320 3 2 12 0). Time Qed.

Lemma nonhalt76599: ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0LF_---1LE_0LC1RA_0LC0RA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 4 320 3 2 3 0). Time Qed.

Lemma nonhalt76603: ~halts (TM_from_str "1RB1RE_0LC0LC_1LD1LC_1RA0RF_---1RF_0RD1LA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 4 320 3 2 3 0). Time Qed.

Lemma nonhalt76606: ~halts (TM_from_str "1RB0RF_1RC1RE_0LD0LD_1LA1LD_---1RF_0RA1LB") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 4 320 3 2 3 0). Time Qed.

Lemma nonhalt76620: ~halts (TM_from_str "1RB0LD_1LC0RE_1LA1LD_0LB0RF_1LB1RC_---0RB") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 24 320 3 1 8 0). Time Qed.

Lemma nonhalt76621: ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LD_1LB1RE_0RE0RA_1LB---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 21 320 3 2 8 0). Time Qed.

Lemma nonhalt76623: ~halts (TM_from_str "1RB0RE_0RC---_1LD0LC_1RA1LE_1LC0RF_1RD1RE") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 18 320 3 1 8 0). Time Qed.

Lemma nonhalt76624: ~halts (TM_from_str "1RB---_1RC0LE_1RD0RE_1LB1RA_1RB1LF_0LF0LD") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 21 320 3 2 8 0). Time Qed.

Lemma nonhalt76627: ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LB_0RE0RE_1RA0LF_1RC---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 21 320 3 2 8 0). Time Qed.

Lemma nonhalt76634: ~halts (TM_from_str "1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 2 4 0). Time Qed.

Lemma nonhalt76635: ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RD_1LB0RA_0RB0LB_0LA---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 21 320 3 2 8 0). Time Qed.

Lemma nonhalt76637: ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RD_1LC1LE_0LC---_1LC0RB") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 12 320 3 2 8 0). Time Qed.

Lemma nonhalt76640: ~halts (TM_from_str "1RB0LB_1RC0RE_1LD0RB_1LB0LC_1RA0LF_0LE---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 13 320 3 2 4 0). Time Qed.

Lemma nonhalt76642: ~halts (TM_from_str "1RB---_1RC0RB_1LD1LB_1RE0LD_0RF0RA_0LC1RD") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 14 320 3 2 16 0). Time Qed.

Lemma nonhalt76643: ~halts (TM_from_str "1RB1LD_1RC1LB_0LB0RD_1LE0RC_1LF---_1LC0LA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 14 320 3 2 16 0). Time Qed.

Lemma nonhalt76645: ~halts (TM_from_str "1RB0LC_1LC0RF_0LA1LD_0RE1LB_0RA1RD_---1RA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 2 8 0). Time Qed.

Lemma nonhalt76646: ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LB_0RA0LF_---0LE") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 2 8 0). Time Qed.

Lemma nonhalt76651: ~halts (TM_from_str "1RB1RF_0RC1RE_1LD0RA_1LD1LA_---1RF_1RA0LF") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 21 320 3 2 8 0). Time Qed.

Lemma nonhalt76653: ~halts (TM_from_str "1RB0LD_0RC0RD_1LA1LF_1LE0RB_1LA0LC_0LB---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 4 320 3 2 8 0). Time Qed.

Lemma nonhalt76656: ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1RC1LA_0RC0LF_---0LC") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 24 320 3 1 8 0). Time Qed.

Lemma nonhalt76665: ~halts (TM_from_str "1RB0LE_1RC0RE_0RD---_1LA0LD_1RF0RA_1LD1RE") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 21 320 3 2 6 0). Time Qed.

Lemma nonhalt76666: ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RD_1LE1RE_1RA0LE_---0LD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 21 320 3 2 6 0). Time Qed.

Lemma nonhalt76670: ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0LF_1RE0LA_1LD0RF_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 21 320 3 2 8 0). Time Qed.

Lemma nonhalt76680: ~halts (TM_from_str "1RB1LB_1LC0RB_1LD0RB_0LE1LF_1RA0LA_---1LC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 21 320 3 2 6 0). Time Qed.

Lemma nonhalt76681: ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RB_0LE0RE_1LB0RF_1LD---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 4 320 3 1 16 0). Time Qed.

Lemma nonhalt76682: ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RF_---0LE_0LD0LF_1RA0LA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 21 320 3 2 6 0). Time Qed.

Lemma nonhalt76686: ~halts (TM_from_str "1RB1RE_1LC0RA_0RD0LD_1LE0LF_1LA0LB_0LC---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 14 320 3 2 8 0). Time Qed.

Lemma nonhalt76690: ~halts (TM_from_str "1RB1LC_1LC0RA_1RE0LD_1LC0LB_---1RF_1RD1RC") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 16 320 3 2 12 0). Time Qed.

Lemma nonhalt76695: ~halts (TM_from_str "1RB1LD_1LC1RE_---0RA_1LA0RF_1RD0RD_1RC0LD") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 15 320 3 2 4 0). Time Qed.
