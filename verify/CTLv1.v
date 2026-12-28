From BusyCoq Require Import CTL62.

Lemma nonhalt195: ~halts (TM_from_str "1RB0RA_1LC0LC_1RD0LB_0RF1RE_0RD1LE_1RA---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 24 3200 2 9 1 0). Time Qed.

Lemma nonhalt302: ~halts (TM_from_str "1RB0RF_1LC0RA_---0LD_1LE0RD_1RA0RC_1RA0LB") c0.
Proof. solve_cert (NG 0 100000 100000 8 1 8 0 true). Time Qed.

Lemma nonhalt360: ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LB_0LE0LB_1RA1LF_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 2 3200 0 12 0 0). Time Qed.

Lemma nonhalt584: ~halts (TM_from_str "1RB0RA_1RC---_1RD1RF_1LE0LD_1RA1LD_0RC1RF") c0.
Proof. solve_cert (NG 0 3000 3000 2 2 0 0 true). Time Qed.

Lemma nonhalt702: ~halts (TM_from_str "1RB---_1LC1LE_1LA0RD_1RB0RE_1LF1RD_0LB1LF") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 3200 2 2 4 0). Time Qed.

Lemma nonhalt723: ~halts (TM_from_str "1RB---_1LC1RC_1RA1LD_0LE0LD_1RE0RF_1LA0RF") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 0 2 2 0). Time Qed.

Lemma nonhalt799: ~halts (TM_from_str "1RB1RC_1LC---_1RA1LD_0LE0LD_1RE0RF_1LC0RF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 3200 2 2 2 0). Time Qed.

Lemma nonhalt949: ~halts (TM_from_str "1RB1LF_1LC0LE_---1LD_0LE1LA_1RA0RF_1RE0LB") c0.
Proof. solve_cert (NG 0 100000 100000 6 0 4 0 true). Time Qed.

Lemma nonhalt971: ~halts (TM_from_str "1RB1LE_0RC1RC_1LD---_0LE0LD_0RF1RA_1RF0RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 2 3 0). Time Qed.

Lemma nonhalt1004: ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LC_0RE1RF_1RA---") c0.
Proof. solve_cert (NG 0 3000 3000 2 2 0 0 true). Time Qed.

Lemma nonhalt1253: ~halts (TM_from_str "1RB1LC_0RC0RA_1LD1RE_0LA0RE_---1RF_0LB0RF") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt1637: ~halts (TM_from_str "1RB0RD_0LC0LB_1RC1RD_0RE0RA_0RF---_1LF1RB") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt1675: ~halts (TM_from_str "1RB0LA_0LC1RF_1LC1LD_1LE0LA_1LA---_0RC0RF") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt1809: ~halts (TM_from_str "1RB1RD_1RC1LD_1LB0RE_0RA1LC_---1RF_1RD0LD") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 3200 2 3 1 0). Time Qed.

Lemma nonhalt2486: ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LA_1LE---_0LC0RF_1RE0RE") c0.
Proof. solve_cert (NG 0 100000 100000 8 2 0 0 false). Time Qed.

Lemma nonhalt2504: ~halts (TM_from_str "1RB0LA_1LC---_0LD1LB_1RD0RE_0RF0RD_1LF0LA") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt2532: ~halts (TM_from_str "1RB0LA_1LC1RE_1LD1LC_1LA---_0RF0RE_1LF0LA") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt2639: ~halts (TM_from_str "1RB1LF_1RC0LC_1RD0LE_1LE0RF_---1LA_1RD0LA") c0.
Proof. solve_cert (NG 0 3000 3000 2 2 0 0 true). Time Qed.

Lemma nonhalt2900: ~halts (TM_from_str "1RB0LD_0LC1RF_1LC1LD_1LE0LA_1LA---_0RC0RF") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt2969: ~halts (TM_from_str "1RB0LA_1LC1RD_1LA1LB_---0RE_0RF0RD_1LF0LA") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt3020: ~halts (TM_from_str "1RB0RD_0LC0LB_1RC1RD_1RE0RA_1RF---_1LF1LB") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt3053: ~halts (TM_from_str "1RB0RA_0LC0LB_1RC1RD_0RE0RA_0RF---_1LF1RB") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt3388: ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1LD_1LC---_0RF0RE_1LF0LA") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt3543: ~halts (TM_from_str "1RB0LE_0RC0RA_0RD1LF_1LE0LD_1LA1LC_0RB---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 2 3200 0 8 0 0). Time Qed.

Lemma nonhalt3589: ~halts (TM_from_str "1RB0LA_1LC---_1RD1LD_1LB1RE_0RF0RE_1LF0LA") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt3663: ~halts (TM_from_str "1RB---_1LC0RE_1RA1LD_0LE0LD_1RE1RF_1RC1LB") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt3667: ~halts (TM_from_str "1RB1RA_1LC0RB_1LF1LD_1RA0LE_1LD1RE_0LD---") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 2 3200 2 14 0 0). Time Qed.

Lemma nonhalt3671: ~halts (TM_from_str "1RB0LC_1LC1LA_0LD0LB_1RE0RF_1RE0RA_1RD---") c0.
Proof. solve_cert (NG 0 3000 3000 2 2 0 0 true). Time Qed.

Lemma nonhalt3856: ~halts (TM_from_str "1RB1RF_1LC0LB_1RD1LB_1RE0RD_1RA---_0RA1RF") c0.
Proof. solve_cert (NG 0 3000 3000 2 2 0 0 true). Time Qed.

Lemma nonhalt4070: ~halts (TM_from_str "1RB1RF_1LC0RB_1RA1LD_0LE0LD_1RE0RB_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt4079: ~halts (TM_from_str "1RB1RF_1LB1LC_0LD0LC_1RD0RE_1LF0RE_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt4182: ~halts (TM_from_str "1RB0LA_1LC---_0LD1LB_1RD0RE_0RF0RE_1LF0LA") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt4396: ~halts (TM_from_str "1RB---_1LC0RB_1RF1LD_0LE0LD_1RE0RB_1RA1RF") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt4463: ~halts (TM_from_str "1RB0LD_1LC0RE_1RF1LD_1LA0LD_0RA1RC_---1RD") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 2 2 0 0). Time Qed.

Lemma nonhalt4522: ~halts (TM_from_str "1RB---_1LC0RE_0RA1LD_0LE0LD_1RE1RF_1RC1LB") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt4557: ~halts (TM_from_str "1RB0LA_1LC---_1LD1LB_1RD1RE_0RF0RE_1LF0LA") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt4621: ~halts (TM_from_str "1RB---_1LC1RD_1LA1LB_0RE0RD_1LE0LF_1RB0LF") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt4645: ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RE_1LA---_0LF0RF_1LC1RF") c0.
Proof. solve_cert (NG 0 100000 100000 2 0 12 1 true). Time Qed.

Lemma nonhalt4731: ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RD_1RF1LE_0LB0LE_---0RB") c0.
Proof. solve_cert (NG 0 30000 30000 3 0 2 0 true). Time Qed.

Lemma nonhalt4813: ~halts (TM_from_str "1RB---_1LB1LC_0LD0LC_1RD1RE_1RF1LF_1RA0RD") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt4912: ~halts (TM_from_str "1RB0LA_0RC1RD_0RD0RF_0LE1RA_1LA1RC_1LD---") c0.
Proof. solve_cert (NG 0 100000 100000 3 1 4 0 true). Time Qed.

Lemma nonhalt4936: ~halts (TM_from_str "1RB0RA_0LC0LB_1RC1RD_1RE0RA_1RF---_1LF1LB") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 3 0). Time Qed.

Lemma nonhalt5098: ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1RA_1LE0LD_1LA1LD_---1RA") c0.
Proof. solve_cert (NG 0 3000 3000 2 2 0 0 true). Time Qed.

Lemma nonhalt5279: ~halts (TM_from_str "1RB1LE_1RC0RB_1RD---_1RE1RF_1LA0LE_0RD1RF") c0.
Proof. solve_cert (NG 0 3000 3000 2 2 0 0 true). Time Qed.

Lemma nonhalt5542: ~halts (TM_from_str "1RB0LB_1RC0LD_1LD0RF_---1LE_1RA1LF_1RC0LE") c0.
Proof. solve_cert (NG 0 3000 3000 2 2 0 0 true). Time Qed.

Lemma nonhalt5745: ~halts (TM_from_str "1RB0RC_1LC0LB_1RE1LD_1LB0RF_---0RD_0RA1RF") c0.
Proof. solve_cert (NG 0 3000 3000 2 2 0 0 true). Time Qed.

Lemma nonhalt5780: ~halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_0LB1RB_1RC0RF_---0RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 10 3200 2 1 6 0). Time Qed.

Lemma nonhalt6190: ~halts (TM_from_str "1RB0RE_1LC0RA_1RD1RC_1LE1LB_---0LF_1LA1RD") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 1 3200 2 3 3 0). Time Qed.

Lemma nonhalt6194: ~halts (TM_from_str "1RB0RD_1LC1RF_1LD1LC_1RA0RE_---0LC_0RC1RB") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 1 3200 2 3 3 0). Time Qed.

Lemma nonhalt6383: ~halts (TM_from_str "1RB0RE_1LC1LE_1LA0LD_1LB---_1LF1RA_0LB1LF") c0.
Proof. solve_cert (NG 0 30000 30000 5 8 8 0 true). Time Qed.

Lemma nonhalt6474: ~halts (TM_from_str "1RB1LC_1LA0LF_1LD---_1LE0LE_1RF1RB_1LB0RE") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 7 3200 2 1 1 0). Time Qed.

Lemma nonhalt6562: ~halts (TM_from_str "1RB1RE_0RC0RB_0RD1RB_1LD0LE_1RF0LE_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 1 3200 2 3 2 0). Time Qed.

Lemma nonhalt6770: ~halts (TM_from_str "1RB0RA_1LC1RA_1RA1LD_0LE0LC_0LC0LF_---1LC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 0 2 2 0). Time Qed.

Lemma nonhalt6805: ~halts (TM_from_str "1RB0LE_0RC1RB_0RD0RF_1LD0LE_0LA1LE_---0RB") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 1 3200 2 3 2 0). Time Qed.

Lemma nonhalt6848: ~halts (TM_from_str "1RB0RD_1LC1LE_1RD0LB_0RA1RE_0RF0RD_---0LD") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 4 3200 0 2 2 0). Time Qed.

Lemma nonhalt7013: ~halts (TM_from_str "1RB---_1RC0RA_1LD0RB_0LE0LC_0LF0LC_1RB0RF") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 2 3200 1 2 0 0). Time Qed.

Lemma nonhalt7465: ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0RA_0RD0LE_1LB0LC_---0LA") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 14 3200 2 9 1 0). Time Qed.

Lemma nonhalt7592: ~halts (TM_from_str "1RB1RE_1LB0LC_0LD0RA_1RD1LA_---0RF_1RC1RB") c0.
Proof. solve_cert (NG 0 10000 10000 2 6 2 0 true). Time Qed.

Lemma nonhalt7700: ~halts (TM_from_str "1RB0LA_1LC0RC_---1LD_1RE1LF_1RA0RE_1LE1LE") c0.
Proof. solve_cert (NG 0 10000 10000 5 1 0 0 true). Time Qed.

Lemma nonhalt8140: ~halts (TM_from_str "1RB1LB_0LC0RD_1LA1LB_1RE0RF_---1LB_1LF0RA") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt8454: ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RB_0LE0LA_0LA0LF_---1LA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 0 2 2 0). Time Qed.

Lemma nonhalt8960: ~halts (TM_from_str "1RB1RF_0LC0RA_1LD0RC_0LE---_1LA0LF_0LB0RC") c0.
Proof. solve_cert (NG 0 100000 100000 6 0 2 0 true). Time Qed.

Lemma nonhalt9237: ~halts (TM_from_str "1RB0LA_0RC1RD_1LC1LA_0LF1RE_---0RF_0RB0RA") c0.
Proof. solve_cert (NG 0 30000 30000 5 1 4 0 true). Time Qed.

Lemma nonhalt9391: ~halts (TM_from_str "1RB0RA_1LC0LF_1RA1LD_1LE0LE_0LB---_0RD0RC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 0 2 2 0). Time Qed.

Lemma nonhalt9402: ~halts (TM_from_str "1RB1LD_1LC0RA_0RF1RA_0LD1LE_0LB0LA_---1RC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 0 2 2 0). Time Qed.

Lemma nonhalt9458: ~halts (TM_from_str "1RB1RF_1LC0LB_---1LD_1LE0RF_1RF0LE_0RA1RA") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt9566: ~halts (TM_from_str "1RB1LC_1LA0RF_1RD---_0RF0LE_1LD0LD_1LB0RB") c0.
Proof. solve_cert (NG 0 10000 10000 2 6 2 0 true). Time Qed.

Lemma nonhalt9599: ~halts (TM_from_str "1RB0LC_1RC0RA_1RD0RB_0LE0LD_---1LF_1LA0LF") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt9636: ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0LB_0RA0RF_0RA---") c0.
Proof. solve_cert (NG 0 30000 30000 14 12 6 0 true). Time Qed.

Lemma nonhalt9667: ~halts (TM_from_str "1RB0RA_1LC0RD_1LD0LB_1LE0LC_0RF0RE_---1RA") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt9684: ~halts (TM_from_str "1RB1LA_1LC0LB_0LA0RD_1RF1RE_0RD0RE_0RB---") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt9709: ~halts (TM_from_str "1RB0LE_0RC---_0RD1RF_1LE1RA_0LA1RC_0LA0RF") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt9718: ~halts (TM_from_str "1RB1LA_0LC1RD_1RA0LB_0RE1RF_1LC1RE_---1RC") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt9735: ~halts (TM_from_str "1RB1RA_1RC0LB_0RD0RA_1RE1RC_1LF1LB_---1LE") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt9747: ~halts (TM_from_str "1RB0RA_1RC0LB_1LD1RF_1LE0LD_0LA1LA_1LE---") c0.
Proof. solve_cert (NG 0 100000 100000 6 0 0 0 true). Time Qed.

Lemma nonhalt9865: ~halts (TM_from_str "1RB0RE_0LC1RD_1LA1LC_0RF0LA_1RA1LB_---0RA") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt9993: ~halts (TM_from_str "1RB0RE_1LC0RE_1LA1LD_0LC---_1LE0RF_0RE0LB") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt10019: ~halts (TM_from_str "1RB0LA_0RC1LA_1RD1LA_0RE1RF_1LE0RC_---1RA") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt10062: ~halts (TM_from_str "1RB1RC_0RC1RD_0LD0RA_1LE1RF_1RA0LE_0LE---") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt10075: ~halts (TM_from_str "1RB0LD_0RC0LF_1LB1RD_1LE0RD_1LC0LB_0LA---") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt10097: ~halts (TM_from_str "1RB0LE_1RC1LC_1LD0RA_---1LE_1LB1LF_0LA1LC") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt10202: ~halts (TM_from_str "1RB0RB_1LC1LE_1RE1LD_1LB1LC_0LC0RF_---0RA") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt10243: ~halts (TM_from_str "1RB0RF_0LC0LB_---1LD_1LE0LD_1RF0LA_1RA0RE") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt10291: ~halts (TM_from_str "1RB0LF_1LC1RD_0LA1LA_---1LE_1RA0RE_1LB0LA") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt10310: ~halts (TM_from_str "1RB1LC_1LA0RE_0RD1LB_1RA1RC_---1RF_1RC0LC") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt10491: ~halts (TM_from_str "1RB1RF_1LC0RC_1RD0LD_1LE0RA_0LB1LB_---1RB") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt10508: ~halts (TM_from_str "1RB0LE_0RC---_0RD0RA_1RE1LD_1LF0LA_1RC1LD") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 0 0 true). Time Qed.

Lemma nonhalt10519: ~halts (TM_from_str "1RB0LE_0RC0RD_1LD0RF_1RA0RA_1LA1LE_---1LE") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt10531: ~halts (TM_from_str "1RB1LE_1LC1RD_1LA1LA_0RB0LC_1RF1LF_---1LD") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt10544: ~halts (TM_from_str "1RB1RF_0RC0RA_1LC1RD_1RA0LE_0RA0LD_0RA---") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt10605: ~halts (TM_from_str "1RB---_1LC1RD_1RE0LD_1LC1RF_1LA0RE_0RB1RC") c0.
Proof. solve_cert (NG 0 30000 30000 3 0 24 1 true). Time Qed.

Lemma nonhalt10617: ~halts (TM_from_str "1RB1LD_1LC0RE_1LA0RA_0LB1LB_1RF1LE_---1RC") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt10640: ~halts (TM_from_str "1RB0RE_1LC0RB_0LD1LA_0LA0LC_0RF1LB_1RA---") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt10643: ~halts (TM_from_str "1RB1RE_1LC1LF_1RD0LD_0LB1RE_0RA---_0LA0RF") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt10652: ~halts (TM_from_str "1RB1LD_1RC0RD_1LD0RE_1RE0LC_1LF0RB_1LA---") c0.
Proof. solve_cert (NG 0 30000 30000 1 1 4 0 true). Time Qed.

Lemma nonhalt10682: ~halts (TM_from_str "1RB0RE_1LC0RB_0LA0LD_1RA1LC_0RF1RB_---0RD") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt10740: ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RB_1RE1LB_1LD0RF_---1RA") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt10764: ~halts (TM_from_str "1RB0RC_1LC0LE_0RD1LB_---1RC_1RF1LE_1RC0RA") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt10779: ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0RD_1LD1LA_1RD---") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt10843: ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0LC_0LE0RA_1RE0LD_0RB---") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt10848: ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RC_0LB1RE_0RB---_0RD0LA") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt10849: ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LD_1LE1LC_1RF0RE_---1RA") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt10852: ~halts (TM_from_str "1RB1RF_0RC---_1LD0LC_0LE0RA_1RC1LE_0RA0RF") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt10880: ~halts (TM_from_str "1RB0LA_0RC0RD_1RD0RF_0RE0LD_1LE1RA_0RC---") c0.
Proof. solve_cert (NG 0 10000 10000 3 0 4 0 true). Time Qed.

Lemma nonhalt10912: ~halts (TM_from_str "1RB---_0LC0RB_1RE0LD_1LB1LC_0RF0RA_1LB1RC") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt10927: ~halts (TM_from_str "1RB1LD_0RC1RF_1LC0RA_1RE0LD_0RA1LD_---1RD") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 0 0 false). Time Qed.

Lemma nonhalt11059: ~halts (TM_from_str "1RB1LA_1RC0LF_1RD---_1LE0RB_0LB1LE_0RA0LA") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11082: ~halts (TM_from_str "1RB0LA_1RC---_0RD1RE_1LD0RA_1LF1LA_0RC0RF") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11089: ~halts (TM_from_str "1RB1LE_1LC0RB_0LE1LD_0RA1LB_0LD0LF_1RD---") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11163: ~halts (TM_from_str "1RB0RA_1LC0LB_1RE0LD_1LE1LF_1LA0RC_0RB---") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11188: ~halts (TM_from_str "1RB1LD_1LB0RC_0RB1RD_0RE1LE_1LA0LF_0LD---") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11245: ~halts (TM_from_str "1RB1LE_0LC0RD_1LA1LB_0RA0RB_1LF1LF_0LB---") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11257: ~halts (TM_from_str "1RB0RC_0LC0LD_0RE0LD_1LB1LD_1RA0RF_0LC---") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt11270: ~halts (TM_from_str "1RB0RA_0LC1RE_1LA1LD_1LB0LF_0RA0RD_0LE---") c0.
Proof. solve_cert (RWL_mod 1001 1000 1000 10 3200 2 1 8 0). Time Qed.

Lemma nonhalt11296: ~halts (TM_from_str "1RB1LF_0LC1RE_1LD1RD_1LE0RF_1LA0RE_---0LB") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11310: ~halts (TM_from_str "1RB0RB_1RC0LE_0RD0RA_1LA0RF_1LB1LE_---1RE") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11315: ~halts (TM_from_str "1RB---_0RC1LD_1RD1LF_1LE0RD_0LF1LB_0LB0LA") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11331: ~halts (TM_from_str "1RB0LE_0RC1LE_0RD0RA_1LD1LE_1LF1LB_0LA---") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 3 3200 0 2 0 0). Time Qed.

Lemma nonhalt11334: ~halts (TM_from_str "1RB1RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_0LD---") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11381: ~halts (TM_from_str "1RB---_1RC1RE_0RD0RE_1LE0RB_1LF1LD_1RA0LF") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11460: ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_0RC1RD_0LA1RF_---0RE") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11544: ~halts (TM_from_str "1RB0LE_1RC0LB_1LD1RE_0RF1LB_---0RD_1RA1LA") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11558: ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RF_0LA---_1LA1LE_1RA0RA") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11587: ~halts (TM_from_str "1RB0RA_1RC0RA_1LD0RB_0LE0LC_0LA1LF_0RD---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 2 3200 1 2 0 0). Time Qed.

Lemma nonhalt11628: ~halts (TM_from_str "1RB0LA_1RC---_1RD1RF_0RE0RF_1LF0RC_1LA1LE") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11635: ~halts (TM_from_str "1RB1LE_1LC0LE_1LD0LB_1RE0LC_0LF0RA_---0RD") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11648: ~halts (TM_from_str "1RB1LC_0LA0RE_1RD0LC_1RA0RB_0RF---_1LB0RC") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11693: ~halts (TM_from_str "1RB0LF_1RC1RB_0LD0RC_0RB1LE_1LB0LA_---0LC") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11734: ~halts (TM_from_str "1RB1LA_1LC0RE_1RA0LD_1LB1LC_1RF1RB_---1RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 20 3200 1 7 0 0). Time Qed.

Lemma nonhalt11794: ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RC_0LE---_1LF1LB_0LA1LA") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11826: ~halts (TM_from_str "1RB1LE_0RC1RC_1RD1RB_1LA1LD_0LA0LF_---1LA") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11902: ~halts (TM_from_str "1RB0LD_0RC0RA_0LD0RB_1LE---_0LF0LE_1LA0LF") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11931: ~halts (TM_from_str "1RB---_1RC1RE_1LD0LB_0RB0LD_0LF0RA_1RF0LE") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11936: ~halts (TM_from_str "1RB0LB_0LC1RF_1LA1LD_0LE0RD_1RC1RF_0RE---") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt11998: ~halts (TM_from_str "1RB0LD_1LC0LB_1RD0RC_1LA0RE_1RA1RF_0LC---") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt12090: ~halts (TM_from_str "1RB1RD_0RC0RD_1LD0RA_1LE1LC_1RF0LE_1RA---") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt12116: ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_1LE1LD_0RF1LA_---1RA") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt12118: ~halts (TM_from_str "1RB0RC_1RC1RA_0RD1LD_0LE0RF_1LA1RB_---1RE") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt12144: ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_0LB1LD_0RC1LF_---0LE") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt12163: ~halts (TM_from_str "1RB1LF_1LC0LE_1LD0LB_1RE0LC_---0RA_0LF0RD") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt12175: ~halts (TM_from_str "1RB---_1RC0RC_1LD1RB_0RB0LE_0LD1LF_1LE---") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt12225: ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0LB1RF_0RA1RE_---0RD") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt12236: ~halts (TM_from_str "1RB1LE_1LC0RB_1LF1LD_0RA0LC_0RB---_0LD1LA") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt12248: ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1LC_1RA0LC_1RD0RD_---1LA") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt12343: ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_---0LE_0LF0RC_0LC0RA") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 2 0 true). Time Qed.

Lemma nonhalt12391: ~halts (TM_from_str "1RB1RF_1LB0LC_1LD0RB_1RE0RF_1RA1RC_---0RE") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 2 9 1 0). Time Qed.

Lemma nonhalt12586: ~halts (TM_from_str "1RB0LD_1RC0LE_1LD0RE_1RE0LA_0RA1RF_1RB---") c0.
Proof. solve_cert (NG 0 30000 30000 3 4 2 0 true). Time Qed.

Lemma nonhalt12651: ~halts (TM_from_str "1RB1RD_1LC0LE_1LD0LB_1RA0RC_---1LF_0RF0RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt13023: ~halts (TM_from_str "1RB0LE_1LC1RF_---0RD_1LA1RE_1RD0LD_1RA0RC") c0.
Proof. solve_cert (NG 0 10000 10000 7 12 4 0 true). Time Qed.

Lemma nonhalt13087: ~halts (TM_from_str "1RB1LC_1LC1LE_1RD1LB_0LB0RA_---1LF_0LD0LA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 0 16 0 0). Time Qed.

Lemma nonhalt13094: ~halts (TM_from_str "1RB---_0LC0RD_0LF0LD_0RE0LB_1LB1RC_1RF0RA") c0.
Proof. solve_cert (NG 0 100000 100000 1 2 2 0 true). Time Qed.

Lemma nonhalt13477: ~halts (TM_from_str "1RB0RE_1LC1LE_1LA1LD_0RB---_1RF1RA_0LB1LF") c0.
Proof. solve_cert (NG 0 10000 10000 7 12 4 0 true). Time Qed.

Lemma nonhalt13522: ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1RE1LF_1LF1RA_1RA0LF") c0.
Proof. solve_cert (NG 0 10000 10000 7 12 4 0 true). Time Qed.

Lemma nonhalt13753: ~halts (TM_from_str "1RB0RE_1LC1LE_0LA1LD_0RE---_1RF1RA_0LB1LF") c0.
Proof. solve_cert (NG 0 10000 10000 7 12 4 0 true). Time Qed.

Lemma nonhalt14163: ~halts (TM_from_str "1RB1LE_1LC0RB_0RA1LD_1LB0LF_1RA0LE_0LC---") c0.
Proof. solve_cert (NG 0 10000 10000 7 12 4 0 true). Time Qed.

Lemma nonhalt14226: ~halts (TM_from_str "1RB1LB_1RC0LB_0RD0RE_1LE0RC_0LA0RF_1LE---") c0.
Proof. solve_cert (NG 0 10000 10000 7 12 4 0 true). Time Qed.

Lemma nonhalt14365: ~halts (TM_from_str "1RB0LF_0LC---_0RE0RD_1LE0LD_1RF0RA_1LD1RC") c0.
Proof. solve_cert (NG 0 10000 10000 7 12 4 0 true). Time Qed.

Lemma nonhalt14676: ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LA_1RF1RB_1RA0RD_---0RB") c0.
Proof. solve_cert (NG 0 10000 10000 7 12 4 0 true). Time Qed.

Lemma nonhalt14724: ~halts (TM_from_str "1RB1LE_1LC1RD_1RD0LB_1LA0RD_0LF1RC_0LA---") c0.
Proof. solve_cert (NG 0 10000 10000 7 12 4 0 true). Time Qed.

Lemma nonhalt14982: ~halts (TM_from_str "1RB0RE_1LC1LE_1LA1LD_0LC---_1LF1RA_0LB1LF") c0.
Proof. solve_cert (NG 0 10000 10000 7 12 4 0 true). Time Qed.

Lemma nonhalt15107: ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LB_1RB1RC_0LB0LF_1LD---") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt15136: ~halts (TM_from_str "1RB1RD_1LC0RA_0LD0LB_0LE1RF_1RA0RE_0LC---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 3 2 0). Time Qed.

Lemma nonhalt15150: ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0RB_0LE0LC_0LA1LF_0RD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 3 2 0). Time Qed.

Lemma nonhalt15160: ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LB_0LE0LB_1RA0RF_0RD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 3 2 0). Time Qed.

Lemma nonhalt15217: ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0RE---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 3 2 0). Time Qed.

Lemma nonhalt15292: ~halts (TM_from_str "1RB1RD_1RC0RA_0LD0LE_1RA1LC_1LD1LF_---0LB") c0.
Proof. solve_cert (NG 0 3000 3000 8 2 6 0 true). Time Qed.

Lemma nonhalt15348: ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RA_1LE1RF_1LA0LD_0LE---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 3 2 0). Time Qed.

Lemma nonhalt15365: ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LA_0RE---_1RE1RA_0RD0LA") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt15378: ~halts (TM_from_str "1RB1LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 3 2 0). Time Qed.

Lemma nonhalt15449: ~halts (TM_from_str "1RB0LA_0RC0LB_1RD0RF_0RE0LD_1LE1RA_0RD---") c0.
Proof. solve_cert (NG 0 100000 100000 3 2 2 0 true). Time Qed.

Lemma nonhalt15456: ~halts (TM_from_str "1RB---_0RC0RF_0RD0RA_1LE0LD_1LF0LD_1RB0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 3 2 0). Time Qed.

Lemma nonhalt15502: ~halts (TM_from_str "1RB0LD_0LC1RE_0RA1LC_1LA0LF_0RF---_1RD0RB") c0.
Proof. solve_cert (NG 0 100000 100000 6 0 0 0 true). Time Qed.

Lemma nonhalt15553: ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RA_1LE0LD_1LA1LF_0RD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 3 2 0). Time Qed.

Lemma nonhalt15588: ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LB_0LE0LB_1RA0RE_0LE---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 3 2 0). Time Qed.

Lemma nonhalt15654: ~halts (TM_from_str "1RB1RD_1LC0RA_0LD0LB_0LE1LF_1RA0RE_0RC---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 3 2 0). Time Qed.

Lemma nonhalt15689: ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0RB_0LE0LC_0LA1RF_0LD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 3 2 0). Time Qed.

Lemma nonhalt15700: ~halts (TM_from_str "1RB---_0RC0RF_0RD0RA_1LE0LD_1LF1LC_1RB0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 3 2 0). Time Qed.

Lemma nonhalt15707: ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LB_0LE1LF_1RA0RE_0RC---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 3 2 0). Time Qed.

Lemma nonhalt15857: ~halts (TM_from_str "1RB1RA_1LC0RF_1RA1LD_1LE0LC_0LB---_1LE0RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 3200 2 2 4 0). Time Qed.

Lemma nonhalt16228: ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA0LE_1RB1RE_1LB1RC") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 3200 2 2 4 0). Time Qed.

Lemma nonhalt16319: ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RB_1LA1LC_1RC1RF_---0RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 10 3200 2 3 16 0). Time Qed.

Lemma nonhalt16324: ~halts (TM_from_str "1RB1RF_0RC0RB_1LC0LD_1RD1RE_0RB1RA_---0RC") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 15 3200 0 2 2 0). Time Qed.

Lemma nonhalt16360: ~halts (TM_from_str "1RB0LD_0LC0RA_0LE0RD_1RE---_1LF1RE_0LA0LB") c0.
Proof. solve_cert (NG 0 30000 30000 3 4 0 0 true). Time Qed.

Lemma nonhalt16471: ~halts (TM_from_str "1RB1RD_1LC1RA_0RB1LD_1RE0LD_1RC0RF_---0RD") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt16472: ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1LD_1RE0LC_0RB1RF_0RD---") c0.
Proof. solve_cert (NG 0 100000 100000 6 0 0 0 true). Time Qed.

Lemma nonhalt16480: ~halts (TM_from_str "1RB1RD_0RC1RF_1LD0LD_1LE---_1RF1LB_0RA0RB") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt16486: ~halts (TM_from_str "1RB0LE_0LC---_0LA1LD_1RE0LC_1LC0RF_1RD0RA") c0.
Proof. solve_cert (NG 0 100000 100000 3 1 4 0 true). Time Qed.

Lemma nonhalt16496: ~halts (TM_from_str "1RB0RE_1LC0RA_0RF0LD_1LE1RC_1RA0RC_---0LB") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt16523: ~halts (TM_from_str "1RB1LC_1LA1RD_1LD0LF_1LE0RD_1RB0LA_---0LE") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt16567: ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1LE0RA_0LA1LE_0LD0LF") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt16568: ~halts (TM_from_str "1RB1RA_1LC1LF_---0LD_1LE1RB_1RF0RC_1RA0RE") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 1 3200 2 3 3 0). Time Qed.

Lemma nonhalt16584: ~halts (TM_from_str "1RB0RF_0LC0RA_0LE1LD_1LB0LE_1LF---_1RA0RD") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt16595: ~halts (TM_from_str "1RB0LB_1LC1RB_---0LD_1RE1LD_0RE0RF_1LA1RF") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt16615: ~halts (TM_from_str "1RB1RD_1RC0LC_1LD1RF_0RD0LE_1RF0LB_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt16643: ~halts (TM_from_str "1RB1LF_1LC0RD_1RE0LD_1LC0RA_---1RF_1LD1RC") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt16652: ~halts (TM_from_str "1RB0LA_1LC0LF_1LE0LD_1LC0RE_1RF0LC_---0RA") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt16665: ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RD_0LE0RC_1LA0LD_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt16667: ~halts (TM_from_str "1RB1RD_1LC0LE_0RA0RD_1RE0LB_1LD0RF_1RA---") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt16701: ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RF_1LC1RD_0LB1LE_---1RA") c0.
Proof. solve_cert (NG 0 10000 10000 1 6 0 0 true). Time Qed.

Lemma nonhalt16743: ~halts (TM_from_str "1RB0LE_1RC---_1RD1LA_1LA0RF_0RB0LA_0LA0RE") c0.
Proof. solve_cert (NG 0 10000 10000 6 8 0 0 true). Time Qed.

Lemma nonhalt16744: ~halts (TM_from_str "1RB1RC_1LA0RA_1RA1LD_0LC0LE_1LC1LF_---0LB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt16747: ~halts (TM_from_str "1RB0LA_1LC0RC_---1LD_0RE1LE_1RA1RF_0RD1RD") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt16765: ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1RA1LC_1RF1LF_0LD1RC") c0.
Proof. solve_cert (NG 0 100000 100000 1 1 6 0 true). Time Qed.

Lemma nonhalt16768: ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0RE_1LE1LA_1RC0LA_0RA---") c0.
Proof. solve_cert (NG 0 100000 100000 6 0 0 0 true). Time Qed.

Lemma nonhalt16786: ~halts (TM_from_str "1RB0LF_1LC1RD_1LA1LC_1RE0RB_0RA---_0LB0LC") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 10 0 0). Time Qed.

Lemma nonhalt16857: ~halts (TM_from_str "1RB0RF_0LC0RE_1RA1LD_1LB0LE_0LD0RA_1RC---") c0.
Proof. solve_cert (NG 0 30000 30000 7 0 0 0 true). Time Qed.

Lemma nonhalt16881: ~halts (TM_from_str "1RB0RF_1LC1RD_1LE0RD_0RB1RC_1RA0LE_---1RE") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt16910: ~halts (TM_from_str "1RB0LA_1RC0RF_0RD1LA_1LC1RE_1RD1RA_---0RA") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt16929: ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0LA_0LE0RA_1RF1LC_1LE---") c0.
Proof. solve_cert (NG 0 10000 10000 2 6 0 0 true). Time Qed.

Lemma nonhalt16938: ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_---0RE_1LA1RE_1LB1LB") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt16980: ~halts (TM_from_str "1RB0LB_1LC0RE_1LA0LD_1LB1LF_1RA0LF_0RA---") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt16992: ~halts (TM_from_str "1RB0RD_1LC0RB_1LD0LC_1RE0RF_1RA0RE_---0LB") c0.
Proof. solve_cert (NG 0 100000 100000 1 4 2 0 true). Time Qed.

Lemma nonhalt16997: ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LB_1LB0RC_---1RF_1RF0RA") c0.
Proof. solve_cert (NG 0 100000 100000 1 4 2 0 true). Time Qed.

Lemma nonhalt17006: ~halts (TM_from_str "1RB1RF_1LC0LB_---1LD_1LE0RF_1LF0LE_0RA1RA") c0.
Proof. solve_cert (NG 0 100000 100000 1 4 2 0 true). Time Qed.

Lemma nonhalt17102: ~halts (TM_from_str "1RB1RE_0LC0LF_0LD1LC_1RD1RA_---0RB_1LB0LB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt17255: ~halts (TM_from_str "1RB1RD_0RC0RD_1LC1LA_1RF0LE_1RC0LD_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 3 3 0). Time Qed.

Lemma nonhalt17472: ~halts (TM_from_str "1RB1LE_0LC1RE_---0LD_1LA0RF_1RD0LE_1LB0RD") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt17498: ~halts (TM_from_str "1RB1LC_0RC1RD_0LD0RA_1LE0RF_1RA0LE_1RC---") c0.
Proof. solve_cert (NG 0 100000 100000 6 0 0 0 true). Time Qed.

Lemma nonhalt17542: ~halts (TM_from_str "1RB---_1LC1LE_0RE1RD_1RF0RC_1RF0LA_1LB0LF") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt17577: ~halts (TM_from_str "1RB1LD_1RC0RE_1RD0LF_1LA1LB_0RC1RA_---0LD") c0.
Proof. solve_cert (NG 0 100000 100000 6 0 0 0 true). Time Qed.

Lemma nonhalt17842: ~halts (TM_from_str "1RB0RA_0RC0LD_1LC0RB_1LE1LE_0LA1LF_0LE---") c0.
Proof. solve_cert (NG 0 100000 100000 7 4 2 0 true). Time Qed.

Lemma nonhalt17907: ~halts (TM_from_str "1RB1RC_1LA0RE_0RF0LD_1LD1LB_---1RF_0RA0RD") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt17990: ~halts (TM_from_str "1RB0RA_1RC0RE_0LD---_1LE1RD_0RF0LE_1LC1RA") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18016: ~halts (TM_from_str "1RB0RD_0RC---_1RD0LF_1LE1RA_1LC1LE_0LD0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 3 3 0). Time Qed.

Lemma nonhalt18064: ~halts (TM_from_str "1RB0LE_1LC0RA_0RD1LB_0RA1RD_1LA0LF_---0RC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt18113: ~halts (TM_from_str "1RB0LD_0LC1RA_0LD1LC_1LA0RE_1RD0RF_---0LB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt18146: ~halts (TM_from_str "1RB0LA_0RC1RC_1RD0LD_1LA1RE_0RF---_0LA0RA") c0.
Proof. solve_cert (NG 0 100000 100000 6 0 0 0 true). Time Qed.

Lemma nonhalt18161: ~halts (TM_from_str "1RB1RD_1RC0LB_1LD0RA_1RF1LE_0LC0RE_---0RB") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18185: ~halts (TM_from_str "1RB0RD_1LC0RE_1RA0LB_1RE0LA_0LF0RA_1LD---") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 3 3200 1 2 0 0). Time Qed.

Lemma nonhalt18194: ~halts (TM_from_str "1RB0RE_1LC1RA_---0LD_1RE0LF_0RB1LE_1LA1RB") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18207: ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RA_1LE1LA_0LA0LF_0LC---") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 16 3200 2 3 1 0). Time Qed.

Lemma nonhalt18219: ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_0RA0RF_0RC---") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18240: ~halts (TM_from_str "1RB1LD_0RC0RD_1RD1RF_0RE1RB_1LF0LF_1LA---") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18265: ~halts (TM_from_str "1RB0LD_0RC---_1RD1RF_1RE0LE_1LF1RB_0RF0LA") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18282: ~halts (TM_from_str "1RB0LF_1LC1LD_1RD1LB_1RA0RE_0RA1RC_---0LB") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18305: ~halts (TM_from_str "1RB0LA_1RC1LD_0RD1RE_0LE0RB_1LA0RF_1RD---") c0.
Proof. solve_cert (NG 0 100000 100000 6 0 0 0 true). Time Qed.

Lemma nonhalt18306: ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RA_1LC0RE_0LC---_1RA1RE") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt18331: ~halts (TM_from_str "1RB1LF_1LC0LC_1RD1LB_1LA1RE_---0RB_1LD0RF") c0.
Proof. solve_cert (NG 0 100000 100000 6 0 0 0 true). Time Qed.

Lemma nonhalt18343: ~halts (TM_from_str "1RB0RD_1LC0LA_1LD1LB_1RA0RE_---1RF_0LF0LC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt18350: ~halts (TM_from_str "1RB0LA_0RC0RD_1LA1RE_1RC0LF_1LD0RA_1RC---") c0.
Proof. solve_cert (NG 0 10000 10000 2 6 2 0 true). Time Qed.

Lemma nonhalt18405: ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LC_1LE1RF_1RC1LA_---0RA") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18406: ~halts (TM_from_str "1RB1LC_0RC1RD_1LD0LA_1RE0LF_---1RF_1LA0RA") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18410: ~halts (TM_from_str "1RB0LB_1LC1LF_1RD1LD_0RA0RE_1RF0LD_---1RC") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18421: ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1LE1RF_1RA0RC_0RF0LB") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18427: ~halts (TM_from_str "1RB---_1RC0RD_0LD0LE_0RF0LE_1LC1LE_1RB0RA") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt18429: ~halts (TM_from_str "1RB---_1RC0RE_1RD0LF_1RE0LC_1LC0RA_0LB1LD") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt18455: ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1LB0LD_1LD0RA_0LC0LF") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt18477: ~halts (TM_from_str "1RB0RE_1LC0LB_1LE1LD_1RB1LF_0RD1RA_1RA---") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18484: ~halts (TM_from_str "1RB---_1RC0RF_1LD0LC_1LF1LE_1RC1LA_0RE1RB") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18490: ~halts (TM_from_str "1RB0RC_1LC1LD_1RA0LD_1RE0LB_0RA1RF_0RD---") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18491: ~halts (TM_from_str "1RB1RB_0LC1RE_1LE1LD_1LC0LC_0RF0RA_---1RE") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18508: ~halts (TM_from_str "1RB0LA_1LC0RD_1LA1LB_0RE1RD_0RA0RF_---1RE") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18510: ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0LE_1RB0LC_0RB0RD_0RC---") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18558: ~halts (TM_from_str "1RB0RA_0RC0RB_1RD0RD_1LE0LB_1RA0LF_0LD---") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18578: ~halts (TM_from_str "1RB0LA_1LC0RD_1RE1LA_1LE0RB_0LF1RA_---0LB") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18598: ~halts (TM_from_str "1RB0LA_0RC0LE_1RD---_0RE1LB_1LA1RF_1RE0LA") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18628: ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE1LB_1RC1LD_---1RD") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18630: ~halts (TM_from_str "1RB0LE_1LC0RB_0RF1RD_1RA1LD_0LD1LE_---0RC") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18633: ~halts (TM_from_str "1RB0LC_0RC---_1RD0LA_1RE0RA_1LC0RF_0LE0RC") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18636: ~halts (TM_from_str "1RB1RE_0LB1RC_1LD1RF_0LE1LC_0RA0LF_---0RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt18638: ~halts (TM_from_str "1RB0RE_1LC0LD_1RA0LD_0LB0RA_1RC1RF_1RD---") c0.
Proof. solve_cert (NG 0 10000 10000 2 6 2 0 true). Time Qed.

Lemma nonhalt18651: ~halts (TM_from_str "1RB0RF_0LC0RE_0LE1LD_1LB1LC_1RA1RB_---0RD") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18659: ~halts (TM_from_str "1RB1RD_1LC1RF_1RA1LB_0LE0RD_0RB0RC_---0LC") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18660: ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RD_0RB---") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18661: ~halts (TM_from_str "1RB1RA_1LC0LF_1LD1RC_1RE0LE_---0LB_1RF0RA") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18682: ~halts (TM_from_str "1RB0LF_0RC---_1RD0RD_0RE1RC_1LE1RA_1LC0LA") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18740: ~halts (TM_from_str "1RB0RD_1LC0LA_1RD0LB_0LF1RE_0RA---_0RC1LF") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18744: ~halts (TM_from_str "1RB1RF_0LC1LC_1RD1LB_1RE0RD_---0LA_0RA1RB") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt18752: ~halts (TM_from_str "1RB0LE_1LC0LD_0RD1LB_0RA1RD_1LA0LF_---0RC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt18761: ~halts (TM_from_str "1RB0RC_0LC1RA_0LD1LC_1LA0RE_1RD0RF_---0LB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt18811: ~halts (TM_from_str "1RB1RE_1LC1RA_0RA0LD_1LA1RB_---1RF_0RC0RD") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt18917: ~halts (TM_from_str "1RB0LF_1LC0RE_0RC0LD_1LA0LB_1RA0RE_---0LE") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 3 3200 1 2 0 0). Time Qed.

Lemma nonhalt18933: ~halts (TM_from_str "1RB1RD_0RC0LB_0LD1RE_0RE1RD_1LF0RA_1LB---") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt18939: ~halts (TM_from_str "1RB1RE_1LC1LB_0LA1LD_1RC0LD_1RF---_1RA0RD") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt19034: ~halts (TM_from_str "1RB0LC_0RC1LF_0LD1RE_1LE0RD_1LB0RD_0LA---") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt19113: ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1LE_1RE1LC_1LA---_0RE0LA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt19145: ~halts (TM_from_str "1RB0LA_0RC1RC_0RD1LA_0RE1RF_1LE1LB_---0RB") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt19172: ~halts (TM_from_str "1RB1RF_1RC0LE_1RD0RA_1LB0RB_1LD0RF_0LD---") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt19200: ~halts (TM_from_str "1RB0LF_1LC1RC_1LA0RD_0RE0LB_0RF---_1RC0LD") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt19253: ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RD_1LF0RE_---1LC_1LA1RF") c0.
Proof. solve_cert (NG 0 100000 100000 6 1 0 0 true). Time Qed.

Lemma nonhalt19257: ~halts (TM_from_str "1RB---_0LC1RC_1LE1LD_0LE0LD_0RA0RF_1RF1RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 1 3200 2 3 3 0). Time Qed.

Lemma nonhalt19269: ~halts (TM_from_str "1RB1RC_1LA1RE_1RF0LD_1LE1LD_1LC0RB_---0RA") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt19270: ~halts (TM_from_str "1RB1RF_1LC0RE_0RD0LC_1LA---_1RF0RC_1RA0LF") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt19293: ~halts (TM_from_str "1RB0RD_0LC0LE_1RD1LB_1RA1RC_1LC1LF_---0LA") c0.
Proof. solve_cert (NG 0 10000 10000 2 0 12 1 true). Time Qed.

Lemma nonhalt19309: ~halts (TM_from_str "1RB0RF_1LC1RD_0LA0LD_1RE0LC_0RB---_1RA0LE") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt19345: ~halts (TM_from_str "1RB1LF_1RC0LF_1LD0RC_1LA0LE_---1LC_0LA1LB") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt19370: ~halts (TM_from_str "1RB1LD_1RC0RF_0LA0RE_1LC0LE_0LD0RB_1RA---") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 3 3200 1 2 0 0). Time Qed.

Lemma nonhalt19438: ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_0RE0RA_---0RF_1LC1RE") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt19461: ~halts (TM_from_str "1RB0LD_0RC1RF_1LD0LE_1RE0LC_0RA1LA_0RE---") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt19499: ~halts (TM_from_str "1RB0LD_1RC0LA_1LA0RE_0LF1LB_1RF---_1RA0RC") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt19527: ~halts (TM_from_str "1RB0RD_0LC1LD_1LA1LB_1LE1RA_0LF1RF_---1LC") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt19533: ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LB0RF_1RC1RF_0LB---") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt19579: ~halts (TM_from_str "1RB0LE_0RC1LC_1RD0LA_0RE1RF_1LA0LB_0RB---") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt19679: ~halts (TM_from_str "1RB0RC_1LC0RD_1RD0LB_1LE0RA_1LF---_1RA1LC") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt19792: ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0LD_1LE1RF_1LB1LA_1RA---") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt19799: ~halts (TM_from_str "1RB0RE_1RC0LD_1LD0RA_0LE1LB_1RF0LC_0LD---") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt19833: ~halts (TM_from_str "1RB0LF_1RC0LC_1LD0RA_1LB0LE_1LC1LF_0RB---") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt19869: ~halts (TM_from_str "1RB1LC_1LA1LD_1RD0LA_1LF0RE_1RC1RE_---0LB") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt20002: ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0RB_0LE0LA_0LA1RF_0RA---") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt20007: ~halts (TM_from_str "1RB0LE_1RC0RF_0LD0RA_0LE1LD_1RA0LA_---1RE") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 3200 2 2 6 0). Time Qed.

Lemma nonhalt20047: ~halts (TM_from_str "1RB1RF_1LC0RA_1RA0LD_1LE0RD_0LB0RC_0RD---") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt20056: ~halts (TM_from_str "1RB0RF_1RC---_1LD0RA_1LE0LD_1RF1LE_1RF1RA") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt20065: ~halts (TM_from_str "1RB0LC_1LC0RF_1RA0LD_0LE1LA_1RC0RB_1RE---") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt20096: ~halts (TM_from_str "1RB---_1RC1LD_1LB0LE_1LF0LE_0LB0RF_0RE0LA") c0.
Proof. solve_cert (NG 0 10000 10000 2 6 2 0 true). Time Qed.

Lemma nonhalt20126: ~halts (TM_from_str "1RB1RA_1LC0LF_---0LD_0LE0LB_1RE0RA_1LE0LE") c0.
Proof. solve_cert (NG 0 10000 10000 2 6 2 0 true). Time Qed.

Lemma nonhalt20136: ~halts (TM_from_str "1RB1RA_0RC0RF_1LD1LE_0LE---_1RF0LC_0RA0LA") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt20148: ~halts (TM_from_str "1RB1LB_0RC1LD_1LD0RA_1LE0LE_1RC0LF_1LC---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 2 8 2 0). Time Qed.

Lemma nonhalt20151: ~halts (TM_from_str "1RB1RD_1LC1LB_1RD0LB_0RA0RE_0RF1RE_---1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 2 2 0). Time Qed.

Lemma nonhalt20162: ~halts (TM_from_str "1RB0LA_1LC1RD_1RA0RD_0RC1LE_0LF---_1LA0LC") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt20171: ~halts (TM_from_str "1RB1RF_1RC0LB_1LD0RD_---1LE_0RA1LA_0RE1RE") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt20184: ~halts (TM_from_str "1RB0RF_1LC1RB_0RE0LD_1LB1LF_---1RC_1RA0RB") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt20194: ~halts (TM_from_str "1RB0RF_0RC1LE_1LB1RD_1RC1RE_1RA0LE_---0RE") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt20211: ~halts (TM_from_str "1RB0LC_1LA1RC_0RD1LE_1LB1RD_1RF0LB_---0RE") c0.
Proof. solve_cert (NG 0 30000 30000 5 0 4 0 true). Time Qed.

Lemma nonhalt20220: ~halts (TM_from_str "1RB1RC_1LC1LE_0RD0LB_---1RA_1LF0RE_0LA0LE") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt20228: ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RB_1LE0RD_0LC0RA_0RD---") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt20256: ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0RA_1LA0RF_1LD0LE_---0RE") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 3 3200 1 2 0 0). Time Qed.

Lemma nonhalt20290: ~halts (TM_from_str "1RB0LB_1RC0LA_1LB1RD_1LE---_0LA0RF_1RE0RE") c0.
Proof. solve_cert (NG 0 100000 100000 11 0 0 0 true). Time Qed.

Lemma nonhalt20343: ~halts (TM_from_str "1RB0RA_1RC0RC_1LD0LF_1RA0LE_---1LC_1RD0LF") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 3 3200 1 2 0 0). Time Qed.

Lemma nonhalt20349: ~halts (TM_from_str "1RB1RF_1RC0RB_0LD1RA_---0RE_1LE0LA_0RB1RD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 10 3200 2 3 1 0). Time Qed.

Lemma nonhalt20379: ~halts (TM_from_str "1RB0LD_0RC---_1LD1RA_0LE0LA_1RC0RF_1RE1LD") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt20463: ~halts (TM_from_str "1RB0RE_1RC0LD_1LB---_0LE1LD_1RF1RA_1RA1RF") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 3 1 0). Time Qed.

Lemma nonhalt20931: ~halts (TM_from_str "1RB1RE_0LB0RC_1LD0RF_1LE0LD_1RA0LC_1RA---") c0.
Proof. solve_cert (NG 0 100000 100000 1 2 2 0 true). Time Qed.

Lemma nonhalt20943: ~halts (TM_from_str "1RB---_0LC0RC_0LD1LC_1LE1LB_0RE1RF_0RF1RA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 20 3200 0 7 1 0). Time Qed.

Lemma nonhalt20957: ~halts (TM_from_str "1RB1RD_1RC0RB_0LD1RF_0RB0RE_1LE0LA_---1RA") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 5 3200 0 14 2 0). Time Qed.

Lemma nonhalt21007: ~halts (TM_from_str "1RB0RD_0RC1RF_0RD0RC_1LD0LE_1RE1RB_---1RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 2 5 1 0). Time Qed.

Lemma nonhalt21016: ~halts (TM_from_str "1RB0LA_1RC1LD_0LD1RE_---1LA_0RF0RE_1LC1RE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 2 3 0). Time Qed.

Lemma nonhalt21075: ~halts (TM_from_str "1RB1RF_1LC1LB_1LD0LB_0RE1RD_---1RA_0RA0RD") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 0 2 0 0). Time Qed.

Lemma nonhalt21094: ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RA_0LE---_1LF0RE_0LA1LC") c0.
Proof. solve_cert (NG 0 100000 100000 1 4 0 0 true). Time Qed.

Lemma nonhalt21132: ~halts (TM_from_str "1RB0RE_1LC1LA_---1LD_1LA1LB_1RA0LF_1LE0LD") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 10 3200 0 15 1 0). Time Qed.

Lemma nonhalt21133: ~halts (TM_from_str "1RB0RB_1LB0LC_1RC1RD_0RE1RF_1LB0RE_---1RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 15 3200 0 7 1 0). Time Qed.

Lemma nonhalt21134: ~halts (TM_from_str "1RB0LD_0RC1RB_0LD1RF_1LE0RB_0LA0LD_0RD---") c0.
Proof. solve_cert (NG 0 100000 100000 1 4 0 0 true). Time Qed.

Lemma nonhalt21150: ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE0LE_1RA0RF_0RD---") c0.
Proof. solve_cert (NG 0 100000 100000 1 4 0 0 true). Time Qed.

Lemma nonhalt21151: ~halts (TM_from_str "1RB0RE_1LB0LC_1RC0LD_1RC1LA_1RA1RF_1RA---") c0.
Proof. solve_cert (NG 0 10000 10000 2 0 12 1 true). Time Qed.

Lemma nonhalt21157: ~halts (TM_from_str "1RB1RF_0RC0RA_1LD1LA_1LE1LD_---1LF_1RC0LC") c0.
Proof. solve_cert (NG 0 30000 30000 11 6 8 0 true). Time Qed.

Lemma nonhalt21167: ~halts (TM_from_str "1RB0RF_0LC1RA_---0LD_1LE1LD_1LA0RC_0RE1RF") c0.
Proof. solve_cert (NG 0 100000 100000 1 2 4 0 true). Time Qed.

Lemma nonhalt21174: ~halts (TM_from_str "1RB---_0LC0LA_1RD1LC_0RF0RE_1LE1LB_0LE0RD") c0.
Proof. solve_cert (NG 0 10000 10000 2 6 2 0 true). Time Qed.

Lemma nonhalt21228: ~halts (TM_from_str "1RB0LA_1RC0RB_1LD0LF_1LE0LD_1LA0LC_---0RA") c0.
Proof. solve_cert (NG 0 30000 30000 1 6 2 0 true). Time Qed.

Lemma nonhalt21243: ~halts (TM_from_str "1RB1LE_0RC1RB_1RD0LC_1LA1RF_0LD0RE_1RC---") c0.
Proof. solve_cert (NG 0 10000 10000 1 6 0 0 true). Time Qed.

Lemma nonhalt21259: ~halts (TM_from_str "1RB0RA_1LC1LD_1RA0LB_1LC1LE_0LF---_0RC0LC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 22 3200 2 1 2 0). Time Qed.

Lemma nonhalt21268: ~halts (TM_from_str "1RB0LF_1LC1RD_---1LD_1RE0RD_1LA0RD_0LE1LB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 2 2 0 0). Time Qed.

Lemma nonhalt21314: ~halts (TM_from_str "1RB1LB_1LC0RB_0LF0LD_1LE0RD_1LA---_1RA0LF") c0.
Proof. solve_cert (NG 0 10000 10000 4 12 8 0 true). Time Qed.

Lemma nonhalt21315: ~halts (TM_from_str "1RB---_0RC0RB_1LD0LA_1LE0LB_0LC1LF_1RB0LF") c0.
Proof. solve_cert (NG 0 10000 10000 1 4 4 0 true). Time Qed.

Lemma nonhalt21357: ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RC_1LC0LB_1LF0RA_0LA---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 3200 2 2 12 0). Time Qed.

Lemma nonhalt21362: ~halts (TM_from_str "1RB0LF_0LB1RC_1RD0RE_0LC0RA_1RF---_1LA0RB") c0.
Proof. solve_cert (NG 0 100000 100000 3 12 8 0 true). Time Qed.

Lemma nonhalt21416: ~halts (TM_from_str "1RB1RD_0LC1RA_0LD1LA_0RF0RE_1LB1RE_0RE---") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 3200 2 2 4 0). Time Qed.

Lemma nonhalt21423: ~halts (TM_from_str "1RB0LE_1LB1LC_0LD1LF_0LE0LD_1RE0RB_---1LA") c0.
Proof. solve_cert (CPS_LRU 1001 1000 1000 5 3200 0 11 1 0). Time Qed.

Lemma nonhalt21459: ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0RF_0LB0LA_---1LC_0RD1RF") c0.
Proof. solve_cert (NG 0 10000 10000 1 6 0 0 true). Time Qed.

Lemma nonhalt21462: ~halts (TM_from_str "1RB0RA_1LC0RC_1RF1LD_0LE---_1LA0LE_1RE1RA") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 8 0 true). Time Qed.

Lemma nonhalt21503: ~halts (TM_from_str "1RB0RF_1RC1LD_0LD0RA_---0LE_1RF1LE_0RC1RB") c0.
Proof. solve_cert (NG 0 10000 10000 2 0 12 1 true). Time Qed.

Lemma nonhalt21526: ~halts (TM_from_str "1RB---_0RC0RD_0LD0RB_1LD1LE_0LF1LA_1RB1LF") c0.
Proof. solve_cert (NG 0 10000 10000 2 6 2 0 true). Time Qed.

Lemma nonhalt21559: ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_1RE0LA_1LA0RC_0LB---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 3 3200 2 2 6 0). Time Qed.

Lemma nonhalt21580: ~halts (TM_from_str "1RB1LC_0RC0RA_0LD1RD_0LE0LB_1RE0RF_1LC---") c0.
Proof. solve_cert (NG 0 10000 10000 2 0 12 1 true). Time Qed.

Lemma nonhalt21605: ~halts (TM_from_str "1RB1LF_1RC---_1LD1LC_1RE0RD_1LF1RA_0LC0LF") c0.
Proof. solve_cert (NG 0 100000 100000 6 1 0 0 true). Time Qed.

Lemma nonhalt21620: ~halts (TM_from_str "1RB1LD_0RC1RB_1RD0RE_1LA0LD_---1RF_1RC0RF") c0.
Proof. solve_cert (NG 0 100000 100000 5 6 4 0 true). Time Qed.

Lemma nonhalt21683: ~halts (TM_from_str "1RB0LD_1LC1RB_1LA1RD_0RB1LE_1RF0LC_---0RE") c0.
Proof. solve_cert (NG 0 100000 100000 6 1 0 0 true). Time Qed.

Lemma nonhalt21687: ~halts (TM_from_str "1RB1LA_0LC0LE_1RC0RD_0RE1RD_1LF0LA_0LB---") c0.
Proof. solve_cert (NG 0 10000 10000 2 6 2 0 true). Time Qed.

Lemma nonhalt21714: ~halts (TM_from_str "1RB---_1LC0RE_1LA1RD_1LF0RC_1LD1RE_1LB0LE") c0.
Proof. solve_cert (NG 0 10000 10000 2 6 2 0 true). Time Qed.

Lemma nonhalt21717: ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LB_1LB0RC_---1RF_0RC0RA") c0.
Proof. solve_cert (NG 0 10000 10000 2 6 2 0 true). Time Qed.

Lemma nonhalt21722: ~halts (TM_from_str "1RB0LB_1LC1LD_1RF1LA_---1LE_0RA0LC_0RE1LF") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 10 3200 2 3 1 0). Time Qed.

Lemma nonhalt21723: ~halts (TM_from_str "1RB0RF_1RC0RC_1LD1RB_1LE0LD_1RA0LA_0RE---") c0.
Proof. solve_cert (NG 0 10000 10000 1 6 0 0 true). Time Qed.

Lemma nonhalt21757: ~halts (TM_from_str "1RB0LC_1RC0RC_1LD0RF_1LA0LE_0RE0LD_0RA---") c0.
Proof. solve_cert (NG 0 100000 100000 2 4 0 0 true). Time Qed.

Lemma nonhalt21762: ~halts (TM_from_str "1RB1LC_1LA0LE_1LD0LE_0RE0LF_0LA0RD_1RA---") c0.
Proof. solve_cert (NG 0 10000 10000 2 6 2 0 true). Time Qed.

Lemma nonhalt21795: ~halts (TM_from_str "1RB0RB_1LC0RA_0RE0LD_0LE1LF_0LB1RA_1LE---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 1 3200 2 3 6 0). Time Qed.

Lemma nonhalt21798: ~halts (TM_from_str "1RB1LC_0LA1LF_0RC1LD_1RE1LB_---1RF_1LA0RD") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 3200 2 2 16 0). Time Qed.

Lemma nonhalt21799: ~halts (TM_from_str "1RB1RD_1RC0RB_0LD1RF_1LB0RE_1LE0LA_---1RA") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 3200 2 2 16 0). Time Qed.

Lemma nonhalt21812: ~halts (TM_from_str "1RB---_1RC0RD_1LC0RB_1LD0LE_1LB0LF_1RE1LA") c0.
Proof. solve_cert (NG 0 10000 10000 2 6 2 0 true). Time Qed.

Lemma nonhalt21822: ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RF_0LE1LA_0RA0RC_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 3200 2 2 3 0). Time Qed.

Lemma nonhalt21827: ~halts (TM_from_str "1RB1RA_0RC---_1LD1LE_1LC0RF_1RA0LF_1LE0RD") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 3200 2 2 16 0). Time Qed.

Lemma nonhalt21861: ~halts (TM_from_str "1RB1RF_1LB0LC_1RC0LD_0LC0RE_1RA---_0RA---") c0.
Proof. solve_cert (NG 0 100000 100000 2 2 6 0 true). Time Qed.

Lemma nonhalt21870: ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0LA_1RE0LE_1LA1LF_---1LC") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 5 3200 0 11 1 0). Time Qed.

Lemma nonhalt21875: ~halts (TM_from_str "1RB0LA_1RC0LF_1RD0RC_1RE0RE_1LB0LA_---1LE") c0.
Proof. solve_cert (NG 0 100000 100000 1 4 0 0 true). Time Qed.

Lemma nonhalt21880: ~halts (TM_from_str "1RB1LA_0LC0RA_0LD1LC_1RD1RE_0LC1RF_---0RB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 2 3 0). Time Qed.

Lemma nonhalt21893: ~halts (TM_from_str "1RB0RF_1LC0LB_1RE1RD_1LE1LB_1RA0RE_1RC---") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 3200 2 2 4 0). Time Qed.

Lemma nonhalt21922: ~halts (TM_from_str "1RB0LD_1LC0LF_0RD1LB_---0RE_1RA1RE_0LA1LF") c0.
Proof. solve_cert (NG 0 10000 10000 1 1 4 0 true). Time Qed.

Lemma nonhalt21924: ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RA_1LB1RC_---0RF_0LA0RC") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 3200 2 2 4 0). Time Qed.

Lemma nonhalt21926: ~halts (TM_from_str "1RB1RF_1LB0LC_1RC1RD_0RE1RA_0RB0RE_---0RB") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 3200 2 2 4 0). Time Qed.

Lemma nonhalt21928: ~halts (TM_from_str "1RB1LF_1LC0RD_---1LD_0LE0LA_0LF0LC_1RF0RA") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 3200 2 2 4 0). Time Qed.

Lemma nonhalt21930: ~halts (TM_from_str "1RB0RB_1LB0LC_1RC1RD_0RE1RF_0RB0RE_---1RA") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 3200 2 2 4 0). Time Qed.

Lemma nonhalt21932: ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0LA_1LA0LE_---0LC_1RF0RA") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 3200 2 2 4 0). Time Qed.

Lemma nonhalt21941: ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1RB_---1RE_1RC0LF_0LC0LE") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 3200 2 2 4 0). Time Qed.

Lemma nonhalt21945: ~halts (TM_from_str "1RB1RC_1LA0RA_---1RD_1LE1RF_1LF1LE_1LA0LB") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 3200 2 2 4 0). Time Qed.

Lemma nonhalt21947: ~halts (TM_from_str "1RB1LC_1LC1LE_1RD0LD_1LB0RA_---0LF_0RD0LC") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 3200 2 2 4 0). Time Qed.

Lemma nonhalt21970: ~halts (TM_from_str "1RB1LD_0RC1LA_1LA1RE_1LE0LA_0RF0RB_---1RC") c0.
Proof. solve_cert (NG 0 30000 30000 6 2 0 0 false). Time Qed.

Lemma nonhalt21995: ~halts (TM_from_str "1RB0LB_1RC0RF_1RD0RD_1LE1RC_1LA0LE_0RA---") c0.
Proof. solve_cert (NG 0 100000 100000 1 4 0 0 true). Time Qed.

Lemma nonhalt22003: ~halts (TM_from_str "1RB0RA_1LB1RC_1RF1LD_0LE0LD_1LA1LE_1RE---") c0.
Proof. solve_cert (NG 0 100000 100000 6 1 0 0 true). Time Qed.

Lemma nonhalt22016: ~halts (TM_from_str "1RB---_1RC0RC_0RD0LD_1LE1RA_0LF1LB_0RB0RD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 2 3 0). Time Qed.

Lemma nonhalt22038: ~halts (TM_from_str "1RB0LC_1RC0RB_0LD1LD_1LE1LC_1RF0RE_---1RA") c0.
Proof. solve_cert (NG 0 100000 100000 1 4 0 0 true). Time Qed.

Lemma nonhalt22079: ~halts (TM_from_str "1RB0RE_1LC1RA_---1LD_0RD1LE_1RA0LF_0LD1LB") c0.
Proof. solve_cert (NG 0 100000 100000 1 4 0 0 true). Time Qed.

Lemma nonhalt22099: ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LA_0RE0RB_1LE1LC_---1LD") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 20 3200 0 3 1 0). Time Qed.

Lemma nonhalt22105: ~halts (TM_from_str "1RB0RC_1LC1RD_1RA1LD_1RE1LF_---0RA_0LA0LF") c0.
Proof. solve_cert (NG 0 30000 30000 6 1 0 0 false). Time Qed.

Lemma nonhalt22139: ~halts (TM_from_str "1RB0LA_0RC0RB_1LD1LF_1LE0LA_0LC1LA_0RD---") c0.
Proof. solve_cert (NG 0 30000 30000 1 2 6 0 true). Time Qed.

Lemma nonhalt22166: ~halts (TM_from_str "1RB0RF_1LC0RE_1RA0LD_1LA1LE_1RC1LB_---1RB") c0.
Proof. solve_cert (NG 0 100000 100000 11 0 0 0 true). Time Qed.

Lemma nonhalt22181: ~halts (TM_from_str "1RB1LB_1LC1LD_0LF1LA_---1LE_0LC0RA_1RF0RE") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 0 4 0 0). Time Qed.

Lemma nonhalt22184: ~halts (TM_from_str "1RB0LF_1RC---_1RD0RE_1LE0LD_0RA0LD_1RF1RE") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 0 4 0 0). Time Qed.

Lemma nonhalt22185: ~halts (TM_from_str "1RB0RF_1LC0LB_1RD0LB_1RA1RE_1RE1RF_0RC---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 0 4 0 0). Time Qed.

Lemma nonhalt22291: ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0RC_1LE0LD_1RA0RF_---0LC") c0.
Proof. solve_cert (NG 0 10000 10000 1 6 0 0 true). Time Qed.

Lemma nonhalt22310: ~halts (TM_from_str "1RB0RF_0LC0RA_1LC0LD_1RA1LE_0LD1LD_---0RC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 0 2 1 0). Time Qed.

Lemma nonhalt22320: ~halts (TM_from_str "1RB0RC_0LC---_1LD1RC_0LE1RA_1RF0LF_0RD0LD") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 0 8 0 0). Time Qed.

Lemma nonhalt22384: ~halts (TM_from_str "1RB1LE_1LC0LA_1RD0LB_0RA1RC_1RE0LF_---0RC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 1 6 1 0). Time Qed.

Lemma nonhalt22400: ~halts (TM_from_str "1RB0RE_1RC0LC_0LD0RA_0LE1LB_1RC0RF_1LD---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 21 3200 2 3 6 0). Time Qed.

Lemma nonhalt22487: ~halts (TM_from_str "1RB0RE_0LC0RF_0LD1LC_1RE0LF_1RA1RD_---0LD") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 3200 2 2 6 0). Time Qed.

Lemma nonhalt22499: ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_0RA1LA_1LB0LF_---0LC") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 3200 2 2 4 0). Time Qed.

Lemma nonhalt22511: ~halts (TM_from_str "1RB1RA_1RC0RB_1LD0RE_1LF1LE_1LC0LA_0LB---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 15 0 0). Time Qed.

Lemma nonhalt22512: ~halts (TM_from_str "1RB0LE_0RC---_1RD0LC_0RE1RA_1LF0RC_0LA1LE") c0.
Proof. solve_cert (NG 0 100000 100000 1 4 0 0 true). Time Qed.

Lemma nonhalt22519: ~halts (TM_from_str "1RB0RA_1LC0RC_1LE0LD_0LB---_1LF0LF_1RA1LE") c0.
Proof. solve_cert (NG 0 100000 100000 1 4 0 0 true). Time Qed.

Lemma nonhalt22524: ~halts (TM_from_str "1RB1RF_1LB0LC_1RC1RD_0RE1RA_1LB0RE_---0RB") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 3200 2 2 4 0). Time Qed.

Lemma nonhalt22526: ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1RB_---1LA_1RB0LF_0LA1LC") c0.
Proof. solve_cert (NG 0 100000 100000 1 4 0 0 true). Time Qed.

Lemma nonhalt22567: ~halts (TM_from_str "1RB1RE_0LC0RD_1LD1LC_1RA0LF_---0RF_1RD0LD") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 3200 2 2 6 0). Time Qed.

Lemma nonhalt22582: ~halts (TM_from_str "1RB0LA_1RC1LB_0RD0RA_1RE0LE_1LF1LA_---0LD") c0.
Proof. solve_cert (NG 0 100000 100000 8 0 0 0 true). Time Qed.

Lemma nonhalt22589: ~halts (TM_from_str "1RB0RF_1RC0RB_1RD0RA_1LE0RD_1LA0LE_---0LD") c0.
Proof. solve_cert (NG 0 100000 100000 3 1 4 0 true). Time Qed.

Lemma nonhalt22600: ~halts (TM_from_str "1RB1LA_0RC0RF_1LD1RA_1LE0LA_---1LB_0LA0LC") c0.
Proof. solve_cert (NG 0 10000 10000 3 0 6 0 true). Time Qed.

Lemma nonhalt22601: ~halts (TM_from_str "1RB1RE_0LC0RF_---1LD_1LE0LA_0RF0LB_1RB1RA") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 6 0 true). Time Qed.

Lemma nonhalt22602: ~halts (TM_from_str "1RB0RF_0LC0RF_1LA0LD_1LE---_1LB1LC_0RA0LE") c0.
Proof. solve_cert (NG 0 30000 30000 7 0 12 0 true). Time Qed.

Lemma nonhalt22603: ~halts (TM_from_str "1RB0LB_1LC0RE_1LF1LD_1RA0LD_0LD0RA_---1LE") c0.
Proof. solve_cert (NG 0 100000 100000 1 6 2 0 true). Time Qed.

Lemma nonhalt22604: ~halts (TM_from_str "1RB---_0RC0RB_0LD1LE_1LD0LE_1LF0LE_0LA1LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 2 3 0). Time Qed.

Lemma nonhalt22613: ~halts (TM_from_str "1RB1LA_0RC1RB_1LD0LE_1LC0RD_1LA1LF_---0LD") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 3200 2 2 4 0). Time Qed.

Lemma nonhalt22665: ~halts (TM_from_str "1RB1LF_1LB1LC_0LD1LA_0LE0LD_1RE0RB_---0LE") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 3200 2 2 4 0). Time Qed.

Lemma nonhalt22683: ~halts (TM_from_str "1RB0RA_1LC0LB_1RD0LD_1LE1RF_1LA1LB_0RA---") c0.
Proof. solve_cert (NG 0 100000 100000 3 1 4 0 true). Time Qed.

Lemma nonhalt22715: ~halts (TM_from_str "1RB1RA_1LC0LF_---0LD_0LE0LB_1RE0RA_1LB0LE") c0.
Proof. solve_cert (NG 0 30000 30000 2 6 4 0 true). Time Qed.

Lemma nonhalt22722: ~halts (TM_from_str "1RB1LC_1RC1RD_1LD0RC_0RA0LE_---0LF_1LA0RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 15 0 0). Time Qed.

Lemma nonhalt22727: ~halts (TM_from_str "1RB---_0RC0RB_0LD1LE_1LD1RC_1LF0LE_0LA1LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 2 3 0). Time Qed.

Lemma nonhalt22774: ~halts (TM_from_str "1RB1LB_1LC1LD_1RF1LA_---1LE_0LC0RA_0RE0LF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 10 3200 0 15 1 0). Time Qed.

Lemma nonhalt22778: ~halts (TM_from_str "1RB0RA_0RC1RC_1LD---_0LE0LD_0RF1RA_1RF1LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 2 3 0). Time Qed.

Lemma nonhalt22779: ~halts (TM_from_str "1RB1LC_1LA0RC_0LD1RE_1RA1LD_1LF0RA_---0LE") c0.
Proof. solve_cert (NG 0 100000 100000 2 2 6 0 true). Time Qed.

Lemma nonhalt22784: ~halts (TM_from_str "1RB1LE_0LC0RC_1RD1LA_0LA0RF_1LC0LB_---1RA") c0.
Proof. solve_cert (NG 0 30000 30000 8 0 2 0 true). Time Qed.

Lemma nonhalt22794: ~halts (TM_from_str "1RB0LF_1LC0RA_---0LD_0LE1LA_1RA0LB_0RE0LF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 3200 2 2 3 0). Time Qed.

Lemma nonhalt22815: ~halts (TM_from_str "1RB1RE_1LC0RA_0LE0LD_1LE1LF_1RA1LC_---0LB") c0.
Proof. solve_cert (NG 0 30000 30000 11 6 8 0 true). Time Qed.

Lemma nonhalt22836: ~halts (TM_from_str "1RB0RA_0RC1RC_1LD---_0LE0LD_0RF1RA_1RF0RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 2 3 0). Time Qed.

Lemma nonhalt22853: ~halts (TM_from_str "1RB0LA_0LC1RE_0LF1LD_1LA0RB_1RD0RE_---0LC") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 3 3200 1 2 0 0). Time Qed.

Lemma nonhalt22854: ~halts (TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LE1RF_---0RC") c0.
Proof. solve_cert (NG 0 3000 3000 1 2 6 0 true). Time Qed.

Lemma nonhalt22898: ~halts (TM_from_str "1RB1RC_0RC1RA_0RD1RF_1LE0LB_1LD0LA_---1RD") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 10 3200 2 3 6 0). Time Qed.

Lemma nonhalt22972: ~halts (TM_from_str "1RB0LA_1RC0LD_1RD1LA_1LE0RF_---1LF_1LB1RD") c0.
Proof. solve_cert (NG 0 100000 100000 3 1 6 0 true). Time Qed.

Lemma nonhalt22996: ~halts (TM_from_str "1RB---_0RC0RB_0LD1LE_1LD0LE_1LF1RC_0LA1LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 2 3 0). Time Qed.

Lemma nonhalt23008: ~halts (TM_from_str "1RB1LF_0RC1RD_0LD0LA_1LE0LE_0LA0RA_1LD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 3200 2 2 3 0). Time Qed.

Lemma nonhalt23081: ~halts (TM_from_str "1RB0RA_1LC0RE_0LB0LD_1LA0LF_1RA1LE_0LC---") c0.
Proof. solve_cert (NG 0 100000 100000 2 12 4 0 true). Time Qed.

Lemma nonhalt23111: ~halts (TM_from_str "1RB1LA_1LC0RC_0RF1RD_0RB0RE_1LE0LA_---0LE") c0.
Proof. solve_cert (NG 0 100000 100000 8 1 0 0 false). Time Qed.

Lemma nonhalt23112: ~halts (TM_from_str "1RB0RF_1LB1LC_1RD0LE_0RF0RB_0RC1LA_---1RE") c0.
Proof. solve_cert (NG 0 100000 100000 7 4 2 0 true). Time Qed.

Lemma nonhalt23148: ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0LB_1RA0LE_0LA0LC_---0RD") c0.
Proof. solve_cert (NG 0 30000 30000 11 6 8 0 true). Time Qed.

Lemma nonhalt23186: ~halts (TM_from_str "1RB0LD_1LC1RC_1LA0RB_1LB0LE_1RE0LF_---0RA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 10 3200 0 7 1 0). Time Qed.

Lemma nonhalt23203: ~halts (TM_from_str "1RB0LB_1LC0RB_0LF0LD_1LE0RD_1LA---_1RA0LF") c0.
Proof. solve_cert (NG 0 10000 10000 6 8 8 0 true). Time Qed.

Lemma nonhalt23209: ~halts (TM_from_str "1RB0LA_0RC0RB_1LD0LA_0RD1LE_1LF---_0LC1LA") c0.
Proof. solve_cert (NG 0 10000 10000 1 6 4 0 true). Time Qed.

Lemma nonhalt23288: ~halts (TM_from_str "1RB0RC_0LA0LF_1LD0LE_1RE0RE_1LB1RD_---0LC") c0.
Proof. solve_cert (NG 0 10000 10000 4 8 2 0 true). Time Qed.

Lemma nonhalt23316: ~halts (TM_from_str "1RB0RA_1LC0LF_1LD0LC_1LE0LB_1RA0LE_---0RE") c0.
Proof. solve_cert (NG 0 10000 10000 1 6 0 0 true). Time Qed.

Lemma nonhalt23327: ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1LA1RA_0RA1LF_0LA---") c0.
Proof. solve_cert (NG 0 100000 100000 15 2 6 0 true). Time Qed.

Lemma nonhalt23346: ~halts (TM_from_str "1RB0RE_1RC1LC_1RD0LB_1LB0RA_1LE0RF_---0LD") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 0 8 0 0). Time Qed.

Lemma nonhalt23374: ~halts (TM_from_str "1RB0RE_0LC0LF_---1LD_1RE1LB_1LF1RA_0LD1RE") c0.
Proof. solve_cert (NG 0 30000 30000 1 2 6 0 true). Time Qed.

Lemma nonhalt23388: ~halts (TM_from_str "1RB1RE_0LC0RA_---1LD_1LE0LA_0RF0LB_0LF1RA") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 6 0 true). Time Qed.

Lemma nonhalt23394: ~halts (TM_from_str "1RB1LA_1RC0LB_1RD0RF_1RE0RB_1LA0RC_---0RD") c0.
Proof. solve_cert (NG 0 100000 100000 8 0 0 0 true). Time Qed.

Lemma nonhalt23397: ~halts (TM_from_str "1RB0RA_0RC0RA_1LD0LC_0LE0LC_1LA0LF_0LB---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 24 3200 1 10 1 0). Time Qed.

Lemma nonhalt23409: ~halts (TM_from_str "1RB---_1LC0RD_0RA0LD_1LE0LB_1RF0LC_1LD0RE") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 3 3200 1 2 0 0). Time Qed.

Lemma nonhalt23435: ~halts (TM_from_str "1RB0RE_1LC0RB_0LA0LD_1LE0RC_1RF1LD_---1RA") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 4 3200 0 2 1 0). Time Qed.

Lemma nonhalt23440: ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RB_---1LE_1RF1LA_0LE1LC") c0.
Proof. solve_cert (NG 0 100000 100000 8 0 0 0 true). Time Qed.

Lemma nonhalt23443: ~halts (TM_from_str "1RB1RB_1LC0RF_1LD0LB_1RE1LC_---1RA_0RA1RD") c0.
Proof. solve_cert (NG 0 100000 100000 8 0 0 0 true). Time Qed.

Lemma nonhalt23465: ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LA_1RC0RE_0RD0RF_1RE---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 12 3200 2 10 0 0). Time Qed.

Lemma nonhalt23495: ~halts (TM_from_str "1RB1LC_0RC---_1LD0RD_0LE1LB_0LA1LF_1LE0RF") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 6 0 true). Time Qed.

Lemma nonhalt23517: ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0RD_1LA0LF_---1LD_1RA0LF") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 3 3200 1 2 0 0). Time Qed.

Lemma nonhalt23519: ~halts (TM_from_str "1RB1RC_0RC0LE_1RD0RF_1LB0LE_0LD0RA_1RA---") c0.
Proof. solve_cert (NG 0 100000 100000 4 0 24 1 true). Time Qed.

Lemma nonhalt23575: ~halts (TM_from_str "1RB---_0RC0RB_1LD0LA_1LE1LD_0LC1LF_1RB0LF") c0.
Proof. solve_cert (NG 0 30000 30000 1 2 6 0 true). Time Qed.

Lemma nonhalt23581: ~halts (TM_from_str "1RB1RA_0LC0RC_0LE0RD_1LC---_0LF0LC_1RF0RA") c0.
Proof. solve_cert (NG 0 10000 10000 2 12 2 0 true). Time Qed.

Lemma nonhalt23636: ~halts (TM_from_str "1RB0RD_1LC0RC_0LD1RA_1LE0LB_1LA1LF_---0RB") c0.
Proof. solve_cert (NG 0 100000 100000 3 1 4 0 true). Time Qed.

Lemma nonhalt23644: ~halts (TM_from_str "1RB0RE_1LC0RD_1RE0LD_0LC0RF_1RA1RE_1LD---") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 24 3200 1 13 2 0). Time Qed.

Lemma nonhalt23649: ~halts (TM_from_str "1RB---_1LC1RB_1LE0RD_1LA1RC_1LF0LB_0LD0RB") c0.
Proof. solve_cert (NG 0 30000 30000 2 6 4 0 true). Time Qed.

Lemma nonhalt23652: ~halts (TM_from_str "1RB1LF_1LC0RE_---1LD_1RE1LB_1RE1RA_0LD0LF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 10 3200 0 15 1 0). Time Qed.

Lemma nonhalt23659: ~halts (TM_from_str "1RB0RA_1LC---_1RF1LD_0LE1LC_1RC0LD_1RA0RC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 6 3200 2 2 0 0). Time Qed.

Lemma nonhalt23670: ~halts (TM_from_str "1RB0RA_1LC0RF_1RE0LD_0LB---_1LA0LF_0RC0LE") c0.
Proof. solve_cert (NG 0 30000 30000 14 6 8 0 true). Time Qed.

Lemma nonhalt23673: ~halts (TM_from_str "1RB1LF_1LC0RD_---1LD_1LE1RB_1RA0LB_1RE0LF") c0.
Proof. solve_cert (NG 0 100000 100000 2 2 6 0 true). Time Qed.

Lemma nonhalt23679: ~halts (TM_from_str "1RB---_1LC0RD_0LE1LA_1LF0RB_1LE1LF_1RD1LB") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 3200 2 2 8 0). Time Qed.

Lemma nonhalt23681: ~halts (TM_from_str "1RB0LA_1LB0LC_1LD0RE_0LE1LF_1RC1RA_1LE---") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 8 0 true). Time Qed.

Lemma nonhalt23688: ~halts (TM_from_str "1RB0LD_1RC1RE_1RD0RF_1LA0LD_1RE1RF_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 0 4 0 0). Time Qed.

Lemma nonhalt23712: ~halts (TM_from_str "1RB0LD_0RC0RF_1RD0LE_1RE0RA_1LC0LE_0RC---") c0.
Proof. solve_cert (NG 0 30000 30000 11 12 6 0 true). Time Qed.

Lemma nonhalt23723: ~halts (TM_from_str "1RB0RE_0LC0LD_1RF0RD_1LE0RC_0LB0LE_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 24 3200 2 2 0 0). Time Qed.

Lemma nonhalt23760: ~halts (TM_from_str "1RB0RE_1RC1LC_0LD1LF_---1LE_1RF0LE_1RA0LC") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 2 3200 2 13 1 0). Time Qed.

Lemma nonhalt23764: ~halts (TM_from_str "1RB1LB_0LC1RE_1LD1LC_0RB0RF_---0RA_1RA1RF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 1 3200 2 3 4 0). Time Qed.

Lemma nonhalt23778: ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RB_1LE---_0LA0RA_1RF0RD") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 4 0 true). Time Qed.

Lemma nonhalt23788: ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_0LF1LE_0LE1LD_1LA1LC") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 3 3200 2 2 2 0). Time Qed.

Lemma nonhalt23791: ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RC_1LA---_0RB0LC_1RE0LA") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 6 3200 2 3 1 0). Time Qed.

Lemma nonhalt23795: ~halts (TM_from_str "1RB1RE_1RC0RA_0LD0RF_0LE1LD_1RA0LF_---0LE") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 3200 2 2 6 0). Time Qed.

Lemma nonhalt23805: ~halts (TM_from_str "1RB0LF_1LC1RA_---1LD_1LE0LB_1RF0LE_0RD0RA") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 4 3200 0 2 1 0). Time Qed.

Lemma nonhalt23807: ~halts (TM_from_str "1RB0RF_1LC0LE_0LD0RC_1LE0RA_1RA1LC_1RD---") c0.
Proof. solve_cert (NG 0 100000 100000 1 6 2 0 true). Time Qed.

Lemma nonhalt23808: ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1RF_---0LA_1LB1LC_0RA1RC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt23810: ~halts (TM_from_str "1RB1LA_0RC0RE_0LD0RB_1LA---_1LE1LF_0LA0LD") c0.
Proof. solve_cert (NG 0 30000 30000 7 4 0 0 false). Time Qed.

Lemma nonhalt23818: ~halts (TM_from_str "1RB0RE_1LC1LD_---1LA_1RE0LD_1RF0LF_1LB0RA") c0.
Proof. solve_cert (NG 0 100000 100000 1 6 2 0 true). Time Qed.

Lemma nonhalt23841: ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LF_0RE---_1RF1LF_1RC0RA") c0.
Proof. solve_cert (NG 0 100000 100000 2 2 6 0 true). Time Qed.

Lemma nonhalt23842: ~halts (TM_from_str "1RB0LA_0RC0RB_1LD1LF_1LE1LB_0LC1LA_0RA---") c0.
Proof. solve_cert (NG 0 10000 10000 1 6 4 0 true). Time Qed.

Lemma nonhalt23848: ~halts (TM_from_str "1RB0LA_0RC0RB_1LD1LF_1LE1LF_0LC1LA_0RA---") c0.
Proof. solve_cert (NG 0 100000 100000 1 6 2 0 true). Time Qed.

Lemma nonhalt23894: ~halts (TM_from_str "1RB0RA_1LC1RE_---0LD_1RA0LF_0RD1RB_1LA1LB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt23904: ~halts (TM_from_str "1RB---_0LC0LA_1RD1LC_0RF0RE_1LE1LB_0LA0RD") c0.
Proof. solve_cert (NG 0 30000 30000 5 1 4 0 true). Time Qed.

Lemma nonhalt23927: ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RF_1RA1LE_1LC0LE_---1RA") c0.
Proof. solve_cert (NG 0 100000 100000 1 6 2 0 true). Time Qed.

Lemma nonhalt23930: ~halts (TM_from_str "1RB0LF_1LC1RA_0LE0LD_1RA0RB_1LA1LC_---0RA") c0.
Proof. solve_cert (NG 0 30000 30000 9 32 0 0 false). Time Qed.

Lemma nonhalt23938: ~halts (TM_from_str "1RB1RE_1LC0RE_0LD0LB_1RA0LF_1RD1RD_---1LB") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 3200 2 3 6 0). Time Qed.

Lemma nonhalt23948: ~halts (TM_from_str "1RB1LD_0RC1RC_1LA1RF_1RE0LB_---0RD_0RB0LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 3200 2 3 16 0). Time Qed.

Lemma nonhalt23949: ~halts (TM_from_str "1RB1RF_1RC0RC_0LD1RA_1RB0LE_---1LC_1LD0RB") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 18 3200 2 5 1 0). Time Qed.

Lemma nonhalt23955: ~halts (TM_from_str "1RB0LC_0RC---_1RD0LA_1LA0RE_1RF0RE_1LC0RD") c0.
Proof. solve_cert (NG 0 10000 10000 1 6 6 0 true). Time Qed.

Lemma nonhalt23961: ~halts (TM_from_str "1RB1RE_1RC0RD_1LD0LB_1RE0LC_0LD0RF_0RA---") c0.
Proof. solve_cert (NG 0 30000 30000 9 0 0 0 true). Time Qed.

Lemma nonhalt23981: ~halts (TM_from_str "1RB1LC_0RC0RA_0RD0LF_1LE0LE_1LA---_0LB1LE") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 24 3200 1 5 2 0). Time Qed.

Lemma nonhalt24000: ~halts (TM_from_str "1RB---_0RC0LA_1LD1RC_1LB0LE_0LC0RF_1RE0RD") c0.
Proof. solve_cert (NG 0 100000 100000 1 4 2 0 true). Time Qed.

Lemma nonhalt24053: ~halts (TM_from_str "1RB0LA_1RC0LE_1RD0RA_1RE1LE_0LF1LB_---1LA") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 2 3200 2 3 1 0). Time Qed.

Lemma nonhalt24063: ~halts (TM_from_str "1RB1RC_1LC0LB_1RF1LD_0LE1LC_1LB0RA_---0RE") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt24068: ~halts (TM_from_str "1RB---_1RC0RD_1LD0LC_0RE0LC_1RA0LF_1RF1RD") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 10 3200 0 2 2 0). Time Qed.

Lemma nonhalt24116: ~halts (TM_from_str "1RB1RC_0LC0RF_1LD0LC_1RE0LB_1RA0RE_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 24 3200 1 3 2 0). Time Qed.

Lemma nonhalt24117: ~halts (TM_from_str "1RB---_0LC1RE_0LD1LD_0RE0RF_0RA1LB_1RF0LB") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 1 3200 2 2 6 0). Time Qed.

Lemma nonhalt24123: ~halts (TM_from_str "1RB---_0LC1RE_0LD1LB_0RE0RF_0RA1LD_1RF0LB") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 1 3200 2 2 6 0). Time Qed.

Lemma nonhalt24140: ~halts (TM_from_str "1RB0LF_0LC1RE_1LC1LD_1LA0LA_0RB0RE_---0LA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 4 3200 2 3 4 0). Time Qed.

Lemma nonhalt24141: ~halts (TM_from_str "1RB0RD_1RC0RA_1RD1RE_0LE1LD_1RF0LD_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 3200 2 3 6 0). Time Qed.

Lemma nonhalt24145: ~halts (TM_from_str "1RB0RA_1LC0LC_1RD0LB_0RF1RE_0RD1LD_1RA---") c0.
Proof. solve_cert (NG 0 100000 100000 13 60 0 0 false). Time Qed.

Lemma nonhalt24156: ~halts (TM_from_str "1RB0LC_0RC---_1RD0LA_1LA1RE_1RE1RF_1RB0RF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt24163: ~halts (TM_from_str "1RB---_1LC0RE_1LE1LD_0LC0LA_1RB1RF_0RD0LB") c0.
Proof. solve_cert (NG 0 100000 100000 6 4 0 0 true). Time Qed.

Lemma nonhalt24168: ~halts (TM_from_str "1RB---_1LC1RE_1RD0LC_1LE0RC_1RF0LD_0LD1RA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 16 3200 2 2 2 0). Time Qed.

Lemma nonhalt24172: ~halts (TM_from_str "1RB0LF_0RC1RA_1LC1RD_1RE1LD_---0RF_1RC1LA") c0.
Proof. solve_cert (NG 0 100000 100000 12 60 0 0 false). Time Qed.

Lemma nonhalt24176: ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_0LC1RF_0LA1LA_0RC---") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 24 3200 1 5 0 0). Time Qed.

Lemma nonhalt24177: ~halts (TM_from_str "1RB0LF_0LC0RE_---1LD_1LE1LB_1RA0RA_1LA1LF") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 24 3200 1 5 0 0). Time Qed.

Lemma nonhalt24189: ~halts (TM_from_str "1RB0LC_1LC0RD_1RA1LA_1RC0RE_1LE0RF_---0LB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 2 4 2 0). Time Qed.

Lemma nonhalt24200: ~halts (TM_from_str "1RB1RC_0RC1RA_0RD1RF_1LE0LB_1LE0LA_---1RD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 2 4 0 0). Time Qed.

Lemma nonhalt24214: ~halts (TM_from_str "1RB0LD_0RC0RE_1RD0LE_1LA1LF_1RF---_0RA0RF") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 20 3200 2 9 1 0). Time Qed.

Lemma nonhalt24248: ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0RC_1LA0LC_0RA0RB_0LD---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 14 3200 2 3 16 0). Time Qed.

Lemma nonhalt24249: ~halts (TM_from_str "1RB0RE_1LC0LD_0RA0LD_0LB0RF_1RF---_1RC1RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 6 3200 2 1 2 0). Time Qed.

Lemma nonhalt24251: ~halts (TM_from_str "1RB1RD_1LC0RA_0LD1LB_1RA0LE_---1LF_1LA0LB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 24 3200 0 6 2 0). Time Qed.

Lemma nonhalt24259: ~halts (TM_from_str "1RB0RC_1LC1LA_0RD0LB_0LF1RE_1RD---_1RA0RF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 20 3200 2 3 1 0). Time Qed.

Lemma nonhalt24266: ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_1LB0LB_---1RF_1RD1RC") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 24 3200 1 3 2 0). Time Qed.

Lemma nonhalt24277: ~halts (TM_from_str "1RB0RC_1LC0LB_0RD0LB_1RF0LE_1RE1RC_1RA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 0 4 0 0). Time Qed.

Lemma nonhalt24302: ~halts (TM_from_str "1RB1RE_1LC0RA_---1LD_1RB0LE_1LD1RF_1LC0RB") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 16 3200 1 10 1 0). Time Qed.

Lemma nonhalt24318: ~halts (TM_from_str "1RB1RA_1LC0LF_---0LD_0LE0LB_1RE0RA_1RA0LE") c0.
Proof. solve_cert (NG 0 100000 100000 13 0 0 0 true). Time Qed.

Lemma nonhalt24319: ~halts (TM_from_str "1RB1RA_1RC0RB_1LD0RE_0LF1LE_1LC0LA_1LB---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 3200 2 2 6 0). Time Qed.

Lemma nonhalt24332: ~halts (TM_from_str "1RB---_0LC1RE_1LC1LD_1LA0LF_0RB0RE_1LD0LD") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 4 3200 2 3 4 0). Time Qed.

Lemma nonhalt24337: ~halts (TM_from_str "1RB1RD_1LC0RA_1LA0LC_1RB1RE_0RF---_0LB0RB") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 3200 2 1 4 0). Time Qed.

Lemma nonhalt24339: ~halts (TM_from_str "1RB0RE_1LB1RC_0LE1LD_1RA0LC_0LD0RF_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 18 3200 2 5 1 0). Time Qed.

Lemma nonhalt24342: ~halts (TM_from_str "1RB1LC_1RC0RA_0RD0LF_0LE0RF_1LA---_1RE0LC") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 21 3200 1 10 1 0). Time Qed.

Lemma nonhalt24348: ~halts (TM_from_str "1RB---_0LC1RE_1LC1LD_1LA0LF_0RB0RE_1LD0LF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 4 3200 2 3 4 0). Time Qed.

Lemma nonhalt24355: ~halts (TM_from_str "1RB---_1LC0RE_1RE1LD_0LB0RD_1RF0RA_1LD0LC") c0.
Proof. solve_cert (NG 0 100000 100000 1 4 4 0 true). Time Qed.

Lemma nonhalt24364: ~halts (TM_from_str "1RB0RF_1RC1RD_0LD1LC_1RE0LC_0RA---_1RA0RC") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 24 3200 1 5 0 0). Time Qed.

Lemma nonhalt24375: ~halts (TM_from_str "1RB0LA_0RC0RE_0RD1RF_1LD1LA_1RA1LC_---1RE") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 24 3200 1 5 0 0). Time Qed.

Lemma nonhalt24378: ~halts (TM_from_str "1RB1RA_1RC0RA_1LD0LF_---1LE_1LA1LF_0LB1LC") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 24 3200 1 5 0 0). Time Qed.

Lemma nonhalt24380: ~halts (TM_from_str "1RB1RE_1RC0LB_1LD1RF_1LB0LE_1LC0RE_---1RA") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 24 3200 1 5 0 0). Time Qed.

Lemma nonhalt24392: ~halts (TM_from_str "1RB0RF_0RC0RB_1RD0LE_1RE0RA_1LC0LE_1RE---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 20 3200 2 3 16 0). Time Qed.

Lemma nonhalt24393: ~halts (TM_from_str "1RB---_0RC0RD_1LD0RE_0LE1LD_1RA0LF_0LE0LC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 24 3200 2 9 1 0). Time Qed.

Lemma nonhalt24396: ~halts (TM_from_str "1RB1LE_1LC0RE_1LE1RD_1LB0RD_1RF0LA_---1RA") c0.
Proof. solve_cert (NG 0 100000 100000 1 12 2 0 true). Time Qed.

Lemma nonhalt24399: ~halts (TM_from_str "1RB0RF_1LC1RC_0RD0LC_0LB1RE_0RA---_1RA1LF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 8 3200 2 2 6 0). Time Qed.

Lemma nonhalt24428: ~halts (TM_from_str "1RB0LF_1LC0RA_1RE1LD_1LE---_1RF1LB_1LA0RF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 20 3200 2 9 1 0). Time Qed.

Lemma nonhalt24430: ~halts (TM_from_str "1RB1RD_1RC---_0RD0LE_1LE1RA_1RC0LF_0RC1LF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 1 3200 2 2 6 0). Time Qed.

Lemma nonhalt24431: ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1LA_0LE---_1LF0LF_1RA0RB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 10 3200 2 3 1 0). Time Qed.

Lemma nonhalt24434: ~halts (TM_from_str "1RB1LA_1RC1LD_1RD0RC_0LE0LA_1LF0RE_1LD---") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt24436: ~halts (TM_from_str "1RB0LF_0RC---_1RD1RC_0RE1RA_1LE0LA_0RD1LD") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 20 3200 2 9 1 0). Time Qed.

Lemma nonhalt24441: ~halts (TM_from_str "1RB0RB_0RC0RA_1LD0LC_0LE0LC_1LA0LF_0LB---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 24 3200 1 10 1 0). Time Qed.

Lemma nonhalt24451: ~halts (TM_from_str "1RB1RE_1RC0RF_1LD0LC_1RA0LC_1RE1RF_0RD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 5 3200 2 2 3 0). Time Qed.

Lemma nonhalt24452: ~halts (TM_from_str "1RB1LF_0RC0LA_0RD1RD_1RE0RB_1LB0LE_1LE---") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 18 3200 2 9 1 0). Time Qed.

Lemma nonhalt24456: ~halts (TM_from_str "1RB1LD_1RC0LB_0RD0RA_0RE1RF_1LE1LB_---1RA") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 20 3200 2 9 1 0). Time Qed.

Lemma nonhalt24470: ~halts (TM_from_str "1RB1RE_1LC0RB_0RD0LC_1LB1RA_1RD0RF_0LB---") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 24 3200 1 3 2 0). Time Qed.

Lemma nonhalt24489: ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RD_0LE1LA_0LA0RF_0RB---") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 20 3200 1 4 1 0). Time Qed.

Lemma nonhalt24495: ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_1RE1LB_1LF0RE_1RB0LE") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 20 3200 2 5 1 0). Time Qed.

Lemma nonhalt24505: ~halts (TM_from_str "1RB0RB_1LC0LE_1LE1RD_1RF1RC_0LD0LB_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 10 3200 2 3 1 0). Time Qed.

Lemma nonhalt24507: ~halts (TM_from_str "1RB1LA_1RC1RF_0RD---_1LE0RA_1RA0LF_1LA0LE") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 10 3200 2 3 6 0). Time Qed.

Lemma nonhalt24508: ~halts (TM_from_str "1RB0LF_0LC0RC_1RE1LD_0RB0LA_1RB1RC_---0LC") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 4 3200 0 4 0 0). Time Qed.

Lemma nonhalt24516: ~halts (TM_from_str "1RB0RF_1LC0RE_0RD1LD_1LB0LE_0RA0LD_---1RC") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 22 3200 2 1 3 0). Time Qed.

Lemma nonhalt24520: ~halts (TM_from_str "1RB0LE_1LC1LF_1RD0LB_0RA0RE_1RF---_0RC0RF") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 20 3200 2 4 0 0). Time Qed.

Lemma nonhalt24522: ~halts (TM_from_str "1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LA0LC_---0RA") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 20 3200 2 9 1 0). Time Qed.

Lemma nonhalt24529: ~halts (TM_from_str "1RB0LE_1LC0RB_0RA1LD_1LA---_1RC0LF_1LC1LF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 16 3200 2 8 2 0). Time Qed.

Lemma nonhalt24531: ~halts (TM_from_str "1RB1RE_1RC0LE_0LD1RD_0RA1LE_1LF0LC_---1LB") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 18 3200 2 9 1 0). Time Qed.

Lemma nonhalt24536: ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0RC_1LB1RC_1LB0LF_---0LA") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 4 3200 0 4 0 0). Time Qed.

Lemma nonhalt24541: ~halts (TM_from_str "1RB0RF_1LC0LB_1RD1RC_1LB1RE_1RE1RF_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 5 3200 2 2 3 0). Time Qed.

Lemma nonhalt24543: ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1LD_1LB---_0RF0RE_1LF0LA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 5 3200 2 2 3 0). Time Qed.

Lemma nonhalt24544: ~halts (TM_from_str "1RB0LA_1LC1RE_1LD1LB_1LA---_0RF0RE_1LF0LA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 5 3200 2 2 3 0). Time Qed.

Lemma nonhalt24547: ~halts (TM_from_str "1RB1RC_0LC0RE_1LD0LC_1RE0LB_0RA0RF_1RA---") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 16 3200 2 9 1 0). Time Qed.

Lemma nonhalt24550: ~halts (TM_from_str "1RB0RE_1LC0LA_0LD1LB_1RE1LF_1RA0LF_0LA---") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 24 3200 2 14 0 0). Time Qed.

Lemma nonhalt24559: ~halts (TM_from_str "1RB0RA_1LC0LB_1RE0LD_1LE1LF_1LA0RC_1LC---") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 20 3200 2 4 2 0). Time Qed.

Lemma nonhalt24563: ~halts (TM_from_str "1RB---_1LB0RC_0RF0LD_1LE0LF_1LC0LE_0RB1LA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 3200 2 1 8 0). Time Qed.

Lemma nonhalt24570: ~halts (TM_from_str "1RB1LD_1RC1RE_0LD1LA_1RA1LC_0RF0RB_---0RB") c0.
Proof. solve_cert (NG 0 100000 100000 3 12 0 0 true). Time Qed.

Lemma nonhalt24575: ~halts (TM_from_str "1RB0LD_0RC0LA_1RD1RA_0LE1RF_---1LC_1LB1RF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 3200 2 3 6 0). Time Qed.

Lemma nonhalt24578: ~halts (TM_from_str "1RB0LE_1RC1RD_1RD1LA_1LE0RC_---0LF_0LB1LC") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 8 3200 2 2 8 0). Time Qed.

Lemma nonhalt24583: ~halts (TM_from_str "1RB1LA_0RC0RF_1LD1RD_1LE0RA_---1LF_0LA0LD") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 24 3200 2 3 6 0). Time Qed.

Lemma nonhalt24682: ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0LA_0LE0RD_1LA0RB_1RE---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 1 3200 2 2 6 0). Time Qed.

Lemma nonhalt24700: ~halts (TM_from_str "1RB---_1RC1LE_1RD1RA_1LB0RD_0LF0LE_1RF0RD") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 3200 2 5 3 0). Time Qed.

Lemma nonhalt24701: ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RC_0LE0LD_1RE0RC_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 3200 2 5 3 0). Time Qed.

Lemma nonhalt24702: ~halts (TM_from_str "1RB1RD_1RC---_1LD0RC_1RA1LE_0LF0LE_1RF0RC") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 3200 2 5 3 0). Time Qed.

Lemma nonhalt24703: ~halts (TM_from_str "1RB1LE_1RC1RA_1RD---_1LA0RD_0LF0LE_1RF0RD") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 3200 2 5 3 0). Time Qed.

Lemma nonhalt24708: ~halts (TM_from_str "1RB0LF_1LC0RC_---1LD_0LE0LD_0RA0RF_1RF1RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 1 3200 2 4 3 0). Time Qed.

Lemma nonhalt24723: ~halts (TM_from_str "1RB1RC_1LC0RC_1RD0LC_0LE0RA_---1LF_1RB1LD") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 3200 2 1 6 0). Time Qed.

Lemma nonhalt24724: ~halts (TM_from_str "1RB0LB_1LC0RD_---1LA_0LA1RE_0RF1LC_1LF1RD") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 3200 2 1 6 0). Time Qed.

Lemma nonhalt24757: ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RB_1LE1LA_---0LA_1RC1LD") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 3200 2 1 6 0). Time Qed.

Lemma nonhalt24771: ~halts (TM_from_str "1RB1RD_0LC0RB_1RA1LC_1RE0RF_1RF---_1RC0LB") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 9 3200 1 2 1 0). Time Qed.

Lemma nonhalt24772: ~halts (TM_from_str "1RB0LA_0RC0RE_0LD1RF_0LD1LA_1LF---_1LA0RF") c0.
Proof. solve_cert (NG 0 300000 300000 3 0 8 0 true). Time Qed.

Lemma nonhalt24779: ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1LC1RE_0RC1RF_1LA---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 16 3200 2 1 16 0). Time Qed.

Lemma nonhalt24792: ~halts (TM_from_str "1RB---_1LC0RB_1RF1LD_0LE0LD_1RE0RB_1RA1RC") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 2 3200 2 5 4 0). Time Qed.

Lemma nonhalt24793: ~halts (TM_from_str "1RB1RF_1LC0RB_1RA1LD_0LE0LD_1RE0RB_1RC---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 2 3200 2 5 4 0). Time Qed.

Lemma nonhalt24799: ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB1LE_0LB1LF_1RC---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 16 3200 2 1 16 0). Time Qed.

Lemma nonhalt24819: ~halts (TM_from_str "1RB0LD_0RC0RE_1RD0LC_1LA0LD_1RF---_0RA0RF") c0.
Proof. solve_cert (CPS_LRU 1001 300000 300000 16 3200 2 2 0 0). Time Qed.

Lemma nonhalt33397: ~halts (TM_from_str "1RB0LE_0RC1RA_1RD1RE_1LC---_0RB1LF_1LB0LF") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 21 3200 1 14 1 0). Time Qed.

Lemma nonhalt33680: ~halts (TM_from_str "1RB---_1RC1LE_1RD0LD_1LB0RA_1RF0RC_1RA0LF") c0.
Proof. solve_cert (NG 0 300000 300000 7 12 8 0 true). Time Qed.

Lemma nonhalt33810: ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RB_0LE0LC_0LA1LF_0LA---") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 16 3200 0 5 1 0). Time Qed.

Lemma nonhalt33921: ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LF_0RE0LE_1RB0RE_1LD---") c0.
Proof. solve_cert (NG 0 10000 10000 10 12 8 0 true). Time Qed.

Lemma nonhalt33935: ~halts (TM_from_str "1RB1RF_1LC0LE_1RD0LB_0RA1RC_0LB0RE_0RD---") c0.
Proof. solve_cert (NG 0 10000 10000 8 12 12 0 true). Time Qed.

Lemma nonhalt34184: ~halts (TM_from_str "1RB1RA_1RC1RE_1LD1RB_1LA1LD_0LB1RF_---0RC") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 16 3200 0 5 1 0). Time Qed.

Lemma nonhalt34293: ~halts (TM_from_str "1RB1RF_1RC0LE_0RD0RB_1RE1RA_1LB0LC_0LA---") c0.
Proof. solve_cert (NG 0 3000 3000 6 12 6 0 true). Time Qed.

Lemma nonhalt34509: ~halts (TM_from_str "1RB---_1RC0LE_1RD1RE_1LE0RF_0RC1LB_0LF0LA") c0.
Proof. solve_cert (NG 0 300000 300000 6 6 8 0 true). Time Qed.

Lemma nonhalt34636: ~halts (TM_from_str "1RB0LB_1LC1RF_0RF1LD_0LE0LA_1RA---_0RB1RA") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 8 3200 2 2 8 0). Time Qed.

Lemma nonhalt34705: ~halts (TM_from_str "1RB1RE_1LC0RA_---0LD_1LA0LA_0LA0RF_1LB1RC") c0.
Proof. solve_cert (NG 0 3000 3000 2 12 12 0 true). Time Qed.

Lemma nonhalt34914: ~halts (TM_from_str "1RB0LA_1RC1LA_1RD---_0RE1LF_1RF1RA_0LB0RE") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 10 3200 1 2 1 0). Time Qed.

Lemma nonhalt35172: ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1LF_0LB1LD_1RB1RD_0RC---") c0.
Proof. solve_cert (NG 0 100000 100000 15 4 12 0 true). Time Qed.

Lemma nonhalt35662: ~halts (TM_from_str "1RB1RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0LA---") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 8 3200 2 2 8 0). Time Qed.

Lemma nonhalt35686: ~halts (TM_from_str "1RB0LE_1LC0RA_0RA0LD_1LC1LA_1RA1LF_---0LC") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 10 3200 0 14 2 0). Time Qed.

Lemma nonhalt36002: ~halts (TM_from_str "1RB1LF_0LC0RC_1LD0LC_1RE0RA_1RF1RD_1LB---") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 8 3200 2 2 8 0). Time Qed.

Lemma nonhalt36177: ~halts (TM_from_str "1RB0LB_1LC1RF_0RF1LD_0LE0LA_0LF---_0RB1RA") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 8 3200 2 2 8 0). Time Qed.

Lemma nonhalt36225: ~halts (TM_from_str "1RB---_0LC0RC_1LD0LC_1RE1LB_0RB1RF_1RE0RA") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 8 3200 2 2 8 0). Time Qed.

Lemma nonhalt36292: ~halts (TM_from_str "1RB1LF_1LC0RE_0LD1LB_0RA1LA_0RB1RA_---0LC") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 14 3200 2 1 4 0). Time Qed.

Lemma nonhalt36481: ~halts (TM_from_str "1RB0RF_0RC1LE_1RD1LF_1LE---_1LB0LE_1RA0RE") c0.
Proof. solve_cert (NG 0 10000 10000 15 12 2 0 true). Time Qed.

Lemma nonhalt36607: ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB1LF_0RB0LE_0RD---") c0.
Proof. solve_cert (NG 0 100000 100000 16 3 0 0 false). Time Qed.

Lemma nonhalt36818: ~halts (TM_from_str "1RB0LF_1LC0RA_0LA1RD_---0RE_0RF1RB_1LB0RD") c0.
Proof. solve_cert (NG 0 30000 30000 6 60 0 0 false). Time Qed.

Lemma nonhalt36852: ~halts (TM_from_str "1RB1LD_1LC0RA_1RE1LA_0LE---_1LF0RC_1LB1LF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 16 3200 2 2 12 0). Time Qed.

Lemma nonhalt36870: ~halts (TM_from_str "1RB0LA_1RC---_0RD0RA_1RE0LF_1RF1LA_1LA1RB") c0.
Proof. solve_cert (NG 0 10000 10000 11 12 2 0 true). Time Qed.

Lemma nonhalt36978: ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LE_0RE1RF_0RA1RE_0LD---") c0.
Proof. solve_cert (NG 0 10000 10000 11 12 2 0 true). Time Qed.

Lemma nonhalt37034: ~halts (TM_from_str "1RB1RC_0LC0RA_1LE0RD_1LC1RF_1RB0LC_---0RB") c0.
Proof. solve_cert (NG 0 10000 10000 11 12 2 0 true). Time Qed.

Lemma nonhalt37096: ~halts (TM_from_str "1RB0LA_0RC1RD_0LD0RA_1LE1RF_1RA0LE_---1LD") c0.
Proof. solve_cert (NG 0 10000 10000 11 12 2 0 true). Time Qed.

Lemma nonhalt37146: ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1RD_1RE1LD_---0RB_1RC1LA") c0.
Proof. solve_cert (NG 0 10000 10000 11 12 2 0 true). Time Qed.

Lemma nonhalt37149: ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0LA_1RB0LE_---0LC_1LB0RA") c0.
Proof. solve_cert (NG 0 10000 10000 11 12 2 0 true). Time Qed.

Lemma nonhalt37272: ~halts (TM_from_str "1RB1RE_1LC0RA_1RA1LD_0LE1LF_0LB1LE_0RD---") c0.
Proof. solve_cert (NG 0 10000 10000 11 12 2 0 true). Time Qed.

Lemma nonhalt37276: ~halts (TM_from_str "1RB1LB_0LC0RC_1RD1LD_1RE0LD_0RF1RA_0RA---") c0.
Proof. solve_cert (NG 0 10000 10000 11 12 2 0 true). Time Qed.

Lemma nonhalt37371: ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1LD_0RA1RD_0RD1RF_0LE---") c0.
Proof. solve_cert (NG 0 10000 10000 11 12 2 0 true). Time Qed.

Lemma nonhalt37516: ~halts (TM_from_str "1RB0RA_1LC0LB_1RA1LD_1LE1LF_0LC1LB_0RD---") c0.
Proof. solve_cert (NG 0 10000 10000 11 12 2 0 true). Time Qed.

Lemma nonhalt37544: ~halts (TM_from_str "1RB1LB_1LC1RB_---0LD_1LA1LE_1LD0RF_1LA1RE") c0.
Proof. solve_cert (NG 0 10000 10000 11 12 2 0 true). Time Qed.

Lemma nonhalt37636: ~halts (TM_from_str "1RB0RF_0LC1RE_0RD1LC_---0LE_1RA1RF_0RA0LB") c0.
Proof. solve_cert (NG 0 10000 10000 11 12 2 0 true). Time Qed.

Lemma nonhalt37966: ~halts (TM_from_str "1RB1RF_1LC1LB_0RD1RC_1LA1RE_---0RA_0LA1RE") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 11 3200 0 4 2 0). Time Qed.

Lemma nonhalt38039: ~halts (TM_from_str "1RB1LF_1RC1RB_1LD1LC_1LA0LE_---1LA_0RA1LD") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 1 3200 2 4 4 0). Time Qed.

Lemma nonhalt38199: ~halts (TM_from_str "1RB0LD_0LC0RF_1LD1LC_1RE0RB_---1RA_1LB1RE") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 3 3200 1 2 1 0). Time Qed.

Lemma nonhalt38485: ~halts (TM_from_str "1RB1LC_1RC0RD_1LA0LC_0RE0LA_1RE1RF_---0RA") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 5 3200 1 4 1 0). Time Qed.

Lemma nonhalt38586: ~halts (TM_from_str "1RB0RD_1LC0LE_1RF1RD_0RA0LB_1LB0RE_---1RC") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 5 3200 1 4 1 0). Time Qed.

Lemma nonhalt38672: ~halts (TM_from_str "1RB1RE_1LC0RF_1RD1LD_1RE0LD_1RA0RC_---1RB") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 10 3200 0 3 1 0). Time Qed.

Lemma nonhalt38845: ~halts (TM_from_str "1RB0RD_1RC---_1RD1RF_1LE1RA_1LC1LE_0LE0LF") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 24 3200 2 6 3 0). Time Qed.

Lemma nonhalt38890: ~halts (TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0LA---") c0.
Proof. solve_cert (NG 0 10000 10000 11 12 6 0 true). Time Qed.

Lemma nonhalt39025: ~halts (TM_from_str "1RB0RB_0RC0RA_1LD0LF_1LE1LA_1RA0LD_1LC---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 2 3200 0 3 0 0). Time Qed.

Lemma nonhalt39037: ~halts (TM_from_str "1RB1RD_1LC0RB_0LD1LB_1LE0LC_0RF1RE_---1RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 16 3200 2 3 16 0). Time Qed.

Lemma nonhalt39288: ~halts (TM_from_str "1RB0RC_1LC0RE_---1LD_1RE0LF_1RA0RD_0LD0LE") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 12 3200 2 5 8 0). Time Qed.

Lemma nonhalt39322: ~halts (TM_from_str "1RB---_0RC1LD_1RD1RF_0LE0RC_1RA1LF_1RE0LF") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 4 1 0). Time Qed.

Lemma nonhalt39354: ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0RF_---0LA_1LE0RD_0LE0RF") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 3200 2 1 8 0). Time Qed.

Lemma nonhalt39394: ~halts (TM_from_str "1RB0LF_1LC1RC_1LD0RC_1LE0LB_1LA1RD_---1LA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 4 1 0). Time Qed.

Lemma nonhalt39455: ~halts (TM_from_str "1RB1RE_1RC1RB_1LD0RA_1LB1LD_---1RF_0LE0LB") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 4 3200 2 2 16 0). Time Qed.

Lemma nonhalt39485: ~halts (TM_from_str "1RB1LF_1RC1RB_1LD1LC_1LA1LE_---0LA_0RA0RC") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 1 3200 2 4 4 0). Time Qed.

Lemma nonhalt39534: ~halts (TM_from_str "1RB0RB_0LC1RB_0LD1LC_1RE1LD_0RA0RF_---0RA") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 1 3200 2 2 16 0). Time Qed.

Lemma nonhalt39544: ~halts (TM_from_str "1RB0LF_0RC1RA_1RD1RF_1RE---_1LB0LE_0RB1LE") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 4 1 0). Time Qed.

Lemma nonhalt39595: ~halts (TM_from_str "1RB0LE_1LC1RA_---0LD_1RA0LA_0RD1RF_1RE0RC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 4 1 0). Time Qed.

Lemma nonhalt39626: ~halts (TM_from_str "1RB1LF_1RC1RB_1LD1LC_1LA0LE_---1LA_0RA0RC") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 1 3200 2 4 4 0). Time Qed.

Lemma nonhalt39630: ~halts (TM_from_str "1RB0LC_1LC1LE_1RD1LB_0RA1LD_0RB0LF_---0LD") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 13 3200 2 2 8 0). Time Qed.

Lemma nonhalt39673: ~halts (TM_from_str "1RB1LA_1LC0RA_1LA1LD_1LC1LE_0RD0LF_---0LA") c0.
Proof. solve_cert (RWL_mod 1001 1000 1000 22 3200 2 6 3 0). Time Qed.

Lemma nonhalt39686: ~halts (TM_from_str "1RB1RF_1LC0RC_1LE0LD_1LB0LA_1RD1RA_0RE---") c0.
Proof. solve_cert (NG 0 30000 30000 11 48 0 0 false). Time Qed.

Lemma nonhalt39704: ~halts (TM_from_str "1RB1RE_1RC1RB_1LD0RA_1LB1LD_---1RF_0LE1RC") c0.
Proof. solve_cert (RWL_mod 1001 1000 1000 21 3200 2 3 16 0). Time Qed.

Lemma nonhalt39724: ~halts (TM_from_str "1RB---_0LC0LD_1RD0LC_1RE1LB_0RF0RD_1LC0RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 15 3200 2 4 6 0). Time Qed.

Lemma nonhalt39797: ~halts (TM_from_str "1RB0LE_1RC0LD_0RD1LE_1LB0RA_---0LF_0LA1LB") c0.
Proof. solve_cert (CPS_LRU 1001 100000 100000 16 3200 0 5 1 0). Time Qed.

Lemma nonhalt39890: ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RA_0LA0LC_0LF---_0RE0LB") c0.
Proof. solve_cert (NG 0 10000 10000 11 12 6 0 true). Time Qed.

Lemma nonhalt39925: ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RB_1LA1LB_0RA0LF_---0RC") c0.
Proof. solve_cert (RWL_mod 1001 1000 1000 23 3200 2 4 8 0). Time Qed.

Lemma nonhalt39949: ~halts (TM_from_str "1RB1RE_1RC0RF_1LD1RA_1LB1LD_0LA0RC_---0LD") c0.
Proof. solve_cert (NG 0 10000 10000 11 12 6 0 true). Time Qed.

Lemma nonhalt39959: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_0LE---") c0.
Proof. solve_cert (NG 0 10000 10000 11 12 6 0 true). Time Qed.

Lemma nonhalt40021: ~halts (TM_from_str "1RB1RA_1RC1RE_1LD0LA_1LA1LD_0LB0RF_---1RC") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 1 3200 2 4 12 0). Time Qed.

Lemma nonhalt40027: ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1LC_---0LE_1LB1LF_0RE1LA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 3 3200 2 4 2 0). Time Qed.

Lemma nonhalt40041: ~halts (TM_from_str "1RB0LE_1LC0RA_1RA1LD_1LE---_1LA1LF_0LC1RE") c0.
Proof. solve_cert (NG 0 30000 30000 2 32 0 0 false). Time Qed.

Lemma nonhalt40057: ~halts (TM_from_str "1RB1RA_1RC1RE_1LD1RB_1LA1LD_0LB0RF_---1RC") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 23 3200 1 14 1 0). Time Qed.

Lemma nonhalt40059: ~halts (TM_from_str "1RB1RA_1LC0LF_1RA1LD_1LB1LE_0RD0LC_---0RA") c0.
Proof. solve_cert (NG 0 30000 30000 15 8 12 0 true). Time Qed.

Lemma nonhalt40110: ~halts (TM_from_str "1RB1RF_1RC1RA_1RD---_1LE1LF_0RB1LE_0RD0LD") c0.
Proof. solve_cert (NG 0 10000 10000 14 12 8 0 true). Time Qed.

Lemma nonhalt40115: ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LC0LB_1RD1RA_0RE1LB") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 13 3200 2 2 8 0). Time Qed.

Lemma nonhalt40127: ~halts (TM_from_str "1RB1LB_1LC0RE_1RE0LD_0LC0LB_1RA0RF_1RC---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 24 3200 2 6 12 0). Time Qed.
