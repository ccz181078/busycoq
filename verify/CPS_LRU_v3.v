From BusyCoq Require Import CTL62.

Lemma nonhalt40484: ~halts (TM_from_str "1RB1RF_0LC0RD_1LF1RD_0RE0LA_1LB1LA_---0LE") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 3 3200 1 2 0 0). Time Qed.

Lemma nonhalt40872: ~halts (TM_from_str "1RB0LD_1LC0RF_---1LD_1LE0LF_1RE1RC_1RB1LA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 3 3200 1 2 0 0). Time Qed.

Lemma nonhalt40913: ~halts (TM_from_str "1RB1RE_0RC1LD_1LA0RA_0LB1LE_1RF0RB_---1RC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 3 3200 1 2 0 0). Time Qed.

Lemma nonhalt41423: ~halts (TM_from_str "1RB1LD_1LB0LC_0LD0LC_1RD0RE_0RF1RA_0RB---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt41495: ~halts (TM_from_str "1RB1LF_0RC0LD_1RD1RE_1LB0LD_1RA---_1RB0RF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 16 3200 1 5 0 0). Time Qed.

Lemma nonhalt42049: ~halts (TM_from_str "1RB1LD_0RC0RD_1LD0RA_1RE0LF_0RC1RC_---0LA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 10 3200 0 7 1 0). Time Qed.

Lemma nonhalt42502: ~halts (TM_from_str "1RB0LA_1LC---_1RD1LD_0LB1RE_0RF0RE_1LF0LA") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt42753: ~halts (TM_from_str "1RB1LD_0RC---_0RD1RD_1RE1LF_1LA1RC_1LA0LA") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 3 3200 1 9 2 0). Time Qed.

Lemma nonhalt43036: ~halts (TM_from_str "1RB0RA_0LC0LA_---1LD_0LE1LE_1LF0LC_1RA1RF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 3 3200 1 9 2 0). Time Qed.

Lemma nonhalt43470: ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1RE_1LA0LB_0RF1RE_---1RB") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt45070: ~halts (TM_from_str "1RB1LE_1RC1RD_1LD1RC_---0LA_0LF1LF_1RF0RB") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 3 3200 1 9 2 0). Time Qed.

Lemma nonhalt45256: ~halts (TM_from_str "1RB0RE_1LC0RD_1LE1LD_0LC0RB_1LA0LF_1LB---") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt45760: ~halts (TM_from_str "1RB1RE_1RC1RA_0RD0RF_1LE0RB_1LF0LF_---1LA") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt45904: ~halts (TM_from_str "1RB1LB_1LC0RF_1RD0LC_0RE---_1LB1RA_0RA1LA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt45942: ~halts (TM_from_str "1RB1RE_1LC0LD_1RD0LB_0RA1RC_0RF1RE_---1RD") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt46762: ~halts (TM_from_str "1RB1LB_1LC0RE_1RA0RD_1LE1LD_1RF0LD_---0RC") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 6 3200 1 2 0 0). Time Qed.


Lemma nonhalt46835: ~halts (TM_from_str "1RB1RF_1LC0RA_1LE1LD_0LE---_1LF1RF_1LA0LB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt46838: ~halts (TM_from_str "1RB0RE_0RC0RD_0LD---_1LE1RF_1LA0LB_1RA1RF") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt46947: ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_1RE1RA_0RB0RE_0LD---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt46952: ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0LD_0RF0LC_1RC0RB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 6 3200 0 2 0 0). Time Qed.

Lemma nonhalt47020: ~halts (TM_from_str "1RB0LD_1RC---_1LD0RA_0LF1LE_1RE0LA_1RF1RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt47111: ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_1LD0LA_0LF0LE_1LA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.



Lemma nonhalt47366: ~halts (TM_from_str "1RB1LF_1RC---_1LD1RA_1LE0RD_0LF0LE_1RF0RC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.


Lemma nonhalt47453: ~halts (TM_from_str "1RB0LE_1RC1RE_0RD0RC_1LD0LA_1RD0LF_0LB---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.



Lemma nonhalt47653: ~halts (TM_from_str "1RB0RF_1LC0LE_0RB0LD_0LB0LD_1RE0RF_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt47669: ~halts (TM_from_str "1RB0RC_1LC1RE_1LF0LD_1LA1LB_0LA0RE_1RB---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt47684: ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_1LD1LE_0LA0LF_0LE---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.


Lemma nonhalt47698: ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RB_0RA0LA_0LA0RD_---0RE") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt47771: ~halts (TM_from_str "1RB0RC_1LC0RD_1LA0LB_1LC1RE_0LE1RF_1RA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.


Lemma nonhalt47917: ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RB_1LA0LB_0LF0RF_0LD---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.


Lemma nonhalt48042: ~halts (TM_from_str "1RB---_1LB0LC_0LD0LC_1RD0RE_0RB0RF_1RA0RF") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt48079: ~halts (TM_from_str "1RB0LD_0RC1RF_1LC1LD_1LE0RB_1LA---_1LF0RD") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt48106: ~halts (TM_from_str "1RB0RA_1RC---_1LC0LD_0LE0LD_1RE0RF_0RC0RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.



Lemma nonhalt48482: ~halts (TM_from_str "1RB1RE_1RC0RD_1LD0RF_---0LE_1LB1RC_1RA0RA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 10 3200 2 6 0 0). Time Qed.

Lemma nonhalt48524: ~halts (TM_from_str "1RB0LD_1RC0LF_1LD0RA_1LB1LE_1RE0LA_---1RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.


Lemma nonhalt48653: ~halts (TM_from_str "1RB---_1LC0RF_1LD1RC_0LE0LD_1RE0RB_0RA0RF") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.


Lemma nonhalt48760: ~halts (TM_from_str "1RB0LB_1RC0LE_1LD1RB_---0LA_0RA1RF_1RE0RD") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt48845: ~halts (TM_from_str "1RB1LA_0RC0RB_1LC0LD_1RA0LE_0LF0LE_1LD---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.


Lemma nonhalt49124: ~halts (TM_from_str "1RB1LE_1LC0LE_0RB0LD_0LB0LD_1RE0RF_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.


Lemma nonhalt49224: ~halts (TM_from_str "1RB0LE_0RC1LE_1LD0LF_1RB1LC_---0LD_0RD1LA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt49238: ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1LC_1RC1LD_---0RF_0LA0RB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.


Lemma nonhalt49332: ~halts (TM_from_str "1RB0RE_0RC0RD_0LD---_1LE1RF_1LA0LB_1RA1RC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt49471: ~halts (TM_from_str "1RB1LE_1RC0LB_0RD0RC_1LD0LA_1LF1RD_1LA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.


Lemma nonhalt49522: ~halts (TM_from_str "1RB1LA_1RC0LD_1LD0RB_0RA1LE_1LB1LF_0LA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 3 0 0). Time Qed.


Lemma nonhalt51334: ~halts (TM_from_str "1RB1RA_0RC1LF_0RD0RA_1LD1LE_1RC0LE_---1LB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 8 3200 1 2 0 0). Time Qed.

Lemma nonhalt51902: ~halts (TM_from_str "1RB0LA_0RC---_1RD1RF_1RE1LE_1LA1LC_0RA0RD") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 8 3200 1 2 0 0). Time Qed.

Lemma nonhalt52009: ~halts (TM_from_str "1RB1RF_0LC1RA_---1LD_0LE1LF_0RA0LC_1RE0RB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 8 3200 1 2 0 0). Time Qed.

Lemma nonhalt52341: ~halts (TM_from_str "1RB0RB_1LC0RB_1RF0LD_1LE0LA_1LA0LC_---1RB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 8 3200 1 2 0 0). Time Qed.

Lemma nonhalt52976: ~halts (TM_from_str "1RB1LD_1RC1RE_0RD1LE_1LA1RF_1LF0RB_---0LA") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 6 3200 1 2 0 0). Time Qed.

Lemma nonhalt53164: ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0RD_1RF0LE_1LD1LE_---0RA") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 6 3200 1 2 0 0). Time Qed.

Lemma nonhalt53261: ~halts (TM_from_str "1RB---_1RC1LC_1LD0RC_0LF1LE_1LB0LA_0RB0LD") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 6 3200 0 2 0 0). Time Qed.

Lemma nonhalt54796: ~halts (TM_from_str "1RB0RA_1RC0LE_1RD1RF_0LB1RA_1LB1LE_---0RD") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 6 3200 1 2 0 0). Time Qed.


Lemma nonhalt55299: ~halts (TM_from_str "1RB---_1LC1RC_1RE0LD_1RA1LC_1LF0RA_1RA0LF") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 2 3200 2 12 2 0). Time Qed.

Lemma nonhalt55402: ~halts (TM_from_str "1RB1LB_1RC0LB_0RD---_1RE1LD_0RF1LF_1LF1RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 2 3200 2 12 2 0). Time Qed.

Lemma nonhalt55405: ~halts (TM_from_str "1RB1RD_1RC0LE_1LD0RE_1LB0RA_1RF0LA_1LE---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 2 3200 2 12 2 0). Time Qed.

Lemma nonhalt55611: ~halts (TM_from_str "1RB0RB_1LC1RD_1LD0LB_0RA1LE_0LF0RC_1LC---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 6 3200 1 3 0 0). Time Qed.

Lemma nonhalt55716: ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RA_0LE1LA_1LB1LF_---0LE") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 2 3200 2 12 2 0). Time Qed.

Lemma nonhalt55794: ~halts (TM_from_str "1RB1LB_1RC0LB_0RD1LF_1RE1LB_0RF---_1LF1RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 2 3200 2 12 2 0). Time Qed.

Lemma nonhalt56266: ~halts (TM_from_str "1RB1RA_1LC1LF_1LB1LD_1LE0LC_1RA0RE_---0RE") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 2 3200 2 12 2 0). Time Qed.

Lemma nonhalt56317: ~halts (TM_from_str "1RB0LE_1RC0LE_1RD0RA_1LE0RF_1LB1LC_0LA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 3 3200 1 2 1 0). Time Qed.

Lemma nonhalt56380: ~halts (TM_from_str "1RB0RD_1RC1LC_1LA0RE_1LE1LD_1RF0LD_---0RA") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 6 3200 1 2 0 0). Time Qed.


Lemma nonhalt56551: ~halts (TM_from_str "1RB1LD_0RC0LC_1RD1RA_0LE1RF_1LA1LE_---0RB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 3 3200 1 2 1 0). Time Qed.

Lemma nonhalt56620: ~halts (TM_from_str "1RB---_1LB1RC_0RD0RC_1LD0RE_1LF0LE_1LA0LE") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 3 3200 1 2 1 0). Time Qed.

Lemma nonhalt56664: ~halts (TM_from_str "1RB---_1RC0LE_1RD0RD_1LB0RA_1LF0LE_0LB1RC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 1 5 2 0). Time Qed.

Lemma nonhalt56727: ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LA_1LF1RF_1RD0LB") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 6 3200 1 2 0 0). Time Qed.

Lemma nonhalt56742: ~halts (TM_from_str "1RB1LD_0RC0RF_1LD0LE_0LA1RC_1RA0RD_---0RD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt57115: ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RF_1LA1LB_1RA0LD_0LE---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 3 3200 1 2 1 0). Time Qed.

Lemma nonhalt57474: ~halts (TM_from_str "1RB0LE_0LC0RF_1RC1RD_1LA0LB_0RB0LD_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 3 3200 1 2 1 0). Time Qed.

Lemma nonhalt57619: ~halts (TM_from_str "1RB1LD_0RC1RC_1LC0LD_1LE0LE_1RF0RA_---1RD") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 3 3200 1 2 1 0). Time Qed.

Lemma nonhalt58252: ~halts (TM_from_str "1RB0LF_0LC0RA_---0LD_1RE1LD_1RA0LA_1LA1LB") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 6 3200 0 5 1 0). Time Qed.

Lemma nonhalt58636: ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RB_---0LE_1RF1LE_1LB1RB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 1 5 2 0). Time Qed.

Lemma nonhalt58690: ~halts (TM_from_str "1RB0RF_1RC0LC_1RD0LB_1LC1RE_0RA0RB_1RD---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 1 2 1 0). Time Qed.

Lemma nonhalt58693: ~halts (TM_from_str "1RB0RA_1RC0LA_0LD1LD_1LF0LE_---1LC_1RA1RF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 3 3200 1 5 2 0). Time Qed.


Lemma nonhalt59126: ~halts (TM_from_str "1RB1LB_1RC0RD_1LD1LC_1RE0LC_---0RF_1RA0RC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 6 3200 1 3 0 0). Time Qed.

Lemma nonhalt59597: ~halts (TM_from_str "1RB0LA_1LC1RB_1RE0LD_0RB1LF_0LF0RC_---1LA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 6 3200 1 3 0 0). Time Qed.

Lemma nonhalt59950: ~halts (TM_from_str "1RB0LD_0RC0LE_1RD1RA_1LA0RF_0LC1LB_0RB---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 6 3200 1 3 0 0). Time Qed.

Lemma nonhalt59959: ~halts (TM_from_str "1RB0RB_1LC1RD_1LD0LB_0RA0LE_0LF0LC_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 6 3200 1 3 0 0). Time Qed.
