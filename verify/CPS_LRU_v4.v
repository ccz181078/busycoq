From BusyCoq Require Import CTL62.





Lemma nonhalt60081: ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RB_0RA0LC_0LD1LA_1RA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 16 3200 1 14 1 0). Time Qed.



Lemma nonhalt60382: ~halts (TM_from_str "1RB0RE_0LC1LB_1LE1LD_1RA0LD_0LF0RA_1RD---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 2 3200 2 6 0 0). Time Qed.


Lemma nonhalt60541: ~halts (TM_from_str "1RB1LD_1RC0RF_0LD1RF_1LA1LE_---1LF_1RB0LA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt60627: ~halts (TM_from_str "1RB0RE_0LC1RD_1LA1LC_0RF1RE_0RA1LB_---1RD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 2 3200 2 6 0 0). Time Qed.



Lemma nonhalt61068: ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1RF_0LA1RE_---0LF_1RD0RB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.


Lemma nonhalt61174: ~halts (TM_from_str "1RB0LB_1LC1RB_---0LD_1LA1LE_1LD0RF_1RB1RE") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 1 2 1 0). Time Qed.

Lemma nonhalt61344: ~halts (TM_from_str "1RB1RF_1LC1RD_0LC1LA_0RA0RE_1LB0RB_---0LC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 1 2 1 0). Time Qed.


Lemma nonhalt61733: ~halts (TM_from_str "1RB0RE_0LC---_1LE0RD_1RE1RA_1LF0RC_1LD0LB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 5 0 0). Time Qed.

Lemma nonhalt61748: ~halts (TM_from_str "1RB0RF_1LC1RE_1RD0LC_0RE---_1LB1RA_0RA1LE") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.


Lemma nonhalt61963: ~halts (TM_from_str "1RB1RD_0LC1LE_1LD1LB_1RA0LC_1LF0RA_---0RC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.



Lemma nonhalt62308: ~halts (TM_from_str "1RB1RA_0RC1LE_0RD---_1LA1RD_1LF1LE_0LB0LF") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt62469: ~halts (TM_from_str "1RB1LD_0LC1RA_---1LA_1LE1RE_1LF0RE_0LA0LB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt62505: ~halts (TM_from_str "1RB1LB_1LC0RB_0LD1LA_1RA0LE_1LF0LD_1LC---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 2 0 0). Time Qed.

Lemma nonhalt62514: ~halts (TM_from_str "1RB0RC_1RC0LA_0RD---_1LE0LF_0LF1LE_1RA0LE") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 2 0 0). Time Qed.

Lemma nonhalt62552: ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LB_0RA0RC_1LF0RD_---0LC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 2 0 0). Time Qed.

Lemma nonhalt62662: ~halts (TM_from_str "1RB1RD_1RC0RD_1LD0LA_1RB0LE_1LF0LC_---0LB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 2 0 0). Time Qed.


Lemma nonhalt62763: ~halts (TM_from_str "1RB1RE_1LC0LE_0RD0LB_1RA1RD_1RF0LC_1RC---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 2 0 0). Time Qed.



Lemma nonhalt63129: ~halts (TM_from_str "1RB0LF_0RC1RA_0RD---_1LE0RA_1LE1LF_1RA0LA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 2 0 0). Time Qed.

Lemma nonhalt63142: ~halts (TM_from_str "1RB1LA_1RC1RF_1LD1LE_0RA0LC_1RE1RD_0RB---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 2 0 0). Time Qed.


Lemma nonhalt63218: ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RE_0RE---_1LF0LA_0LA1LF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 2 0 0). Time Qed.

Lemma nonhalt63363: ~halts (TM_from_str "1RB1RC_1LC1RF_0RA0LD_1LE0LD_1RA0LB_1RA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 13 3200 0 3 0 0). Time Qed.

Lemma nonhalt63449: ~halts (TM_from_str "1RB1LA_1RC0RF_0LD1LC_---1LE_0LA1RA_0RE1RC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt63452: ~halts (TM_from_str "1RB0RC_0LC0RD_0LD1LC_1RE1LF_0RA---_1LB0LC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 0 2 0 0). Time Qed.

Lemma nonhalt63454: ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RF_1RE0LA_1LA0RD_---0RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt63467: ~halts (TM_from_str "1RB1RE_1LC1LE_0RD0LC_1LB1RD_0RF0RA_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 20 3200 0 2 0 0). Time Qed.

Lemma nonhalt63615: ~halts (TM_from_str "1RB1LB_1RC0LB_0RD0RE_1LE1RA_0RF1LD_---1RD") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt63625: ~halts (TM_from_str "1RB0LA_0RC0RD_1LD1RF_0RE1LC_---1RC_1RA1LA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt63632: ~halts (TM_from_str "1RB0LF_1LC---_1LA1RD_1LB0RE_0RD0RF_0LA1LF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 2 14 0 0). Time Qed.

Lemma nonhalt63641: ~halts (TM_from_str "1RB1RA_0RC0RB_0LD1RA_0LE---_1RF1LE_1LC1LF") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt63833: ~halts (TM_from_str "1RB1RA_1RC0LB_0RD1LB_0RE1RF_1LE1LC_---0RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 2 0 0). Time Qed.

Lemma nonhalt63847: ~halts (TM_from_str "1RB0RE_0RC1LA_1LD0RF_0LA0LD_1LC1RF_---1RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 1 14 1 0). Time Qed.



Lemma nonhalt63951: ~halts (TM_from_str "1RB0LC_0LA0RD_1RD1LC_1RE0LF_1RA---_0RA0LA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt64029: ~halts (TM_from_str "1RB0RF_1RC0RD_1LD1RA_---0LE_1LB1LE_1LE0RF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.


Lemma nonhalt64046: ~halts (TM_from_str "1RB0RC_1LC0LC_1RD1LB_1RF0RE_---0RA_0RA1LC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt64051: ~halts (TM_from_str "1RB1RE_0LC1RC_1RA1LD_1LC0LC_1RF0RC_---0LE") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 18 3200 1 7 0 0). Time Qed.


Lemma nonhalt64090: ~halts (TM_from_str "1RB0RD_1LC1LE_1RD0LB_1RA0RC_1LC0RF_---1RE") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt64100: ~halts (TM_from_str "1RB1LC_1RC0RA_0LD0RE_1RE1LD_---0RF_1RA0LF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt64135: ~halts (TM_from_str "1RB0RB_1LC0RA_1LD0LC_1LE1RC_1LF---_1RB1LB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt64171: ~halts (TM_from_str "1RB---_1RC1LF_1RD0LC_0RE1RA_0LF0RD_1RE1LC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.


Lemma nonhalt64240: ~halts (TM_from_str "1RB1LB_1LC0RE_---0LD_0LE1LA_0LF1RE_1RA0RA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt64262: ~halts (TM_from_str "1RB0RE_1LC0LA_---1LD_0RE1LF_1RA0LE_0LD1LB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt64270: ~halts (TM_from_str "1RB1RF_0RC---_0RD0RA_1LD1LE_1RF0LE_0RA1RE") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt64298: ~halts (TM_from_str "1RB0RF_1LC1RE_1RD0LB_---0RA_1LE0LA_0RB1RC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.




Lemma nonhalt64361: ~halts (TM_from_str "1RB1RE_0LC1RA_1RD1LC_1RF0LB_0RA0RD_0RE---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt64383: ~halts (TM_from_str "1RB0RB_1RC1LC_1LD0RF_---0LE_0LF1LB_0LA1RF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt64386: ~halts (TM_from_str "1RB0LF_0RC---_1RD1RC_1LE0RA_1RE0LA_1LC0LD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.


Lemma nonhalt64405: ~halts (TM_from_str "1RB1RF_1RC0RE_1LD1RE_1LE0LD_1RA0LA_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 0 0). Time Qed.


Lemma nonhalt64451: ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1RF_---0LE_0LA0RF_1LE1RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 8 3200 1 2 1 0). Time Qed.


Lemma nonhalt64558: ~halts (TM_from_str "1RB---_1LC0RB_0LE1LD_1LA1LF_1RA0LF_1LB0LE") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 2 2 0 0). Time Qed.


Lemma nonhalt64583: ~halts (TM_from_str "1RB0RD_1RC1RE_1LD0RC_1LA0LC_---1RF_1RA1LC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 3 3200 1 2 1 0). Time Qed.

Lemma nonhalt64589: ~halts (TM_from_str "1RB1LD_0RC0RD_1LD0RA_1RE0LF_0RB1RC_---0LA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 2 1 0). Time Qed.

Lemma nonhalt64590: ~halts (TM_from_str "1RB0LE_0RC1RD_0RD0RA_1LA0RF_---0LF_1RC1LA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 2 1 0). Time Qed.

Lemma nonhalt64694: ~halts (TM_from_str "1RB1LE_1LC1RF_1RE0LD_1RC0LA_1RB1RC_0RD---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 9 3200 2 2 0 0). Time Qed.

Lemma nonhalt64706: ~halts (TM_from_str "1RB---_0RC1LF_0LD1RB_1LE0RB_0LA0LF_1LD0LC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 2 3200 2 5 1 0). Time Qed.

Lemma nonhalt64731: ~halts (TM_from_str "1RB0LC_0RC---_1RD1RB_1RE0LE_1LF0RC_0LA0LF") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 6 3200 1 10 1 0). Time Qed.


Lemma nonhalt64783: ~halts (TM_from_str "1RB0RE_1LB0LC_0LD1LC_1RD1RA_1RF0RA_---1RC") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 14 3200 0 6 0 0). Time Qed.


Lemma nonhalt64944: ~halts (TM_from_str "1RB0LC_1LA0RA_1LD1LA_1RE0RA_1RB1RF_1RE---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 16 3200 0 2 0 0). Time Qed.

Lemma nonhalt64958: ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1RE0RD_1LA0LA_1LB0RB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 2 3 1 0). Time Qed.


Lemma nonhalt65022: ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_0RF1LB_1LA0LB_0LC1RD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 2 3200 2 5 1 0). Time Qed.


Lemma nonhalt65174: ~halts (TM_from_str "1RB1LC_0RC0LA_1LD0RE_1LE1LB_1RF1LA_---0RB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 8 3200 1 2 1 0). Time Qed.


Lemma nonhalt65238: ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RC_1LE0LB_1LF0LD_1LA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 8 3200 1 2 1 0). Time Qed.

Lemma nonhalt65282: ~halts (TM_from_str "1RB0RD_1RC---_0LA0RC_1LD0LE_1LF0LE_1LB0LA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 8 3200 1 2 1 0). Time Qed.

Lemma nonhalt65304: ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0RA_0LE0RB_1LB0LF_0RB---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 8 3200 1 2 1 0). Time Qed.

Lemma nonhalt65388: ~halts (TM_from_str "1RB0RD_1RC0LE_1RD0RA_0LB1LF_---1LD_0LD0RC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 20 3200 0 4 2 0). Time Qed.

Lemma nonhalt65435: ~halts (TM_from_str "1RB0RB_1LC0RA_0LE1LD_0LC---_1LF---_1LA0LF") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt65593: ~halts (TM_from_str "1RB---_0LC1RD_1RA0LD_0RC1LE_1RF0LF_1LB0RE") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 18 3200 2 2 0 0). Time Qed.

Lemma nonhalt65675: ~halts (TM_from_str "1RB0LD_1RC0RC_1LA0RF_0RB0LE_0LB0LE_1RB---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 3 3200 2 2 2 0). Time Qed.


Lemma nonhalt65765: ~halts (TM_from_str "1RB1LE_0LC0RD_1LA1LB_1LC0RB_1LC0LF_0LB---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 24 3200 0 4 0 0). Time Qed.

Lemma nonhalt65794: ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0RB_1LA1LC_0LB---_1RD1RC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 24 3200 1 5 0 0). Time Qed.

Lemma nonhalt65804: ~halts (TM_from_str "1RB0RB_0LC0RA_1LC1LD_0LE---_0LF1LE_1LA1RC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt65823: ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RA_1LE0LF_0LA1LB_1LD---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 9 3200 1 14 1 0). Time Qed.

Lemma nonhalt65856: ~halts (TM_from_str "1RB0RB_1LC0RA_0LE1LD_0LC---_1RC1LF_1LA0LF") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt65865: ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LA_1RA0LC_0RF---_0LD1RD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 21 3200 2 2 0 0). Time Qed.


Lemma nonhalt65935: ~halts (TM_from_str "1RB0RB_1LC0RA_0LE1LD_1RC0LC_1LF---_1LA0LF") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt65983: ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1RE0RD_1LA0LA_0RB---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt66019: ~halts (TM_from_str "1RB0RF_1LC---_1RD1LC_1RA0LE_1LD1LE_1RA0RC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 14 1 0). Time Qed.


Lemma nonhalt66201: ~halts (TM_from_str "1RB0LB_1LC1RE_---1LD_0RB0LF_0RA1RF_1RB0LA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt66232: ~halts (TM_from_str "1RB0RE_1LC1LB_1RD0LC_0RA---_1LA1RF_1RC1RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 6 3200 2 2 0 0). Time Qed.

Lemma nonhalt66255: ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LF_1RD1LB_1LC0RB_1LD---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt66266: ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RA_0LB1LF_---1LD_0LD0RC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 2 12 2 0). Time Qed.

Lemma nonhalt66268: ~halts (TM_from_str "1RB0LA_0RC---_1RD0RE_1LA1LD_1LC1RF_1RA1RC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 2 10 0 0). Time Qed.


Lemma nonhalt66312: ~halts (TM_from_str "1RB0RA_1LC1LB_1LE1LD_0LB1RE_1RF0RD_---1RA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 2 3200 2 2 0 0). Time Qed.

Lemma nonhalt66330: ~halts (TM_from_str "1RB0LE_0RC1RF_1LB1RD_1RE0RD_1LA0LA_0RB---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 2 3 1 0). Time Qed.


Lemma nonhalt66419: ~halts (TM_from_str "1RB0RB_0RC1RD_1LA1LE_1LE1RE_0RF0LC_---1RB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 15 3200 1 3 0 0). Time Qed.

Lemma nonhalt66424: ~halts (TM_from_str "1RB---_0LB1RC_0RD0LE_1RE1RA_1LC1RF_0LF0RB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 2 9 1 0). Time Qed.

Lemma nonhalt66438: ~halts (TM_from_str "1RB0RA_0LC1RA_---1RD_1LE0LA_1LF0LD_1LA0LC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 0 3 0 0). Time Qed.

Lemma nonhalt66440: ~halts (TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB0RC_0RB---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 9 3200 1 2 0 0). Time Qed.


Lemma nonhalt66463: ~halts (TM_from_str "1RB0RA_0RC0RB_1LC0LD_1LE0RF_1RA0LF_0LA---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 7 3200 1 3 0 0). Time Qed.

Lemma nonhalt66487: ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LF_1LE0LB_1LB0RB_1LC---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 8 3200 2 2 2 0). Time Qed.

Lemma nonhalt66494: ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RF_1LE0RD_1LB0LD_---1RA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 3 3200 1 2 1 0). Time Qed.

Lemma nonhalt66505: ~halts (TM_from_str "1RB0LA_1LC0LD_---1LA_1LB0RE_0RF1RE_1RD1LF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 16 3200 1 3 0 0). Time Qed.

Lemma nonhalt66533: ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LF_0LB0LE_0LE---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 18 3200 1 3 0 0). Time Qed.


Lemma nonhalt66545: ~halts (TM_from_str "1RB---_1RC0RE_1LD0RA_0LE0LD_1RF1RC_0RB0RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 1 3 2 0). Time Qed.

Lemma nonhalt66652: ~halts (TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1RD---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 15 3200 0 2 0 0). Time Qed.

Lemma nonhalt66698: ~halts (TM_from_str "1RB1LE_1LC0RC_1LD1LA_0LA---_0LB0RF_1LA1RE") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 7 0 0). Time Qed.



Lemma nonhalt66755: ~halts (TM_from_str "1RB1LA_0RC1RE_0LD0RE_0LA1LF_0RB1LC_1LE---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 1 3 0 0). Time Qed.


Lemma nonhalt66767: ~halts (TM_from_str "1RB---_0LC1RD_0LD1LB_0RE0LB_0RF1RA_1LC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt66772: ~halts (TM_from_str "1RB1RA_1LC0RB_1LD0LB_0RE1LE_---1LF_1RA1LC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 0 3 1 0). Time Qed.

Lemma nonhalt66777: ~halts (TM_from_str "1RB0RA_1RC0LE_1LD1LC_1RA0LB_1LF0LC_1LB---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 1 3 0 0). Time Qed.



Lemma nonhalt66813: ~halts (TM_from_str "1RB1RF_0LC0RA_---1RD_1LE0LB_1LA0LD_1RA0LA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 3 3200 1 2 1 0). Time Qed.

Lemma nonhalt66844: ~halts (TM_from_str "1RB0LF_1LB0RC_0RB1LD_0LE1LD_1LA0LD_---0RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 2 9 1 0). Time Qed.

Lemma nonhalt66859: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA1RD_0LA---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 9 3200 1 2 0 0). Time Qed.

Lemma nonhalt66863: ~halts (TM_from_str "1RB---_1LC0LA_0LD1LB_0RE0LC_1RF0RF_1LD1RE") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 2 3200 1 4 1 0). Time Qed.

Lemma nonhalt66945: ~halts (TM_from_str "1RB0RC_1LC1LE_1RA0LD_1LA1LE_1LF0RF_---1LC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 18 3200 1 4 1 0). Time Qed.

Lemma nonhalt66952: ~halts (TM_from_str "1RB0LB_1LC0RE_0LF0LD_1LE0LA_1RA0LE_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 2 1 0). Time Qed.


Lemma nonhalt66974: ~halts (TM_from_str "1RB0LA_1RC1RB_1RD0RA_1LE0RD_0LC0LF_---1LA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 13 3200 1 2 0 0). Time Qed.

Lemma nonhalt67002: ~halts (TM_from_str "1RB0RC_1LC0RE_0RB0LD_0LB1LF_1LB1RA_0LA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 21 3200 1 3 0 0). Time Qed.




Lemma nonhalt67082: ~halts (TM_from_str "1RB0LA_0RC---_1RD1LF_0RE1RA_1LF0LC_1RE1LD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 14 3200 0 2 0 0). Time Qed.


Lemma nonhalt67100: ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0RE_---1RE_1RC1RF_0LC0LF") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 2 1 0). Time Qed.






Lemma nonhalt67119: ~halts (TM_from_str "1RB1RF_1LC0RA_1RD1LB_---1RE_0LB1RA_0LD0LF") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 2 1 0). Time Qed.




Lemma nonhalt67133: ~halts (TM_from_str "1RB1LE_0LC1RD_0LA1LA_1LB1RA_1LF0RE_1LB---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 1 2 1 0). Time Qed.

Lemma nonhalt67141: ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0RD_0LF1RE_1RF---_1RC0RF") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 6 3200 1 9 2 0). Time Qed.



Lemma nonhalt67193: ~halts (TM_from_str "1RB0LD_0RC1RB_1LD0LF_1LE---_0LF1LC_0RA1LF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 3 3200 2 2 0 0). Time Qed.

Lemma nonhalt67198: ~halts (TM_from_str "1RB0RF_1RC0LE_1RD1RB_1LB1RF_0LA1LB_1RA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 24 3200 1 3 0 0). Time Qed.


Lemma nonhalt67250: ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0RE---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 14 3200 0 2 0 0). Time Qed.

Lemma nonhalt67251: ~halts (TM_from_str "1RB0LB_1LC1LD_1RD1RC_0LE0RA_---1LF_0LB0LA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 10 3200 0 16 0 0). Time Qed.

Lemma nonhalt67253: ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0RE0RD_0LB1RA_0RC0RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 15 3200 2 4 0 0). Time Qed.

Lemma nonhalt67260: ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RC_1LE0LA_0LB1RD_---1LD") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 1 5 2 0). Time Qed.


Lemma nonhalt67296: ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LC_1RE0LC_0RB0RD_1RA---") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 14 3200 0 15 1 0). Time Qed.

Lemma nonhalt67331: ~halts (TM_from_str "1RB---_0RC1RC_1LD0RB_1LE0LF_1LA0LB_1LE0RE") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 2 3200 2 2 2 0). Time Qed.


Lemma nonhalt67342: ~halts (TM_from_str "1RB0LD_1RC0RC_1LA1RF_0LE0LD_1LB0LB_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 1 5 2 0). Time Qed.

Lemma nonhalt67346: ~halts (TM_from_str "1RB0LC_0LC1LE_1RA1LD_1LB0LA_0LF0RE_0RC---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 16 3200 1 10 1 0). Time Qed.

Lemma nonhalt67351: ~halts (TM_from_str "1RB1LE_1RC---_0RD0RC_1LD0LA_0LF1RD_1LB0LB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 20 3200 0 4 0 0). Time Qed.


Lemma nonhalt67386: ~halts (TM_from_str "1RB0LD_0RC---_1RD1RD_1RE1LE_1LF0RC_1LB0LA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 24 3200 2 2 0 0). Time Qed.

Lemma nonhalt67413: ~halts (TM_from_str "1RB1LE_0LC1LB_0LD1LB_0LE---_0LF0RF_1RF1RA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt67436: ~halts (TM_from_str "1RB1RE_0RC1RB_0RD0RF_0RE---_0RF0LF_1LF1LA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 1 3 0 0). Time Qed.



Lemma nonhalt67476: ~halts (TM_from_str "1RB1LE_1RC0RC_1RD0LA_1LA0RF_1RB1LB_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 22 3200 1 9 2 0). Time Qed.

Lemma nonhalt67477: ~halts (TM_from_str "1RB1RE_1LC0RF_1RD1LB_---0LE_0RA1RE_0RD0LB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 14 3200 1 7 0 0). Time Qed.

Lemma nonhalt67490: ~halts (TM_from_str "1RB1LB_1RC0RC_1LD0RA_---0LE_1LF1RE_1RC0LF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 2 4 0 0). Time Qed.

Lemma nonhalt67508: ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LB_0LE1RF_1LA0LB_---0RC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 0 3 1 0). Time Qed.

Lemma nonhalt67523: ~halts (TM_from_str "1RB0RF_1RC0RA_0LD---_1LE0LD_0LF1LD_1LA0RD") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 3 0 0). Time Qed.

Lemma nonhalt67529: ~halts (TM_from_str "1RB0LA_1LC0LD_0LF1LA_0RB0RE_1RD1RE_---1LB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 10 3200 2 2 0 0). Time Qed.

Lemma nonhalt67539: ~halts (TM_from_str "1RB0RC_1RC0LC_1RD0LB_1LC1RE_0RA0RF_1RC---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt67542: ~halts (TM_from_str "1RB0LA_0RC0RB_1LC0RD_1LA1LE_1LF0LF_0LD---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 1 2 1 0). Time Qed.

Lemma nonhalt67545: ~halts (TM_from_str "1RB---_1LC0RF_1RD1RC_1LE0RB_1LB0LE_1RA0RC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt67546: ~halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LE0LA_1LF0LB_1LA0LE") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 1 0). Time Qed.

Lemma nonhalt67551: ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RA_0LA1LF_0LC0LE_1LB---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 13 3200 1 2 1 0). Time Qed.


Lemma nonhalt67581: ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1LE_0LC---_1LF0LB_1RA0LE") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 2 2 0 0). Time Qed.

Lemma nonhalt67592: ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RB_1LD0LA_0LA0RD_---0RE") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 1 3 0 0). Time Qed.


Lemma nonhalt67629: ~halts (TM_from_str "1RB0RC_1LC0RF_1RE0LD_0LC1RB_1RA---_1RA0RD") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 3 3200 2 3 1 0). Time Qed.

Lemma nonhalt67656: ~halts (TM_from_str "1RB---_1RC0RB_1LD1RE_1LF0LC_0RC0LF_1RA0LF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 2 2 0 0). Time Qed.

Lemma nonhalt67685: ~halts (TM_from_str "1RB1RF_0RC0RB_1RD0LE_1RE0RA_1LC0LE_0LD---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 18 3200 1 3 0 0). Time Qed.

Lemma nonhalt67686: ~halts (TM_from_str "1RB0RA_0RC0RE_1RD0LD_1LC1LB_0LA1RF_1RA---") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 15 3200 1 2 0 0). Time Qed.


Lemma nonhalt67692: ~halts (TM_from_str "1RB0LF_1LC0RA_0LC0LD_1RD1RE_0RF1RB_0RB---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 1 3 0 0). Time Qed.





Lemma nonhalt67726: ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE---_0RF0RF_0RA1RF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 24 3200 1 15 0 0). Time Qed.

Lemma nonhalt67754: ~halts (TM_from_str "1RB1LE_1LC1RC_1LD0RB_---1LA_0RB0LF_0RF0LB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 1 0). Time Qed.



Lemma nonhalt67819: ~halts (TM_from_str "1RB---_1LC1RB_1LE0RD_1RC1RD_1LA0LF_1LE0LB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 4 1 0). Time Qed.

Lemma nonhalt67822: ~halts (TM_from_str "1RB---_1LC0RF_1RD1RC_1LE0RB_1LB0LE_1RA1LC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt67838: ~halts (TM_from_str "1RB1RD_0RC1RF_0RD---_0RE0LE_1LE1LA_0RB1RF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt67852: ~halts (TM_from_str "1RB1RE_1LC0RB_0LD0LC_1RD0LA_1RF0RF_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 0 3 0 0). Time Qed.

Lemma nonhalt67858: ~halts (TM_from_str "1RB0LF_1LC1RC_1LD0RB_---1LE_0RE1LA_0RF0LB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 1 2 1 0). Time Qed.

Lemma nonhalt67875: ~halts (TM_from_str "1RB0RE_1LC0RD_0LA1LA_1RA0RD_1LB1LF_0LE---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 11 3200 1 3 0 0). Time Qed.

Lemma nonhalt67901: ~halts (TM_from_str "1RB---_0RC1RF_1LC0LD_0LE0LF_1RF0LB_1RA0RB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 17 3200 2 2 0 0). Time Qed.

Lemma nonhalt67905: ~halts (TM_from_str "1RB1LF_1LC1RF_1LD0RC_0LE---_1RF1LB_1RC0LA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 3 3200 2 2 0 0). Time Qed.




Lemma nonhalt67931: ~halts (TM_from_str "1RB1RE_1LC0RF_---0LD_1LE1LF_1RA0RC_1RB0LD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 16 3200 0 2 0 0). Time Qed.



Lemma nonhalt67977: ~halts (TM_from_str "1RB1LC_0RC1RB_1LD0LE_1LA---_0RF1LE_1RB0LD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 3 3200 2 2 0 0). Time Qed.



Lemma nonhalt67999: ~halts (TM_from_str "1RB0LA_1LC1RD_1RF1LA_---0RE_0RF1RC_1RA0RA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 14 3200 0 2 0 0). Time Qed.

Lemma nonhalt68024: ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RE_0LE---_1LF1LD_1LA0RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 6 3200 1 10 1 0). Time Qed.

Lemma nonhalt68028: ~halts (TM_from_str "1RB---_0LB0RC_0RD1LD_0LE1RF_1LC1RA_1RE0LC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 12 3200 1 2 0 0). Time Qed.


Lemma nonhalt68051: ~halts (TM_from_str "1RB0RD_0LC0RF_0LE1LD_1LB0RB_0LF---_1LA0RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 4 3200 1 5 0 0). Time Qed.

Lemma nonhalt68059: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_0RE---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 12 3200 1 2 0 0). Time Qed.

Lemma nonhalt68063: ~halts (TM_from_str "1RB0LD_1LC1RE_0RF0LD_1RE1LF_0RC---_0LB1RA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 12 3200 1 2 0 0). Time Qed.



Lemma nonhalt68112: ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1LC---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 12 3200 1 2 0 0). Time Qed.


Lemma nonhalt68182: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_0RD---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 12 3200 1 2 0 0). Time Qed.

Lemma nonhalt68188: ~halts (TM_from_str "1RB1LB_0LC1RF_1LE1RD_0RE---_0RB0LA_1RC0LA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 12 3200 1 2 0 0). Time Qed.


Lemma nonhalt68201: ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0LE1LD_1LB0RA_0RD0RB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 12 3200 1 2 0 0). Time Qed.

Lemma nonhalt68202: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA0RB_0LA---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 12 3200 1 2 0 0). Time Qed.


Lemma nonhalt68230: ~halts (TM_from_str "1RB---_0RC1RD_0LD1RC_1LE0RA_0LE0LF_1RA1RE") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 12 3200 1 2 0 0). Time Qed.

Lemma nonhalt68234: ~halts (TM_from_str "1RB0LD_1RC---_0RD1LC_0RE1RD_1LF0RF_0LA1RA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 3 3200 1 4 1 0). Time Qed.

Lemma nonhalt68235: ~halts (TM_from_str "1RB1LE_0RC0RB_1LC0LD_1RA0LE_0LA1LF_0LE---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 7 3200 1 3 0 0). Time Qed.

Lemma nonhalt68241: ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0RD---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 12 3200 1 2 0 0). Time Qed.

Lemma nonhalt68254: ~halts (TM_from_str "1RB0LD_0RC0LE_1RD0RF_1LA0LD_---0RF_1RA0RB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 12 3200 1 2 0 0). Time Qed.

Lemma nonhalt68294: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_1LB---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 9 3200 1 2 0 0). Time Qed.

Lemma nonhalt68297: ~halts (TM_from_str "1RB---_1RC0RB_1LD1RE_0LF1RC_0RC0RF_0RA0LC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 4 1 0). Time Qed.

Lemma nonhalt68312: ~halts (TM_from_str "1RB1RF_1RC0LC_1LD0RA_0LE0LD_1RF0LA_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 6 3200 1 10 1 0). Time Qed.

Lemma nonhalt68318: ~halts (TM_from_str "1RB0RA_1RC0LE_1LD1LC_1RA0LB_1LF1RC_1LB---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 1 3 0 0). Time Qed.

Lemma nonhalt68344: ~halts (TM_from_str "1RB0RE_1LC1LB_1RD0LC_0RA---_1LA1RF_0LC1RA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 4 1 0). Time Qed.

Lemma nonhalt68349: ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RF_1LA---_1LB1LE_1RC0RA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 4 1 0). Time Qed.

Lemma nonhalt68352: ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_1RE0LA_1RA1RF_0RD---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 4 1 0). Time Qed.


Lemma nonhalt68388: ~halts (TM_from_str "1RB1RA_1RC0LB_0RD0RA_1RE0RE_1LF1LB_---1LE") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 20 3200 1 4 1 0). Time Qed.

Lemma nonhalt68422: ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RB_1LD1RA_0RB0LA_0RB---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 2 2 0 0). Time Qed.


Lemma nonhalt68440: ~halts (TM_from_str "1RB---_1LC0RB_0LA0LD_0LE0LF_1RE0RF_1RB1RF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 3 3200 1 4 1 0). Time Qed.

Lemma nonhalt68448: ~halts (TM_from_str "1RB1LD_1RC0LD_1LA0RE_1RC1LB_0RF1RA_---1RC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 12 3200 1 11 0 0). Time Qed.


Lemma nonhalt68455: ~halts (TM_from_str "1RB0LE_1RC1LE_0RD0RC_1LD0LA_0LB1LF_0LE---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 7 3200 1 3 0 0). Time Qed.

Lemma nonhalt68482: ~halts (TM_from_str "1RB1LF_1LC0RD_1RB1LA_0RC0LE_1RA---_1LD0LC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 3 2 0). Time Qed.

Lemma nonhalt68485: ~halts (TM_from_str "1RB1LD_0RC0RF_1RD0RC_1RE0LD_1LA0RA_---1RE") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 11 0 0). Time Qed.

Lemma nonhalt68504: ~halts (TM_from_str "1RB0RF_1LC---_1RD0LC_1RE0RE_0LA1RA_1LF1LC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 3 3200 2 12 2 0). Time Qed.

Lemma nonhalt68505: ~halts (TM_from_str "1RB1LB_1LA1RC_0RF0RD_1RF1LE_0LA---_0LD1RB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 9 3200 0 3 1 0). Time Qed.

Lemma nonhalt68506: ~halts (TM_from_str "1RB0RC_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 12 3200 0 4 0 0). Time Qed.


Lemma nonhalt68537: ~halts (TM_from_str "1RB1RE_0RC0RA_1LC1RD_1LE0LD_0RA1RF_---1RA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 2 2 0 0). Time Qed.

Lemma nonhalt68556: ~halts (TM_from_str "1RB---_1RC1RA_1LD0RD_1RC0LE_1LF1LD_1RB0RD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 16 3200 0 2 0 0). Time Qed.

Lemma nonhalt68558: ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RF_1LE0LC_1RA0LD_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 10 3200 0 4 0 0). Time Qed.

Lemma nonhalt68560: ~halts (TM_from_str "1RB0LF_0LC0LD_1RA1LB_1LF0RE_1RD1RE_---1LC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 24 3200 0 3 0 0). Time Qed.


Lemma nonhalt68565: ~halts (TM_from_str "1RB1RA_1LC0RE_1LA1LD_0LC1LB_1RF1LD_---1LA") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 20 3200 0 5 1 0). Time Qed.


Lemma nonhalt68585: ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1LC_1LE0LE_1LF0RB_0LA---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 2 2 0 0). Time Qed.

Lemma nonhalt68587: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_1RE---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 9 3200 1 2 0 0). Time Qed.

Lemma nonhalt68594: ~halts (TM_from_str "1RB0RB_1LC0RA_0LD1LC_1LE1LB_1RB1LF_0LA---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 22 3200 1 2 0 0). Time Qed.

Lemma nonhalt68609: ~halts (TM_from_str "1RB1RE_1LC1RD_1RD0LC_1RE---_0RF1RB_1RA0LB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 9 3200 2 2 0 0). Time Qed.

Lemma nonhalt68635: ~halts (TM_from_str "1RB0RE_1LB0RC_1RF0LD_1LE1LD_1RA1RC_---0RA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 24 3200 1 3 0 0). Time Qed.

Lemma nonhalt68637: ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LB_0LE0LC_1RF1RA_0RE---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 2 2 0 0). Time Qed.

Lemma nonhalt68638: ~halts (TM_from_str "1RB1RD_1RC0LA_1LA0RB_1LF1LE_0LA1LB_---0LD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 22 3200 0 16 0 0). Time Qed.

Lemma nonhalt68650: ~halts (TM_from_str "1RB0RF_1RC---_1RD1RA_1LE0RA_0RB0LF_0LE1RD") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 7 3200 1 3 0 0). Time Qed.

Lemma nonhalt68655: ~halts (TM_from_str "1RB0LC_1LC1LB_0RD1RC_1LE1RA_1LF1LA_---0LD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 10 3200 1 3 2 0). Time Qed.

Lemma nonhalt68671: ~halts (TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1RA---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 9 3200 1 2 0 0). Time Qed.

Lemma nonhalt68677: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_1RC---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 9 3200 1 2 0 0). Time Qed.

Lemma nonhalt68705: ~halts (TM_from_str "1RB0LF_1LC1RA_---0RD_0LE1LD_1LA1LD_0LC0RA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 21 3200 1 5 0 0). Time Qed.

Lemma nonhalt68709: ~halts (TM_from_str "1RB0LF_0RC---_1LD0RF_0LE1LC_1LF1LC_0LA1LB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 21 3200 2 2 0 0). Time Qed.

Lemma nonhalt68726: ~halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC0LD_0LC---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 9 3200 1 2 0 0). Time Qed.


Lemma nonhalt68743: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD1RE_1LA0LD_0LE0RF_1RA---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 9 3200 1 2 0 0). Time Qed.


Lemma nonhalt68748: ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1LD_1RD1LE_0LF0RB_---1RA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 8 3200 1 2 1 0). Time Qed.

Lemma nonhalt68750: ~halts (TM_from_str "1RB0RA_1LC0RA_0LF0RD_0RD0LE_1LB---_1LA1LD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 9 3200 1 2 0 0). Time Qed.



Lemma nonhalt68765: ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RD_1LB0RA_0RB0LB_1LA---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 14 3200 0 6 0 0). Time Qed.

Lemma nonhalt68772: ~halts (TM_from_str "1RB---_1RC1RB_1LD0LE_1LE0LC_1LF0RA_1RF0RB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 9 3200 1 2 0 0). Time Qed.

Lemma nonhalt68786: ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RE_1LA0LD_0RC1RF_0RA---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 14 3200 0 2 0 0). Time Qed.

Lemma nonhalt68808: ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_1RA1LD_1LA1LE_1RB0RD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 7 0 0). Time Qed.

Lemma nonhalt68820: ~halts (TM_from_str "1RB0LE_0LC0RC_1RE1LD_1LB0RD_0LF0RD_---1LA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 2 3 1 0). Time Qed.

Lemma nonhalt68823: ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_1RE1LA_0RB0RE_0LD---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 1 3 0 0). Time Qed.

Lemma nonhalt68827: ~halts (TM_from_str "1RB0RF_0RC0RB_1LD1RA_0LE---_0LF1LE_1RB1RD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 2 5 1 0). Time Qed.

Lemma nonhalt68834: ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LE_1RC0LB_0LF0RB_0LC---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 5 3200 1 14 1 0). Time Qed.

Lemma nonhalt68838: ~halts (TM_from_str "1RB0RE_0RC0LE_1LD1RA_1LB1LF_0RA0LD_1RA---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 17 3200 1 3 0 0). Time Qed.


Lemma nonhalt68854: ~halts (TM_from_str "1RB1RA_1LC0RD_1LD1LB_0RE1LF_---1RA_0LC1LC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 0 2 0 0). Time Qed.

Lemma nonhalt68873: ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0RA_1LB0LE_1RB0LD_0RB---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 16 3200 2 12 2 0). Time Qed.

Lemma nonhalt68926: ~halts (TM_from_str "1RB0LA_0RC---_1RD0RE_1LA1LD_1LC1RF_0LA1RC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 2 1 0). Time Qed.

Lemma nonhalt68940: ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_1LF0LC_0RB---_1RA0LA") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 6 3200 1 4 1 0). Time Qed.


Lemma nonhalt68962: ~halts (TM_from_str "1RB1LF_1RC0RE_1LD---_1LA0LD_1RF0RF_1RA1LD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 9 3200 1 2 0 0). Time Qed.


Lemma nonhalt68983: ~halts (TM_from_str "1RB1LE_1RC0LA_1RD1RF_1LD0RA_0LB0LE_0RB---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 8 3200 0 8 0 0). Time Qed.

Lemma nonhalt68985: ~halts (TM_from_str "1RB0RE_0LC0LA_1RA1LD_0LE0LC_1RC0LF_---0LC") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 7 3200 2 14 0 0). Time Qed.

Lemma nonhalt68997: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC0RF_1RE---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 17 3200 0 2 0 0). Time Qed.


Lemma nonhalt69042: ~halts (TM_from_str "1RB1LD_1LC0RB_0LD1LB_1RE0LF_0LA0RA_0LA---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 20 3200 2 14 0 0). Time Qed.

Lemma nonhalt69054: ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0LB_1LA1LD_1LC1LF_---0RB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 8 3200 1 2 1 0). Time Qed.

Lemma nonhalt69058: ~halts (TM_from_str "1RB---_1RC0RB_0RD0RF_1RE0LE_1LD1LC_0LB1RA") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 15 3200 1 2 0 0). Time Qed.

Lemma nonhalt69072: ~halts (TM_from_str "1RB0LF_1LC1RA_0RB0RD_---1LE_1LA1LC_0LD1RC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 8 3200 1 2 1 0). Time Qed.


Lemma nonhalt69092: ~halts (TM_from_str "1RB0LC_1LC0LD_1LA0LD_1LE0RF_1RD0RA_1RE---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 24 3200 1 15 0 0). Time Qed.

Lemma nonhalt69093: ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0LA_0LB0RC_0LF1LC_---1LB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 10 3200 0 14 2 0). Time Qed.

Lemma nonhalt69098: ~halts (TM_from_str "1RB0RC_0LC0RC_0RA1LD_0LE---_0LF0LC_1LA0LB") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 16 3200 0 5 1 0). Time Qed.

Lemma nonhalt69105: ~halts (TM_from_str "1RB0RE_0LC1RD_---1LD_1RE0LE_1RA1LF_1LB0LD") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 24 3200 0 2 1 0). Time Qed.

Lemma nonhalt69109: ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RB_1LA0RE_---1LF_0LA1RD") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 2 2 2 0). Time Qed.

Lemma nonhalt69113: ~halts (TM_from_str "1RB0RA_1LC0RB_1LF0LD_1LE---_1LB0LB_1RA0LC") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 9 3200 1 2 0 0). Time Qed.

Lemma nonhalt69121: ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_0LC0LB_1LF0RA_0RD---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 16 3200 1 15 0 0). Time Qed.

Lemma nonhalt69137: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_1RE---") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 17 3200 0 2 0 0). Time Qed.

Lemma nonhalt69138: ~halts (TM_from_str "1RB1LB_1LC---_0LD0LC_1RD1RE_1RF1LF_0RA0RF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 14 3200 0 4 0 0). Time Qed.

Lemma nonhalt69165: ~halts (TM_from_str "1RB1RE_1LC0RB_0LF0LD_1LE---_1LA0LE_0RA1LB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 14 3200 0 3 0 0). Time Qed.

Lemma nonhalt69169: ~halts (TM_from_str "1RB1LE_0LC0RD_0LA1LA_0RB1RC_0LF1LF_1LC---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 2 2 0 0). Time Qed.

Lemma nonhalt69176: ~halts (TM_from_str "1RB1RE_1RC0RA_1RD0LF_1LE0RB_---0LC_1LA0LB") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 4 3200 2 12 2 0). Time Qed.

Lemma nonhalt69178: ~halts (TM_from_str "1RB1LE_0LC0RD_0LA1LA_0RB1LE_0LF1LF_1LC---") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 5 3200 2 2 0 0). Time Qed.

Lemma nonhalt69195: ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_0RE0LE_1RF0RB_1LC0LF") c0.
Proof. solve_cert (CPS_LRU 1001 30000 30000 9 3200 1 2 0 0). Time Qed.

Lemma nonhalt69200: ~halts (TM_from_str "1RB0RF_1RC0LE_0LD1RA_---0LE_1RA1LE_1LC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 10000 10000 1 3200 0 2 1 0). Time Qed.

Lemma nonhalt69201: ~halts (TM_from_str "1RB0RF_1RC0LB_0LD1RA_---0LE_1RA1LE_1LC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 1 3200 0 12 0 0). Time Qed.

Lemma nonhalt69203: ~halts (TM_from_str "1RB0RF_1RC0RF_0LD1RA_---0LE_1RA1LE_1LC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 1 3200 0 12 0 0). Time Qed.

Lemma nonhalt69209: ~halts (TM_from_str "1RB0RF_1RC0LF_0LD1RA_---0LE_1RA1LE_1LC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 1 3200 0 12 0 0). Time Qed.

Lemma nonhalt69211: ~halts (TM_from_str "1RB0RF_1RC1LD_0LD1RA_---0LE_1RA1LE_1LC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 1 3200 0 12 0 0). Time Qed.

Lemma nonhalt69212: ~halts (TM_from_str "1RB0RF_1RC1RB_0LD1RA_---0LE_1RA1LE_1LC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 1 3200 0 12 0 0). Time Qed.

Lemma nonhalt69213: ~halts (TM_from_str "1RB0RF_1RC1RF_0LD1RA_---0LE_1RA1LE_1LC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 1 3200 0 12 0 0). Time Qed.

Lemma nonhalt69215: ~halts (TM_from_str "1RB0RF_1RC1LB_0LD1RA_---0LE_1RA1LE_1LC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 1 3200 0 12 0 0). Time Qed.

Lemma nonhalt69216: ~halts (TM_from_str "1RB0RF_1RC1LF_0LD1RA_---0LE_1RA1LE_1LC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 1 3200 0 12 0 0). Time Qed.

Lemma nonhalt69220: ~halts (TM_from_str "1RB0RF_1RC1RA_0LD1RA_---0LE_1RA1LE_1LC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 1 3200 0 12 0 0). Time Qed.

Lemma nonhalt69222: ~halts (TM_from_str "1RB0RF_1RC0LC_0LD1RA_---0LE_1RA1LE_1LC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 1 3200 0 12 0 0). Time Qed.

Lemma nonhalt69224: ~halts (TM_from_str "1RB0RF_1RC0RE_0LD1RA_---0LE_1RA1LE_1LC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 1 3200 0 12 0 0). Time Qed.

Lemma nonhalt69226: ~halts (TM_from_str "1RB0RF_1RC1RC_0LD1RA_---0LE_1RA1LE_1LC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 1 3200 0 12 0 0). Time Qed.

Lemma nonhalt69227: ~halts (TM_from_str "1RB0RF_1RC1LE_0LD1RA_---0LE_1RA1LE_1LC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 1 3200 0 12 0 0). Time Qed.

Lemma nonhalt69228: ~halts (TM_from_str "1RB0RF_1RC1RE_0LD1RA_---0LE_1RA1LE_1LC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 1 3200 0 12 0 0). Time Qed.

Lemma nonhalt69229: ~halts (TM_from_str "1RB0RF_1RC1LC_0LD1RA_---0LE_1RA1LE_1LC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 1 3200 0 12 0 0). Time Qed.

Lemma nonhalt69230: ~halts (TM_from_str "1RB0RF_1RC0LD_0LD1RA_---0LE_1RA1LE_1LC1RF") c0.
Proof. solve_cert (CPS_LRU 1001 3000 3000 1 3200 0 12 0 0). Time Qed.
