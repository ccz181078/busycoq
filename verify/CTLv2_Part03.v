From BusyCoq Require Import CTL62.






































































































































Lemma nonhalt153: ~halts (TM_from_str "1RB---_1LC1RB_1LE0RD_1LA1RC_1LF0LB_0LD0RF") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 5 3200 2 2 4 0). Time Qed.

Lemma nonhalt155: ~halts (TM_from_str "1RB1RA_0LC1LE_---1LD_0RA0LE_0LF1RD_1RD1LB") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 4 0). Time Qed.

Lemma nonhalt156: ~halts (TM_from_str "1RB0RD_1LC1RF_---0LD_0LE1LD_1RA0LF_1LB0RA") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 3 3200 2 2 4 0). Time Qed.






Lemma nonhalt171: ~halts (TM_from_str "1RB0LB_0LC1RA_1RE0RD_1RC0RE_1LF1LA_---0LA") c0.
Proof. solve_cert (RWL_mod 0 400000 400000 6 3200 2 1 4 0). Time Qed.


Lemma nonhalt173: ~halts (TM_from_str "1RB0RF_1LC0LE_1RA0LD_0LE1LE_0LC0RC_1RC---") c0.
Proof. solve_cert (CPS_LRU 0 400000 400000 24 3200 2 2 1 0). Time Qed.


Lemma nonhalt188: ~halts (TM_from_str "1RB0LB_1LC0LC_1RD0RD_1LE1RC_0RA0LF_---1LA") c0.
Proof. solve_cert (CPS_LRU 0 1600000 1600000 4 3200 2 2 1 0). Time Qed.

Lemma nonhalt189: ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1RF_0LE1LD_1RE1RA_---0LA") c0.
Proof. solve_cert (CPS_LRU 0 1600000 1600000 4 3200 2 2 1 0). Time Qed.


Lemma nonhalt194: ~halts (TM_from_str "1RB1RA_1LC0RE_1LA0LD_1LB0RD_1RF1RB_---0LD") c0.
Proof. solve_cert (CPS_LRU 0 800000 800000 4 3200 1 2 2 0). Time Qed.



Lemma nonhalt198: ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LB_---1RA_1LF0RC_1LB1LC") c0.
Proof. solve_cert (CPS_LRU 0 200000 200000 6 3200 2 5 1 0). Time Qed.





Lemma nonhalt203: ~halts (TM_from_str "1RB0RF_1RC---_1RD1RF_1LE0RD_0LA1LE_0LE1RA") c0.
Proof. solve_cert (CPS_LRU 0 100000 100000 20 3200 1 2 1 0). Time Qed.



Lemma nonhalt206: ~halts (TM_from_str "1RB1RF_1LC0RB_0LD1LC_1RE0RF_1RA---_0LC1RD") c0.
Proof. solve_cert (CPS_LRU 0 100000 100000 20 3200 1 2 1 0). Time Qed.


Lemma nonhalt209: ~halts (TM_from_str "1RB0RB_0RC0RE_0LD0RA_1LE0LF_1RC1LD_0LB---") c0.
Proof. solve_cert (CPS_LRU 0 100000 100000 16 3200 0 3 1 0). Time Qed.


Lemma nonhalt212: ~halts (TM_from_str "1RB0LE_0LC0RD_1LA1LC_---0RE_0LF0RA_1RA0LF") c0.
Proof. solve_cert (CPS_LRU 0 400000 400000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt213: ~halts (TM_from_str "1RB0LA_1RC0LF_0LD0RE_1LB1LD_---0RF_0LA0RB") c0.
Proof. solve_cert (CPS_LRU 0 400000 400000 4 3200 1 2 0 0). Time Qed.

Lemma nonhalt214: ~halts (TM_from_str "1RB---_0RC1RE_0LD1RC_0LB0RA_1LF0RD_1RA0LF") c0.
Proof. solve_cert (CPS_LRU 0 400000 400000 20 3200 1 2 0 0). Time Qed.

Lemma nonhalt215: ~halts (TM_from_str "1RB1LA_0RC1LE_1RD1RC_0LA0LE_1LF0RD_---1LD") c0.
Proof. solve_cert (CPS_LRU 0 800000 800000 12 3200 1 2 0 0). Time Qed.


Lemma nonhalt275: ~halts (TM_from_str "1RB1LD_0LC1RC_1LA0RC_---0LE_0RA1LF_0RF0LB") c0.
Proof. solve_cert (CPS_LRU 0 100000 100000 7 3200 0 4 0 0). Time Qed.

Lemma nonhalt278: ~halts (TM_from_str "1RB0LC_1LA0RD_0RB0LA_0RE0LE_1RF---_1RB0RA") c0.
Proof. solve_cert (CPS_LRU 0 800000 800000 8 3200 1 3 0 0). Time Qed.


Lemma nonhalt281: ~halts (TM_from_str "1RB0LA_0LC0RE_1LA0RD_1LA0LE_1LF0RB_1LC---") c0.
Proof. solve_cert (CPS_LRU 0 800000 800000 8 3200 1 3 0 0). Time Qed.




Lemma nonhalt285: ~halts (TM_from_str "1RB---_1RC0LD_1LD0RE_1LB0LB_1RF0RE_1RB0RA") c0.
Proof. solve_cert (CPS_LRU 0 800000 800000 8 3200 1 3 0 0). Time Qed.



Lemma nonhalt298: ~halts (TM_from_str "1RB0RA_1LC0RA_0LF1LD_0LE---_0LC1LB_1LA0RA") c0.
Proof. solve_cert (CPS_LRU 0 200000 200000 12 3200 2 6 0 0). Time Qed.

Lemma nonhalt299: ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0RA_0RF1LE_0LB1LC_1LA---") c0.
Proof. solve_cert (CPS_LRU 0 200000 200000 15 3200 2 6 0 0). Time Qed.

Lemma nonhalt300: ~halts (TM_from_str "1RB1RF_1LC0RD_---0LD_1LE0LE_0RA0LB_1RA0RD") c0.
Proof. solve_cert (CPS_LRU 0 200000 200000 8 3200 2 6 0 0). Time Qed.

Lemma nonhalt301: ~halts (TM_from_str "1RB1RA_1LC1RE_---0LD_0LE1LE_0LF0RA_1RA1LB") c0.
Proof. solve_cert (CPS_LRU 0 200000 200000 15 3200 2 6 0 0). Time Qed.


Lemma nonhalt303: ~halts (TM_from_str "1RB0LD_0RC1RE_1RD0LD_1LA0LD_0RF---_0RB1RA") c0.
Proof. solve_cert (CPS_LRU 0 200000 200000 12 3200 2 6 0 0). Time Qed.

Lemma nonhalt304: ~halts (TM_from_str "1RB1RF_1LC0RD_---0LD_1LE0LE_0RA0LB_1RA0RA") c0.
Proof. solve_cert (CPS_LRU 0 200000 200000 8 3200 2 6 0 0). Time Qed.

Lemma nonhalt305: ~halts (TM_from_str "1RB0RB_1LC0RD_1LF1LD_1RE0LC_---0RA_0LA1RC") c0.
Proof. solve_cert (CPS_LRU 0 200000 200000 8 3200 2 6 0 0). Time Qed.

Lemma nonhalt306: ~halts (TM_from_str "1RB0RF_1LC0RD_1LD1LC_0RE0LC_---1RA_0RC1RF") c0.
Proof. solve_cert (CPS_LRU 0 200000 200000 16 3200 2 0 0 0). Time Qed.

Lemma nonhalt307: ~halts (TM_from_str "1RB1RA_0LC0RA_---1LD_1LE0LF_1RA0LB_0LA1LF") c0.
Proof. solve_cert (CPS_LRU 0 200000 200000 16 3200 2 0 0 0). Time Qed.

Lemma nonhalt312: ~halts (TM_from_str "1RB1RC_0RC---_1LD0RD_0RA0LE_1LF0LA_1RF1LE") c0.
Proof. solve_cert (CPS_LRU 0 100000 100000 8 3200 2 14 0 0). Time Qed.


Lemma nonhalt315: ~halts (TM_from_str "1RB0RD_0RC1RE_1LD1RE_1LB---_0RA1LF_0LE0LF") c0.
Proof. solve_cert (CPS_LRU 0 400000 400000 4 3200 2 30 0 0). Time Qed.





Lemma nonhalt320: ~halts (TM_from_str "1RB0RD_1LC0LD_1RD0LD_0LB1RE_0RF---_0RA1RF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 3 3200 2 2 3 0). Time Qed.

Lemma nonhalt321: ~halts (TM_from_str "1RB1LF_1LC0RD_0LD0LC_1LA1RE_1RA1LB_---1LE") c0.
Proof. solve_cert (NG 0 1000000 1000000 9 48 0 0 false). Time Qed.


Lemma nonhalt323: ~halts (TM_from_str "1RB1LC_0LC1RF_1LE0RD_1RC1RA_1LD0LB_0LA---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 3200 2 2 16 0). Time Qed.




Lemma nonhalt329: ~halts (TM_from_str "1RB1LC_1LA0RE_0LD---_0LB1LA_1RB0RF_1RD0RA") c0.
Proof. solve_cert (CPS_LRU 1001 1000000 1000000 4 3200 2 2 0 0). Time Qed.

Lemma nonhalt330: ~halts (TM_from_str "1RB0LA_1LC0LB_1RD0LB_0RA0RE_1RF---_0RC0RF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 22 3200 2 5 4 0). Time Qed.


Lemma nonhalt332: ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_1LE1RA_0RA1LF_0RD---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 3200 2 2 16 0). Time Qed.

Lemma nonhalt333: ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_0RC1LF_1LD1RC_0RE---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 3200 2 2 16 0). Time Qed.





Lemma nonhalt345: ~halts (TM_from_str "1RB---_1RC0RF_1LD1LE_1RB0LC_0LC1RD_0RD1RA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 3200 2 2 16 0). Time Qed.



Lemma nonhalt348: ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_0RC1RF_0LB1RC_0LE---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 3200 2 2 16 0). Time Qed.


Lemma nonhalt351: ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_0LB1LF_0RA1LB_0RE---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 3200 2 2 16 0). Time Qed.

Lemma nonhalt352: ~halts (TM_from_str "1RB0LC_0RC0RB_1RD1LE_1LA1RF_1LD1RA_---1RE") c0.
Proof. solve_cert (NG 0 1000000 1000000 9 48 0 0 false). Time Qed.

Lemma nonhalt353: ~halts (TM_from_str "1RB0RF_1LC0LB_1RE0LD_1LB1LC_1RA0RC_0RE---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 3200 2 6 12 0). Time Qed.

Lemma nonhalt354: ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0LA_0LB0RC_0LF1LC_---0RC") c0.
Proof. solve_cert (CPS_LRU 1001 1000000 1000000 16 3200 2 2 2 0). Time Qed.

Lemma nonhalt355: ~halts (TM_from_str "1RB1LF_1RC1RD_1RD0LA_0LE0RC_---1LA_0LD1LC") c0.
Proof. solve_cert (CPS_LRU 1001 1000000 1000000 16 3200 2 2 2 0). Time Qed.

Lemma nonhalt356: ~halts (TM_from_str "1RB1LC_1RC1LF_1LD0RE_0LE0LD_1LB1RA_---1LA") c0.
Proof. solve_cert (NG 0 1000000 1000000 9 48 0 0 false). Time Qed.


Lemma nonhalt358: ~halts (TM_from_str "1RB1RA_1LC0RA_---1RD_1RB1LE_1LB0LF_1LD0LA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 14 3200 2 2 6 0). Time Qed.







Lemma nonhalt365: ~halts (TM_from_str "1RB1LC_1LC0RE_1LF0LD_1LA0LE_1RB1RE_---0RE") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 14 3200 2 2 6 0). Time Qed.





Lemma nonhalt370: ~halts (TM_from_str "1RB0LD_0LC0RA_---1LD_1RE1LF_1RA1RE_0LB1LA") c0.
Proof. solve_cert (CPS_LRU 1001 1000000 1000000 16 3200 2 2 2 0). Time Qed.


Lemma nonhalt372: ~halts (TM_from_str "1RB0RC_1RC1LD_1LD0RA_0LB0LE_0RB0LF_0LB---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 2 3200 2 8 6 0). Time Qed.

Lemma nonhalt373: ~halts (TM_from_str "1RB1RF_0RC1LD_1LD0RB_0LE0LD_1RE1LA_---0RA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 2 3200 2 10 3 0). Time Qed.

Lemma nonhalt374: ~halts (TM_from_str "1RB0RC_1LC0LB_0RD1LB_0RF0LE_1RE1RC_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 2 3200 2 10 3 0). Time Qed.

Lemma nonhalt375: ~halts (TM_from_str "1RB0LF_0RC0RB_1LC1RD_1LF1LE_---0LD_0LA1RB") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 2 3200 2 10 3 0). Time Qed.

Lemma nonhalt378: ~halts (TM_from_str "1RB0RC_1RC0RF_1LD0RA_0LB0LE_0RB0LD_0LC---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 3200 2 8 4 0). Time Qed.

Lemma nonhalt380: ~halts (TM_from_str "1RB0RA_0LC1RD_0LD1LC_1RE0RB_1RF---_1RA1RB") c0.
Proof. solve_cert (CPS_LRU 10000001 3000000 3000000 20 3200 1 2 1 0). Time Qed.

Lemma nonhalt381: ~halts (TM_from_str "1RB1RA_1RC0LF_1LD0LE_---1LE_0RA0LB_0LC1RE") c0.
Proof. solve_cert (CPS_LRU 10000001 3000000 3000000 10 3200 1 2 1 0). Time Qed.






































































































































































































































































