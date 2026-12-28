From BusyCoq Require Import CTL62.









































































































































































































































































Lemma nonhalt403: ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1LE1LA_0RF1LF_1RC1RA") c0.
Proof. solve_cert (CPS_LRU 10000001 3000000 3000000 35 3200 2 0 0 0). Time Qed.

Lemma nonhalt404: ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LB_0RE1LF_1LA---_0RC0LE") c0.
Proof. solve_cert (RWL_mod 10000001 10000000 10000000 12 3200 30 1 6 0). Time Qed.

Lemma nonhalt405: ~halts (TM_from_str "1RB1LE_0RC0RD_1LC1LA_---0RA_1RE1RF_0RB0LA") c0.
Proof. solve_cert (NG 0 1000000 1000000 13 120 0 0 false). Time Qed.

Lemma nonhalt406: ~halts (TM_from_str "1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF0LA_---1RE") c0.
Proof. solve_cert (RWL_mod 10000001 3000000 3000000 24 3200 6 1 8 0). Time Qed.

Lemma nonhalt407: ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LA1LF_---1RD") c0.
Proof. solve_cert (RWL_mod 10000001 3000000 3000000 24 3200 6 1 8 0). Time Qed.




Lemma nonhalt411: ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RE_0RB0LB_0LA1RF_---0RA") c0.
Proof. solve_cert (RWL_mod 10000001 3000000 3000000 24 3200 6 1 8 0). Time Qed.











Lemma nonhalt422: ~halts (TM_from_str "1RB0RB_1RC1RF_1LD0LE_---1LC_1LB1LA_0RB1LC") c0.
Proof. solve_cert (RWL_mod 10000001 3000000 3000000 24 3200 6 1 8 0). Time Qed.

Lemma nonhalt423: ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF0RC_---1LE") c0.
Proof. solve_cert (RWL_mod 10000001 3000000 3000000 24 3200 6 1 8 0). Time Qed.





Lemma nonhalt428: ~halts (TM_from_str "1RB0LD_1LC1RF_1LA1RD_0RB1LE_---0LB_0LC0RC") c0.
Proof. solve_cert (RWL_mod 10000001 3000000 3000000 24 3200 6 1 8 0). Time Qed.







Lemma nonhalt435: ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RE_0LA0LB_0RA1RF_---0RA") c0.
Proof. solve_cert (RWL_mod 10000001 3000000 3000000 24 3200 6 1 8 0). Time Qed.

Lemma nonhalt436: ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LB_---1LE") c0.
Proof. solve_cert (RWL_mod 10000001 3000000 3000000 24 3200 6 1 8 0). Time Qed.

Lemma nonhalt437: ~halts (TM_from_str "1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RC_---1RE") c0.
Proof. solve_cert (RWL_mod 10000001 3000000 3000000 24 3200 6 1 8 0). Time Qed.

Lemma nonhalt438: ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LB_0RB0RC_0LB1LF_---0LB") c0.
Proof. solve_cert (RWL_mod 10000001 3000000 3000000 24 3200 6 1 8 0). Time Qed.

Lemma nonhalt439: ~halts (TM_from_str "1RB0RB_1RC1RD_1LD0LE_1LF1LC_1LB1LA_---1RA") c0.
Proof. solve_cert (RWL_mod 10000001 3000000 3000000 24 3200 6 1 8 0). Time Qed.





Lemma nonhalt444: ~halts (TM_from_str "1RB0LD_1LC1RF_1LA1RD_0LB1LE_---0LB_0RB0RC") c0.
Proof. solve_cert (RWL_mod 10000001 3000000 3000000 24 3200 6 1 8 0). Time Qed.

Lemma nonhalt445: ~halts (TM_from_str "1RB1LD_1LC1RE_0RA0LB_1LA1LF_0RB0RC_---1RE") c0.
Proof. solve_cert (RWL_mod 10000001 3000000 3000000 24 3200 12 1 8 0). Time Qed.


Lemma nonhalt451: ~halts (TM_from_str "1RB1LA_0RC0LE_0RD---_0RE1RD_1RF0LA_1LB1LB") c0.
Proof. solve_cert (CPS_LRU 0 3000000 3000000 6 3200 3 0 0 0). Time Qed.



Lemma nonhalt454: ~halts (TM_from_str "1RB0LE_0LC1LC_0LA1RD_1RE0RD_1LF1RE_---0LB") c0.
Proof. solve_cert (CPS_LRU 1001 1000000 1000000 9 3200 1 3 0 0). Time Qed.


Lemma nonhalt456: ~halts (TM_from_str "1RB1RF_1LC0RD_---0LD_1LE0LE_0RA0LB_1RA1LD") c0.
Proof. solve_cert (CPS_LRU 1001 1000000 1000000 8 3200 1 14 1 0). Time Qed.

Lemma nonhalt457: ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RF_1LE1LD_1RF1LA_---0RA") c0.
Proof. solve_cert (CPS_LRU 1001 1000000 1000000 4 3200 1 13 2 0). Time Qed.

Lemma nonhalt459: ~halts (TM_from_str "1RB1RF_1LC1LA_---0LD_1LE0LE_0RA0LB_1RA0RD") c0.
Proof. solve_cert (CPS_LRU 1001 1000000 1000000 16 3200 0 7 1 0). Time Qed.

Lemma nonhalt460: ~halts (TM_from_str "1RB0RA_0RC0RE_1RD---_0LE1RF_1RA1LD_0RD0LF") c0.
Proof. solve_cert (CPS_LRU 1001 1000000 1000000 4 3200 1 4 1 0). Time Qed.

Lemma nonhalt463: ~halts (TM_from_str "1RB0RE_0RC---_1LD0LD_1RE0LC_1LF1RC_0RA1RF") c0.
Proof. solve_cert (CPS_LRU 1001 1000000 1000000 18 3200 2 8 2 0). Time Qed.

Lemma nonhalt464: ~halts (TM_from_str "1RB0LF_1LC1RF_0RD1RC_1RE0RB_0RF---_1LA0LA") c0.
Proof. solve_cert (CPS_LRU 1001 1000000 1000000 18 3200 2 8 2 0). Time Qed.

Lemma nonhalt465: ~halts (TM_from_str "1RB1LD_0RC1RF_1RD1RF_1LE0LD_0RC1RA_0RE---") c0.
Proof. solve_cert (CPS_LRU 1001 1000000 1000000 16 3200 0 7 1 0). Time Qed.

Lemma nonhalt466: ~halts (TM_from_str "1RB---_0RC1LE_1LD1LE_1RE0LF_1LF0RD_0RA0LC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 3200 2 4 6 0). Time Qed.

Lemma nonhalt467: ~halts (TM_from_str "1RB0RE_1LC0RE_1LA1LD_0LB---_1RF0RC_0RB0RA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 3200 2 4 6 0). Time Qed.

Lemma nonhalt468: ~halts (TM_from_str "1RB0RA_1LC0LE_0LF0LD_1LE---_1LB0RB_1RF1LA") c0.
Proof. solve_cert (CPS_LRU 1001 1000000 1000000 8 3200 2 4 0 0). Time Qed.

Lemma nonhalt477: ~halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA1LE_0LF0RA_---0LB") c0.
Proof. solve_cert (NG 0 1000000 1000000 4 16 0 0 true). Time Qed.

Lemma nonhalt478: ~halts (TM_from_str "1RB0LE_0RC1RA_0LD0RE_1LA0LA_1LC0RF_0RA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 4 16 0 0 true). Time Qed.

Lemma nonhalt479: ~halts (TM_from_str "1RB0LF_0RC0LA_1RD0RD_1LE0RA_0LB1LD_0LD---") c0.
Proof. solve_cert (NG 0 1000000 1000000 4 16 0 0 true). Time Qed.


Lemma nonhalt481: ~halts (TM_from_str "1RB0RB_1LC1RA_1LF0LD_1RA1LE_1LD0LC_---1RB") c0.
Proof. solve_cert (NG 0 1000000 1000000 2 16 0 0 true). Time Qed.


Lemma nonhalt483: ~halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA1LE_0LC1LF_0LE---") c0.
Proof. solve_cert (NG 0 1000000 1000000 12 16 0 0 true). Time Qed.


Lemma nonhalt485: ~halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA1LE_0LC1LF_1LA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 16 0 0 true). Time Qed.

Lemma nonhalt486: ~halts (TM_from_str "1RB1RA_0RC0RE_1LD1LE_1RD1LC_1RF0LC_---0RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 16 0 0 true). Time Qed.

Lemma nonhalt487: ~halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA1LE_0LC1LF_1RA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 16 0 0 true). Time Qed.

Lemma nonhalt488: ~halts (TM_from_str "1RB1LF_1LB1LC_1RD0LE_---0RB_0RC0LA_1RC0RF") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 16 0 0 true). Time Qed.

Lemma nonhalt489: ~halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA1LE_0LC1LF_1LE---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 16 0 0 true). Time Qed.

Lemma nonhalt490: ~halts (TM_from_str "1RB0LF_1RC0RC_1RD1RA_1LE1LF_---1LD_1LC1LA") c0.
Proof. solve_cert (NG 0 1000000 1000000 4 24 0 0 true). Time Qed.

Lemma nonhalt491: ~halts (TM_from_str "1RB0LF_0RC1LD_0LD0RA_1LE0RD_0LA1LC_0LC---") c0.
Proof. solve_cert (NG 0 1000000 1000000 4 24 0 0 true). Time Qed.

Lemma nonhalt492: ~halts (TM_from_str "1RB0LB_1LC0RB_0LF0LD_1LE0LD_1LA---_0RF1RB") c0.
Proof. solve_cert (NG 0 1000000 1000000 8 24 0 0 true). Time Qed.

Lemma nonhalt493: ~halts (TM_from_str "1RB0RA_1RC---_1LD0RD_1RE0LD_0RF0RA_0LF1LD") c0.
Proof. solve_cert (NG 0 1000000 1000000 8 24 0 0 true). Time Qed.

Lemma nonhalt494: ~halts (TM_from_str "1RB---_1LC0RC_1RD0LC_0RE0RF_0LE1LC_1RA0RF") c0.
Proof. solve_cert (NG 0 1000000 1000000 8 24 0 0 true). Time Qed.

Lemma nonhalt495: ~halts (TM_from_str "1RB0RA_1LC0RE_1RB0LD_1RA0LC_1RF---_1RD0RC") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 24 0 0 true). Time Qed.

Lemma nonhalt496: ~halts (TM_from_str "1RB0RC_1LC0RF_1RE1LD_0LB1LF_---0RA_0LA0RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 24 0 0 true). Time Qed.

Lemma nonhalt497: ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0RC_1LE0RF_1RD0LB_1RA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 24 0 0 true). Time Qed.

Lemma nonhalt498: ~halts (TM_from_str "1RB0LD_1RC0RB_1LD0RE_1RC0LA_1RF---_1RA0RD") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 24 0 0 true). Time Qed.

Lemma nonhalt499: ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_1LE0LB_1LF0RB_1LA0LF") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 24 0 0 true). Time Qed.

Lemma nonhalt500: ~halts (TM_from_str "1RB---_1RC0RF_1RD0LF_1RE0RD_1LF0RA_1RE0LC") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 24 0 0 true). Time Qed.



Lemma nonhalt503: ~halts (TM_from_str "1RB1RC_0LC0RF_1RB0RD_1RE---_1LF0LA_1RA0LE") c0.
Proof. solve_cert (NG 0 1000000 1000000 14 24 0 0 true). Time Qed.

Lemma nonhalt504: ~halts (TM_from_str "1RB0RC_0LC0RA_1RA1LD_0LE---_1LA0LF_1LE1LB") c0.
Proof. solve_cert (NG 0 1000000 1000000 13 20 0 0 true). Time Qed.

Lemma nonhalt505: ~halts (TM_from_str "1RB0RD_1RC0LB_0LD0RE_1LB1LD_---0RF_0RA0LB") c0.
Proof. solve_cert (NG 0 1000000 1000000 2 28 0 0 true). Time Qed.

Lemma nonhalt506: ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1RC_1RE0LB_---1RF_1RA0RD") c0.
Proof. solve_cert (NG 0 1000000 1000000 2 28 0 0 true). Time Qed.

























































































































































