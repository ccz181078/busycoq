From BusyCoq Require Import CTL62.



































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































Lemma nonhalt12409: ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1LC_0RA1LC_---0RF_1LF0RD") c0.
Proof. solve_cert (NG 0 300000 300000 16 2 6 0 true). Time Qed.

Lemma nonhalt12410: ~halts (TM_from_str "1RB1LD_0LC0RE_1RD0RD_1LA0LD_0RC1RF_---0RC") c0.
Proof. solve_cert (NG 0 300000 300000 12 1 12 0 true). Time Qed.



Lemma nonhalt12415: ~halts (TM_from_str "1RB0RF_1LC0RE_---1LD_1RB1LF_1RA1RE_1LD0LB") c0.
Proof. solve_cert (NG 0 100000 100000 4 1 6 0 true). Time Qed.


Lemma nonhalt12418: ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_1LA1LD_1RF0LC_---1LD") c0.
Proof. solve_cert (NG 0 100000 100000 14 2 12 0 true). Time Qed.

Lemma nonhalt12419: ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0RA_---0RE_1RC1LF_1LE0LC") c0.
Proof. solve_cert (NG 0 100000 100000 4 1 6 0 true). Time Qed.





Lemma nonhalt12431: ~halts (TM_from_str "1RB0RC_1RC0RE_0LD1RA_0LE1LD_1RF0LE_0LC---") c0.
Proof. solve_cert (NG 0 100000 100000 4 2 12 0 true). Time Qed.

Lemma nonhalt12439: ~halts (TM_from_str "1RB0LD_1RC0LF_1RD0RB_1LE1LA_---1LA_0RA1LB") c0.
Proof. solve_cert (NG 0 300000 300000 10 1 8 0 true). Time Qed.

Lemma nonhalt12440: ~halts (TM_from_str "1RB1LA_0LC0RF_0LA1RD_1RE0RB_1RC---_1LF0LD") c0.
Proof. solve_cert (NG 0 30000 30000 11 2 4 0 true). Time Qed.

Lemma nonhalt12442: ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE0LB_0LC---_0RB0RA") c0.
Proof. solve_cert (NG 0 30000 30000 9 2 8 0 true). Time Qed.


Lemma nonhalt12447: ~halts (TM_from_str "1RB0LE_0RC1RE_0LD0RF_1LE0RA_1LA0LA_0RD---") c0.
Proof. solve_cert (NG 0 30000 30000 13 1 12 0 true). Time Qed.


Lemma nonhalt12450: ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1RC_0RD1RF_0RE---") c0.
Proof. solve_cert (NG 0 300000 300000 10 2 8 0 true). Time Qed.


Lemma nonhalt12453: ~halts (TM_from_str "1RB0LB_1RC0RB_0LD0RA_1LB1LE_0LD1LF_1LC---") c0.
Proof. solve_cert (NG 0 300000 300000 16 0 12 0 true). Time Qed.

Lemma nonhalt12454: ~halts (TM_from_str "1RB0LA_0RC1RE_1LD0RC_1LA0RF_---1RD_1RA0LA") c0.
Proof. solve_cert (NG 0 300000 300000 16 0 12 0 true). Time Qed.



Lemma nonhalt12459: ~halts (TM_from_str "1RB1RE_0LC1LB_---1LD_1RE1LF_1RF0RD_1RA0LB") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 0 0 0 true). Time Qed.

Lemma nonhalt12461: ~halts (TM_from_str "1RB1LC_1LC1RD_1LD0LB_1LA0RE_0RF1RE_---1RB") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 0 0 0 true). Time Qed.

Lemma nonhalt12464: ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LF_0LC0LE_0LD---_1LC0RA") c0.
Proof. solve_cert (NG 0 300000 300000 13 2 6 0 true). Time Qed.

Lemma nonhalt12465: ~halts (TM_from_str "1RB1RD_1LC1LD_1RA0LB_0RE0RC_1RB1RF_1RA---") c0.
Proof. solve_cert (NG 0 100000 100000 16 1 12 0 true). Time Qed.

Lemma nonhalt12466: ~halts (TM_from_str "1RB1RA_1LC0RA_0LE0RD_1LF0LC_1LD0RB_0RA---") c0.
Proof. solve_cert (NG 0 30000 30000 7 2 6 0 true). Time Qed.

Lemma nonhalt12468: ~halts (TM_from_str "1RB---_1RC0LE_1RD0RE_1LB0LF_1RF0LD_0RB0RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 13 2 4 0 true). Time Qed.

Lemma nonhalt12469: ~halts (TM_from_str "1RB1LE_0RC0RD_0LD1RA_1RE1RD_1LF0LA_---1LE") c0.
Proof. solve_cert (NG 0 300000 300000 13 1 4 0 true). Time Qed.

Lemma nonhalt12470: ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1LD_1RE1LA_1LC1RA_---0LC") c0.
Proof. solve_cert (NG 0 300000 300000 11 0 8 0 true). Time Qed.

Lemma nonhalt12472: ~halts (TM_from_str "1RB1RF_1LC---_0LD1LD_1RE0LC_1RA1LF_1RF0RE") c0.
Proof. solve_cert (NG 0 100000 100000 6 2 4 0 true). Time Qed.

Lemma nonhalt12474: ~halts (TM_from_str "1RB1RF_1RC1RA_1RD0RF_0LE---_0LF1LE_1RA0LC") c0.
Proof. solve_cert (NG 0 300000 300000 7 2 8 0 true). Time Qed.

Lemma nonhalt12477: ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LB_0LE1LD_1RA1LF_0LC---") c0.
Proof. solve_cert (NG 0 30000 30000 16 2 6 0 true). Time Qed.

Lemma nonhalt12479: ~halts (TM_from_str "1RB0LD_1RC1RA_1RD1RB_1RE0RA_0LF---_0LA1LF") c0.
Proof. solve_cert (NG 0 300000 300000 7 2 8 0 true). Time Qed.

Lemma nonhalt12480: ~halts (TM_from_str "1RB---_1LC0RE_1LE0LD_1RD1RA_0RF0LC_1RC1RE") c0.
Proof. solve_cert (NG 0 1000000 1000000 11 2 4 0 true). Time Qed.


Lemma nonhalt12483: ~halts (TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB0LD_0RB---") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 2 12 0 true). Time Qed.



Lemma nonhalt12489: ~halts (TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB1LE_0RB---") c0.
Proof. solve_cert (NG 0 300000 300000 12 1 12 0 true). Time Qed.

Lemma nonhalt12490: ~halts (TM_from_str "1RB1LF_1RC0LB_0RD0RC_1RE0RD_0LA1LB_0LE---") c0.
Proof. solve_cert (NG 0 100000 100000 15 2 8 0 true). Time Qed.



Lemma nonhalt12499: ~halts (TM_from_str "1RB0RE_1LC1LD_---1LD_1RE0LB_1RA0LF_0RD1LE") c0.
Proof. solve_cert (NG 0 100000 100000 13 2 6 0 true). Time Qed.

Lemma nonhalt12500: ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0RA_1RC0LA_0RF---_1RA0RB") c0.
Proof. solve_cert (NG 0 300000 300000 10 6 4 0 true). Time Qed.

Lemma nonhalt12507: ~halts (TM_from_str "1RB0LE_0RC0RA_0LD1RF_1LA0LD_1LD1RF_0RB---") c0.
Proof. solve_cert (NG 0 10000 10000 3 8 0 0 true). Time Qed.


Lemma nonhalt12510: ~halts (TM_from_str "1RB0RE_1LC1RE_---1LD_1LE1LA_1RA1LF_0LD1LB") c0.
Proof. solve_cert (NG 0 10000 10000 3 6 4 0 true). Time Qed.

Lemma nonhalt12515: ~halts (TM_from_str "1RB0RC_1LC0LB_1RE0LD_1LB1RF_0RD0RC_0RA---") c0.
Proof. solve_cert (NG 0 10000 10000 5 8 2 0 true). Time Qed.

Lemma nonhalt12517: ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RA_0LE0LC_0RB1LF_0LD---") c0.
Proof. solve_cert (NG 0 30000 30000 1 8 2 0 true). Time Qed.

Lemma nonhalt12518: ~halts (TM_from_str "1RB1LF_1LC0RE_0LD1LB_1LA0RA_0RA0LB_1RD---") c0.
Proof. solve_cert (NG 0 30000 30000 4 6 2 0 true). Time Qed.

Lemma nonhalt12522: ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1LD_1LC0RE_0RB1RF_---0RB") c0.
Proof. solve_cert (NG 0 10000 10000 7 12 2 0 true). Time Qed.

Lemma nonhalt12524: ~halts (TM_from_str "1RB1RF_0LC0RF_1RE1LD_0LC0RA_1RD---_1LC1RA") c0.
Proof. solve_cert (NG 0 10000 10000 6 6 6 0 true). Time Qed.

Lemma nonhalt12526: ~halts (TM_from_str "1RB---_0RC0RB_0LD0RE_1RE0LE_0LF0RA_1LD1RF") c0.
Proof. solve_cert (NG 0 10000 10000 3 8 6 0 true). Time Qed.

Lemma nonhalt12527: ~halts (TM_from_str "1RB0LF_1LC0RA_1RD1LC_---1RE_0RC1RA_1LC1LA") c0.
Proof. solve_cert (NG 0 300000 300000 1 6 0 0 true). Time Qed.

Lemma nonhalt12531: ~halts (TM_from_str "1RB0RE_1LB0RC_1LD1LC_1RA0LC_1RF1LE_---0RB") c0.
Proof. solve_cert (NG 0 10000 10000 1 8 6 0 true). Time Qed.


Lemma nonhalt12536: ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RE_1LA0LD_0RB1RF_1LD---") c0.
Proof. solve_cert (NG 0 300000 300000 2 8 4 0 true). Time Qed.


Lemma nonhalt12544: ~halts (TM_from_str "1RB1RD_1RC0RB_1LD0RA_0LE0LC_0RB1LF_0LD---") c0.
Proof. solve_cert (NG 0 3000 3000 2 8 0 0 true). Time Qed.


Lemma nonhalt12550: ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LE_1LE1RC_1LF1LA_0LC---") c0.
Proof. solve_cert (NG 0 10000 10000 3 6 4 0 true). Time Qed.


Lemma nonhalt12553: ~halts (TM_from_str "1RB0LB_1LC1RF_1RE0LD_0LB0RC_0RA1RC_1LA---") c0.
Proof. solve_cert (NG 0 10000 10000 4 12 2 0 true). Time Qed.

Lemma nonhalt12554: ~halts (TM_from_str "1RB0RA_1RC0LD_1RD1RA_1RE0LF_1LB1LC_---0LE") c0.
Proof. solve_cert (NG 0 300000 300000 8 4 8 0 true). Time Qed.

Lemma nonhalt12557: ~halts (TM_from_str "1RB1LC_0LA---_1LD1LE_1RE0LA_1RF1RD_0RA0RE") c0.
Proof. solve_cert (NG 0 100000 100000 11 6 0 0 true). Time Qed.



Lemma nonhalt12560: ~halts (TM_from_str "1RB0LB_0RC0LF_1LD0RE_1LE1LD_0LA0RD_---0LD") c0.
Proof. solve_cert (NG 0 30000 30000 8 12 0 0 true). Time Qed.


Lemma nonhalt12565: ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_0LB---_0LF0LA_0RA1LD") c0.
Proof. solve_cert (NG 0 300000 300000 7 8 4 0 true). Time Qed.

Lemma nonhalt12576: ~halts (TM_from_str "1RB---_1LC0LB_1RE0LD_1LB1RF_0RD0RC_0RE---") c0.
Proof. solve_cert (NG 0 10000 10000 2 6 2 0 true). Time Qed.

Lemma nonhalt12577: ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LE_1LA1LB_---0LD_1RA0RF") c0.
Proof. solve_cert (NG 0 30000 30000 2 12 2 0 true). Time Qed.

Lemma nonhalt12578: ~halts (TM_from_str "1RB0LC_1LA0RC_1LD0RB_1LA1LE_0LF---_1LC0LD") c0.
Proof. solve_cert (NG 0 300000 300000 11 4 4 0 true). Time Qed.

Lemma nonhalt12581: ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0RB_---0LE_0LA1LE_0RC1LE") c0.
Proof. solve_cert (NG 0 10000 10000 3 8 6 0 true). Time Qed.

Lemma nonhalt12583: ~halts (TM_from_str "1RB---_0RC0LD_1RD0LA_1LE0RB_0LF1LD_1RA1LC") c0.
Proof. solve_cert (NG 0 300000 300000 12 4 8 0 true). Time Qed.

Lemma nonhalt12584: ~halts (TM_from_str "1RB0RF_1RC0LE_1RD1RA_0LB---_1LF1LE_0RC1LB") c0.
Proof. solve_cert (NG 0 30000 30000 12 12 0 0 true). Time Qed.


Lemma nonhalt12592: ~halts (TM_from_str "1RB0LF_1RC0LE_1LD0RA_---1LE_1LA1LB_1LD1RA") c0.
Proof. solve_cert (NG 0 30000 30000 2 12 0 0 true). Time Qed.

Lemma nonhalt12593: ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RA_1LA0RD_0LF0LA_---1RC") c0.
Proof. solve_cert (NG 0 100000 100000 1 8 6 0 true). Time Qed.

Lemma nonhalt12596: ~halts (TM_from_str "1RB0LC_1RC0RA_0LD0LF_0RB1RE_1LA---_1RF1RD") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 0 0 true). Time Qed.



Lemma nonhalt12601: ~halts (TM_from_str "1RB0LF_0RC0RE_1RD1RA_1LE0LD_0RA0LD_1RE---") c0.
Proof. solve_cert (NG 0 100000 100000 2 12 2 0 true). Time Qed.



Lemma nonhalt12606: ~halts (TM_from_str "1RB0LE_0RC0RA_0LD1RF_1LA0LD_1LD1LB_0RB---") c0.
Proof. solve_cert (NG 0 30000 30000 2 8 0 0 true). Time Qed.

Lemma nonhalt12608: ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RE_1LA0LD_0RF0LD_---0RA") c0.
Proof. solve_cert (NG 0 10000 10000 3 6 4 0 true). Time Qed.

Lemma nonhalt12615: ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LB_0RE1LF_1RB1RA_0LC---") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 2 0 true). Time Qed.


Lemma nonhalt12618: ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0RB_1LE0LD_1RA0LC_0RA---") c0.
Proof. solve_cert (NG 0 30000 30000 15 12 2 0 true). Time Qed.


Lemma nonhalt12620: ~halts (TM_from_str "1RB0LC_0RC0RF_1RD1RC_1LE1RB_---1LF_1LD0LA") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 4 0 true). Time Qed.

Lemma nonhalt12621: ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RB_0RE0LB_1RA---_1RE1RB") c0.
Proof. solve_cert (NG 0 30000 30000 1 8 2 0 true). Time Qed.


Lemma nonhalt12627: ~halts (TM_from_str "1RB0RA_1LC0RD_1LD0LB_1RA1RE_1RF0RC_---1RA") c0.
Proof. solve_cert (NG 0 100000 100000 11 6 0 0 true). Time Qed.


Lemma nonhalt12630: ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LB_0RA1LB_---0LF_1LC1RA") c0.
Proof. solve_cert (NG 0 30000 30000 3 4 4 0 true). Time Qed.



Lemma nonhalt12644: ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RE_1LA0LD_0RB1RF_0RE---") c0.
Proof. solve_cert (NG 0 30000 30000 7 12 0 0 true). Time Qed.




Lemma nonhalt12652: ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RA_1LB1LA_0LD1LF_---0LD") c0.
Proof. solve_cert (NG 0 30000 30000 8 12 2 0 true). Time Qed.

Lemma nonhalt12656: ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LC_1RE---_0RA0LB_1RE1RB") c0.
Proof. solve_cert (NG 0 30000 30000 6 8 4 0 true). Time Qed.



Lemma nonhalt12659: ~halts (TM_from_str "1RB1LD_1RC0LA_1LD1RE_1LB1LD_---0RF_1LF0RD") c0.
Proof. solve_cert (NG 0 10000 10000 3 6 4 0 true). Time Qed.


Lemma nonhalt12663: ~halts (TM_from_str "1RB1RA_0RC0RF_1RD0LE_1LE1LC_1RA0LD_1RE---") c0.
Proof. solve_cert (NG 0 300000 300000 2 12 2 0 true). Time Qed.

Lemma nonhalt12664: ~halts (TM_from_str "1RB0LB_0LC0RD_1LA1RC_1RE---_0RF0RE_0LA0RB") c0.
Proof. solve_cert (NG 0 30000 30000 1 8 4 0 true). Time Qed.




Lemma nonhalt12669: ~halts (TM_from_str "1RB0LC_1LA0RC_1RD0LA_1RB1RE_0RF---_1RC0RD") c0.
Proof. solve_cert (NG 0 10000 10000 9 8 0 0 true). Time Qed.

Lemma nonhalt12671: ~halts (TM_from_str "1RB0RA_0LC0RD_1LD1LB_1RA1RE_1LC1LF_---1LE") c0.
Proof. solve_cert (NG 0 100000 100000 2 12 0 0 true). Time Qed.




Lemma nonhalt12677: ~halts (TM_from_str "1RB0RA_1LC1RE_1LD1RC_1RA1LB_0RF1LF_---0LD") c0.
Proof. solve_cert (NG 0 1000000 1000000 4 6 0 0 true). Time Qed.


Lemma nonhalt12682: ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_0LE0LB_1RA0LF_0LD---") c0.
Proof. solve_cert (NG 0 10000 10000 4 12 2 0 true). Time Qed.




Lemma nonhalt12692: ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LE_0RB0LC") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 2 0 true). Time Qed.

Lemma nonhalt12693: ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LC0LA_1LA1LF_---1RC") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 2 0 true). Time Qed.






Lemma nonhalt12699: ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_1LE---_0LF0RA_1LA0RD") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 2 0 true). Time Qed.

Lemma nonhalt12700: ~halts (TM_from_str "1RB0LD_1RC0RA_0LD1RF_1LA1LE_1LA0LB_0RB---") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 2 0 true). Time Qed.

Lemma nonhalt12702: ~halts (TM_from_str "1RB0RB_1LC0RA_0LD1LC_1LE1LD_1RB1LF_0LA---") c0.
Proof. solve_cert (NG 0 100000 100000 11 4 6 0 true). Time Qed.


Lemma nonhalt12706: ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_0LE1RB_1RF1LC_1RA---") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 2 0 true). Time Qed.

Lemma nonhalt12707: ~halts (TM_from_str "1RB1LC_0LA1LD_1RD0LF_1LB0RE_0RC0LD_1RE---") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 2 0 true). Time Qed.

Lemma nonhalt12709: ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RA_1LA0LC_0RE0LF_1LA---") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 2 0 true). Time Qed.

Lemma nonhalt12710: ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LE_1LE1RC_0LF1LA_1RA---") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 2 0 true). Time Qed.


Lemma nonhalt12712: ~halts (TM_from_str "1RB---_0RC0LD_1RD0LA_1LE0RB_0LF1LD_1RE1LC") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 2 0 true). Time Qed.

Lemma nonhalt12714: ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LB_1RE1LA_1RF---_0RA0LB") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 2 0 true). Time Qed.


Lemma nonhalt12716: ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RE_1LA0LD_0RB1RF_1RE---") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 2 0 true). Time Qed.


Lemma nonhalt12722: ~halts (TM_from_str "1RB0LE_0RC1RA_1RD1RD_1LA0RF_0LD0RA_1LE---") c0.
Proof. solve_cert (NG 0 30000 30000 5 12 2 0 true). Time Qed.

Lemma nonhalt12725: ~halts (TM_from_str "1RB0RE_1LC1RF_0RA0LD_0LB1LF_1RC---_1RA0RC") c0.
Proof. solve_cert (NG 0 100000 100000 5 12 2 0 true). Time Qed.

Lemma nonhalt12727: ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RA_0LA0LC_0LD1LF_1LE---") c0.
Proof. solve_cert (NG 0 100000 100000 11 12 2 0 true). Time Qed.

Lemma nonhalt12729: ~halts (TM_from_str "1RB0RE_0LC1RF_1LE1LD_1LE0LA_1RA0LC_0RA---") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 2 0 true). Time Qed.

Lemma nonhalt12733: ~halts (TM_from_str "1RB1RE_0RC0RA_1RD1LF_1LA---_1RA0LC_1LE1LA") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 2 0 true). Time Qed.



Lemma nonhalt12739: ~halts (TM_from_str "1RB0LE_0RC1RA_1RD0LD_1LA1RF_0LD0RA_1LC---") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 2 0 true). Time Qed.


Lemma nonhalt12746: ~halts (TM_from_str "1RB1RA_0LC1RE_1LD1RC_---0LE_1RA0RF_1LB1RA") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 2 0 true). Time Qed.

Lemma nonhalt12748: ~halts (TM_from_str "1RB1LD_1RC---_0RD0LE_1RE0LB_1LF0RC_0LA1LE") c0.
Proof. solve_cert (NG 0 10000 10000 3 12 2 0 true). Time Qed.


Lemma nonhalt12750: ~halts (TM_from_str "1RB---_1LC1RE_0LE1RD_0RA1RC_0LF0RB_1RA0LC") c0.
Proof. solve_cert (NG 0 1000000 1000000 3 6 2 0 true). Time Qed.


Lemma nonhalt12756: ~halts (TM_from_str "1RB0RE_1LC0RF_0LD1RD_1LE0RB_1RA0LC_0RA---") c0.
Proof. solve_cert (NG 0 100000 100000 12 4 6 0 true). Time Qed.

Lemma nonhalt12757: ~halts (TM_from_str "1RB1RF_1RC0LA_1RD0RA_1LE0RA_1LB0LE_0RB---") c0.
Proof. solve_cert (NG 0 100000 100000 12 4 6 0 true). Time Qed.

Lemma nonhalt12758: ~halts (TM_from_str "1RB1LD_1RC0RF_0LD1RF_1LF1LE_---1LF_1RB0LA") c0.
Proof. solve_cert (NG 0 10000 10000 4 8 0 0 true). Time Qed.

Lemma nonhalt12759: ~halts (TM_from_str "1RB0RA_1RC0LD_1LD0RE_1LB0LB_1RA1RF_0LC---") c0.
Proof. solve_cert (NG 0 30000 30000 3 6 6 0 true). Time Qed.


Lemma nonhalt12762: ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RF_0LE0RA_1LA0LB_1RA---") c0.
Proof. solve_cert (NG 0 30000 30000 1 8 2 0 true). Time Qed.

Lemma nonhalt12763: ~halts (TM_from_str "1RB---_1RC0LB_1RD1LB_1RE1RF_1LC0RF_0RA0RB") c0.
Proof. solve_cert (NG 0 100000 100000 5 6 2 0 true). Time Qed.


Lemma nonhalt12768: ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RD_0RE1RA_1LF0LE_1LB---") c0.
Proof. solve_cert (NG 0 30000 30000 14 12 2 0 true). Time Qed.


Lemma nonhalt12770: ~halts (TM_from_str "1RB1LF_0RC0LD_1RD0RE_1LE0LC_0LA0RB_1LD---") c0.
Proof. solve_cert (NG 0 10000 10000 3 6 4 0 true). Time Qed.


Lemma nonhalt12773: ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0RB_0RC1LE_1LF0LD_---0LB") c0.
Proof. solve_cert (NG 0 1000000 1000000 3 6 6 0 true). Time Qed.

Lemma nonhalt12774: ~halts (TM_from_str "1RB0LE_1RC1RE_0LD1RB_1LA1LD_1LF0RB_---0LD") c0.
Proof. solve_cert (NG 0 30000 30000 1 12 2 0 true). Time Qed.


Lemma nonhalt12777: ~halts (TM_from_str "1RB0RC_1LC1RA_1RF0LD_1LE1LD_1LB0LA_---1RB") c0.
Proof. solve_cert (NG 0 1000000 1000000 9 6 2 0 true). Time Qed.

Lemma nonhalt12779: ~halts (TM_from_str "1RB0LF_1LC0RC_1LE1RD_0RC0RB_0LA1LB_0LC---") c0.
Proof. solve_cert (NG 0 100000 100000 10 8 2 0 true). Time Qed.

Lemma nonhalt12780: ~halts (TM_from_str "1RB1LD_1RC1RD_1LA1RB_1RE0RB_---0LF_1LA1LF") c0.
Proof. solve_cert (NG 0 10000 10000 4 12 2 0 true). Time Qed.


Lemma nonhalt12782: ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0LA_0LA0RC_1LA1LC_---0RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 3 8 2 0 true). Time Qed.


Lemma nonhalt12787: ~halts (TM_from_str "1RB0RA_1LC0RE_0LD0LB_0RE1LF_1RA1LF_0LC---") c0.
Proof. solve_cert (NG 0 30000 30000 7 4 2 0 true). Time Qed.


Lemma nonhalt12789: ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RA_0LA0LC_0LF0RB_---0LC") c0.
Proof. solve_cert (NG 0 30000 30000 11 12 2 0 true). Time Qed.

Lemma nonhalt12791: ~halts (TM_from_str "1RB0RE_1LC0RA_1LE1LD_1LB0LE_1RB1LF_0LC---") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 6 8 0 true). Time Qed.

Lemma nonhalt12794: ~halts (TM_from_str "1RB0RD_1LC0RC_1RA1LD_0RE0LF_---0LC_0LB0RF") c0.
Proof. solve_cert (NG 0 100000 100000 3 8 6 0 true). Time Qed.

Lemma nonhalt12797: ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RE_1LA0LD_0RB1RF_1RC---") c0.
Proof. solve_cert (NG 0 30000 30000 8 12 2 0 true). Time Qed.


Lemma nonhalt12800: ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RC_1LA1RF_1LA0LA_0RE---") c0.
Proof. solve_cert (NG 0 30000 30000 8 12 2 0 true). Time Qed.

Lemma nonhalt12801: ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1LE_1LA0LD_0RF---_0RB1RF") c0.
Proof. solve_cert (NG 0 30000 30000 8 12 2 0 true). Time Qed.

Lemma nonhalt12802: ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_1LB---_0RA1RF_1LC0LB") c0.
Proof. solve_cert (NG 0 30000 30000 3 12 0 0 true). Time Qed.

Lemma nonhalt12803: ~halts (TM_from_str "1RB0LF_0RC0RF_1RD1LF_0RE0RA_1LF---_1RA1LC") c0.
Proof. solve_cert (NG 0 30000 30000 11 12 2 0 true). Time Qed.

Lemma nonhalt12805: ~halts (TM_from_str "1RB0LB_1RC1LE_0RD1RA_1LA0RF_0LB0LA_0RB---") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 4 0 true). Time Qed.



Lemma nonhalt12809: ~halts (TM_from_str "1RB0RC_1LA0RE_1LE0LD_1LC---_0LF0RA_1LB0RB") c0.
Proof. solve_cert (NG 0 1000000 1000000 8 4 6 0 true). Time Qed.


Lemma nonhalt12813: ~halts (TM_from_str "1RB0LF_1LC0RA_1RD1LC_---1RE_1RD1RA_1LC1LA") c0.
Proof. solve_cert (NG 0 30000 30000 1 6 0 0 true). Time Qed.


Lemma nonhalt12816: ~halts (TM_from_str "1RB0RA_0RC0RD_0LC1RD_1LE1RF_1RA0LD_0LE---") c0.
Proof. solve_cert (NG 0 10000 10000 7 8 6 0 true). Time Qed.

Lemma nonhalt12818: ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_0RA1LE_1LA---_0LB0LC") c0.
Proof. solve_cert (NG 0 30000 30000 10 8 6 0 true). Time Qed.

Lemma nonhalt12819: ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RE_1LA0LD_0RB1RF_1RD---") c0.
Proof. solve_cert (NG 0 10000 10000 2 8 4 0 true). Time Qed.

Lemma nonhalt12823: ~halts (TM_from_str "1RB0RA_1LC0RE_0LD0LB_0RE1LF_1RA1RC_0LC---") c0.
Proof. solve_cert (NG 0 3000 3000 2 8 0 0 true). Time Qed.

Lemma nonhalt12824: ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1LE_1LA0LD_1LF0LB_---1LD") c0.
Proof. solve_cert (NG 0 300000 300000 9 6 0 0 true). Time Qed.


Lemma nonhalt12826: ~halts (TM_from_str "1RB0LD_1RC1LA_1LA1RF_1RE0LB_0RA1RD_1RD---") c0.
Proof. solve_cert (NG 0 100000 100000 13 6 6 0 true). Time Qed.


Lemma nonhalt12829: ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RA_0LA0LC_0LD1LF_0LE---") c0.
Proof. solve_cert (NG 0 100000 100000 6 12 0 0 true). Time Qed.

Lemma nonhalt12831: ~halts (TM_from_str "1RB1LA_1LC0RE_---1LD_1LE0LD_0RA0LF_1LD1LB") c0.
Proof. solve_cert (NG 0 100000 100000 9 12 0 0 true). Time Qed.

Lemma nonhalt12833: ~halts (TM_from_str "1RB---_1RC0RB_1LD0RE_0LE0LC_1RB1LF_0LD1LA") c0.
Proof. solve_cert (NG 0 30000 30000 2 12 2 0 true). Time Qed.



Lemma nonhalt12836: ~halts (TM_from_str "1RB---_1LC0RF_1LD0LB_0LE0LC_1RF1LA_1RB0RD") c0.
Proof. solve_cert (NG 0 300000 300000 7 8 4 0 true). Time Qed.


Lemma nonhalt12839: ~halts (TM_from_str "1RB0RE_1LC0RF_1LA0RD_---1RC_0LB1LE_0LE0RA") c0.
Proof. solve_cert (NG 0 100000 100000 2 6 6 0 true). Time Qed.

Lemma nonhalt12840: ~halts (TM_from_str "1RB0RF_1LC0RE_---1LD_1RE1LE_1LF1RA_1LA0LB") c0.
Proof. solve_cert (NG 0 300000 300000 5 12 0 0 true). Time Qed.

Lemma nonhalt12842: ~halts (TM_from_str "1RB0LB_1LC1RF_1LA0LD_1LE0RB_1LF---_1RC0RD") c0.
Proof. solve_cert (NG 0 1000000 1000000 2 8 4 0 true). Time Qed.

Lemma nonhalt12843: ~halts (TM_from_str "1RB0LD_1LC0RE_1LD0LB_1RE0LF_0RA1LA_0LC---") c0.
Proof. solve_cert (NG 0 100000 100000 12 4 6 0 true). Time Qed.

Lemma nonhalt12844: ~halts (TM_from_str "1RB0LF_1LC0LE_1RA0LD_0RE0LB_0RC1RE_---1LA") c0.
Proof. solve_cert (NG 0 300000 300000 2 8 4 0 true). Time Qed.

Lemma nonhalt12848: ~halts (TM_from_str "1RB1RA_0RC0LA_1LD0RD_0LE0RF_1RA0LB_---0RA") c0.
Proof. solve_cert (NG 0 30000 30000 8 12 2 0 true). Time Qed.



Lemma nonhalt12853: ~halts (TM_from_str "1RB1RA_1LC0LF_---1LD_0LE0RB_0RA0LB_1LB1RE") c0.
Proof. solve_cert (NG 0 1000000 1000000 6 8 2 0 true). Time Qed.


Lemma nonhalt12858: ~halts (TM_from_str "1RB---_0LC0LD_1LF1RD_1LE1RC_1LB0RD_0LA0LE") c0.
Proof. solve_cert (NG 0 30000 30000 11 12 2 0 true). Time Qed.

Lemma nonhalt12861: ~halts (TM_from_str "1RB---_1RC0RF_1RD1RA_1LE0RC_1LB1LF_1RB0LE") c0.
Proof. solve_cert (NG 0 1000000 1000000 13 12 2 0 true). Time Qed.

Lemma nonhalt12864: ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RD0RF_1RB---") c0.
Proof. solve_cert (NG 0 100000 100000 7 6 8 0 true). Time Qed.

Lemma nonhalt12865: ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RE_1LA0LD_0RB1RF_0LC---") c0.
Proof. solve_cert (NG 0 1000000 1000000 16 12 0 0 true). Time Qed.

Lemma nonhalt12867: ~halts (TM_from_str "1RB1RD_1LC1RA_0RD1LD_1RE0RA_---0LF_1LC1LF") c0.
Proof. solve_cert (NG 0 300000 300000 16 12 0 0 true). Time Qed.

Lemma nonhalt12868: ~halts (TM_from_str "1RB0RD_1LC1LE_1LD0LC_1RA0LB_1LF0LA_---1LC") c0.
Proof. solve_cert (NG 0 30000 30000 8 12 2 0 true). Time Qed.


Lemma nonhalt12871: ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_1LE0LD_0LA0LC_0LE---") c0.
Proof. solve_cert (NG 0 10000 10000 4 12 2 0 true). Time Qed.

Lemma nonhalt12872: ~halts (TM_from_str "1RB0RD_0LC0RF_---1LD_1RA0LE_1LF0LA_1RE1RC") c0.
Proof. solve_cert (NG 0 100000 100000 15 6 8 0 true). Time Qed.



Lemma nonhalt12879: ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_1LE0LD_0LA1LD_0RB1RD") c0.
Proof. solve_cert (NG 0 30000 30000 1 12 2 0 true). Time Qed.

Lemma nonhalt12881: ~halts (TM_from_str "1RB0RE_0LB1LC_1LD0LE_1RA1RC_1LF0RD_0LA---") c0.
Proof. solve_cert (NG 0 30000 30000 11 12 2 0 true). Time Qed.


Lemma nonhalt12884: ~halts (TM_from_str "1RB1RA_0LC0RA_---1LD_0LE1LD_1LA0LF_1RE1LB") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 8 2 0 true). Time Qed.

Lemma nonhalt12885: ~halts (TM_from_str "1RB1LD_0RC0RB_0LD0LF_0RE1LC_1RC---_0LA1RA") c0.
Proof. solve_cert (NG 0 100000 100000 9 8 6 0 true). Time Qed.


Lemma nonhalt12888: ~halts (TM_from_str "1RB0LB_1LC1RE_1RA1LD_0RA1LE_0LF0RC_---1RC") c0.
Proof. solve_cert (NG 0 100000 100000 12 12 0 0 true). Time Qed.


Lemma nonhalt12892: ~halts (TM_from_str "1RB0LA_0RC0RD_0LD1RE_1LA0RF_1RD---_0RA0RE") c0.
Proof. solve_cert (NG 0 10000 10000 11 8 6 0 true). Time Qed.

Lemma nonhalt12893: ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_1LA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 6 6 0 true). Time Qed.


Lemma nonhalt12899: ~halts (TM_from_str "1RB1RF_1LC1RA_---0LD_1LE1LD_1RA1LF_1RC0RA") c0.
Proof. solve_cert (NG 0 100000 100000 7 8 6 0 true). Time Qed.

Lemma nonhalt12900: ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LD_1LE0LA_---0RB_1RB0RB") c0.
Proof. solve_cert (NG 0 1000000 1000000 3 6 6 0 true). Time Qed.

Lemma nonhalt12904: ~halts (TM_from_str "1RB1RC_1LC0LF_1RD0LB_1RA1RE_0RD---_0LA1LC") c0.
Proof. solve_cert (NG 0 1000000 1000000 1 6 4 0 true). Time Qed.

Lemma nonhalt12906: ~halts (TM_from_str "1RB0LD_1RC1RF_0LA---_1LE1LD_0RB1LA_1RA0RE") c0.
Proof. solve_cert (NG 0 30000 30000 8 12 2 0 true). Time Qed.

Lemma nonhalt12907: ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LB_0RB0RA_0LC1LF_1RD---") c0.
Proof. solve_cert (NG 0 300000 300000 16 6 2 0 true). Time Qed.

Lemma nonhalt12908: ~halts (TM_from_str "1RB1RA_1LC1RF_1RE0LD_1LC0LC_0RA1RE_0RD---") c0.
Proof. solve_cert (NG 0 30000 30000 8 12 2 0 true). Time Qed.



Lemma nonhalt12911: ~halts (TM_from_str "1RB1LC_1LC1RF_1RA0LD_1RE0LA_0RC1RD_1RD---") c0.
Proof. solve_cert (NG 0 100000 100000 7 4 6 0 true). Time Qed.





Lemma nonhalt12920: ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_0LC1LC_0RB1RA_0RC---") c0.
Proof. solve_cert (NG 0 100000 100000 10 6 8 0 true). Time Qed.

Lemma nonhalt12921: ~halts (TM_from_str "1RB---_0RC0RE_1LD0RB_1LE1LC_1RC1LF_0LD1LA") c0.
Proof. solve_cert (NG 0 300000 300000 12 12 0 0 true). Time Qed.



Lemma nonhalt12924: ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1LE0LB_1RF1RE_---1RB") c0.
Proof. solve_cert (NG 0 30000 30000 10 12 2 0 true). Time Qed.

Lemma nonhalt12928: ~halts (TM_from_str "1RB1RB_1RC0RF_1LD0RA_---1LE_1RC0LE_0RC1RA") c0.
Proof. solve_cert (NG 0 300000 300000 13 6 4 0 true). Time Qed.

Lemma nonhalt12929: ~halts (TM_from_str "1RB---_1LC0RE_1RA1LD_0LC1LF_0RD1RB_1RF1LB") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 12 0 0 true). Time Qed.



Lemma nonhalt12935: ~halts (TM_from_str "1RB1RE_0RC0RB_1RD1LC_1LE1RA_---0LF_0LC1LA") c0.
Proof. solve_cert (NG 0 10000 10000 4 12 2 0 true). Time Qed.


Lemma nonhalt12937: ~halts (TM_from_str "1RB0RF_0RC1LE_1RD0RE_1LE0LE_1RA1LD_---0RC") c0.
Proof. solve_cert (NG 0 30000 30000 7 8 2 0 true). Time Qed.



Lemma nonhalt12940: ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0LE_1RE0LC_0RA0RF_1RA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 4 8 0 true). Time Qed.

Lemma nonhalt12942: ~halts (TM_from_str "1RB0RE_1RC0LE_1RD1RA_1LB1RF_1LB0LD_0RC---") c0.
Proof. solve_cert (NG 0 30000 30000 8 12 2 0 true). Time Qed.


Lemma nonhalt12944: ~halts (TM_from_str "1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LD_1RC0LB") c0.
Proof. solve_cert (NG 0 100000 100000 3 8 4 0 true). Time Qed.

Lemma nonhalt12945: ~halts (TM_from_str "1RB0RD_1LC1RD_1LD0LC_1RE0LE_1RA1RF_0RE---") c0.
Proof. solve_cert (NG 0 30000 30000 4 12 2 0 true). Time Qed.

Lemma nonhalt12948: ~halts (TM_from_str "1RB1LA_1LC0LD_1RE1RA_1RF0LB_0RA0RD_0RE---") c0.
Proof. solve_cert (NG 0 30000 30000 4 12 2 0 true). Time Qed.


Lemma nonhalt12951: ~halts (TM_from_str "1RB1RA_1RC0LB_1RD0RD_1LE1RF_1LB0LC_---0RA") c0.
Proof. solve_cert (NG 0 30000 30000 3 12 2 0 true). Time Qed.





Lemma nonhalt12956: ~halts (TM_from_str "1RB0RD_1RC0RF_1LD1RA_0RB0LE_0LC1LA_1RD---") c0.
Proof. solve_cert (NG 0 300000 300000 9 8 4 0 true). Time Qed.

Lemma nonhalt12957: ~halts (TM_from_str "1RB1RF_0LC---_1RA0LD_1LE1LD_0RA1LC_1RC0RE") c0.
Proof. solve_cert (NG 0 30000 30000 8 12 2 0 true). Time Qed.


Lemma nonhalt12959: ~halts (TM_from_str "1RB1LD_1RC0RD_0LA0RB_1LE1LC_0LF0RD_1LA---") c0.
Proof. solve_cert (NG 0 30000 30000 4 12 2 0 true). Time Qed.

Lemma nonhalt12960: ~halts (TM_from_str "1RB0RF_1LC1LF_1RD1LB_1RF1RE_---0RC_1RA0LC") c0.
Proof. solve_cert (NG 0 30000 30000 8 12 2 0 true). Time Qed.



Lemma nonhalt12964: ~halts (TM_from_str "1RB0LC_1RC1RF_0RD0LD_1LE0RA_0LA0LB_1LA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 12 2 0 true). Time Qed.

Lemma nonhalt12966: ~halts (TM_from_str "1RB1RE_0LC0RC_1RA0LD_1LA1LE_1RA1LF_---1LB") c0.
Proof. solve_cert (NG 0 30000 30000 4 12 2 0 true). Time Qed.

Lemma nonhalt12967: ~halts (TM_from_str "1RB0RE_0LC1LA_0LE0RD_1LC---_1RF0LC_1RA0RC") c0.
Proof. solve_cert (NG 0 30000 30000 4 12 2 0 true). Time Qed.

Lemma nonhalt12972: ~halts (TM_from_str "1RB1LF_0RC---_0RD1RC_1LE1LB_0LA0LE_1LE0LD") c0.
Proof. solve_cert (NG 0 30000 30000 8 12 2 0 true). Time Qed.

Lemma nonhalt12974: ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RD0RF_1RA---") c0.
Proof. solve_cert (NG 0 100000 100000 9 8 6 0 true). Time Qed.


Lemma nonhalt12977: ~halts (TM_from_str "1RB0LB_0LC0RD_1LA1LC_0RA1RE_1RB0RF_0LC---") c0.
Proof. solve_cert (NG 0 1000000 1000000 5 6 4 0 true). Time Qed.

Lemma nonhalt12978: ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0LF_1LE1RB_1LA0LC_1LB---") c0.
Proof. solve_cert (NG 0 100000 100000 1 12 0 0 true). Time Qed.



Lemma nonhalt12981: ~halts (TM_from_str "1RB1LC_1LC0LF_1RD1LB_---0RE_1LF0RA_0LC1RF") c0.
Proof. solve_cert (NG 0 100000 100000 3 8 2 0 true). Time Qed.

Lemma nonhalt12982: ~halts (TM_from_str "1RB---_1LC0LB_1RD0LB_0RE0LE_1RB0RF_1RC1RA") c0.
Proof. solve_cert (NG 0 100000 100000 13 6 8 0 true). Time Qed.

Lemma nonhalt12984: ~halts (TM_from_str "1RB0RD_1LC1LB_---1LD_1RE0LF_1RA0RE_1LD1RF") c0.
Proof. solve_cert (NG 0 30000 30000 10 12 2 0 true). Time Qed.



Lemma nonhalt12988: ~halts (TM_from_str "1RB1RC_1LA1RF_1LD0RC_1LE0RA_1RB0LE_---1RD") c0.
Proof. solve_cert (NG 0 300000 300000 15 6 8 0 true). Time Qed.

Lemma nonhalt12989: ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0RA_1RE1LA_1RF0RB_0LA---") c0.
Proof. solve_cert (NG 0 30000 30000 10 12 2 0 true). Time Qed.

Lemma nonhalt12990: ~halts (TM_from_str "1RB1LA_1RC0LD_0RD0RC_0LE1LF_1LC---_0LA0LB") c0.
Proof. solve_cert (NG 0 1000000 1000000 16 4 6 0 true). Time Qed.

Lemma nonhalt12991: ~halts (TM_from_str "1RB1LB_1LA0LC_1LE1RD_0RC1RB_1LF0LA_---0RC") c0.
Proof. solve_cert (NG 0 300000 300000 13 6 4 0 true). Time Qed.

Lemma nonhalt12992: ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1RC_1RE0LB_---1RA_1RA1RD") c0.
Proof. solve_cert (NG 0 100000 100000 10 8 2 0 true). Time Qed.

Lemma nonhalt12993: ~halts (TM_from_str "1RB0RD_1LC1LA_1LF0LD_1RE0LB_0RC---_0RF1RA") c0.
Proof. solve_cert (NG 0 300000 300000 13 8 6 0 true). Time Qed.





Lemma nonhalt13001: ~halts (TM_from_str "1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LC_1RD0RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 12 2 0 true). Time Qed.

Lemma nonhalt13002: ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA0RD_---0LD") c0.
Proof. solve_cert (NG 0 1000000 1000000 2 8 0 0 true). Time Qed.

Lemma nonhalt13003: ~halts (TM_from_str "1RB0LD_1LC1RF_1RD1LB_0RA1RE_---0RF_0RD0LC") c0.
Proof. solve_cert (NG 0 300000 300000 3 4 8 0 true). Time Qed.

Lemma nonhalt13004: ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RF_1RC1RF_0LA1LA_0RA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 16 4 8 0 true). Time Qed.


Lemma nonhalt13006: ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1RB_1RE0LE_1LA---_0LA0LB") c0.
Proof. solve_cert (NG 0 300000 300000 1 4 4 0 true). Time Qed.



Lemma nonhalt13009: ~halts (TM_from_str "1RB0LD_1LC1RB_0LC1LA_1RE1LD_1RF0RB_---0RE") c0.
Proof. solve_cert (NG 0 100000 100000 3 8 2 0 true). Time Qed.

Lemma nonhalt13010: ~halts (TM_from_str "1RB1RF_1LC1RA_---0LD_1LE1LD_0RB1LF_1RC0RA") c0.
Proof. solve_cert (NG 0 100000 100000 14 12 2 0 true). Time Qed.

Lemma nonhalt13011: ~halts (TM_from_str "1RB0LC_1LA0RC_1LD0RB_1LE0LF_1LB0RA_0LD---") c0.
Proof. solve_cert (NG 0 100000 100000 3 8 2 0 true). Time Qed.

Lemma nonhalt13012: ~halts (TM_from_str "1RB0LF_1LC0RA_---0LD_1RE1LD_1RE1RB_1LA1LB") c0.
Proof. solve_cert (NG 0 100000 100000 9 8 6 0 true). Time Qed.

Lemma nonhalt13013: ~halts (TM_from_str "1RB1LF_0LC0RA_1LE1LD_0LE1LB_1LA1RC_0LB---") c0.
Proof. solve_cert (NG 0 100000 100000 9 8 6 0 true). Time Qed.

Lemma nonhalt13015: ~halts (TM_from_str "1RB1RA_1LC1RE_1LF1LD_1RA0LB_0RF---_1RD0LC") c0.
Proof. solve_cert (NG 0 30000 30000 11 12 2 0 true). Time Qed.

Lemma nonhalt13016: ~halts (TM_from_str "1RB0RE_0RC1RA_1RD0LD_1LE---_1RA1LF_0LE0LA") c0.
Proof. solve_cert (NG 0 300000 300000 1 4 4 0 true). Time Qed.


Lemma nonhalt13018: ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0LC_1LE1RA_0LB1LC_---0RD") c0.
Proof. solve_cert (NG 0 1000000 1000000 8 8 2 0 true). Time Qed.

Lemma nonhalt13020: ~halts (TM_from_str "1RB0LA_0RC0RA_0LD1RE_1LA0RB_1RD1RF_1RD---") c0.
Proof. solve_cert (NG 0 300000 300000 6 6 8 0 true). Time Qed.

Lemma nonhalt13023: ~halts (TM_from_str "1RB1LE_1LC1RF_1LD0RC_1LE1RE_1RA0LE_---0RD") c0.
Proof. solve_cert (NG 0 100000 100000 11 4 8 0 true). Time Qed.

Lemma nonhalt13025: ~halts (TM_from_str "1RB0RA_1RC0RE_1LD1LC_---1LE_1RA0LF_1LE1RF") c0.
Proof. solve_cert (NG 0 100000 100000 12 12 2 0 true). Time Qed.

Lemma nonhalt13027: ~halts (TM_from_str "1RB0LC_1LA1RE_1RD1LD_1LE0LA_0LF0RB_---1RA") c0.
Proof. solve_cert (NG 0 300000 300000 6 4 6 0 true). Time Qed.

Lemma nonhalt13028: ~halts (TM_from_str "1RB0RB_0RC1RF_1LD0LC_1LE---_1RA0LF_1RE1LE") c0.
Proof. solve_cert (NG 0 100000 100000 15 8 6 0 true). Time Qed.


Lemma nonhalt13030: ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1RE_0LA1LB_1RA1LE_---0RC") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 12 0 0 true). Time Qed.


Lemma nonhalt13033: ~halts (TM_from_str "1RB---_1RC0LB_0RD1RE_0LE1RF_1LB0RC_0RE0RA") c0.
Proof. solve_cert (NG 0 100000 100000 8 8 6 0 true). Time Qed.

Lemma nonhalt13034: ~halts (TM_from_str "1RB0LE_1LB0RC_0RB1RD_0LA1LE_1LD0LF_1LA---") c0.
Proof. solve_cert (NG 0 300000 300000 3 12 2 0 true). Time Qed.

Lemma nonhalt13036: ~halts (TM_from_str "1RB0LC_1LA0LE_1LD---_0LB0RA_0RF1RE_1RB0RE") c0.
Proof. solve_cert (NG 0 100000 100000 3 8 2 0 true). Time Qed.

Lemma nonhalt13038: ~halts (TM_from_str "1RB0RD_0LC---_0LD1LC_1RE0LA_1RF1RD_1RA1RE") c0.
Proof. solve_cert (NG 0 300000 300000 10 12 0 0 true). Time Qed.


Lemma nonhalt13042: ~halts (TM_from_str "1RB0RD_1LB1LC_0LD1LC_1RE0LC_0RF---_0RA1RF") c0.
Proof. solve_cert (NG 0 300000 300000 6 12 0 0 true). Time Qed.

Lemma nonhalt13043: ~halts (TM_from_str "1RB0LA_1RC0RE_1LD0RB_1LA0LD_1RA0RF_1RE---") c0.
Proof. solve_cert (NG 0 30000 30000 15 12 2 0 true). Time Qed.


Lemma nonhalt13045: ~halts (TM_from_str "1RB1LC_1LB0RC_0RF0LD_0LE---_1LA1LC_0RB0LD") c0.
Proof. solve_cert (NG 0 1000000 1000000 4 4 4 0 true). Time Qed.

Lemma nonhalt13046: ~halts (TM_from_str "1RB1RA_1LC0RE_1LA0LD_1LB0RD_1RF1RB_---0RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 6 12 0 0 true). Time Qed.

Lemma nonhalt13047: ~halts (TM_from_str "1RB1RB_1LC1RF_1RF1LD_1RE0LC_---0RD_1RA1RD") c0.
Proof. solve_cert (NG 0 100000 100000 10 6 8 0 true). Time Qed.


Lemma nonhalt13051: ~halts (TM_from_str "1RB0RE_1LC1LB_1LD0LB_1RA0LE_0RA0LF_1RE---") c0.
Proof. solve_cert (NG 0 100000 100000 3 12 0 0 true). Time Qed.



Lemma nonhalt13054: ~halts (TM_from_str "1RB0LF_1RC0LC_1RD0RA_1LE0RC_1LC0LD_0LA---") c0.
Proof. solve_cert (NG 0 300000 300000 15 8 6 0 true). Time Qed.


Lemma nonhalt13056: ~halts (TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RE1RC_1LF1RC_---1LD") c0.
Proof. solve_cert (NG 0 30000 30000 11 12 2 0 true). Time Qed.

Lemma nonhalt13059: ~halts (TM_from_str "1RB---_1LC1RF_1LD0LB_0LE1LC_1LA0RA_0RB0RC") c0.
Proof. solve_cert (NG 0 300000 300000 1 4 4 0 true). Time Qed.

Lemma nonhalt13064: ~halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC0RF_0LC---") c0.
Proof. solve_cert (NG 0 100000 100000 7 2 12 0 true). Time Qed.

Lemma nonhalt13065: ~halts (TM_from_str "1RB0RC_1LA0RE_0LD1LC_1LA0LC_1RF---_0RA0LB") c0.
Proof. solve_cert (NG 0 100000 100000 3 8 2 0 true). Time Qed.

Lemma nonhalt13066: ~halts (TM_from_str "1RB1LD_1LC0RF_1LE0RA_0LC---_1LA1LB_1RE1RB") c0.
Proof. solve_cert (NG 0 1000000 1000000 2 8 4 0 true). Time Qed.



Lemma nonhalt13069: ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_0LA0LE_1LD1RF_0RB---") c0.
Proof. solve_cert (NG 0 100000 100000 5 12 0 0 true). Time Qed.

Lemma nonhalt13071: ~halts (TM_from_str "1RB1LF_0RC0RA_1LD0RB_1LE0LC_1RC1LA_0LD---") c0.
Proof. solve_cert (NG 0 100000 100000 5 12 0 0 true). Time Qed.

Lemma nonhalt13072: ~halts (TM_from_str "1RB0RA_0LC1RD_1RC1LA_1LE0RD_0LB0LF_---1LD") c0.
Proof. solve_cert (NG 0 300000 300000 16 12 2 0 true). Time Qed.


Lemma nonhalt13076: ~halts (TM_from_str "1RB---_0RC0LD_1RD0RE_1LC0RA_0LF1LE_1LC0LE") c0.
Proof. solve_cert (NG 0 100000 100000 3 8 2 0 true). Time Qed.

Lemma nonhalt13080: ~halts (TM_from_str "1RB0LD_0RC0LE_1RD0LA_1RE1LC_1LC1RF_1RA---") c0.
Proof. solve_cert (NG 0 300000 300000 12 4 8 0 true). Time Qed.

Lemma nonhalt13082: ~halts (TM_from_str "1RB---_0RC0LB_1LD0RE_1LE0LF_1RC1RB_1LC0LA") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 6 6 0 true). Time Qed.

Lemma nonhalt13084: ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RF_1LA0LE_1LD0RC_0RB---") c0.
Proof. solve_cert (NG 0 1000000 1000000 5 6 0 0 true). Time Qed.


Lemma nonhalt13088: ~halts (TM_from_str "1RB0LC_1LA1LD_1RD0LE_1RA0RF_0LB1RA_---1RC") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 8 4 0 true). Time Qed.

Lemma nonhalt13089: ~halts (TM_from_str "1RB0RD_1RC0LE_1RD1RA_1LB1RF_1LB0LD_0RC---") c0.
Proof. solve_cert (NG 0 100000 100000 9 8 6 0 true). Time Qed.




Lemma nonhalt13098: ~halts (TM_from_str "1RB0RD_0RC0RF_1RD0RB_1LE0LE_1RA0LD_1RC---") c0.
Proof. solve_cert (NG 0 1000000 1000000 2 1 12 0 true). Time Qed.

Lemma nonhalt13099: ~halts (TM_from_str "1RB0LE_1RC0LD_1RD1RA_1LA1RF_1LB1LA_0RB---") c0.
Proof. solve_cert (NG 0 1000000 1000000 1 12 2 0 true). Time Qed.

Lemma nonhalt13100: ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0LE_1LE1LF_1RA0LC_---0LB") c0.
Proof. solve_cert (NG 0 100000 100000 11 1 12 0 true). Time Qed.

Lemma nonhalt13102: ~halts (TM_from_str "1RB0RD_1LC0RA_0LD0LB_0LE0RF_1RA1LC_1RC---") c0.
Proof. solve_cert (NG 0 100000 100000 1 12 0 0 true). Time Qed.

Lemma nonhalt13103: ~halts (TM_from_str "1RB0LA_0RC1RE_1LD0RF_0RE1LF_---1RC_0LA1RA") c0.
Proof. solve_cert (NG 0 100000 100000 11 1 12 0 true). Time Qed.


Lemma nonhalt13105: ~halts (TM_from_str "1RB0LE_1LC1RA_1RF0LD_1LA1LD_1RC0RA_---1RC") c0.
Proof. solve_cert (NG 0 100000 100000 5 12 2 0 true). Time Qed.


Lemma nonhalt13108: ~halts (TM_from_str "1RB1LD_1RC0RE_1LD0RB_0LE0LC_0LA0RF_1RD---") c0.
Proof. solve_cert (NG 0 300000 300000 1 12 2 0 true). Time Qed.


Lemma nonhalt13111: ~halts (TM_from_str "1RB0RA_0RC1RE_1LD1RA_1LB---_0LF0LE_1LC0RF") c0.
Proof. solve_cert (NG 0 100000 100000 8 12 2 0 true). Time Qed.

Lemma nonhalt13113: ~halts (TM_from_str "1RB0RC_1LC1RF_1RE0LD_1LC1LA_1RA0RB_1RC---") c0.
Proof. solve_cert (NG 0 100000 100000 11 1 12 0 true). Time Qed.

Lemma nonhalt13115: ~halts (TM_from_str "1RB0LD_0LC1RD_---1LA_0RE1LE_1LF0RE_0LA1LC") c0.
Proof. solve_cert (NG 0 100000 100000 11 1 12 0 true). Time Qed.

Lemma nonhalt13116: ~halts (TM_from_str "1RB1LB_1LA0LC_1LF1RD_0RE1RB_0LA1RD_---0LA") c0.
Proof. solve_cert (NG 0 100000 100000 9 8 6 0 true). Time Qed.

Lemma nonhalt13118: ~halts (TM_from_str "1RB0LA_0RC1LE_1LD1RC_0RE0RF_1RA1LA_---1RD") c0.
Proof. solve_cert (NG 0 30000 30000 15 12 2 0 true). Time Qed.


Lemma nonhalt13121: ~halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC0RA_0LC---") c0.
Proof. solve_cert (NG 0 100000 100000 7 2 12 0 true). Time Qed.


Lemma nonhalt13124: ~halts (TM_from_str "1RB1RF_1RC0LD_0LD0RB_1RA1LE_1LD1LB_---0RD") c0.
Proof. solve_cert (NG 0 100000 100000 2 6 4 0 true). Time Qed.


Lemma nonhalt13131: ~halts (TM_from_str "1RB0LC_1LC0RE_0LA0LD_0RE1LC_1RF---_1RA0RF") c0.
Proof. solve_cert (NG 0 1000000 1000000 8 12 2 0 true). Time Qed.

Lemma nonhalt13132: ~halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC1RD_0LC---") c0.
Proof. solve_cert (NG 0 300000 300000 9 2 12 0 true). Time Qed.



Lemma nonhalt13139: ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LA_1RE0RA_1LC0LB_1RC---") c0.
Proof. solve_cert (NG 0 1000000 1000000 8 8 4 0 true). Time Qed.

Lemma nonhalt13140: ~halts (TM_from_str "1RB0RB_1LC1RE_1RD0LB_0RA0LE_0LC0RF_1RC---") c0.
Proof. solve_cert (NG 0 100000 100000 15 0 12 0 true). Time Qed.

Lemma nonhalt13142: ~halts (TM_from_str "1RB---_0LC0LA_1LE1LD_1LC0RF_1RD1LB_0RD0RE") c0.
Proof. solve_cert (NG 0 300000 300000 13 8 6 0 true). Time Qed.


Lemma nonhalt13144: ~halts (TM_from_str "1RB0LA_1RC0RC_1LD1RE_1LA0LB_---0RF_1RA1RF") c0.
Proof. solve_cert (NG 0 300000 300000 3 6 8 0 true). Time Qed.



Lemma nonhalt13148: ~halts (TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RF0RE_0RB0RC_---0LC") c0.
Proof. solve_cert (NG 0 1000000 1000000 6 6 4 0 true). Time Qed.



Lemma nonhalt13151: ~halts (TM_from_str "1RB0LF_0RC---_0RD1RC_1RE0RA_1LF1LF_0LA1LF") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 12 2 0 true). Time Qed.


Lemma nonhalt13153: ~halts (TM_from_str "1RB0LA_1RC1LA_0RD1RE_1LD0RB_0RF0RC_1RA---") c0.
Proof. solve_cert (NG 0 100000 100000 14 12 2 0 true). Time Qed.

Lemma nonhalt13154: ~halts (TM_from_str "1RB0LC_1LC0RB_0LD0LB_0RA1LE_1LA1LF_0RD---") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 6 8 0 true). Time Qed.


Lemma nonhalt13157: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA1RB_0LA---") c0.
Proof. solve_cert (NG 0 300000 300000 10 2 12 0 true). Time Qed.

Lemma nonhalt13158: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA0RC_0LA---") c0.
Proof. solve_cert (NG 0 300000 300000 10 2 12 0 true). Time Qed.





Lemma nonhalt13163: ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LC_1LF1LA_1RA0LE_---0LC") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 6 2 0 true). Time Qed.


Lemma nonhalt13166: ~halts (TM_from_str "1RB1RF_0LC1LF_1LE1RD_0RC0RD_0LB---_1RA0LF") c0.
Proof. solve_cert (NG 0 1000000 1000000 9 0 8 0 true). Time Qed.



Lemma nonhalt13172: ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0RB_---0LE_1LF1LB_1LB0LC") c0.
Proof. solve_cert (NG 0 300000 300000 13 1 8 0 true). Time Qed.

Lemma nonhalt13173: ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LC---") c0.
Proof. solve_cert (NG 0 1000000 1000000 15 2 6 0 true). Time Qed.

Lemma nonhalt13174: ~halts (TM_from_str "1RB1RE_1RC0RB_0LD0RA_1LE1RD_1RF0LC_---1RB") c0.
Proof. solve_cert (NG 0 30000 30000 8 12 0 0 true). Time Qed.



Lemma nonhalt13179: ~halts (TM_from_str "1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RC---") c0.
Proof. solve_cert (NG 0 300000 300000 12 0 6 0 true). Time Qed.

Lemma nonhalt13180: ~halts (TM_from_str "1RB1RE_1LC---_1LD1LC_0RA1LF_1RF0RD_1RA0LC") c0.
Proof. solve_cert (NG 0 100000 100000 12 12 2 0 true). Time Qed.




Lemma nonhalt13190: ~halts (TM_from_str "1RB1LD_0RC0RE_1RD0RC_1RE0LD_1LF0RA_---1LD") c0.
Proof. solve_cert (NG 0 100000 100000 11 1 12 0 true). Time Qed.

Lemma nonhalt13191: ~halts (TM_from_str "1RB1LA_1LA1RC_0LE1RD_0RB0RF_---1LA_0RD0LC") c0.
Proof. solve_cert (NG 0 1000000 1000000 3 12 2 0 true). Time Qed.


Lemma nonhalt13196: ~halts (TM_from_str "1RB0RF_1RC0LE_1RD1RA_1LE---_1LF1LE_0RC1LB") c0.
Proof. solve_cert (NG 0 100000 100000 12 12 2 0 true). Time Qed.

Lemma nonhalt13200: ~halts (TM_from_str "1RB0LD_0RC1RA_1LD1RB_1LE0LF_1RE0RA_---1LC") c0.
Proof. solve_cert (NG 0 100000 100000 15 0 12 0 true). Time Qed.


Lemma nonhalt13202: ~halts (TM_from_str "1RB---_1RC0LB_1RD1LB_0RE1RF_1LE0RC_0RA0RD") c0.
Proof. solve_cert (NG 0 100000 100000 12 12 2 0 true). Time Qed.

Lemma nonhalt13203: ~halts (TM_from_str "1RB0LF_1RC0RC_0RD1RF_1LE0LD_1LA---_1RA1LA") c0.
Proof. solve_cert (NG 0 30000 30000 15 12 2 0 true). Time Qed.

Lemma nonhalt13204: ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_0RE1RF_1RC0RC_---0RE") c0.
Proof. solve_cert (NG 0 1000000 1000000 16 6 6 0 true). Time Qed.

Lemma nonhalt13206: ~halts (TM_from_str "1RB1LF_0RC1LF_0RD0RA_1LD0RE_---1RA_1RA0LF") c0.
Proof. solve_cert (NG 0 300000 300000 16 0 12 0 true). Time Qed.

Lemma nonhalt13207: ~halts (TM_from_str "1RB0LE_1LC0RE_1LD1LC_1LA0LC_0RB0LF_1RE---") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 6 0 true). Time Qed.

Lemma nonhalt13209: ~halts (TM_from_str "1RB1RE_0LC1LF_0LD1LB_1RD1RE_0LE0RA_---1LC") c0.
Proof. solve_cert (NG 0 300000 300000 16 1 0 0 true). Time Qed.

Lemma nonhalt13211: ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1LA_1RE1RA_1LF1LC_---1LE") c0.
Proof. solve_cert (NG 0 1000000 1000000 13 4 2 0 true). Time Qed.

Lemma nonhalt13213: ~halts (TM_from_str "1RB0RD_0RC---_1RD0LF_1LE1RA_1RE0LC_1RE0LD") c0.
Proof. solve_cert (NG 0 1000000 1000000 6 6 6 0 true). Time Qed.

Lemma nonhalt13214: ~halts (TM_from_str "1RB---_1RC0RE_1RD0RB_1LE0LB_0LA0LF_0RA0LD") c0.
Proof. solve_cert (NG 0 300000 300000 11 1 8 0 true). Time Qed.

Lemma nonhalt13216: ~halts (TM_from_str "1RB1RF_1LC0LE_1RD0LB_1RA0RC_1LB0RA_0RD---") c0.
Proof. solve_cert (NG 0 1000000 1000000 6 2 2 0 true). Time Qed.


Lemma nonhalt13222: ~halts (TM_from_str "1RB1RA_1RC1RF_1LD1LD_---1LE_1RF0LE_0RA0LC") c0.
Proof. solve_cert (NG 0 300000 300000 11 0 0 0 true). Time Qed.

Lemma nonhalt13223: ~halts (TM_from_str "1RB0LF_0RC1LE_1RD0RB_0LB0RA_1LC0LA_1LD---") c0.
Proof. solve_cert (NG 0 1000000 1000000 16 2 12 0 true). Time Qed.

Lemma nonhalt13224: ~halts (TM_from_str "1RB0LB_1RC1RE_1LD1RA_---0LA_0RF0RC_1LC1RC") c0.
Proof. solve_cert (NG 0 1000000 1000000 5 12 2 0 true). Time Qed.

Lemma nonhalt13225: ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_1LC---") c0.
Proof. solve_cert (NG 0 100000 100000 10 60 0 0 false). Time Qed.

Lemma nonhalt13226: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_1RD---") c0.
Proof. solve_cert (NG 0 30000 30000 7 32 0 0 false). Time Qed.

Lemma nonhalt13227: ~halts (TM_from_str "1RB1LE_1RC0LF_1RD1RC_1LE0RB_1LA0LA_0LA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 12 48 0 0 false). Time Qed.

Lemma nonhalt13228: ~halts (TM_from_str "1RB---_1RC0RF_1LD0LC_1RE0LC_0RB0LB_1RD1RA") c0.
Proof. solve_cert (NG 0 30000 30000 5 48 0 0 false). Time Qed.



Lemma nonhalt13234: ~halts (TM_from_str "1RB1RE_1LC0RC_0RA0LD_1LA1LD_1RF0LC_1RB---") c0.
Proof. solve_cert (NG 0 10000 10000 10 16 0 0 false). Time Qed.

Lemma nonhalt13235: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA0LC_0LA---") c0.
Proof. solve_cert (NG 0 100000 100000 11 32 0 0 false). Time Qed.



Lemma nonhalt13239: ~halts (TM_from_str "1RB1RA_1RC0RA_1LD1RF_---0LE_1LF1LE_1LA0RD") c0.
Proof. solve_cert (NG 0 300000 300000 4 60 0 0 false). Time Qed.



Lemma nonhalt13245: ~halts (TM_from_str "1RB0RF_0RC0RB_1RD0LE_1RE0RA_1LC0LE_1RD---") c0.
Proof. solve_cert (NG 0 100000 100000 7 48 0 0 false). Time Qed.


Lemma nonhalt13248: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_0LD---") c0.
Proof. solve_cert (NG 0 100000 100000 10 60 0 0 false). Time Qed.

Lemma nonhalt13249: ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LF_0LB0LE_0RE---") c0.
Proof. solve_cert (NG 0 100000 100000 7 48 0 0 false). Time Qed.

Lemma nonhalt13251: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_0RB---") c0.
Proof. solve_cert (NG 0 100000 100000 11 60 0 0 false). Time Qed.


Lemma nonhalt13256: ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LA1LB_1RA1RF_1LC---") c0.
Proof. solve_cert (NG 0 30000 30000 3 32 0 0 false). Time Qed.

Lemma nonhalt13258: ~halts (TM_from_str "1RB0RA_1RC1LF_1LD1LA_0LA0LE_0LC1RE_---0LB") c0.
Proof. solve_cert (NG 0 100000 100000 11 48 0 0 false). Time Qed.

Lemma nonhalt13259: ~halts (TM_from_str "1RB1LF_1LC1RE_---0LD_1LA1LD_1RB1RF_1RC0RE") c0.
Proof. solve_cert (NG 0 300000 300000 14 24 0 0 false). Time Qed.




Lemma nonhalt13265: ~halts (TM_from_str "1RB1RF_1RC1RD_1LD0RA_1RB0LE_1LB1LC_1LD---") c0.
Proof. solve_cert (NG 0 1000000 1000000 4 32 0 0 false). Time Qed.

Lemma nonhalt13267: ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LA1LB_1RF1RB_---1RC") c0.
Proof. solve_cert (NG 0 30000 30000 2 32 0 0 false). Time Qed.

Lemma nonhalt13268: ~halts (TM_from_str "1RB0RA_1LC1RA_0RF0LD_0LE1LD_1LA0LF_---0LB") c0.
Proof. solve_cert (NG 0 300000 300000 16 60 0 0 false). Time Qed.

Lemma nonhalt13270: ~halts (TM_from_str "1RB1RA_1LC1LE_1RD0LD_0LB0RA_1LF0RD_1LC---") c0.
Proof. solve_cert (NG 0 30000 30000 11 32 0 0 false). Time Qed.

Lemma nonhalt13272: ~halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC0LF_0LC---") c0.
Proof. solve_cert (NG 0 30000 30000 3 48 0 0 false). Time Qed.

Lemma nonhalt13273: ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0RB_0LB0LF_0LB---") c0.
Proof. solve_cert (NG 0 300000 300000 4 60 0 0 false). Time Qed.

Lemma nonhalt13274: ~halts (TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB1LC_0RB---") c0.
Proof. solve_cert (NG 0 100000 100000 11 60 0 0 false). Time Qed.


Lemma nonhalt13276: ~halts (TM_from_str "1RB---_1RC0RE_1LD0LC_1RB0LC_1RF0RA_0RD0RF") c0.
Proof. solve_cert (NG 0 100000 100000 7 48 0 0 false). Time Qed.

Lemma nonhalt13277: ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_1LE---") c0.
Proof. solve_cert (NG 0 30000 30000 4 48 0 0 false). Time Qed.


Lemma nonhalt13279: ~halts (TM_from_str "1RB0LB_1LC0RC_1LF1RD_---0RE_0RB0LE_0LA1LA") c0.
Proof. solve_cert (NG 0 1000000 1000000 14 60 0 0 false). Time Qed.



Lemma nonhalt13285: ~halts (TM_from_str "1RB0RC_1LB1RA_1LD0RA_0LE---_1RA0LF_0LD1LA") c0.
Proof. solve_cert (NG 0 300000 300000 3 16 0 0 false). Time Qed.

Lemma nonhalt13286: ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0RC_0LB0LE_---1LF_1RA0LF") c0.
Proof. solve_cert (NG 0 100000 100000 11 48 0 0 false). Time Qed.

Lemma nonhalt13287: ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RE_1LB1LC_1RF1RC_---1RA") c0.
Proof. solve_cert (NG 0 30000 30000 2 48 0 0 false). Time Qed.

Lemma nonhalt13288: ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB1LF_1LC---") c0.
Proof. solve_cert (NG 0 100000 100000 7 48 0 0 false). Time Qed.




Lemma nonhalt13294: ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_1LD---") c0.
Proof. solve_cert (NG 0 100000 100000 15 32 0 0 false). Time Qed.



Lemma nonhalt13297: ~halts (TM_from_str "1RB---_0RC0RA_1RD0RF_1LE0LB_1LF0LD_1RC0LE") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.


Lemma nonhalt13299: ~halts (TM_from_str "1RB0LA_1LC0RE_1LD0LD_1RA0LB_0RF---_0RD1LA") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.


Lemma nonhalt13301: ~halts (TM_from_str "1RB1RC_0RC0RE_1LD0LC_1LA1RF_0RA1LE_---0RD") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.

Lemma nonhalt13302: ~halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC0LA_0LC---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.


Lemma nonhalt13304: ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB1LF_0LB---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.

Lemma nonhalt13305: ~halts (TM_from_str "1RB0LA_1LC1RC_1RD0LC_0RE1RA_0RB1RF_0RB---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.

Lemma nonhalt13306: ~halts (TM_from_str "1RB0RD_1LC0LE_1LD0LB_1RA0LC_0RA0RF_1RE---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.


Lemma nonhalt13308: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA0LF_0LA---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.

Lemma nonhalt13309: ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB1LF_0RC---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.


Lemma nonhalt13313: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_0LC---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.

Lemma nonhalt13316: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_0LD---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.


Lemma nonhalt13320: ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LB_1RA0RE_0LC0LF_1LE---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.


Lemma nonhalt13322: ~halts (TM_from_str "1RB---_1RC0RF_1LD0LC_1RE0LC_0RB0LB_1RD0RA") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.

Lemma nonhalt13323: ~halts (TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB0RD_0RB---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.



Lemma nonhalt13326: ~halts (TM_from_str "1RB0LA_1LC0RA_1RE0LD_1RC1LA_---1RF_1RA0RC") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.

Lemma nonhalt13328: ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB1LF_1RC---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.

Lemma nonhalt13329: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_0RA---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.



Lemma nonhalt13333: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_1LB---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.

Lemma nonhalt13334: ~halts (TM_from_str "1RB1RD_0RC1LA_1LC1LD_1RE0LD_0RB1RF_---0RA") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.

Lemma nonhalt13335: ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB1LF_1LA---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.



Lemma nonhalt13340: ~halts (TM_from_str "1RB---_1LC0LA_1LE0RD_1RC0RD_0LF0RF_1LD0LB") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.



Lemma nonhalt13343: ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LD_0LB0LF_0LB---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.

Lemma nonhalt13345: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_0RC---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.


Lemma nonhalt13347: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_1LD---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.


Lemma nonhalt13353: ~halts (TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB0RF_0RB---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.

Lemma nonhalt13354: ~halts (TM_from_str "1RB0LC_1RC0LB_1LD0RE_1LA0LA_0RF---_0RA1LB") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.

Lemma nonhalt13356: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC0RF_0RD---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.


Lemma nonhalt13364: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_1RC---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.


Lemma nonhalt13366: ~halts (TM_from_str "1RB0RF_1RC0LB_0RD---_1RE1LE_1LB0RA_1RD0RB") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.



Lemma nonhalt13369: ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0RB_1LA0LC_0LD0LF_1LE---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.


Lemma nonhalt13371: ~halts (TM_from_str "1RB1LF_1LC1LE_0LE0LD_0LB1LE_1RA0RE_---0LA") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.

Lemma nonhalt13372: ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_0LC---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.




Lemma nonhalt13378: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC0RF_1RA---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.


Lemma nonhalt13381: ~halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC1RE_0LC---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.

Lemma nonhalt13382: ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RF0LE_0LB---_1RB1LA") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.


Lemma nonhalt13384: ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_1LE0LC_1RA1RE_1RD---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.

Lemma nonhalt13385: ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RF_1LA1RA_1RD0LE_0RD---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.



Lemma nonhalt13389: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA1RE_0LA---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.

Lemma nonhalt13392: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA0RF_0LA---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.

Lemma nonhalt13394: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_0LB---") c0.
Proof. solve_cert (NG 0 100000 100000 15 60 0 0 false). Time Qed.
















































































































































































































































