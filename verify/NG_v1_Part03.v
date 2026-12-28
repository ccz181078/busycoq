From BusyCoq Require Import CTL62.









































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































Lemma nonhalt13396: ~halts (TM_from_str "1RB1LB_1LC0RD_---0LD_1RE1LD_1RC1RF_0LB0RA") c0.
Proof. solve_cert (NG 0 30000 30000 3 48 0 0 false). Time Qed.






Lemma nonhalt13407: ~halts (TM_from_str "1RB0LC_1RC0RF_1RD1LA_1LE1LC_---1LF_1RA1LD") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13408: ~halts (TM_from_str "1RB1LE_1LC1RC_1LD0RB_1RA1LD_1LF1LA_---0LD") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13409: ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LB_0LB1LF_1RC---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13410: ~halts (TM_from_str "1RB1RE_1RC1LE_0RD0RE_1LE---_1LF0RA_1LB0LF") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.


Lemma nonhalt13412: ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1LA_1RE1LC_1RA1RF_---0RD") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13413: ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0LD_0RA0RF_0RA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.



Lemma nonhalt13418: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_0RB---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13419: ~halts (TM_from_str "1RB0RC_1LC1LD_1RD0LB_1LF0RE_1RC1RA_---1LC") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13421: ~halts (TM_from_str "1RB0RB_0RC1RE_0RD1RA_1LD1LA_1RF0LE_0RA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.


Lemma nonhalt13423: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC0RF_1RD---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13424: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_1RB---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.




Lemma nonhalt13428: ~halts (TM_from_str "1RB1LC_0RC0RF_1RD0LE_1RE0RA_1LC0LE_0RC---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.



Lemma nonhalt13432: ~halts (TM_from_str "1RB0RC_0RC1RF_1RD0LE_1RE0RA_1LC0LE_1LD---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.


Lemma nonhalt13434: ~halts (TM_from_str "1RB0RD_1RC0LF_0RD---_1LE0RE_0LB0LA_1RB0LE") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.


Lemma nonhalt13436: ~halts (TM_from_str "1RB0LA_0RC0RE_1LD0RA_0LE---_1LF0RC_0LA1LC") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.


Lemma nonhalt13439: ~halts (TM_from_str "1RB1RC_1LC0RA_1RE0LD_1LB1LF_---1RB_1LA0LB") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13440: ~halts (TM_from_str "1RB0LD_1LC1RC_0LF0RA_1LE1RC_1LA1LC_---1LD") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13442: ~halts (TM_from_str "1RB0RF_1LC---_1LE0LD_0LE1LE_1RA1LC_0RE1RC") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.


Lemma nonhalt13445: ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0LA_1RE0RC_1LA1LC_---0RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13446: ~halts (TM_from_str "1RB1LA_1RC0LD_1LD0RE_---1LE_1RF0LA_0RD0RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.


Lemma nonhalt13448: ~halts (TM_from_str "1RB0RC_1LC1LD_1RA0LB_0RE1RD_0RA1RF_0LC---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.


Lemma nonhalt13454: ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_1LA0LC_1RA0RD_0RB---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.


Lemma nonhalt13457: ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0LA_0RA0RF_0RA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13458: ~halts (TM_from_str "1RB1LD_1RC1RE_1RD---_1RE0LF_1LA0RA_0LB0LD") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.



Lemma nonhalt13461: ~halts (TM_from_str "1RB0RF_1LC0RA_0LE1LD_1LE---_1LA1LE_0RB0LB") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13462: ~halts (TM_from_str "1RB0LA_1RC0LB_0RD0RF_1LE0RE_1LA0RE_---1RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.


Lemma nonhalt13464: ~halts (TM_from_str "1RB1RD_1RC---_1RD0LF_1LE0RE_1RA1LC_0LA0LC") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.


Lemma nonhalt13467: ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1RE1RB_1RA---_0LD0LA") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13468: ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RC_1LE0RD_0LA0LF_---1LC") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13469: ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1RE_1LB1LB_---1RF_1LC0RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13474: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_0RD---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13475: ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0RD_0LB0LF_0LB---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.


Lemma nonhalt13477: ~halts (TM_from_str "1RB---_1LC1LB_1RE0RD_0RE0LE_1LF0RC_0LB1LA") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.


Lemma nonhalt13480: ~halts (TM_from_str "1RB0LA_0RC0RF_1RD0LE_1RE0RA_1LC0LE_0RC---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13481: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_1RD---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13482: ~halts (TM_from_str "1RB1LB_1RC0LB_0RD1LA_1RE1RF_1LF0LC_---0RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.


Lemma nonhalt13484: ~halts (TM_from_str "1RB1LE_1LC1LA_---1LD_1RE1LB_1RF0LA_1RA0RD") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13485: ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0RA_0RA1RF_1LB---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13486: ~halts (TM_from_str "1RB0LC_0RC0RF_1RD0LE_1RE0RA_1LC0LE_0RC---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.




Lemma nonhalt13493: ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_1LA0LC_1RA0RC_0RB---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13494: ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE1RB_0LB0LF_0LB---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.




Lemma nonhalt13499: ~halts (TM_from_str "1RB---_1RC0LE_1LD0RD_1RF1LB_0LF0LB_1RA1RC") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.





Lemma nonhalt13507: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_1RB---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13508: ~halts (TM_from_str "1RB1RD_1LC1LF_0LD1LB_1RE0RA_1RA1RE_---1LD") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13509: ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0RF_---0LE_1LA1LE_1RB1RC") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.

Lemma nonhalt13510: ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB1LF_0LC---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.



Lemma nonhalt13514: ~halts (TM_from_str "1RB0LE_1LC1LA_1LB1RD_0RC0RD_0LA0LF_0LC---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.


Lemma nonhalt13517: ~halts (TM_from_str "1RB1RD_1LC0RA_1LA0LB_0LE1LD_0LC1LF_0RB---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 48 0 0 false). Time Qed.


Lemma nonhalt13523: ~halts (TM_from_str "1RB1RF_1RC1LF_1RD0RF_0RE---_1LB0LE_1LE0RA") c0.
Proof. solve_cert (NG 0 300000 300000 16 60 0 0 false). Time Qed.


Lemma nonhalt13526: ~halts (TM_from_str "1RB1LE_0RC1RC_1LD0RD_1RA0LA_---0LF_0LD0RF") c0.
Proof. solve_cert (NG 0 300000 300000 16 60 0 0 false). Time Qed.

Lemma nonhalt13528: ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_0RA1LA_1LB1RA_0LA0LE") c0.
Proof. solve_cert (NG 0 100000 100000 12 2 6 0 true). Time Qed.


Lemma nonhalt13532: ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_0RB0RE_1RD1LF_0LC---") c0.
Proof. solve_cert (NG 0 100000 100000 5 12 0 0 true). Time Qed.


Lemma nonhalt13537: ~halts (TM_from_str "1RB0RA_0RC0RA_1LB1LD_1LE---_0LF0RF_1LA0LC") c0.
Proof. solve_cert (NG 0 1000000 1000000 16 2 12 0 true). Time Qed.

Lemma nonhalt13538: ~halts (TM_from_str "1RB0RE_1LC0RA_0LD1LB_1RE1LE_1RF0LB_---1RC") c0.
Proof. solve_cert (NG 0 300000 300000 16 60 0 0 false). Time Qed.

Lemma nonhalt13540: ~halts (TM_from_str "1RB1LE_0RC0RB_1RD0LE_1RE0RA_1LC1RF_0LC---") c0.
Proof. solve_cert (NG 0 300000 300000 13 2 12 0 true). Time Qed.

Lemma nonhalt13541: ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_1RE---") c0.
Proof. solve_cert (NG 0 300000 300000 8 2 6 0 true). Time Qed.



Lemma nonhalt13545: ~halts (TM_from_str "1RB1LC_1LA1RD_1LB0LA_1RA1RE_0RF1RB_---1RE") c0.
Proof. solve_cert (NG 0 300000 300000 16 60 0 0 false). Time Qed.

Lemma nonhalt13547: ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LA_0LA0RC_1LA1LC_---1RA") c0.
Proof. solve_cert (NG 0 300000 300000 2 8 4 0 true). Time Qed.

Lemma nonhalt13548: ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE1RD_0LB0LF_0LB---") c0.
Proof. solve_cert (NG 0 300000 300000 9 60 0 0 false). Time Qed.


Lemma nonhalt13550: ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LC_1LA0LD_1RA1RF_0RA---") c0.
Proof. solve_cert (NG 0 100000 100000 8 12 2 0 true). Time Qed.

Lemma nonhalt13551: ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RE_1LA0LD_0RB1RF_0RD---") c0.
Proof. solve_cert (NG 0 100000 100000 14 12 2 0 true). Time Qed.



Lemma nonhalt13559: ~halts (TM_from_str "1RB1RF_1LC0LA_---0LD_1LE0LB_1RA1LE_1RA0RA") c0.
Proof. solve_cert (NG 0 300000 300000 3 12 2 0 true). Time Qed.


Lemma nonhalt13561: ~halts (TM_from_str "1RB1LE_1LB1RC_1RB1RD_0RB0LA_0LF1LD_---0LD") c0.
Proof. solve_cert (NG 0 1000000 1000000 2 8 2 0 true). Time Qed.

Lemma nonhalt13562: ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LD_1RE0LB_1LD0LA_1RA---") c0.
Proof. solve_cert (NG 0 100000 100000 7 4 6 0 true). Time Qed.



Lemma nonhalt13569: ~halts (TM_from_str "1RB0LB_1RC0LD_1LB0LE_0RA0LC_1RD0RF_1RE---") c0.
Proof. solve_cert (NG 0 100000 100000 7 4 6 0 true). Time Qed.

Lemma nonhalt13570: ~halts (TM_from_str "1RB1LD_0RC1RE_1RD0LB_1LA1RF_---0RF_0RB0LA") c0.
Proof. solve_cert (NG 0 300000 300000 3 4 8 0 true). Time Qed.

Lemma nonhalt13571: ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RE_1LF1LA_0RB0LA_---1LD") c0.
Proof. solve_cert (NG 0 300000 300000 9 60 0 0 false). Time Qed.

Lemma nonhalt13573: ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RA_0LA0LC_0LD1LF_1LB---") c0.
Proof. solve_cert (NG 0 100000 100000 14 12 2 0 true). Time Qed.

Lemma nonhalt13574: ~halts (TM_from_str "1RB0LC_1LC0RB_0LF0LD_0LE---_1LA1LE_0RA1LE") c0.
Proof. solve_cert (NG 0 1000000 1000000 14 0 6 0 true). Time Qed.

Lemma nonhalt13575: ~halts (TM_from_str "1RB---_1LC0RB_1LE1LD_1LA0LF_1RC1LB_1RA0LE") c0.
Proof. solve_cert (NG 0 300000 300000 16 60 0 0 false). Time Qed.

Lemma nonhalt13576: ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0RA_1LA0LD_0LD---") c0.
Proof. solve_cert (NG 0 100000 100000 16 2 12 0 true). Time Qed.


Lemma nonhalt13578: ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_1LE0RF_1RD0LA_0RE---") c0.
Proof. solve_cert (NG 0 300000 300000 3 48 0 0 false). Time Qed.


Lemma nonhalt13582: ~halts (TM_from_str "1RB0RC_0RC1LD_1RD0LB_1LB1RE_0RF0LC_0RA---") c0.
Proof. solve_cert (NG 0 100000 100000 15 6 8 0 true). Time Qed.

Lemma nonhalt13583: ~halts (TM_from_str "1RB---_1LC0LB_0LD1LA_1LE0RF_1RD0LD_1RD0RA") c0.
Proof. solve_cert (NG 0 300000 300000 16 60 0 0 false). Time Qed.

Lemma nonhalt13585: ~halts (TM_from_str "1RB1RD_1LC0RE_1LD1RA_1LE0RC_1RF0LD_---0RA") c0.
Proof. solve_cert (NG 0 300000 300000 13 1 8 0 true). Time Qed.

Lemma nonhalt13586: ~halts (TM_from_str "1RB0RA_0RC---_1RD1LD_1LE0RA_1RF1LE_1LC0LF") c0.
Proof. solve_cert (NG 0 300000 300000 16 60 0 0 false). Time Qed.

Lemma nonhalt13589: ~halts (TM_from_str "1RB0RA_1LC0RF_1RB0LD_0LE---_1LB1LE_0RA1RB") c0.
Proof. solve_cert (NG 0 1000000 1000000 11 60 0 0 false). Time Qed.

Lemma nonhalt13590: ~halts (TM_from_str "1RB1LA_1RC0LD_1LA0RE_1LB1LD_0RF0RA_---0RD") c0.
Proof. solve_cert (NG 0 100000 100000 10 60 0 0 false). Time Qed.

Lemma nonhalt13591: ~halts (TM_from_str "1RB0LB_1RC1RE_0RD1RF_0LE0RA_1LF---_1RA0LF") c0.
Proof. solve_cert (NG 0 1000000 1000000 16 2 12 0 true). Time Qed.

Lemma nonhalt13592: ~halts (TM_from_str "1RB1RF_0RC0LC_1LD0RE_0LE0LA_1RA0LB_1LE---") c0.
Proof. solve_cert (NG 0 300000 300000 6 12 0 0 true). Time Qed.

Lemma nonhalt13594: ~halts (TM_from_str "1RB0LE_0LC0RC_1LD0RD_1LA0RA_0LF---_0RB1LF") c0.
Proof. solve_cert (NG 0 300000 300000 6 12 0 0 true). Time Qed.


Lemma nonhalt13597: ~halts (TM_from_str "1RB0RD_0RC0RF_1LD---_1LE0LB_1LA0LD_0LC0RA") c0.
Proof. solve_cert (NG 0 300000 300000 11 1 8 0 true). Time Qed.


Lemma nonhalt13600: ~halts (TM_from_str "1RB0RE_1LC0LD_1RD1LB_1RF0RA_1RD1RC_0LB---") c0.
Proof. solve_cert (NG 0 300000 300000 32 0 12 0 true). Time Qed.


Lemma nonhalt13604: ~halts (TM_from_str "1RB0RF_1RC0RE_0RD0RA_0LE0RA_1LA0LD_---1LE") c0.
Proof. solve_cert (NG 0 300000 300000 32 0 12 0 true). Time Qed.

Lemma nonhalt13607: ~halts (TM_from_str "1RB---_0RC0LF_0RD0RB_1RE0LA_1LF1RA_0LB0LE") c0.
Proof. solve_cert (NG 0 300000 300000 32 0 12 0 true). Time Qed.

Lemma nonhalt13609: ~halts (TM_from_str "1RB1LC_0RC0RB_0LD0RE_1RC1LE_1LA0LF_0LB---") c0.
Proof. solve_cert (NG 0 300000 300000 32 0 12 0 true). Time Qed.


Lemma nonhalt13614: ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_1RE0RC_1RF1RB_0RA0RD") c0.
Proof. solve_cert (NG 0 300000 300000 32 0 12 0 true). Time Qed.


Lemma nonhalt13619: ~halts (TM_from_str "1RB1LF_0RC---_1RD0RD_1LE0RF_1RD0LA_0LE0LB") c0.
Proof. solve_cert (NG 0 300000 300000 32 0 12 0 true). Time Qed.

Lemma nonhalt13620: ~halts (TM_from_str "1RB0LD_1RC0RB_1LD0RC_1LA0LE_1LC1LF_1RC---") c0.
Proof. solve_cert (NG 0 300000 300000 32 0 12 0 true). Time Qed.


Lemma nonhalt13623: ~halts (TM_from_str "1RB0RC_1LC1RA_1LF0LD_1LA0LE_1LC1LB_0RA---") c0.
Proof. solve_cert (NG 0 300000 300000 32 0 12 0 true). Time Qed.


Lemma nonhalt13626: ~halts (TM_from_str "1RB0RF_1RC1RE_0RD0RA_1RE---_1LF0LC_1RA0LE") c0.
Proof. solve_cert (NG 0 300000 300000 32 0 12 0 true). Time Qed.

Lemma nonhalt13629: ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1LD_0RE1RD_0RB1RF_0LA---") c0.
Proof. solve_cert (NG 0 300000 300000 32 0 12 0 true). Time Qed.

Lemma nonhalt13632: ~halts (TM_from_str "1RB0LC_1LC0RF_1RE1LD_1RE1LE_1RA0RA_0RC---") c0.
Proof. solve_cert (NG 0 300000 300000 32 0 12 0 true). Time Qed.



Lemma nonhalt13638: ~halts (TM_from_str "1RB1RD_0RC0RF_1RD---_1LE0LB_1RF0LD_1RA0RE") c0.
Proof. solve_cert (NG 0 300000 300000 32 0 12 0 true). Time Qed.

Lemma nonhalt13639: ~halts (TM_from_str "1RB1LA_1RC0RE_0RD0RA_0LE1RF_1LA0LD_0LC---") c0.
Proof. solve_cert (NG 0 300000 300000 32 0 12 0 true). Time Qed.

Lemma nonhalt13640: ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1LE1LA_0LF0LC_1LA---") c0.
Proof. solve_cert (NG 0 300000 300000 32 0 12 0 true). Time Qed.

Lemma nonhalt13641: ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RF_0RE0RB_1RF---_1LA0LD") c0.
Proof. solve_cert (NG 0 300000 300000 24 0 12 0 true). Time Qed.

Lemma nonhalt13643: ~halts (TM_from_str "1RB0LA_1RC0LF_1LD0RE_---1LA_0RB1LB_1RE0LC") c0.
Proof. solve_cert (NG 0 300000 300000 24 0 12 0 true). Time Qed.


Lemma nonhalt13646: ~halts (TM_from_str "1RB1RF_0LC0RF_---0LD_1RE1LD_1RA0LB_1LE0RA") c0.
Proof. solve_cert (NG 0 300000 300000 24 0 12 0 true). Time Qed.


Lemma nonhalt13648: ~halts (TM_from_str "1RB1RA_1LC0LD_1RE1LD_1LB0RF_---0RA_1RF0RC") c0.
Proof. solve_cert (NG 0 300000 300000 24 0 12 0 true). Time Qed.


Lemma nonhalt13652: ~halts (TM_from_str "1RB0RE_1LC0RC_0RA1LD_1LE1LB_1RA0RF_---0LD") c0.
Proof. solve_cert (NG 0 100000 100000 60 0 12 0 true). Time Qed.


Lemma nonhalt13654: ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RC_1LB0LE_1RF0LE_0RA---") c0.
Proof. solve_cert (NG 0 300000 300000 60 0 12 0 true). Time Qed.

Lemma nonhalt13655: ~halts (TM_from_str "1RB---_1LC0RF_0RD0LC_1LB0RE_1RA1LA_0LE0RD") c0.
Proof. solve_cert (NG 0 300000 300000 60 0 12 0 true). Time Qed.

Lemma nonhalt13656: ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0LE_1LA0LC_0RB0RF_1RE---") c0.
Proof. solve_cert (NG 0 300000 300000 60 0 12 0 true). Time Qed.

Lemma nonhalt13657: ~halts (TM_from_str "1RB0RD_0LC0RA_1RA1LC_1LE0RD_0LF---_1LB1LD") c0.
Proof. solve_cert (NG 0 300000 300000 60 0 12 0 true). Time Qed.

Lemma nonhalt13659: ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1RE0LA_1RF0LC_1LD0LD") c0.
Proof. solve_cert (NG 0 300000 300000 60 0 12 0 true). Time Qed.


Lemma nonhalt13661: ~halts (TM_from_str "1RB1LB_1RC0RD_1LA1LE_1RA0LC_1LF0LC_---0LA") c0.
Proof. solve_cert (NG 0 300000 300000 60 0 12 0 true). Time Qed.


Lemma nonhalt13663: ~halts (TM_from_str "1RB0LA_0RC---_1RD1RA_0RE0LF_1LF1RE_1LD0LA") c0.
Proof. solve_cert (NG 0 300000 300000 60 0 12 0 true). Time Qed.


Lemma nonhalt13665: ~halts (TM_from_str "1RB0LA_1LC1RA_1RE0LD_0RC1LA_1RB0RF_0RD---") c0.
Proof. solve_cert (NG 0 300000 300000 48 0 12 0 true). Time Qed.




Lemma nonhalt13673: ~halts (TM_from_str "1RB1RE_1RC0RA_1RD0RA_1RE0RD_1LF0LE_---0LA") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 0 24 1 true). Time Qed.

Lemma nonhalt13677: ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LF_0LB0LA_0LC---") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 0 24 1 true). Time Qed.


Lemma nonhalt13687: ~halts (TM_from_str "1RB1LB_0RC0RF_0LD1RD_1LE1RA_0LA1LE_---0RC") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 0 24 1 true). Time Qed.

Lemma nonhalt13688: ~halts (TM_from_str "1RB1RE_1RC0LB_1LC0RD_---0RE_0RF1RA_1LF1LB") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 0 24 1 true). Time Qed.

Lemma nonhalt13689: ~halts (TM_from_str "1RB0RA_1LC1RC_1RA0LD_1LE1LF_0LB0RC_---1LE") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 0 24 1 true). Time Qed.

Lemma nonhalt13692: ~halts (TM_from_str "1RB0RF_1RC0RF_1RD0RC_1LE0LD_---0LF_1RA1RD") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 0 24 1 true). Time Qed.

Lemma nonhalt13693: ~halts (TM_from_str "1RB0RD_1LC1RC_1LD0RC_0LE1RB_1LA1LF_---0LB") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 0 24 1 true). Time Qed.

Lemma nonhalt13709: ~halts (TM_from_str "1RB0RF_0RC0RE_1RD0LE_1RE0RA_1LC0LE_0RD---") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 0 24 1 true). Time Qed.

Lemma nonhalt13711: ~halts (TM_from_str "1RB0RD_1LC0LB_1RA0LB_1RE0RF_0RC0RB_0RA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 0 24 1 true). Time Qed.














































