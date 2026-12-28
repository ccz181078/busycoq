From BusyCoq Require Import CTL62.

Lemma nonhalt7: ~halts (TM_from_str "1RB1LD_1LC1RE_0LD1RA_0LA1LA_---1RF_0RC0RB") c0.
Proof. solve_cert (NG 0 30000 30000 12 1 6 0 true). Time Qed.

Lemma nonhalt22: ~halts (TM_from_str "1RB1RF_1LC0RB_1LD1LD_1RE0LD_1RA0RE_---1RD") c0.
Proof. solve_cert (NG 0 1000000 1000000 15 2 6 0 true). Time Qed.

Lemma nonhalt60: ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_1LA0LA_1RA1RF_---0RC") c0.
Proof. solve_cert (NG 0 100000 100000 11 2 6 0 true). Time Qed.

Lemma nonhalt128: ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RA_1LA1LB_1LF0LF_---0LD") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 2 4 0 true). Time Qed.


Lemma nonhalt331: ~halts (TM_from_str "1RB1LC_1LA1RD_1LB0RF_0LE0RB_0LF0RC_---0LD") c0.
Proof. solve_cert (NG 0 1000000 1000000 12 0 4 0 true). Time Qed.

Lemma nonhalt466: ~halts (TM_from_str "1RB1LF_1RC0RB_1RD---_1RE1RD_1LA1LB_1LE0LF") c0.
Proof. solve_cert (NG 0 3000 3000 2 2 4 0 true). Time Qed.




Lemma nonhalt1094: ~halts (TM_from_str "1RB0LA_0RC1LA_1RD0RB_1LE1LD_1LB0LF_0LC---") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 6 0 true). Time Qed.

Lemma nonhalt1966: ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0LE_0RC0LF_0RD---") c0.
Proof. solve_cert (NG 0 3000 3000 2 2 4 0 true). Time Qed.




Lemma nonhalt2557: ~halts (TM_from_str "1RB1LC_0RC0RF_0RD0LA_1LE0RE_0LC1RA_---0RE") c0.
Proof. solve_cert (NG 0 3000 3000 2 2 4 0 true). Time Qed.


Lemma nonhalt6354: ~halts (TM_from_str "1RB0LC_1LB1LA_1LD1LC_1RE1RF_---0RF_0RE0RB") c0.
Proof. solve_cert (NG 0 3000 3000 2 2 4 0 true). Time Qed.


Lemma nonhalt7048: ~halts (TM_from_str "1RB1LA_1RC0LD_0LA0RC_0LF0LE_0RF0RD_1LB---") c0.
Proof. solve_cert (NG 0 10000 10000 4 0 6 0 true). Time Qed.

Lemma nonhalt7052: ~halts (TM_from_str "1RB0RE_0RC0RA_1LD0LC_0LE0LF_1RA0LB_1LA---") c0.
Proof. solve_cert (NG 0 30000 30000 3 2 6 0 true). Time Qed.


Lemma nonhalt7140: ~halts (TM_from_str "1RB1RE_1LC0RA_---0LD_1LE0LB_1RA0RF_0LE0LA") c0.
Proof. solve_cert (NG 0 30000 30000 10 0 2 0 true). Time Qed.



Lemma nonhalt7248: ~halts (TM_from_str "1RB0LE_1LC0RA_1RA0LD_1LA0LF_0RC1LD_0LB---") c0.
Proof. solve_cert (NG 0 100000 100000 1 2 2 0 true). Time Qed.

Lemma nonhalt7268: ~halts (TM_from_str "1RB0LA_1LC1RE_0RE0LD_0LC0LB_0RA0RF_1RA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 4 1 2 0 true). Time Qed.

Lemma nonhalt7375: ~halts (TM_from_str "1RB1LD_1RC0RA_0RD1RA_0LE0LA_1LF0LA_---0LE") c0.
Proof. solve_cert (NG 0 3000 3000 3 1 6 0 true). Time Qed.

Lemma nonhalt7394: ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0RF_1LA1LB_---1LF_0LA0LF") c0.
Proof. solve_cert (NG 0 30000 30000 3 2 4 0 true). Time Qed.

Lemma nonhalt7407: ~halts (TM_from_str "1RB0RB_1RC1RA_0LD0LF_0LE1LD_1RA1LC_---0RE") c0.
Proof. solve_cert (NG 0 10000 10000 6 0 4 0 true). Time Qed.

Lemma nonhalt7420: ~halts (TM_from_str "1RB1RE_1LC1RB_0LD1RD_1LA1LE_1LF0RA_---0LB") c0.
Proof. solve_cert (NG 0 30000 30000 5 1 2 0 true). Time Qed.

Lemma nonhalt7450: ~halts (TM_from_str "1RB1RD_1RC1LF_0RD---_1LE0RF_0RA0LF_0LB0RE") c0.
Proof. solve_cert (NG 0 3000 3000 3 2 6 0 true). Time Qed.

Lemma nonhalt7492: ~halts (TM_from_str "1RB1RE_1RC---_0LD1RF_0RE1LD_1RE0LC_0RA0RD") c0.
Proof. solve_cert (NG 0 100000 100000 13 2 12 0 true). Time Qed.


Lemma nonhalt7566: ~halts (TM_from_str "1RB0LC_0RC1LB_1RD0LF_1RE0RD_1LE1RB_0LA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 4 1 2 0 true). Time Qed.

Lemma nonhalt7572: ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_0RE0LD_1RA---_0LA0RC") c0.
Proof. solve_cert (NG 0 10000 10000 2 2 6 0 true). Time Qed.



Lemma nonhalt8060: ~halts (TM_from_str "1RB1RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1RC---") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 6 0 true). Time Qed.


Lemma nonhalt8090: ~halts (TM_from_str "1RB1RD_1LC0LF_1LD0LB_1RE0RA_---0RF_1LB0RC") c0.
Proof. solve_cert (NG 0 1000000 1000000 4 1 2 0 true). Time Qed.

Lemma nonhalt8110: ~halts (TM_from_str "1RB1LB_1LC0RB_0LD1LA_1RA0LE_0LF0LD_1LC---") c0.
Proof. solve_cert (NG 0 10000 10000 10 1 8 0 true). Time Qed.

Lemma nonhalt8113: ~halts (TM_from_str "1RB1RA_1LC0RE_1LA0LD_0LB1LB_0LA1RF_0RB---") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 6 0 true). Time Qed.




Lemma nonhalt8160: ~halts (TM_from_str "1RB1RB_0LC1RD_1RA1LC_0RB0RE_0RF0LB_0RA---") c0.
Proof. solve_cert (NG 0 30000 30000 3 2 4 0 true). Time Qed.



Lemma nonhalt8179: ~halts (TM_from_str "1RB0RD_1RC1RD_1LA0RC_1LF0RE_1RF---_0LA0LF") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.

Lemma nonhalt8186: ~halts (TM_from_str "1RB1LC_1LA1RF_1RA0LD_0LE0LC_1RC0RE_---1RE") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.




Lemma nonhalt8210: ~halts (TM_from_str "1RB0RD_1RC1RF_1LD0LE_0LA1RE_1RA1LC_0RA---") c0.
Proof. solve_cert (NG 0 100000 100000 12 0 4 0 true). Time Qed.



Lemma nonhalt8240: ~halts (TM_from_str "1RB0LA_0RC0RA_1RD1RE_1LE0LB_0RF0LD_---1RA") c0.
Proof. solve_cert (NG 0 3000 3000 3 1 6 0 true). Time Qed.

Lemma nonhalt8243: ~halts (TM_from_str "1RB0RE_1LC0LE_1RA0LD_1LC0LB_1LC1RF_0RC---") c0.
Proof. solve_cert (NG 0 3000 3000 3 1 6 0 true). Time Qed.


Lemma nonhalt8270: ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE---_0LC0LB_1LA1LE") c0.
Proof. solve_cert (NG 0 10000 10000 8 1 6 0 true). Time Qed.





Lemma nonhalt8303: ~halts (TM_from_str "1RB0RD_0RC1LA_0LD0RE_1LB0LC_1RF---_0RA1RE") c0.
Proof. solve_cert (NG 0 30000 30000 6 1 4 0 true). Time Qed.



Lemma nonhalt8323: ~halts (TM_from_str "1RB1RC_1LC1RB_1LD0RA_1RA0LE_0LF---_0LB0RF") c0.
Proof. solve_cert (NG 0 30000 30000 8 0 8 0 true). Time Qed.



Lemma nonhalt8339: ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1RE_0LE1LB_1RF0RA_1RC---") c0.
Proof. solve_cert (NG 0 100000 100000 3 1 4 0 true). Time Qed.


Lemma nonhalt8351: ~halts (TM_from_str "1RB0LE_0RC0RB_0LD1RC_1RE0RA_1LA0LF_0LD---") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.




Lemma nonhalt8405: ~halts (TM_from_str "1RB0LB_1RC0RE_1LD1RB_1LA0LD_1RF---_1LD0RB") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.






Lemma nonhalt8462: ~halts (TM_from_str "1RB1LF_0LC1RB_0RD1LD_1LE0LA_1LA---_1LB0RF") c0.
Proof. solve_cert (NG 0 3000 3000 3 1 6 0 true). Time Qed.


Lemma nonhalt8468: ~halts (TM_from_str "1RB0RF_0LC1RC_---0LD_1LE1LE_1RA1LB_1RE1LD") c0.
Proof. solve_cert (NG 0 3000 3000 3 1 6 0 true). Time Qed.



Lemma nonhalt8526: ~halts (TM_from_str "1RB0RB_1LC1RD_0LD0LB_0RA1LE_---1LF_1RA0LF") c0.
Proof. solve_cert (NG 0 10000 10000 1 2 8 0 true). Time Qed.






Lemma nonhalt8632: ~halts (TM_from_str "1RB1LC_0LA0RD_1RD0LF_1RE0RD_1RB0RC_1LE---") c0.
Proof. solve_cert (NG 0 3000 3000 3 1 6 0 true). Time Qed.

Lemma nonhalt8636: ~halts (TM_from_str "1RB0LE_1LC0RC_1RA1LD_0RB0RA_0LA1LF_0LC---") c0.
Proof. solve_cert (NG 0 3000 3000 3 1 6 0 true). Time Qed.






Lemma nonhalt8744: ~halts (TM_from_str "1RB0LF_1RC0LE_1LD0RC_1LA1LB_0RC1RB_---0LD") c0.
Proof. solve_cert (NG 0 3000 3000 3 1 6 0 true). Time Qed.

Lemma nonhalt8745: ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1RD0RB_1RA1RF_1RC1LD") c0.
Proof. solve_cert (NG 0 3000 3000 3 1 6 0 true). Time Qed.


Lemma nonhalt8786: ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LE_1LA0LC_1LA1RF_0RA---") c0.
Proof. solve_cert (NG 0 3000 3000 3 1 6 0 true). Time Qed.

Lemma nonhalt8802: ~halts (TM_from_str "1RB1RD_1LC0RF_---0LD_0LE0LA_1RE0RA_1LE1RC") c0.
Proof. solve_cert (NG 0 3000 3000 3 1 6 0 true). Time Qed.







Lemma nonhalt8863: ~halts (TM_from_str "1RB0RE_0RC0RB_0RD1RD_1LD0LE_1RF1LC_1RA---") c0.
Proof. solve_cert (NG 0 3000 3000 3 1 6 0 true). Time Qed.

Lemma nonhalt8865: ~halts (TM_from_str "1RB0LD_0RC0LF_1LC1RA_1LB1LE_0RA0LA_---1RA") c0.
Proof. solve_cert (NG 0 100000 100000 5 2 6 0 true). Time Qed.


Lemma nonhalt8902: ~halts (TM_from_str "1RB1RC_1LA0RA_1RE1LD_1LE0LD_0RA0LF_---1LB") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 0 0 true). Time Qed.


Lemma nonhalt8916: ~halts (TM_from_str "1RB0RF_1RC1LB_0LD1RE_1LA0LC_1LD1RA_---0RB") c0.
Proof. solve_cert (NG 0 10000 10000 4 2 6 0 true). Time Qed.

Lemma nonhalt8921: ~halts (TM_from_str "1RB---_1LC0LF_0LD0LB_1RE0RD_0RF0RA_1LB0RC") c0.
Proof. solve_cert (NG 0 30000 30000 3 0 4 0 true). Time Qed.


Lemma nonhalt8927: ~halts (TM_from_str "1RB---_1RC1LD_1LB0RF_1RE0LB_0RA0LE_1RE1LB") c0.
Proof. solve_cert (NG 0 30000 30000 5 1 8 0 true). Time Qed.

Lemma nonhalt8936: ~halts (TM_from_str "1RB0LF_1LC1RD_0LE1LA_1LC0RB_---1RA_0LA1LC") c0.
Proof. solve_cert (NG 0 100000 100000 8 1 2 0 true). Time Qed.

Lemma nonhalt8938: ~halts (TM_from_str "1RB---_1RC0LE_1RD0RA_1LE0RF_1LB0LF_1RA1LB") c0.
Proof. solve_cert (NG 0 30000 30000 6 2 0 0 true). Time Qed.







Lemma nonhalt8968: ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LF_1LA1LC_1RF1RD_---0RB") c0.
Proof. solve_cert (NG 0 30000 30000 11 2 4 0 true). Time Qed.

Lemma nonhalt8975: ~halts (TM_from_str "1RB0LB_0LC1RE_0LD1LC_1LA1RF_0RF---_1RA1RD") c0.
Proof. solve_cert (NG 0 30000 30000 4 2 6 0 true). Time Qed.

Lemma nonhalt8985: ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_0RE1RA_---0LB_1RD0LB") c0.
Proof. solve_cert (NG 0 10000 10000 8 1 6 0 true). Time Qed.

Lemma nonhalt8989: ~halts (TM_from_str "1RB0LC_1LC0RA_1RE1LD_1LC1LA_1RA0RF_---1RC") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 2 0 true). Time Qed.

Lemma nonhalt9002: ~halts (TM_from_str "1RB1LD_0LC0RE_1LD1LC_1RE0LA_1RF0RA_---0RD") c0.
Proof. solve_cert (NG 0 10000 10000 4 0 6 0 true). Time Qed.


Lemma nonhalt9016: ~halts (TM_from_str "1RB0LB_1LC---_1RF0LD_1LE0RC_0RA1LE_0RA1RC") c0.
Proof. solve_cert (NG 0 30000 30000 4 2 4 0 true). Time Qed.

Lemma nonhalt9017: ~halts (TM_from_str "1RB0RB_0LC0RF_1RD1LC_1RA0LE_1RD0LE_---0RA") c0.
Proof. solve_cert (NG 0 30000 30000 7 1 2 0 true). Time Qed.

Lemma nonhalt9018: ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LE_1RB0RB_0LF1LA_---0LD") c0.
Proof. solve_cert (NG 0 100000 100000 3 1 4 0 true). Time Qed.



Lemma nonhalt9066: ~halts (TM_from_str "1RB---_1LC1RF_1LE0RD_0LF0RB_1LD0LD_0RA1RC") c0.
Proof. solve_cert (NG 0 100000 100000 4 2 4 0 true). Time Qed.


Lemma nonhalt9075: ~halts (TM_from_str "1RB1LC_1LC0RB_0LE1LD_1LE---_1LF0LB_1LA0RF") c0.
Proof. solve_cert (NG 0 3000 3000 1 2 4 0 true). Time Qed.


Lemma nonhalt9093: ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0RB_1LE1RE_1LA---_1LA0LC") c0.
Proof. solve_cert (NG 0 300000 300000 15 1 6 0 true). Time Qed.

Lemma nonhalt9095: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LC_1LE---_1RF0LE_0RA0RC") c0.
Proof. solve_cert (NG 0 30000 30000 3 2 2 0 true). Time Qed.

Lemma nonhalt9096: ~halts (TM_from_str "1RB0RA_1LC0RB_1LF0LD_1LE---_1LB0LE_1RA0LC") c0.
Proof. solve_cert (NG 0 10000 10000 7 0 2 0 true). Time Qed.


Lemma nonhalt9110: ~halts (TM_from_str "1RB0LC_1LC0RE_0LF0LD_1RE1LA_0RC---_1RA1RB") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt9111: ~halts (TM_from_str "1RB0LF_0RC1LE_1LB1RD_1LC0RD_0LA---_0LD0RB") c0.
Proof. solve_cert (NG 0 30000 30000 12 1 6 0 true). Time Qed.

Lemma nonhalt9114: ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_1RE0LC_---0RF_0RC1RA") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9129: ~halts (TM_from_str "1RB0LA_1RC1LF_1RD0RC_1RE0RA_1LB0LE_---1LA") c0.
Proof. solve_cert (NG 0 1000000 1000000 1 1 4 0 true). Time Qed.

Lemma nonhalt9130: ~halts (TM_from_str "1RB0LA_1LC0LE_0RD1RC_0RB0RE_1LF0LA_1LE---") c0.
Proof. solve_cert (NG 0 30000 30000 6 1 4 0 true). Time Qed.

Lemma nonhalt9134: ~halts (TM_from_str "1RB0RE_1RC0RA_0LD0RB_1LC1LE_1LD0LF_1LA---") c0.
Proof. solve_cert (NG 0 100000 100000 2 0 4 0 true). Time Qed.

Lemma nonhalt9146: ~halts (TM_from_str "1RB1LB_1LC1RE_---0LD_1LA0RF_1RF0RF_1RD0LB") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.


Lemma nonhalt9160: ~halts (TM_from_str "1RB0RF_1LC0RE_1RD0LB_1LB0RA_0LD1RA_0RC---") c0.
Proof. solve_cert (NG 0 300000 300000 1 2 2 0 true). Time Qed.


Lemma nonhalt9187: ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RE_1LA0LE_1RF1LA_1RA---") c0.
Proof. solve_cert (NG 0 100000 100000 7 0 2 0 true). Time Qed.

Lemma nonhalt9193: ~halts (TM_from_str "1RB0RB_0RC0LF_1LC1RD_1RA0LE_0RF0LD_0LA---") c0.
Proof. solve_cert (NG 0 300000 300000 7 2 8 0 true). Time Qed.

Lemma nonhalt9194: ~halts (TM_from_str "1RB1RF_1LC0RF_1RD0LD_1LE---_0LF0RC_0RA0LE") c0.
Proof. solve_cert (NG 0 300000 300000 9 1 2 0 true). Time Qed.

Lemma nonhalt9199: ~halts (TM_from_str "1RB1RC_0LA1RF_1LD0RF_---1LE_1RF0LC_0LA1RA") c0.
Proof. solve_cert (NG 0 3000 3000 3 2 6 0 true). Time Qed.

Lemma nonhalt9201: ~halts (TM_from_str "1RB0LD_0LC0RD_1LE1LA_0RE0LB_1LF1RD_0LA---") c0.
Proof. solve_cert (NG 0 3000 3000 3 2 6 0 true). Time Qed.

Lemma nonhalt9209: ~halts (TM_from_str "1RB0LB_1RC1RE_0LD0RB_1LE1LA_1LF0LC_---1LD") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9215: ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0LA1RE_0RD1LB_0LE---") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.


Lemma nonhalt9249: ~halts (TM_from_str "1RB0RA_1LC1RC_1RA0LD_1LE0LC_1LF---_1RA1LD") c0.
Proof. solve_cert (NG 0 3000 3000 2 2 6 0 true). Time Qed.

Lemma nonhalt9256: ~halts (TM_from_str "1RB0RA_0RC0RF_1LD0RE_1LE0LC_0LA0LD_1RD---") c0.
Proof. solve_cert (NG 0 300000 300000 3 2 4 0 true). Time Qed.

Lemma nonhalt9258: ~halts (TM_from_str "1RB1LF_0RC---_1LD0RF_0RE0LF_1RA1RC_0LA0RD") c0.
Proof. solve_cert (NG 0 3000 3000 3 2 6 0 true). Time Qed.



Lemma nonhalt9271: ~halts (TM_from_str "1RB---_1LC0LF_1RD1LB_0RB1RE_1RF0RD_0RA1LB") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.


Lemma nonhalt9283: ~halts (TM_from_str "1RB0LA_1LC0LE_0RD1RC_0RB0RE_1LE1RF_---1LA") c0.
Proof. solve_cert (NG 0 300000 300000 10 0 4 0 true). Time Qed.




Lemma nonhalt9312: ~halts (TM_from_str "1RB---_1RC0LB_1LD1RF_0RF0LE_0LD0LC_0RB0RA") c0.
Proof. solve_cert (NG 0 30000 30000 1 0 6 0 true). Time Qed.



Lemma nonhalt9319: ~halts (TM_from_str "1RB0RF_0LC0LB_1RE1LD_1LB1RA_0RD---_1RD1RC") c0.
Proof. solve_cert (NG 0 30000 30000 5 1 8 0 true). Time Qed.

Lemma nonhalt9343: ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LF_1LA1LD_1RF1LB_---0RB") c0.
Proof. solve_cert (NG 0 10000 10000 4 2 4 0 true). Time Qed.



Lemma nonhalt9360: ~halts (TM_from_str "1RB1LC_1LC0RB_0LF0LD_1LE0RD_1LA---_1RA0LF") c0.
Proof. solve_cert (NG 0 3000 3000 4 2 8 0 true). Time Qed.


Lemma nonhalt9378: ~halts (TM_from_str "1RB1LD_1LC0LF_1RD0RD_1LB1RE_0LC1RC_---0LA") c0.
Proof. solve_cert (NG 0 3000 3000 3 2 6 0 true). Time Qed.

Lemma nonhalt9379: ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0RB_---1LB_0LB1LF_0LE1LC") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 6 0 true). Time Qed.


Lemma nonhalt9400: ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_1LA0LA_1RF0RA_---0RB") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.


Lemma nonhalt9409: ~halts (TM_from_str "1RB0LC_1LC1RD_1LA0RB_0RE1RC_1LB1RF_---1LD") c0.
Proof. solve_cert (NG 0 100000 100000 15 2 2 0 true). Time Qed.

Lemma nonhalt9413: ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RA_0LA1LF_0RD0LF_0LC---") c0.
Proof. solve_cert (NG 0 10000 10000 8 2 8 0 true). Time Qed.

Lemma nonhalt9420: ~halts (TM_from_str "1RB0RA_1LB1RC_0RD1LC_1RA0LE_0LF---_1RC0LD") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9423: ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RF_1LA0LD_---1LF_1RA0LF") c0.
Proof. solve_cert (NG 0 10000 10000 1 1 4 0 true). Time Qed.




Lemma nonhalt9467: ~halts (TM_from_str "1RB0LA_1LC0RB_0LD1LD_1LA0RE_1RF1RA_---0RE") c0.
Proof. solve_cert (NG 0 3000 3000 1 2 4 0 true). Time Qed.



Lemma nonhalt9478: ~halts (TM_from_str "1RB0LA_1RC---_0RD1RF_0RE0LF_1LB0LA_1LE1RB") c0.
Proof. solve_cert (NG 0 100000 100000 12 0 8 0 true). Time Qed.


Lemma nonhalt9506: ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LA_1RE---_0RF1RC_0RA1RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 1 1 4 0 true). Time Qed.

Lemma nonhalt9507: ~halts (TM_from_str "1RB1RE_1LC0RE_1LE1LD_0RE---_1LF0RA_0LA0LB") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9512: ~halts (TM_from_str "1RB1LD_0RC1RE_0RD0RD_1LA1LE_0LA0LF_---0RA") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.



Lemma nonhalt9529: ~halts (TM_from_str "1RB0LE_0RC1RB_1LC0LD_0RA0LA_0RD0LF_---0LC") c0.
Proof. solve_cert (NG 0 30000 30000 6 0 8 0 true). Time Qed.


Lemma nonhalt9534: ~halts (TM_from_str "1RB---_0LC0RB_1RE0LD_1LC1LB_1RD0RF_1RC0RA") c0.
Proof. solve_cert (NG 0 300000 300000 8 0 6 0 true). Time Qed.

Lemma nonhalt9538: ~halts (TM_from_str "1RB0RA_1LC1RC_1RA1LD_0LE0LC_1LB0LF_---1LA") c0.
Proof. solve_cert (NG 0 300000 300000 3 1 4 0 true). Time Qed.


Lemma nonhalt9545: ~halts (TM_from_str "1RB1RE_0LC0RA_1LE1LD_1RA0LA_1LF0LB_---1LC") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9547: ~halts (TM_from_str "1RB0RD_1LC0LB_1RE0LD_0RE1LF_1RA0RA_0LE---") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.


Lemma nonhalt9551: ~halts (TM_from_str "1RB0RF_1LC1RA_0RA0LD_0RA1LE_0LA0LC_1RC---") c0.
Proof. solve_cert (NG 0 10000 10000 4 2 6 0 true). Time Qed.

Lemma nonhalt9564: ~halts (TM_from_str "1RB0RF_1RC0RF_0LD---_1RA0LE_1LD1LE_1RD0RD") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.


Lemma nonhalt9576: ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LC_0LF0LE_0RF0RD_1LA---") c0.
Proof. solve_cert (NG 0 30000 30000 4 1 4 0 true). Time Qed.





Lemma nonhalt9587: ~halts (TM_from_str "1RB---_0RC0RB_1LD1LA_0LE1LC_1LF1LB_1LB0LC") c0.
Proof. solve_cert (NG 0 10000 10000 8 1 6 0 true). Time Qed.


Lemma nonhalt9606: ~halts (TM_from_str "1RB0LA_0RC1LF_0RD1LC_0LE0RF_1LE1LA_---1RA") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.


Lemma nonhalt9612: ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0RC1LE_0LD1RA_0RE---") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.


Lemma nonhalt9618: ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0RB1LE_0LD1RC_0RE---") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.


Lemma nonhalt9629: ~halts (TM_from_str "1RB0LE_1RC1LF_0RD---_1LD0RE_1RD0LF_1RA0LB") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9633: ~halts (TM_from_str "1RB0RC_1LC---_1RE1LD_1RA0LF_1LD0RA_0LA0LD") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9634: ~halts (TM_from_str "1RB1RC_1LC1RA_0LF0RD_---1RE_0RB0RE_0LA0LE") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9642: ~halts (TM_from_str "1RB---_0RC1RD_1LD0RD_1LE1RC_1RF0LE_1RC1RA") c0.
Proof. solve_cert (NG 0 10000 10000 1 1 8 0 true). Time Qed.



Lemma nonhalt9649: ~halts (TM_from_str "1RB0LD_1RC0LB_0RD0RF_1RE1LE_1LB0RA_---1RA") c0.
Proof. solve_cert (NG 0 3000 3000 1 2 4 0 true). Time Qed.

Lemma nonhalt9652: ~halts (TM_from_str "1RB0LD_0LC1RF_---1LD_0LE0RA_1RE1LB_1RD0RF") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.



Lemma nonhalt9666: ~halts (TM_from_str "1RB0RF_0LC1RF_---1RD_0LE1LB_0LA1LF_1RA0LD") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9667: ~halts (TM_from_str "1RB0LF_1LC0RD_0RE0LD_1LE0RA_1LA0RE_1LC---") c0.
Proof. solve_cert (NG 0 300000 300000 11 2 4 0 true). Time Qed.

Lemma nonhalt9669: ~halts (TM_from_str "1RB1LE_0RC0RA_0RD---_1LE0RA_0LE0LF_1RF1RB") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 8 0 true). Time Qed.


Lemma nonhalt9685: ~halts (TM_from_str "1RB0LD_1RC0RC_1LA0RA_0LF0LE_0LB0LE_1LB---") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 8 0 true). Time Qed.

Lemma nonhalt9692: ~halts (TM_from_str "1RB0LA_1RC0RC_1LD1RE_0LE0LC_0RB1LF_---1LA") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.


Lemma nonhalt9704: ~halts (TM_from_str "1RB1LA_0LC1RC_1LE0RD_1LB1RD_1RD1LF_---0LA") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.



Lemma nonhalt9713: ~halts (TM_from_str "1RB---_0LC1LB_0LE0LD_1LA0RD_0LF0RF_1RF0RD") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9719: ~halts (TM_from_str "1RB0LA_0RC0RD_1LA1RE_1LC0RE_1LF1RA_1LD---") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.



Lemma nonhalt9731: ~halts (TM_from_str "1RB---_1LC1RE_1RE0LD_1LA0LB_1LD0RF_0RD0RE") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.


Lemma nonhalt9743: ~halts (TM_from_str "1RB1LE_1RC---_1RD0LA_1RE1LA_1LF0RE_0LD0LC") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9746: ~halts (TM_from_str "1RB0RB_1RC0RC_0LD0RF_0LE1LD_1LA1RA_---1RA") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.


Lemma nonhalt9766: ~halts (TM_from_str "1RB1LE_0LC0RF_0LE1LD_1LE0LE_1RA0LB_1RE---") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9769: ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RA_---1RE_0LC1LF_1LA1RF") c0.
Proof. solve_cert (NG 0 300000 300000 8 0 2 0 true). Time Qed.


Lemma nonhalt9788: ~halts (TM_from_str "1RB0RD_1LC1RF_1RA0LD_1RC0LE_0RD0LC_0RB---") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9792: ~halts (TM_from_str "1RB1LC_1LC0RE_1RE0LD_0LE0LC_1RF0RA_1LA---") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9796: ~halts (TM_from_str "1RB0LA_0RC1RC_1LC1RD_0RE1LA_1RA0RF_---0RB") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.


Lemma nonhalt9806: ~halts (TM_from_str "1RB0RF_1RC0LB_0RD1RD_1LD1RE_0RA1LB_---0RC") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.


Lemma nonhalt9812: ~halts (TM_from_str "1RB1LA_0RC1LC_1RD0LC_0RE1RE_1LF0RA_0LA---") c0.
Proof. solve_cert (NG 0 30000 30000 6 0 2 0 true). Time Qed.

Lemma nonhalt9814: ~halts (TM_from_str "1RB1LC_1LA1RD_1LB0LE_1RB0RB_0LF1RE_---1LA") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9816: ~halts (TM_from_str "1RB1LD_0RC1RE_1RD0RD_1LA1LE_0LA0LF_---0RA") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9818: ~halts (TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA0LF_---1RC_1RB1LD") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.


Lemma nonhalt9820: ~halts (TM_from_str "1RB0LE_1RC1LE_1LD0RC_0LB0LA_1RF1LC_1RA---") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9824: ~halts (TM_from_str "1RB0RC_1LC1RE_1LD0RD_1RB0LB_1LA0RF_1RA---") c0.
Proof. solve_cert (NG 0 3000 3000 1 2 4 0 true). Time Qed.


Lemma nonhalt9840: ~halts (TM_from_str "1RB1LE_1LC0RB_0LA0LD_1RA0LE_1RF1LB_1RD---") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9850: ~halts (TM_from_str "1RB1LA_0RC0RD_0RD0RF_1LD0LE_0LA1LC_---0RE") c0.
Proof. solve_cert (NG 0 300000 300000 7 2 0 0 true). Time Qed.

Lemma nonhalt9860: ~halts (TM_from_str "1RB1RE_1LC0RA_1RA0LD_0LB1LF_0LE1RC_---1LA") c0.
Proof. solve_cert (NG 0 300000 300000 5 2 8 0 true). Time Qed.

Lemma nonhalt9861: ~halts (TM_from_str "1RB0LE_0RC0RF_1LD---_1LA0RB_0LB0LA_1RD1LA") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.

Lemma nonhalt9866: ~halts (TM_from_str "1RB0LA_0RC0RF_1RD---_1RE0LD_1LA0RE_0LF1RC") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 6 0 true). Time Qed.

Lemma nonhalt9873: ~halts (TM_from_str "1RB0LE_1RC0RB_1LC1RD_0RA1LD_0LF---_1RD0LA") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 4 0 true). Time Qed.







Lemma nonhalt9920: ~halts (TM_from_str "1RB0LC_0LC1RF_1LA1LD_1RE1LC_---1RA_1RA0RE") c0.
Proof. solve_cert (NG 0 10000 10000 15 2 4 0 true). Time Qed.


Lemma nonhalt9945: ~halts (TM_from_str "1RB0RD_0LC1RF_0RA1LD_1RE1LE_1RA0LE_---0RC") c0.
Proof. solve_cert (NG 0 1000000 1000000 9 0 0 0 true). Time Qed.

Lemma nonhalt9948: ~halts (TM_from_str "1RB0LC_1RC0RA_0RD0RB_1LE0LD_0LA0LF_1LB---") c0.
Proof. solve_cert (NG 0 100000 100000 3 0 4 0 true). Time Qed.


Lemma nonhalt9958: ~halts (TM_from_str "1RB0RF_1LC0RE_1RD0LC_1LB0RA_---1LD_1LC1RA") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.

Lemma nonhalt9965: ~halts (TM_from_str "1RB0RD_1RC0LE_1LD1RA_---1RB_1LB1LF_1RD1LE") c0.
Proof. solve_cert (NG 0 30000 30000 9 2 2 0 true). Time Qed.


Lemma nonhalt9970: ~halts (TM_from_str "1RB1LA_1RC0LD_1LD0RE_1LA1LB_0RF---_0RA0LF") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.


Lemma nonhalt9978: ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_---1LB_1RC0RF_1LA1RE") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.

Lemma nonhalt9981: ~halts (TM_from_str "1RB0LC_1LC0RE_1LA0RD_0LB1RE_1RC0RF_0RA---") c0.
Proof. solve_cert (NG 0 300000 300000 1 2 2 0 true). Time Qed.




Lemma nonhalt10068: ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_1RE0LE_1RB0RE_0LC---") c0.
Proof. solve_cert (NG 0 30000 30000 7 1 2 0 true). Time Qed.

Lemma nonhalt10071: ~halts (TM_from_str "1RB0LD_1LC0RD_---1LA_1RE1LD_1RC0RF_1RA0LB") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.

Lemma nonhalt10079: ~halts (TM_from_str "1RB---_0LC1RF_0RA0RD_0LE0RC_0LF1LE_1RA1RD") c0.
Proof. solve_cert (NG 0 3000 3000 2 0 6 0 true). Time Qed.

Lemma nonhalt10085: ~halts (TM_from_str "1RB---_1LC1RF_0RD1LC_0LE1RE_1RA0RB_1RC0LF") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.






Lemma nonhalt10116: ~halts (TM_from_str "1RB1RC_1LC1LB_0RE0RD_1RF1LE_0LB1RA_---0RC") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 4 0 true). Time Qed.

Lemma nonhalt10120: ~halts (TM_from_str "1RB0RE_0RC1LE_1LD0LB_1LA1LF_1LC1RA_0LC---") c0.
Proof. solve_cert (NG 0 100000 100000 12 2 2 0 true). Time Qed.

Lemma nonhalt10121: ~halts (TM_from_str "1RB1LE_1RC0LA_0RD1RE_1RE1RA_1LF0LB_---1LA") c0.
Proof. solve_cert (NG 0 100000 100000 12 2 2 0 true). Time Qed.


Lemma nonhalt10125: ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1LE0LD_0LF0RE_1RA0LE") c0.
Proof. solve_cert (NG 0 300000 300000 4 2 2 0 true). Time Qed.


Lemma nonhalt10138: ~halts (TM_from_str "1RB0RF_1RC0LD_0LD1RE_0LB1LE_1LB1RA_1RE---") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.



Lemma nonhalt10163: ~halts (TM_from_str "1RB1LB_1LC0RB_0LF0LD_1LE1RE_1LA---_1RA0LF") c0.
Proof. solve_cert (NG 0 10000 10000 8 1 6 0 true). Time Qed.

Lemma nonhalt10168: ~halts (TM_from_str "1RB1LD_1RC0RA_1LD0RE_1LE1LB_1RF0LD_---1RB") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 4 0 true). Time Qed.

Lemma nonhalt10169: ~halts (TM_from_str "1RB0LC_1RC---_1RD1RE_1LD0LA_0RD0RF_1RD1RA") c0.
Proof. solve_cert (NG 0 30000 30000 6 1 8 0 true). Time Qed.

Lemma nonhalt10171: ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_0LE1LB_---0RC_1LD0RC") c0.
Proof. solve_cert (NG 0 10000 10000 8 1 6 0 true). Time Qed.


Lemma nonhalt10182: ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RB_1LB0LE_0LC---_0RA1LD") c0.
Proof. solve_cert (NG 0 10000 10000 1 1 4 0 true). Time Qed.



Lemma nonhalt10197: ~halts (TM_from_str "1RB0LB_1LA1RC_0LD0RB_0RD1LE_1LF1LA_---1LD") c0.
Proof. solve_cert (NG 0 10000 10000 4 1 8 0 true). Time Qed.

Lemma nonhalt10198: ~halts (TM_from_str "1RB1LE_0RC---_0LD0LA_1RE1RF_1RF0LC_1LC0RB") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt10199: ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_0LC1LB_0LD1RB_1RC0RA") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.


Lemma nonhalt10220: ~halts (TM_from_str "1RB1LC_0RC---_1LD1RE_0LA0LD_1RD0RF_1RC1RA") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.

Lemma nonhalt10221: ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0LF_1LA---_0LA0RF_1LE0RB") c0.
Proof. solve_cert (NG 0 10000 10000 2 2 4 0 true). Time Qed.


Lemma nonhalt10229: ~halts (TM_from_str "1RB0RA_0RC0LB_1LD0RB_1LE---_1LF0LC_1RA0LB") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 4 0 true). Time Qed.



Lemma nonhalt10257: ~halts (TM_from_str "1RB0LE_1RC1RD_1LD1RC_1LA0RB_0LF---_0LC0RF") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.

Lemma nonhalt10258: ~halts (TM_from_str "1RB0LA_1LC---_1RD0LC_0RE0RA_1RF0RC_1LA0LF") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 4 0 true). Time Qed.

Lemma nonhalt10268: ~halts (TM_from_str "1RB0RF_1LC---_1LE0LD_0RB1LF_1RA0LE_0LA0RC") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.

Lemma nonhalt10274: ~halts (TM_from_str "1RB---_1LB0RC_0RD1RD_1LE1RF_1LE0LF_1RA0LF") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.

Lemma nonhalt10282: ~halts (TM_from_str "1RB---_1LC0LF_1LD0LC_0RE1LF_1RB1RE_0LB0RA") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.


Lemma nonhalt10286: ~halts (TM_from_str "1RB0LA_1RC1RB_1LD0RE_---1LA_0RB0RF_0LE1RD") c0.
Proof. solve_cert (NG 0 100000 100000 12 0 0 0 true). Time Qed.

Lemma nonhalt10304: ~halts (TM_from_str "1RB0LE_0RC1RA_1RD0LD_1LA---_1LF0RA_0RC1LF") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 4 0 true). Time Qed.

Lemma nonhalt10305: ~halts (TM_from_str "1RB0RE_1LC1RB_1LE0LD_1LC1LB_0RF1RE_---1RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 11 0 2 0 true). Time Qed.


Lemma nonhalt10307: ~halts (TM_from_str "1RB---_1LC0LF_1LD0LB_0RE0LC_1RD1RF_1RE0RA") c0.
Proof. solve_cert (NG 0 100000 100000 3 1 4 0 true). Time Qed.

Lemma nonhalt10315: ~halts (TM_from_str "1RB1LC_0LC0RE_1LA0LD_1LB---_0LC1RF_0RC0RB") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.


Lemma nonhalt10341: ~halts (TM_from_str "1RB1RE_1RC1LD_0LD0RF_1RA1LB_---0RC_0RA0LB") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.


Lemma nonhalt10344: ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RC_1LB0LE_1RC1LD_---1RA") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.



Lemma nonhalt10359: ~halts (TM_from_str "1RB0RA_1LC1RC_1RA0LD_1LE0LC_0LF1LD_0RC---") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 8 0 true). Time Qed.

Lemma nonhalt10363: ~halts (TM_from_str "1RB0LD_1RC0RF_1RD1RF_0LE1LA_---1LF_1RA0LF") c0.
Proof. solve_cert (NG 0 30000 30000 3 2 4 0 true). Time Qed.

Lemma nonhalt10365: ~halts (TM_from_str "1RB0LC_0LC1RD_0LA1LD_1LA1RE_1RA0RF_1RD---") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.


Lemma nonhalt10375: ~halts (TM_from_str "1RB1RA_1LC0RD_---1LD_1RA0LE_1LD0LF_0LB1LA") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 6 0 true). Time Qed.

Lemma nonhalt10380: ~halts (TM_from_str "1RB0RE_1LC0LF_---0LD_1RE0LA_1RA0RD_1LE1LB") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 2 0 true). Time Qed.

Lemma nonhalt10391: ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LA_0RE0RF_1RC0RA_1RA---") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.





Lemma nonhalt10415: ~halts (TM_from_str "1RB---_1RC1RE_0RD1RA_1RE1LA_1LF0RC_1LB0LF") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.

Lemma nonhalt10425: ~halts (TM_from_str "1RB0LA_0RC0RD_1LC1LA_0RB1RE_---1RF_1RB0RA") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.




Lemma nonhalt10450: ~halts (TM_from_str "1RB0LC_1RC0LE_1LD0RE_---1LB_1RF1LE_1RD0RA") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.

Lemma nonhalt10455: ~halts (TM_from_str "1RB0LB_1LC0RB_1LD0RA_0LE0LF_0RA1LB_1LA---") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 6 0 true). Time Qed.

Lemma nonhalt10462: ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LF_1RF0RE_---0RD_0LC1RB") c0.
Proof. solve_cert (NG 0 300000 300000 6 0 2 0 true). Time Qed.



Lemma nonhalt10470: ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LD_0RE0LF_0RB---_0LA1LB") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 4 0 true). Time Qed.

Lemma nonhalt10471: ~halts (TM_from_str "1RB---_1LC0RB_0LE0LD_1LA0RD_1LF0LB_1RD0RF") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 4 0 true). Time Qed.

Lemma nonhalt10475: ~halts (TM_from_str "1RB0LE_0LC1RB_1LD0RD_1RE---_1LF0RA_0LC1LE") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 4 0 true). Time Qed.

Lemma nonhalt10478: ~halts (TM_from_str "1RB0LC_0RC---_1LD1RC_0LE1RE_1LF0RE_0LA1LA") c0.
Proof. solve_cert (NG 0 30000 30000 4 0 4 0 true). Time Qed.









Lemma nonhalt10511: ~halts (TM_from_str "1RB0RA_1LC1LD_1RD0LC_1LB1RE_---1RF_1RD1RA") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 4 0 true). Time Qed.

Lemma nonhalt10512: ~halts (TM_from_str "1RB0LB_1LC0RC_1RA1LD_1RE0LF_1LC0LA_1LE---") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 4 0 true). Time Qed.


Lemma nonhalt10522: ~halts (TM_from_str "1RB0LE_0RC1LC_1LA1RD_---0RE_1RF0LA_1LB1RF") c0.
Proof. solve_cert (NG 0 30000 30000 8 1 0 0 true). Time Qed.



Lemma nonhalt10533: ~halts (TM_from_str "1RB1LB_0LC1RD_1RC1LA_1LE0RD_0LB1LF_---1LE") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 4 0 true). Time Qed.

Lemma nonhalt10537: ~halts (TM_from_str "1RB0RF_0LC0RE_---1LD_1RB0LA_1RA1LD_1LF0LB") c0.
Proof. solve_cert (NG 0 100000 100000 8 1 12 0 true). Time Qed.


Lemma nonhalt10545: ~halts (TM_from_str "1RB0LC_1RC0RA_1RD0RB_1LE0LF_---0LA_1LB1LD") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 4 0 true). Time Qed.

Lemma nonhalt10550: ~halts (TM_from_str "1RB0RF_1LC0RB_0RE0LD_1RC0LA_---1RA_0LB0RD") c0.
Proof. solve_cert (NG 0 10000 10000 6 0 8 0 true). Time Qed.

Lemma nonhalt10553: ~halts (TM_from_str "1RB1RB_1RC0LF_1RD1RA_0LE0RA_0LB1LE_---1LD") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 4 0 true). Time Qed.

Lemma nonhalt10555: ~halts (TM_from_str "1RB1RE_0LC0RE_0LD1LC_1RA0LF_1RD1RD_---1LB") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 4 0 true). Time Qed.

Lemma nonhalt10580: ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0LF_---0LE_1RA0LB_1LA1LC") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 4 0 true). Time Qed.

Lemma nonhalt10582: ~halts (TM_from_str "1RB1LA_0LA1RC_0RB0RD_1LA0RE_1RF0LB_0RB---") c0.
Proof. solve_cert (NG 0 10000 10000 12 1 6 0 true). Time Qed.

Lemma nonhalt10586: ~halts (TM_from_str "1RB1LA_0LB1RC_1LA1RD_1RE0LE_0RB0RF_0RD---") c0.
Proof. solve_cert (NG 0 30000 30000 15 2 4 0 true). Time Qed.

Lemma nonhalt10593: ~halts (TM_from_str "1RB1RA_1RC0RF_0LD1RE_1LA0LC_1LC0RE_0RD---") c0.
Proof. solve_cert (NG 0 30000 30000 6 2 2 0 true). Time Qed.


Lemma nonhalt10601: ~halts (TM_from_str "1RB1LD_1RC0RE_1LD---_1LA0LD_1RF0RA_0RD0RB") c0.
Proof. solve_cert (NG 0 3000 3000 1 2 6 0 true). Time Qed.

Lemma nonhalt10603: ~halts (TM_from_str "1RB1LA_1RC0LD_1LD0RA_1LE1LB_1RF1RA_---0RE") c0.
Proof. solve_cert (NG 0 100000 100000 6 1 4 0 true). Time Qed.

Lemma nonhalt10604: ~halts (TM_from_str "1RB0LF_1LC1RA_1LA0RD_1RA1LE_0LD1LC_---0RA") c0.
Proof. solve_cert (NG 0 100000 100000 10 2 6 0 true). Time Qed.


Lemma nonhalt10609: ~halts (TM_from_str "1RB1RA_0LC1RD_---1LD_1LE0RF_1LF1LC_1RA0LD") c0.
Proof. solve_cert (NG 0 3000 3000 8 2 2 0 true). Time Qed.


Lemma nonhalt10626: ~halts (TM_from_str "1RB0RB_1LC1RA_0LD1LC_1LA0LE_0RD0LF_---0LA") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 4 0 true). Time Qed.

Lemma nonhalt10629: ~halts (TM_from_str "1RB1RF_1LC0RF_0LA0LD_1RE0LC_1RA---_0RE1RD") c0.
Proof. solve_cert (NG 0 10000 10000 4 0 4 0 true). Time Qed.


Lemma nonhalt10633: ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_0RE1RA_1RF0LB_---1RA") c0.
Proof. solve_cert (NG 0 30000 30000 15 2 4 0 true). Time Qed.



Lemma nonhalt10647: ~halts (TM_from_str "1RB0LA_0RC0RE_1RD0RA_1LE0LD_1RF0LE_1LA---") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 4 0 true). Time Qed.

Lemma nonhalt10663: ~halts (TM_from_str "1RB0LD_1LC0RA_---1LA_1RA1LE_0LA1LF_0LE1LB") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 6 0 true). Time Qed.

Lemma nonhalt10664: ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0LE_0RA0LC_0RA0RF_1RA---") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.

Lemma nonhalt10665: ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RA_0LE0LA_1LC1LF_---0RD") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 2 0 true). Time Qed.


Lemma nonhalt10675: ~halts (TM_from_str "1RB---_1LC0LC_1RD0LD_1LB0RE_0RA0RF_0RB0RF") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 8 0 true). Time Qed.

Lemma nonhalt10693: ~halts (TM_from_str "1RB0LD_0RC0RD_1LC0LD_0RE0LA_1RF---_1RC1RB") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 8 0 true). Time Qed.

Lemma nonhalt10695: ~halts (TM_from_str "1RB0RA_1LC1RC_1RA1LD_0LE0LC_1LB1LF_---0RD") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 2 0 true). Time Qed.


Lemma nonhalt10705: ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1LA_0LC---_1RF0RB_1RA0RE") c0.
Proof. solve_cert (NG 0 300000 300000 10 2 8 0 true). Time Qed.

Lemma nonhalt10707: ~halts (TM_from_str "1RB1LA_1LC0RD_---0LD_1RE1RF_1LA0LE_1LF0LB") c0.
Proof. solve_cert (NG 0 30000 30000 6 2 8 0 true). Time Qed.


Lemma nonhalt10711: ~halts (TM_from_str "1RB1LD_1RC---_1LA1RE_0RD0LA_0RC1RF_1LA0RD") c0.
Proof. solve_cert (NG 0 3000 3000 5 2 4 0 true). Time Qed.

Lemma nonhalt10714: ~halts (TM_from_str "1RB0RD_1LC1LB_1RD0LB_1RF0RE_1LC1RA_---1RE") c0.
Proof. solve_cert (NG 0 100000 100000 3 1 4 0 true). Time Qed.

Lemma nonhalt10718: ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RE0RF_1RA0LD_1RC---") c0.
Proof. solve_cert (NG 0 100000 100000 7 0 8 0 true). Time Qed.





Lemma nonhalt10739: ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0LE_1RE0RB_0RF1LC_1RC---") c0.
Proof. solve_cert (NG 0 30000 30000 8 1 6 0 true). Time Qed.



Lemma nonhalt10750: ~halts (TM_from_str "1RB0LE_0RC0RB_1RD0LA_1RE0RA_1LA1RF_1LA---") c0.
Proof. solve_cert (NG 0 10000 10000 7 2 6 0 true). Time Qed.










Lemma nonhalt10779: ~halts (TM_from_str "1RB1LC_1LA0RF_1RD0LA_0RE0LD_1RA---_1RD1LA") c0.
Proof. solve_cert (NG 0 10000 10000 8 1 6 0 true). Time Qed.


Lemma nonhalt10787: ~halts (TM_from_str "1RB1RD_0LC0RE_---1LD_1LA0LB_1RA0LF_1LE1LF") c0.
Proof. solve_cert (NG 0 300000 300000 10 0 4 0 true). Time Qed.


Lemma nonhalt10793: ~halts (TM_from_str "1RB1LC_0RC0RB_1LD0LF_1LE---_0LA1RA_0RF1RE") c0.
Proof. solve_cert (NG 0 10000 10000 6 2 8 0 true). Time Qed.

Lemma nonhalt10798: ~halts (TM_from_str "1RB0RA_1LC0LA_0RE1LD_0LE---_1LF1RA_1LB0RE") c0.
Proof. solve_cert (NG 0 10000 10000 6 2 8 0 true). Time Qed.



Lemma nonhalt10805: ~halts (TM_from_str "1RB1RF_0RC0LA_1RD0LE_1RE0RA_1LC0LE_0RB---") c0.
Proof. solve_cert (NG 0 100000 100000 16 2 8 0 true). Time Qed.


Lemma nonhalt10816: ~halts (TM_from_str "1RB0RD_1LC0RE_1LF1LD_0LE1RE_1RA0LC_---0RB") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 6 0 true). Time Qed.

Lemma nonhalt10839: ~halts (TM_from_str "1RB0LD_0LC0RB_1RD1LC_1RA0LE_0LF0RE_1LA---") c0.
Proof. solve_cert (NG 0 10000 10000 6 2 8 0 true). Time Qed.

Lemma nonhalt10842: ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1LE0RB_1LF0LB_1RB1LA") c0.
Proof. solve_cert (NG 0 10000 10000 11 2 4 0 true). Time Qed.

Lemma nonhalt10851: ~halts (TM_from_str "1RB1RD_0RC1RB_0RD1RF_0RE0LE_1LE1LA_---0RE") c0.
Proof. solve_cert (NG 0 300000 300000 11 2 2 0 true). Time Qed.

Lemma nonhalt10859: ~halts (TM_from_str "1RB1LD_0RC0LB_1RD---_1RE1LF_1LD0RA_1RB0LD") c0.
Proof. solve_cert (NG 0 10000 10000 6 2 8 0 true). Time Qed.



Lemma nonhalt10887: ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0RC_1LA0LE_1RE0LC_---0RA") c0.
Proof. solve_cert (NG 0 10000 10000 6 2 8 0 true). Time Qed.


Lemma nonhalt10899: ~halts (TM_from_str "1RB1RF_0LB1LC_1RD0RE_1LE1RB_1RA0LD_0RC---") c0.
Proof. solve_cert (NG 0 10000 10000 6 2 8 0 true). Time Qed.



Lemma nonhalt10928: ~halts (TM_from_str "1RB---_0RC1LF_1RD0LE_1RE1RF_1LF0LD_1RA0LF") c0.
Proof. solve_cert (NG 0 10000 10000 6 2 8 0 true). Time Qed.


Lemma nonhalt10933: ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0LA_1RE1RC_1LC0RE_---0RA") c0.
Proof. solve_cert (NG 0 10000 10000 6 2 8 0 true). Time Qed.





Lemma nonhalt10999: ~halts (TM_from_str "1RB0RD_1LC0RC_1LE1LD_0LC0RE_1RF0LA_---0RA") c0.
Proof. solve_cert (NG 0 10000 10000 4 2 4 0 true). Time Qed.

Lemma nonhalt11002: ~halts (TM_from_str "1RB0LE_1RC0RB_0RD1LF_1LE1LF_0LC---_1LA1RB") c0.
Proof. solve_cert (NG 0 3000 3000 2 0 12 0 true). Time Qed.




Lemma nonhalt11008: ~halts (TM_from_str "1RB0RE_1RC0RC_1LD0LC_1RA1LC_0RB1RF_---0RB") c0.
Proof. solve_cert (NG 0 300000 300000 10 2 8 0 true). Time Qed.

Lemma nonhalt11009: ~halts (TM_from_str "1RB0RA_0LC1RA_---1RD_1LE0LA_0LF0LD_1LA0LB") c0.
Proof. solve_cert (NG 0 10000 10000 14 0 8 0 true). Time Qed.


Lemma nonhalt11016: ~halts (TM_from_str "1RB1LB_0LC0RF_0RA1LD_0LE---_1LA0RC_1RE1RE") c0.
Proof. solve_cert (NG 0 10000 10000 3 0 8 0 true). Time Qed.

Lemma nonhalt11018: ~halts (TM_from_str "1RB1LD_1RC0LA_1LA0RB_0LE1LB_1RA1LF_---1RD") c0.
Proof. solve_cert (NG 0 30000 30000 11 2 2 0 true). Time Qed.


Lemma nonhalt11020: ~halts (TM_from_str "1RB1RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RE---") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.


Lemma nonhalt11023: ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB1LF_0RB0LE_1LC---") c0.
Proof. solve_cert (NG 0 30000 30000 16 1 2 0 true). Time Qed.





Lemma nonhalt11035: ~halts (TM_from_str "1RB0RD_1LC0RA_0RD1LD_1LC0LE_1LA1LF_0LA---") c0.
Proof. solve_cert (NG 0 100000 100000 7 1 4 0 true). Time Qed.

Lemma nonhalt11039: ~halts (TM_from_str "1RB0LF_1LC0LF_---1LD_1LE0LB_0RF0LA_0RA1RF") c0.
Proof. solve_cert (NG 0 30000 30000 14 1 8 0 true). Time Qed.

Lemma nonhalt11040: ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0RA_1LA0LE_1LF1LA_1LD---") c0.
Proof. solve_cert (NG 0 30000 30000 14 1 8 0 true). Time Qed.

Lemma nonhalt11041: ~halts (TM_from_str "1RB1LB_1LC0RC_1RD1LC_---0RE_1RA0LF_1LF1LA") c0.
Proof. solve_cert (NG 0 10000 10000 4 2 4 0 true). Time Qed.


Lemma nonhalt11044: ~halts (TM_from_str "1RB1LD_0RC1LF_1RD0RE_0LE0LA_1RC1LB_0LB---") c0.
Proof. solve_cert (NG 0 30000 30000 3 2 4 0 true). Time Qed.


Lemma nonhalt11053: ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1RB_0LF0LA_1LB0LD_---0RB") c0.
Proof. solve_cert (NG 0 10000 10000 4 2 4 0 true). Time Qed.


Lemma nonhalt11058: ~halts (TM_from_str "1RB0RE_1RC---_0LD1RE_0LA1LD_0LF0RF_0RC0RA") c0.
Proof. solve_cert (NG 0 300000 300000 11 0 0 0 true). Time Qed.


Lemma nonhalt11062: ~halts (TM_from_str "1RB0LD_1RC0RE_1RD---_1LA1LD_0RF1RE_0LD1RA") c0.
Proof. solve_cert (NG 0 100000 100000 3 2 12 0 true). Time Qed.

Lemma nonhalt11064: ~halts (TM_from_str "1RB0RE_1RC0RA_0LD1LF_---1LE_1RF0LE_1RA0LC") c0.
Proof. solve_cert (NG 0 1000000 1000000 3 2 4 0 true). Time Qed.

Lemma nonhalt11070: ~halts (TM_from_str "1RB1RC_0LC1RA_---1RD_1LE0RD_0LF0LD_1LA1LF") c0.
Proof. solve_cert (NG 0 30000 30000 7 2 8 0 true). Time Qed.




Lemma nonhalt11087: ~halts (TM_from_str "1RB1RD_0RC1RB_0RD0RE_1LB0LE_1LF1LA_1LE---") c0.
Proof. solve_cert (NG 0 3000 3000 2 2 6 0 true). Time Qed.



Lemma nonhalt11096: ~halts (TM_from_str "1RB0RF_1RC---_1LD1RA_1LE0LD_1RF1LF_1LD0RA") c0.
Proof. solve_cert (NG 0 3000 3000 2 2 6 0 true). Time Qed.

Lemma nonhalt11098: ~halts (TM_from_str "1RB0RD_0RC1LA_0LD0RE_1LB0LC_1RF---_0RA0RE") c0.
Proof. solve_cert (NG 0 10000 10000 4 2 4 0 true). Time Qed.

Lemma nonhalt11101: ~halts (TM_from_str "1RB0LF_0RC0LC_0RD0RE_1LD0LE_0LA1LE_---1LB") c0.
Proof. solve_cert (NG 0 3000 3000 2 2 6 0 true). Time Qed.

Lemma nonhalt11103: ~halts (TM_from_str "1RB0LB_0RC1LF_0RD0RE_1LD0LE_0LA1LE_---0LC") c0.
Proof. solve_cert (NG 0 3000 3000 2 2 6 0 true). Time Qed.

Lemma nonhalt11108: ~halts (TM_from_str "1RB0LA_0LC0RE_---1LD_1LA0LF_1LB0RD_0RA0LE") c0.
Proof. solve_cert (NG 0 100000 100000 10 1 8 0 true). Time Qed.


Lemma nonhalt11114: ~halts (TM_from_str "1RB0RF_0LC0RD_0LE1LA_0RC0RB_1LF---_1LC0LA") c0.
Proof. solve_cert (NG 0 300000 300000 13 1 6 0 true). Time Qed.


Lemma nonhalt11117: ~halts (TM_from_str "1RB0LF_1LC1RC_1RE0LD_1RA1LD_1RB0RE_---0LA") c0.
Proof. solve_cert (NG 0 10000 10000 8 2 8 0 true). Time Qed.

Lemma nonhalt11121: ~halts (TM_from_str "1RB0LC_1LC0RA_1RA1LD_0LE1LA_1RC1LF_---1RD") c0.
Proof. solve_cert (NG 0 10000 10000 4 2 4 0 true). Time Qed.

Lemma nonhalt11122: ~halts (TM_from_str "1RB1RD_1LC1RA_1LE1LD_1LA0RB_0RA0LF_---1LB") c0.
Proof. solve_cert (NG 0 10000 10000 6 2 4 0 true). Time Qed.

Lemma nonhalt11123: ~halts (TM_from_str "1RB1LA_1LC0RF_0LE0LD_1LB---_1LF0LB_0RA0RE") c0.
Proof. solve_cert (NG 0 30000 30000 13 2 2 0 true). Time Qed.

Lemma nonhalt11130: ~halts (TM_from_str "1RB1LA_0LA1RC_0RB0RD_1RB0RE_1RF0LB_0RB---") c0.
Proof. solve_cert (NG 0 30000 30000 8 0 4 0 true). Time Qed.

Lemma nonhalt11136: ~halts (TM_from_str "1RB0LF_1LC1RA_0LF0LD_1RA1LE_1LA0LC_---0RA") c0.
Proof. solve_cert (NG 0 10000 10000 4 2 4 0 true). Time Qed.





Lemma nonhalt11146: ~halts (TM_from_str "1RB0RD_1LC1RA_1LF0LD_1LA1LE_0RB0LC_1LD---") c0.
Proof. solve_cert (NG 0 30000 30000 10 1 4 0 true). Time Qed.



Lemma nonhalt11155: ~halts (TM_from_str "1RB1RC_1LC1LE_1LD0RA_1LA0LB_0LF1RE_---1RD") c0.
Proof. solve_cert (NG 0 10000 10000 4 2 4 0 true). Time Qed.

Lemma nonhalt11156: ~halts (TM_from_str "1RB0RC_1RC1LB_1LD1RA_0LE0LB_---1LF_1RA0LC") c0.
Proof. solve_cert (NG 0 1000000 1000000 11 2 4 0 true). Time Qed.

Lemma nonhalt11159: ~halts (TM_from_str "1RB1RA_1LC0RA_1LE1LD_1RC0RE_0RF0LB_---1RD") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.



Lemma nonhalt11168: ~halts (TM_from_str "1RB0RC_0LC0LF_1RA1LD_0RA1LE_0LD---_1RD1LB") c0.
Proof. solve_cert (NG 0 1000000 1000000 11 1 2 0 true). Time Qed.

Lemma nonhalt11170: ~halts (TM_from_str "1RB---_1RC1RF_1LD0RF_0LB0LE_1RA0LD_0RA1RE") c0.
Proof. solve_cert (NG 0 10000 10000 4 2 4 0 true). Time Qed.

Lemma nonhalt11179: ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RA_1LA1RD_0LD0LC_1RA---") c0.
Proof. solve_cert (NG 0 30000 30000 13 2 2 0 true). Time Qed.

Lemma nonhalt11184: ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RA_0LE0LA_1LC0LF_---1LB") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 2 0 true). Time Qed.


Lemma nonhalt11193: ~halts (TM_from_str "1RB1LD_1RC1LF_1LA0RC_---1LE_0LA1LC_1RA0LF") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.

Lemma nonhalt11194: ~halts (TM_from_str "1RB---_1LC0RF_1RC0LD_0LE0RA_0RC1LE_0RD1LB") c0.
Proof. solve_cert (NG 0 100000 100000 14 2 12 0 true). Time Qed.



Lemma nonhalt11213: ~halts (TM_from_str "1RB0RC_1LA0RF_0LE0LD_1LE---_1LB0LC_0LE0RA") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.



Lemma nonhalt11216: ~halts (TM_from_str "1RB0LC_1LC0RF_1LA0LD_0LE0RD_1LB---_0RB0RA") c0.
Proof. solve_cert (NG 0 30000 30000 3 2 4 0 true). Time Qed.

Lemma nonhalt11222: ~halts (TM_from_str "1RB---_0RC0LA_1RD1RE_0LE0LD_0RB1LF_1LD0LA") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 4 0 true). Time Qed.

Lemma nonhalt11224: ~halts (TM_from_str "1RB1LD_1RC---_1LA1RE_1RE0LA_0RC1RF_1LA0RD") c0.
Proof. solve_cert (NG 0 10000 10000 4 2 4 0 true). Time Qed.


Lemma nonhalt11232: ~halts (TM_from_str "1RB0RC_1LC1RF_1RA0LD_1LE0RE_1LC0LE_0RA---") c0.
Proof. solve_cert (NG 0 30000 30000 6 1 2 0 true). Time Qed.


Lemma nonhalt11236: ~halts (TM_from_str "1RB1LD_1LC1RB_0RC1LA_1LE0RE_0LC0LF_0LD---") c0.
Proof. solve_cert (NG 0 30000 30000 15 2 4 0 true). Time Qed.

Lemma nonhalt11238: ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0RF_1LE0LE_0LA0LD_0RA---") c0.
Proof. solve_cert (NG 0 100000 100000 4 2 2 0 true). Time Qed.

Lemma nonhalt11240: ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LE_1RE0LC_1RC1RA_---0LA") c0.
Proof. solve_cert (NG 0 100000 100000 12 0 12 0 true). Time Qed.

Lemma nonhalt11243: ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0RD_1LA0LE_1LB1LF_0LD---") c0.
Proof. solve_cert (NG 0 30000 30000 6 2 12 0 true). Time Qed.

Lemma nonhalt11246: ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1LC_---1LE_1LF0LE_1RA0RE") c0.
Proof. solve_cert (NG 0 300000 300000 7 2 2 0 true). Time Qed.

Lemma nonhalt11247: ~halts (TM_from_str "1RB0LA_1RC0LE_1RD0RA_1RE1RA_0LF1LB_---1LA") c0.
Proof. solve_cert (NG 0 30000 30000 3 2 4 0 true). Time Qed.




Lemma nonhalt11261: ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0LE_1RD0LC_1RE1RF_0RB---") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 6 0 true). Time Qed.

Lemma nonhalt11262: ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0RD_1LE0RB_0LB0LD_0RA---") c0.
Proof. solve_cert (NG 0 300000 300000 4 1 4 0 true). Time Qed.


Lemma nonhalt11270: ~halts (TM_from_str "1RB0RC_0RC---_1RD0LF_1RE0RB_1LC0LA_0LE1LF") c0.
Proof. solve_cert (NG 0 300000 300000 14 0 12 0 true). Time Qed.

Lemma nonhalt11278: ~halts (TM_from_str "1RB1RE_1LB0LC_0RD0LF_1RA---_0RB0RC_1RE0LC") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 8 0 true). Time Qed.

Lemma nonhalt11281: ~halts (TM_from_str "1RB---_1LC0LB_1RD0LB_0RE0LE_1RB0RF_1RC0RA") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.


Lemma nonhalt11294: ~halts (TM_from_str "1RB0RA_1LC0LA_1LD0LB_1LE0LC_1RF1RE_---1RA") c0.
Proof. solve_cert (NG 0 100000 100000 7 1 2 0 true). Time Qed.

Lemma nonhalt11295: ~halts (TM_from_str "1RB0RA_1LC0RE_---0LD_0LE1LD_1RF0LE_1RA1RC") c0.
Proof. solve_cert (NG 0 30000 30000 9 1 8 0 true). Time Qed.

Lemma nonhalt11299: ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA0RE_0LF0RF_0RB0RD") c0.
Proof. solve_cert (NG 0 30000 30000 8 0 2 0 true). Time Qed.

Lemma nonhalt11306: ~halts (TM_from_str "1RB1RA_1LC0LF_1LE0LD_1LE---_1RE1LF_0LB0RA") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 8 0 true). Time Qed.


Lemma nonhalt11310: ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_1LA0LE_1LF0LC_0LB0LD") c0.
Proof. solve_cert (NG 0 10000 10000 2 1 6 0 true). Time Qed.


Lemma nonhalt11323: ~halts (TM_from_str "1RB1LA_1RC0LF_0RD---_0RE0RB_1RF1RD_0LA1RE") c0.
Proof. solve_cert (NG 0 300000 300000 9 0 8 0 true). Time Qed.

Lemma nonhalt11324: ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RE_---1LB_0LA0RC_1LE0LE") c0.
Proof. solve_cert (NG 0 100000 100000 4 2 2 0 true). Time Qed.

Lemma nonhalt11327: ~halts (TM_from_str "1RB0RB_0LC0RE_0RD1LC_0LE0LD_1RF0RA_1RA---") c0.
Proof. solve_cert (NG 0 300000 300000 10 0 2 0 true). Time Qed.


Lemma nonhalt11333: ~halts (TM_from_str "1RB0LF_0LC---_1LF1RD_1RE1LD_0RC0RD_1LA0LA") c0.
Proof. solve_cert (NG 0 300000 300000 8 2 0 0 true). Time Qed.

Lemma nonhalt11334: ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB1LF_0RB0LE_0LE---") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 0 8 0 true). Time Qed.

Lemma nonhalt11335: ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1RC_1LE0RE_---0LA_0RA0LB") c0.
Proof. solve_cert (NG 0 10000 10000 1 2 6 0 true). Time Qed.

Lemma nonhalt11336: ~halts (TM_from_str "1RB0LC_0LC---_0LE0RD_1RC1RF_1RD1LE_1RD0RA") c0.
Proof. solve_cert (NG 0 30000 30000 11 2 6 0 true). Time Qed.


Lemma nonhalt11340: ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_0LC---_1LA1LB_0RE1RB") c0.
Proof. solve_cert (NG 0 30000 30000 6 2 2 0 true). Time Qed.




Lemma nonhalt11357: ~halts (TM_from_str "1RB1LE_1RC1RB_0RD1RF_1RE0RB_1LA0LE_---0RC") c0.
Proof. solve_cert (NG 0 100000 100000 11 1 8 0 true). Time Qed.





Lemma nonhalt11375: ~halts (TM_from_str "1RB1RE_0RC0RF_1LC1LD_1RA0LD_1RD0RA_---0RC") c0.
Proof. solve_cert (NG 0 100000 100000 2 0 6 0 true). Time Qed.


Lemma nonhalt11379: ~halts (TM_from_str "1RB0RB_0LC0RF_1RD1LC_1RE0LD_1RA---_1LC0RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 9 1 2 0 true). Time Qed.

Lemma nonhalt11385: ~halts (TM_from_str "1RB0LE_1RC1LF_1RD1RF_1LE---_0LA1LA_1RF0RB") c0.
Proof. solve_cert (NG 0 100000 100000 6 2 4 0 true). Time Qed.



Lemma nonhalt11398: ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_0LE0LF_0LF0LB_1RF0LA") c0.
Proof. solve_cert (NG 0 100000 100000 2 2 6 0 true). Time Qed.


Lemma nonhalt11406: ~halts (TM_from_str "1RB1RB_0RC0RD_1LD1LC_1LE0RA_1RD0LF_0LC---") c0.
Proof. solve_cert (NG 0 10000 10000 11 2 4 0 true). Time Qed.

Lemma nonhalt11409: ~halts (TM_from_str "1RB0RE_1RC1RE_0LD1LF_---1LE_1RF0LE_1RA0LC") c0.
Proof. solve_cert (NG 0 30000 30000 3 2 4 0 true). Time Qed.


Lemma nonhalt11414: ~halts (TM_from_str "1RB---_0RC1RF_0RD1RD_1RE0LF_1LD0RA_0LE0LD") c0.
Proof. solve_cert (NG 0 1000000 1000000 1 1 4 0 true). Time Qed.


Lemma nonhalt11416: ~halts (TM_from_str "1RB0RA_1LC0LE_1RA0LD_1LE0LF_1LB0RD_1LA---") c0.
Proof. solve_cert (NG 0 30000 30000 8 0 8 0 true). Time Qed.




Lemma nonhalt11430: ~halts (TM_from_str "1RB0LD_0RC0RF_1RD0RA_0LE0LC_1LA1RE_1RA---") c0.
Proof. solve_cert (NG 0 30000 30000 13 2 2 0 true). Time Qed.





Lemma nonhalt11439: ~halts (TM_from_str "1RB0RE_1LC1RB_1RE0LD_1LC1LB_0RF1RE_---1RA") c0.
Proof. solve_cert (NG 0 30000 30000 4 2 4 0 true). Time Qed.

Lemma nonhalt11441: ~halts (TM_from_str "1RB0RC_1LC0LB_0RD1LA_1RF1RE_0RF---_1RA0LA") c0.
Proof. solve_cert (NG 0 30000 30000 5 1 8 0 true). Time Qed.

Lemma nonhalt11442: ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_0LE1LA_1RF1LC_1RA1LD") c0.
Proof. solve_cert (NG 0 100000 100000 7 1 6 0 true). Time Qed.

Lemma nonhalt11443: ~halts (TM_from_str "1RB---_0RC0RE_1LC0LD_1RA0LD_1RD0RF_1RC0RF") c0.
Proof. solve_cert (NG 0 100000 100000 9 1 8 0 true). Time Qed.

Lemma nonhalt11444: ~halts (TM_from_str "1RB0LE_1LC0RF_1LA1RD_1RE0RE_0RB0LA_---1RC") c0.
Proof. solve_cert (NG 0 1000000 1000000 6 2 2 0 true). Time Qed.


Lemma nonhalt11448: ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB1LF_0LE---") c0.
Proof. solve_cert (NG 0 300000 300000 9 2 12 0 true). Time Qed.

Lemma nonhalt11450: ~halts (TM_from_str "1RB1LE_0RC0LA_0LD1RF_1LE1LC_1LB1LD_---0RA") c0.
Proof. solve_cert (NG 0 100000 100000 9 1 8 0 true). Time Qed.

Lemma nonhalt11451: ~halts (TM_from_str "1RB1LE_1RC---_1LD0RC_1LF0LA_1LC0LA_0LB0LA") c0.
Proof. solve_cert (NG 0 10000 10000 5 2 8 0 true). Time Qed.

Lemma nonhalt11455: ~halts (TM_from_str "1RB0RA_1LC1RA_1RE0LD_1LB0LF_---0RB_0LC1LC") c0.
Proof. solve_cert (NG 0 300000 300000 12 2 8 0 true). Time Qed.

Lemma nonhalt11458: ~halts (TM_from_str "1RB0RD_1LC0LF_1LD1LB_1RE0RC_---0RA_0LC0RF") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.

Lemma nonhalt11459: ~halts (TM_from_str "1RB---_0RC0LF_0LD0RB_1LE1LC_1RF0LC_1LA0RA") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 6 0 true). Time Qed.

Lemma nonhalt11464: ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LF_1RA1LE_---1LF_0LC0LA") c0.
Proof. solve_cert (NG 0 10000 10000 4 2 6 0 true). Time Qed.

Lemma nonhalt11466: ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB1LF_0RB0LE_0RB---") c0.
Proof. solve_cert (NG 0 300000 300000 15 0 6 0 true). Time Qed.

Lemma nonhalt11470: ~halts (TM_from_str "1RB0LC_0LC---_0LE1RD_0RC0RE_1LF0RA_1RC1LF") c0.
Proof. solve_cert (NG 0 10000 10000 8 2 8 0 true). Time Qed.



Lemma nonhalt11477: ~halts (TM_from_str "1RB0LB_0LC1RC_0RB1RD_1LE1RF_---1LA_0RD0RA") c0.
Proof. solve_cert (NG 0 300000 300000 15 0 6 0 true). Time Qed.

Lemma nonhalt11478: ~halts (TM_from_str "1RB0LC_1LC1RE_1RD1LC_0RA1LA_---0RF_1LD1RF") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.


Lemma nonhalt11486: ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RA_1LB0LC_---0LF_1RF0LD") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.

Lemma nonhalt11487: ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_0LE1LB_1LF0RC_---1LB") c0.
Proof. solve_cert (NG 0 10000 10000 8 2 8 0 true). Time Qed.


Lemma nonhalt11490: ~halts (TM_from_str "1RB1LE_1RC0RC_0RD1RF_1RE0RE_1LA0LE_---0RD") c0.
Proof. solve_cert (NG 0 300000 300000 11 0 8 0 true). Time Qed.

Lemma nonhalt11491: ~halts (TM_from_str "1RB1LE_0RC1RF_1RD0LA_1LA0RB_1RF1LA_---1RC") c0.
Proof. solve_cert (NG 0 30000 30000 9 2 6 0 true). Time Qed.



Lemma nonhalt11501: ~halts (TM_from_str "1RB1LC_0LA1RD_1RA0LC_0RE---_1LB0RF_0RC0LB") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.

Lemma nonhalt11504: ~halts (TM_from_str "1RB1LA_1LC0LD_1RA0LB_1LB0RE_1RF---_1RD0RC") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.

Lemma nonhalt11505: ~halts (TM_from_str "1RB0RF_1LC1LB_---1LD_1LE0LD_1RF0RD_1RA0RE") c0.
Proof. solve_cert (NG 0 100000 100000 7 1 2 0 true). Time Qed.

Lemma nonhalt11508: ~halts (TM_from_str "1RB1LC_1RC---_1RD0LF_1RE0RB_1LF0RA_1LC0LA") c0.
Proof. solve_cert (NG 0 30000 30000 4 1 2 0 true). Time Qed.





Lemma nonhalt11519: ~halts (TM_from_str "1RB1LA_1LC0RE_0RD0LC_1LB1RD_---1RF_1RA1RD") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.





Lemma nonhalt11532: ~halts (TM_from_str "1RB1RD_1RC---_0RD0RC_0LE1RF_1LE0LA_0RC1RA") c0.
Proof. solve_cert (NG 0 10000 10000 3 2 6 0 true). Time Qed.


Lemma nonhalt11539: ~halts (TM_from_str "1RB1RE_0RC---_1RD1LF_1LD1LE_0LF0RF_0RA0LA") c0.
Proof. solve_cert (NG 0 1000000 1000000 16 0 6 0 true). Time Qed.


Lemma nonhalt11546: ~halts (TM_from_str "1RB0LB_1LC0RF_0RE0LD_1LE---_1LA0RE_1LE0RA") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.

Lemma nonhalt11547: ~halts (TM_from_str "1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1RD---") c0.
Proof. solve_cert (NG 0 1000000 1000000 16 2 6 0 true). Time Qed.


Lemma nonhalt11552: ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RC_1LB0LF_---0LC_1LA1RB") c0.
Proof. solve_cert (NG 0 100000 100000 5 0 6 0 true). Time Qed.

Lemma nonhalt11554: ~halts (TM_from_str "1RB1RD_1LC1RD_0LF0LD_1RE0RB_1RA---_0LA0LC") c0.
Proof. solve_cert (NG 0 1000000 1000000 16 2 6 0 true). Time Qed.

Lemma nonhalt11555: ~halts (TM_from_str "1RB0LB_1RC1RF_1LD1RE_---0LA_0RD0RF_1LC1RB") c0.
Proof. solve_cert (NG 0 30000 30000 4 1 6 0 true). Time Qed.

Lemma nonhalt11558: ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1LA_1RE0LE_1RA1LF_---1RA") c0.
Proof. solve_cert (NG 0 30000 30000 6 2 4 0 true). Time Qed.



Lemma nonhalt11564: ~halts (TM_from_str "1RB0RC_1LC0LE_1RD0LB_0RA1RD_1LF1LC_1LB---") c0.
Proof. solve_cert (NG 0 30000 30000 13 1 8 0 true). Time Qed.




Lemma nonhalt11569: ~halts (TM_from_str "1RB0LB_0LC0RD_1LA1RC_1RE1RD_0RB0RF_0RC---") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.

Lemma nonhalt11574: ~halts (TM_from_str "1RB0RA_1LC0LD_---1LD_1LE1RA_0LF0RB_1RA0LC") c0.
Proof. solve_cert (NG 0 30000 30000 6 2 2 0 true). Time Qed.

Lemma nonhalt11578: ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RA_0LA1LE_0LC0LF_0LC---") c0.
Proof. solve_cert (NG 0 10000 10000 15 2 4 0 true). Time Qed.

Lemma nonhalt11583: ~halts (TM_from_str "1RB1RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1RE---") c0.
Proof. solve_cert (NG 0 100000 100000 13 2 4 0 true). Time Qed.

Lemma nonhalt11588: ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LA_1RA1RC_0RF---_0LD1RD") c0.
Proof. solve_cert (NG 0 100000 100000 7 2 4 0 true). Time Qed.



Lemma nonhalt11599: ~halts (TM_from_str "1RB1RA_1LC1LF_---0LD_1RE0LE_0RA0LB_0LC0RC") c0.
Proof. solve_cert (NG 0 300000 300000 9 1 4 0 true). Time Qed.

Lemma nonhalt11600: ~halts (TM_from_str "1RB0RD_1LC0RA_0RD1LD_1LC0LE_1LA1LF_1LA---") c0.
Proof. solve_cert (NG 0 30000 30000 4 2 4 0 true). Time Qed.

Lemma nonhalt11602: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_1RC---") c0.
Proof. solve_cert (NG 0 30000 30000 15 1 8 0 true). Time Qed.

Lemma nonhalt11604: ~halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC1LA_0LC---") c0.
Proof. solve_cert (NG 0 1000000 1000000 12 0 12 0 true). Time Qed.

Lemma nonhalt11605: ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_0LB---") c0.
Proof. solve_cert (NG 0 30000 30000 15 1 8 0 true). Time Qed.

Lemma nonhalt11608: ~halts (TM_from_str "1RB0LB_1LC1RD_1RF1LA_0RF0LE_---0LC_1LD1RC") c0.
Proof. solve_cert (NG 0 10000 10000 3 1 6 0 true). Time Qed.

Lemma nonhalt11614: ~halts (TM_from_str "1RB0LA_0RC0RE_0LD1RA_1LA0RB_1RF---_1RD0RA") c0.
Proof. solve_cert (NG 0 30000 30000 4 2 6 0 true). Time Qed.



Lemma nonhalt11620: ~halts (TM_from_str "1RB0LF_0RC---_1RD0LA_1RE0RA_1LF0RD_0LA1LF") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 2 12 0 true). Time Qed.

Lemma nonhalt11621: ~halts (TM_from_str "1RB1LE_1LC1RB_0LD1RD_1LA0RB_---0LF_1RC1LF") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.

Lemma nonhalt11622: ~halts (TM_from_str "1RB---_0RC0RB_0LD1RF_1LD0LE_1RA1RC_0RB1RE") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.


Lemma nonhalt11624: ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0RB_---1LE_0LF1LB_1RA1LD") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.

Lemma nonhalt11625: ~halts (TM_from_str "1RB1RF_0RC1RE_0RD1RA_1LD1LA_0RB1RE_---0LD") c0.
Proof. solve_cert (NG 0 30000 30000 4 2 6 0 true). Time Qed.

Lemma nonhalt11626: ~halts (TM_from_str "1RB0LE_1RC0RC_0RD0LF_1LD1RA_0RF0LA_0LB---") c0.
Proof. solve_cert (NG 0 30000 30000 13 2 2 0 true). Time Qed.

Lemma nonhalt11632: ~halts (TM_from_str "1RB0RD_1RC---_1RD1RA_1LE1RA_0LF0LA_0LC0LE") c0.
Proof. solve_cert (NG 0 100000 100000 13 2 6 0 true). Time Qed.

Lemma nonhalt11633: ~halts (TM_from_str "1RB1LB_1RC---_1LD0RE_1LF0LC_1RC0RF_0LA0LD") c0.
Proof. solve_cert (NG 0 1000000 1000000 15 1 6 0 true). Time Qed.

Lemma nonhalt11646: ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RA0LD_0RA0RF_0LE1RC") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 4 0 true). Time Qed.

Lemma nonhalt11648: ~halts (TM_from_str "1RB0RC_0LC0RC_0RA1LD_0LE---_0LF0LC_1LA0LA") c0.
Proof. solve_cert (NG 0 30000 30000 9 2 8 0 true). Time Qed.

Lemma nonhalt11654: ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RE_1LA1LD_---0RD_1RC0RA") c0.
Proof. solve_cert (NG 0 300000 300000 13 2 8 0 true). Time Qed.

Lemma nonhalt11656: ~halts (TM_from_str "1RB0LC_0LC---_0LE1RD_0RC0RF_1RC1LE_1RC0RA") c0.
Proof. solve_cert (NG 0 100000 100000 15 0 12 0 true). Time Qed.

Lemma nonhalt11659: ~halts (TM_from_str "1RB1LE_0RC1LD_0RD1RD_1LA1RC_---1LF_0LB0LA") c0.
Proof. solve_cert (NG 0 100000 100000 10 1 8 0 true). Time Qed.

Lemma nonhalt11666: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_1RD---") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.

Lemma nonhalt11668: ~halts (TM_from_str "1RB1LF_0LC0RF_0RD0LD_0LE0RB_1LA---_1RC0LA") c0.
Proof. solve_cert (NG 0 1000000 1000000 13 2 12 0 true). Time Qed.

Lemma nonhalt11669: ~halts (TM_from_str "1RB---_1RC0LF_0RD0RA_1RE0RB_1LB1RE_0LE0LD") c0.
Proof. solve_cert (NG 0 300000 300000 15 0 2 0 true). Time Qed.

Lemma nonhalt11670: ~halts (TM_from_str "1RB1RF_1RC0LB_0RD0RF_1LD1RE_1RA1LB_---0RB") c0.
Proof. solve_cert (NG 0 30000 30000 10 2 8 0 true). Time Qed.


Lemma nonhalt11676: ~halts (TM_from_str "1RB0LA_0RC0RF_1LB1RD_0RE1RA_1LC1RA_---1LE") c0.
Proof. solve_cert (NG 0 100000 100000 15 1 12 0 true). Time Qed.


Lemma nonhalt11678: ~halts (TM_from_str "1RB0LE_1RC0LD_1LB0RF_0LE0LB_0RA1LE_0RE---") c0.
Proof. solve_cert (NG 0 30000 30000 16 1 12 0 true). Time Qed.

Lemma nonhalt11683: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_0RA---") c0.
Proof. solve_cert (NG 0 100000 100000 15 2 8 0 true). Time Qed.

Lemma nonhalt11684: ~halts (TM_from_str "1RB1LF_0RC0RA_1LD1RB_0LE---_1LA0LF_0LB0RD") c0.
Proof. solve_cert (NG 0 100000 100000 15 2 8 0 true). Time Qed.

Lemma nonhalt11685: ~halts (TM_from_str "1RB---_1RC0RD_1LD0RE_1RE0LD_0RF0RA_0LC1RD") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.


Lemma nonhalt11690: ~halts (TM_from_str "1RB1LA_1LC0RF_0LE0LD_1LB---_1LA0LB_0RA0RE") c0.
Proof. solve_cert (NG 0 30000 30000 13 2 2 0 true). Time Qed.

Lemma nonhalt11695: ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RB_1LB0RF_0LC1RC_---0RE") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 6 0 true). Time Qed.


Lemma nonhalt11704: ~halts (TM_from_str "1RB1LD_0LC0RD_---1LA_1RE0LD_0RF0RA_1LF1LB") c0.
Proof. solve_cert (NG 0 300000 300000 5 2 4 0 true). Time Qed.



Lemma nonhalt11711: ~halts (TM_from_str "1RB1LB_1LC0RD_1RF0LD_0LE1LC_1RE0RA_---0RC") c0.
Proof. solve_cert (NG 0 100000 100000 4 2 4 0 true). Time Qed.

Lemma nonhalt11714: ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RB_1LA1LE_1LA0RF_---1RE") c0.
Proof. solve_cert (NG 0 10000 10000 8 1 4 0 true). Time Qed.

Lemma nonhalt11715: ~halts (TM_from_str "1RB1LE_1LC0RA_1LA1LD_1LE0RD_1LF---_0LB1RD") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.


Lemma nonhalt11724: ~halts (TM_from_str "1RB1LB_1LC1RD_0LE0RB_1LE0RD_0LA1LF_1LA---") c0.
Proof. solve_cert (NG 0 100000 100000 5 1 12 0 true). Time Qed.

Lemma nonhalt11725: ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_1LB1RD_0RF1RC_---1RA") c0.
Proof. solve_cert (NG 0 100000 100000 3 0 4 0 true). Time Qed.

Lemma nonhalt11726: ~halts (TM_from_str "1RB0RA_1LC0RD_1RD0LD_1LB0RE_1LA0LF_1LE---") c0.
Proof. solve_cert (NG 0 1000000 1000000 10 2 12 0 true). Time Qed.



Lemma nonhalt11731: ~halts (TM_from_str "1RB0RA_0LC1RF_1LE1LD_0LE---_1LF0RF_1LA0LB") c0.
Proof. solve_cert (NG 0 30000 30000 5 1 8 0 true). Time Qed.

Lemma nonhalt11732: ~halts (TM_from_str "1RB0RA_1LC0RF_1LE0LD_1LB---_1RA0RC_0RC0RF") c0.
Proof. solve_cert (NG 0 1000000 1000000 1 1 6 0 true). Time Qed.

Lemma nonhalt11738: ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_0RC---") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.

Lemma nonhalt11740: ~halts (TM_from_str "1RB0RA_1LC0LD_1RA0LB_1LE0RC_0LA1LF_0RD---") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.

Lemma nonhalt11743: ~halts (TM_from_str "1RB---_0LC0RB_1RE0LD_1LC1LB_1RD0RF_1RC1RA") c0.
Proof. solve_cert (NG 0 100000 100000 10 1 4 0 true). Time Qed.

Lemma nonhalt11745: ~halts (TM_from_str "1RB0RC_1RC1LE_1LD1RA_0RF0LB_0LA1LB_---1RD") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 2 0 0 true). Time Qed.

Lemma nonhalt11746: ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RE_1LB0LD_1RA0RF_1RD---") c0.
Proof. solve_cert (NG 0 300000 300000 9 2 12 0 true). Time Qed.



Lemma nonhalt11755: ~halts (TM_from_str "1RB0LA_1RC0LE_1RD0RA_1RE0RC_0LF1LB_---1LA") c0.
Proof. solve_cert (NG 0 300000 300000 3 2 4 0 true). Time Qed.

Lemma nonhalt11757: ~halts (TM_from_str "1RB0RA_0RC0LE_0RD1RF_1LD1LA_1LB0LE_1RA---") c0.
Proof. solve_cert (NG 0 100000 100000 15 0 12 0 true). Time Qed.

Lemma nonhalt11760: ~halts (TM_from_str "1RB---_1LC0LB_1RF0RD_1RC0LE_1RD0RA_1LB0RE") c0.
Proof. solve_cert (NG 0 30000 30000 8 2 6 0 true). Time Qed.

Lemma nonhalt11763: ~halts (TM_from_str "1RB0RB_0RC0LE_1LD0RF_1LE1RA_1RC0LB_---1RD") c0.
Proof. solve_cert (NG 0 100000 100000 4 2 2 0 true). Time Qed.

Lemma nonhalt11769: ~halts (TM_from_str "1RB0LA_1RC1LA_1LD1RF_1LE0RD_1LA1RA_---0RE") c0.
Proof. solve_cert (NG 0 1000000 1000000 13 0 12 0 true). Time Qed.

Lemma nonhalt11772: ~halts (TM_from_str "1RB0LE_0RC0LA_1LD1RA_1LB---_1LF1RD_0RE0LF") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 4 0 true). Time Qed.

Lemma nonhalt11774: ~halts (TM_from_str "1RB0RF_0LC0RA_1RD1LC_1RE0LD_1RF---_1RB0RB") c0.
Proof. solve_cert (NG 0 100000 100000 8 1 2 0 true). Time Qed.

Lemma nonhalt11778: ~halts (TM_from_str "1RB1LB_1LA0LC_1LF1RD_0RC0LE_---1RA_1LE0LA") c0.
Proof. solve_cert (NG 0 100000 100000 15 2 8 0 true). Time Qed.



Lemma nonhalt11782: ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_0LE0LF_1LA0LB_1RF0LA") c0.
Proof. solve_cert (NG 0 100000 100000 7 2 4 0 true). Time Qed.



Lemma nonhalt11787: ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0RD_0LA1RE_1RF0RB_---1RA") c0.
Proof. solve_cert (NG 0 100000 100000 16 1 8 0 true). Time Qed.

Lemma nonhalt11788: ~halts (TM_from_str "1RB0LF_1LC0RA_---0LD_0LE1LA_1RA0RA_0RD0LC") c0.
Proof. solve_cert (NG 0 10000 10000 4 2 12 0 true). Time Qed.

Lemma nonhalt11790: ~halts (TM_from_str "1RB0LB_1LC0RE_1RA1LD_1LA0LA_1RA1RF_---0RC") c0.
Proof. solve_cert (NG 0 30000 30000 10 1 6 0 true). Time Qed.


Lemma nonhalt11795: ~halts (TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB0LF_0RB---") c0.
Proof. solve_cert (NG 0 1000000 1000000 16 2 12 0 true). Time Qed.

Lemma nonhalt11798: ~halts (TM_from_str "1RB0RA_0LC0RA_1LE0RD_1LB---_0LF0LB_1LA1LC") c0.
Proof. solve_cert (NG 0 30000 30000 5 2 4 0 true). Time Qed.


Lemma nonhalt11802: ~halts (TM_from_str "1RB---_0RC1LC_0RD0RF_0RE0LE_1LE0LF_1RA0LF") c0.
Proof. solve_cert (NG 0 30000 30000 1 2 8 0 true). Time Qed.


Lemma nonhalt11807: ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE1LF_0LB0LE_0RC---") c0.
Proof. solve_cert (NG 0 100000 100000 10 0 12 0 true). Time Qed.


Lemma nonhalt11810: ~halts (TM_from_str "1RB1RE_0LC1RA_1LD1LC_1RA0LE_1LF0RA_---0LC") c0.
Proof. solve_cert (NG 0 100000 100000 13 2 12 0 true). Time Qed.


Lemma nonhalt11812: ~halts (TM_from_str "1RB0RD_0RC0RE_1LD0LD_0LE0RF_1RA0LD_1LD---") c0.
Proof. solve_cert (NG 0 300000 300000 6 2 6 0 true). Time Qed.

Lemma nonhalt11814: ~halts (TM_from_str "1RB0LD_1RC1RF_1RD1RA_1LA0LE_0LC1LA_0RB---") c0.
Proof. solve_cert (NG 0 30000 30000 6 2 2 0 true). Time Qed.


Lemma nonhalt11819: ~halts (TM_from_str "1RB---_0RC0LD_1RD0LA_1LE0RB_0LF1LD_1LC0RC") c0.
Proof. solve_cert (NG 0 100000 100000 3 2 6 0 true). Time Qed.

Lemma nonhalt11820: ~halts (TM_from_str "1RB1LE_1RC---_1RD1RA_0LA0LD_0RF0RE_1LF1LD") c0.
Proof. solve_cert (NG 0 10000 10000 15 0 12 0 true). Time Qed.

Lemma nonhalt11825: ~halts (TM_from_str "1RB0RD_1RC1RA_1LD1LD_1RF0LE_1LA1LC_---0RB") c0.
Proof. solve_cert (NG 0 300000 300000 14 2 0 0 true). Time Qed.



Lemma nonhalt11835: ~halts (TM_from_str "1RB1RE_0LC0RD_1RE0LD_1LC1LF_1LE0RA_1LB---") c0.
Proof. solve_cert (NG 0 100000 100000 16 1 8 0 true). Time Qed.

Lemma nonhalt11842: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA1LC_0LA---") c0.
Proof. solve_cert (NG 0 30000 30000 16 2 8 0 true). Time Qed.



Lemma nonhalt11849: ~halts (TM_from_str "1RB1LA_1RC1RD_1LD1RB_0LA0RE_0RF1LD_---1RC") c0.
Proof. solve_cert (NG 0 30000 30000 13 2 6 0 true). Time Qed.

Lemma nonhalt11852: ~halts (TM_from_str "1RB1RC_0LC0LB_1RF1LD_0RE0RD_1LE1LB_1RA---") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 12 0 true). Time Qed.


Lemma nonhalt11855: ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0LF_1LA0LC_0LB0LD_---0RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 16 2 12 0 true). Time Qed.

Lemma nonhalt11857: ~halts (TM_from_str "1RB0RC_1LC1RA_1RF0LD_1LE1LD_1LC0LA_---1RB") c0.
Proof. solve_cert (NG 0 100000 100000 4 1 6 0 true). Time Qed.

Lemma nonhalt11859: ~halts (TM_from_str "1RB0RA_1LC0RA_1LE1LD_0LC1LF_1RB1LF_0LE---") c0.
Proof. solve_cert (NG 0 100000 100000 2 2 8 0 true). Time Qed.

Lemma nonhalt11860: ~halts (TM_from_str "1RB0LE_1RC---_1LD1RE_1LF0LA_1LD0RC_0LB1LE") c0.
Proof. solve_cert (NG 0 30000 30000 8 2 4 0 true). Time Qed.


Lemma nonhalt11870: ~halts (TM_from_str "1RB0RA_1LB0LC_1RD0LC_1RE---_0RB0RF_1RC0RA") c0.
Proof. solve_cert (NG 0 30000 30000 5 1 8 0 true). Time Qed.



Lemma nonhalt11874: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_0RE---") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.


Lemma nonhalt11878: ~halts (TM_from_str "1RB---_1RC0LE_0RD0RA_1RE0RB_0LF0LD_1LB1RF") c0.
Proof. solve_cert (NG 0 30000 30000 13 2 2 0 true). Time Qed.

Lemma nonhalt11879: ~halts (TM_from_str "1RB---_1LC0RF_1LD0LD_0LE1RA_1RE1LB_1LD0RB") c0.
Proof. solve_cert (NG 0 30000 30000 13 2 2 0 true). Time Qed.




Lemma nonhalt11886: ~halts (TM_from_str "1RB1LB_1LC0RE_1LF0LD_1LA1LD_0RC1RE_0LA---") c0.
Proof. solve_cert (NG 0 30000 30000 13 2 2 0 true). Time Qed.

Lemma nonhalt11887: ~halts (TM_from_str "1RB0LE_0RC1LD_1LC0RB_0LA---_1LF0LF_1RC0RD") c0.
Proof. solve_cert (NG 0 100000 100000 14 1 12 0 true). Time Qed.


Lemma nonhalt11890: ~halts (TM_from_str "1RB0RE_1RC0RC_1LD1LA_1LE1LD_1RF0LD_---0RA") c0.
Proof. solve_cert (NG 0 100000 100000 2 2 6 0 true). Time Qed.


Lemma nonhalt11895: ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_0RE1RF_1RC0RC_---0RE") c0.
Proof. solve_cert (NG 0 30000 30000 8 2 6 0 true). Time Qed.



Lemma nonhalt11916: ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LA1LB_0RF---_0LA1RA") c0.
Proof. solve_cert (NG 0 100000 100000 7 2 4 0 true). Time Qed.






Lemma nonhalt11935: ~halts (TM_from_str "1RB0LF_1LC1RB_---1RD_1LA0RE_1RF1RD_1LD1LB") c0.
Proof. solve_cert (NG 0 30000 30000 6 2 4 0 true). Time Qed.


Lemma nonhalt11938: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_0RD---") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.

Lemma nonhalt11941: ~halts (TM_from_str "1RB1LA_1LA1RC_0LA1RD_0RB0RE_0RF0LC_0RB---") c0.
Proof. solve_cert (NG 0 100000 100000 7 2 4 0 true). Time Qed.



Lemma nonhalt11946: ~halts (TM_from_str "1RB0LE_1LC1LA_1LB1RD_0RC0RD_0LA0LF_0RD---") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.

Lemma nonhalt11947: ~halts (TM_from_str "1RB0RD_0RC0RF_1LD0LD_1RE0LC_1RA1LC_0RE---") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.



Lemma nonhalt11952: ~halts (TM_from_str "1RB1RE_0LC0RA_1RC1RD_1LD0LB_0RF0LF_---0RD") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.






Lemma nonhalt11968: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_0RE---") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.


Lemma nonhalt11971: ~halts (TM_from_str "1RB0LB_1RC1RD_0RD1LD_1LE0RA_1LF0LA_---0LE") c0.
Proof. solve_cert (NG 0 300000 300000 8 2 0 0 true). Time Qed.

Lemma nonhalt11973: ~halts (TM_from_str "1RB0RE_0LC0LD_0LF1LD_1LA1RA_1RD1LB_---1LC") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.


Lemma nonhalt11976: ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LC_0LE0LF_1LA0RB_1LB---") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.

Lemma nonhalt11979: ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB1LF_0LA---") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.

Lemma nonhalt11982: ~halts (TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC0RF_0LA0LB_0LE---") c0.
Proof. solve_cert (NG 0 1000000 1000000 4 1 2 0 true). Time Qed.

Lemma nonhalt11989: ~halts (TM_from_str "1RB0LF_0RC---_1LD0LA_0RD1RE_1RF0RA_1LC1LE") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.

Lemma nonhalt11991: ~halts (TM_from_str "1RB1RE_1RC1LB_1LD0RF_0RE0LD_1LC1RE_---1RA") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.


Lemma nonhalt11998: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_0RB---") c0.
Proof. solve_cert (NG 0 30000 30000 12 2 8 0 true). Time Qed.

Lemma nonhalt11999: ~halts (TM_from_str "1RB0RB_1LC0RA_0LD1LA_0RE0LF_1RA0LB_0LE---") c0.
Proof. solve_cert (NG 0 30000 30000 11 2 12 0 true). Time Qed.


Lemma nonhalt12001: ~halts (TM_from_str "1RB1LE_0RC1LA_1LD0RD_0LA0RD_0LB1LF_0LE---") c0.
Proof. solve_cert (NG 0 100000 100000 6 1 12 0 true). Time Qed.

Lemma nonhalt12004: ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0LA_1LA0RC_1LA1LC_---0RA") c0.
Proof. solve_cert (NG 0 100000 100000 8 1 2 0 true). Time Qed.



Lemma nonhalt12007: ~halts (TM_from_str "1RB0LC_1LC1RD_1LA0RB_0RE1RC_1LB1RF_---1RD") c0.
Proof. solve_cert (NG 0 1000000 1000000 8 1 6 0 true). Time Qed.

Lemma nonhalt12008: ~halts (TM_from_str "1RB0RF_1RC0LD_1LD0RB_1RA1LE_1LD1LB_---1RD") c0.
Proof. solve_cert (NG 0 30000 30000 6 2 2 0 true). Time Qed.

Lemma nonhalt12009: ~halts (TM_from_str "1RB0LB_1RC0LB_0RD1RF_1LE0RD_1LB0RA_---1RE") c0.
Proof. solve_cert (NG 0 300000 300000 12 0 6 0 true). Time Qed.

Lemma nonhalt12013: ~halts (TM_from_str "1RB0RA_0RC0RF_1RD0LE_1RE0RA_1LC0LE_0RC---") c0.
Proof. solve_cert (NG 0 300000 300000 10 2 12 0 true). Time Qed.

Lemma nonhalt12015: ~halts (TM_from_str "1RB1RE_0RC0RF_1LC1LD_1RA0LD_1RD0RA_---1RA") c0.
Proof. solve_cert (NG 0 300000 300000 5 0 4 0 true). Time Qed.

Lemma nonhalt12017: ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1RD_1LE---_1RA0LF_1LE0LB") c0.
Proof. solve_cert (NG 0 100000 100000 10 2 4 0 true). Time Qed.

Lemma nonhalt12018: ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RB_1LE1LB_---0LB_0LD0LE") c0.
Proof. solve_cert (NG 0 30000 30000 2 1 6 0 true). Time Qed.


Lemma nonhalt12024: ~halts (TM_from_str "1RB0LE_1LC1RE_1RF0LD_1LA1LD_1RB0RC_---1RB") c0.
Proof. solve_cert (NG 0 100000 100000 4 1 6 0 true). Time Qed.


Lemma nonhalt12028: ~halts (TM_from_str "1RB0LE_1RC0LB_1RD0RF_1LA0RF_---1LF_0LA0RB") c0.
Proof. solve_cert (NG 0 100000 100000 6 2 12 0 true). Time Qed.

Lemma nonhalt12029: ~halts (TM_from_str "1RB0RD_1RC1LB_0RD0RE_1LD0LB_0RF0LD_---0RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 8 2 4 0 true). Time Qed.


Lemma nonhalt12031: ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0RE_0LE0LC_1RA0LD_0RD---") c0.
Proof. solve_cert (NG 0 100000 100000 12 2 2 0 true). Time Qed.

Lemma nonhalt12032: ~halts (TM_from_str "1RB0LA_1LC0RF_1LA0LD_1LE0LF_0RF---_0RB1RA") c0.
Proof. solve_cert (NG 0 30000 30000 6 1 4 0 true). Time Qed.


Lemma nonhalt12034: ~halts (TM_from_str "1RB0RE_1LC0RA_1LE1LD_1LB0LA_1RB1LF_0LC---") c0.
Proof. solve_cert (NG 0 300000 300000 14 1 6 0 true). Time Qed.



Lemma nonhalt12041: ~halts (TM_from_str "1RB1LE_0LC0RA_---1RD_1LA1RD_0RD1LF_0LE0LB") c0.
Proof. solve_cert (NG 0 100000 100000 5 2 6 0 true). Time Qed.



Lemma nonhalt12047: ~halts (TM_from_str "1RB1RE_1RC0LC_0LD1RF_0LE1LD_1LB1RA_0RA---") c0.
Proof. solve_cert (NG 0 30000 30000 4 2 6 0 true). Time Qed.


Lemma nonhalt12051: ~halts (TM_from_str "1RB1LA_1LC1RE_0LC0LD_1LA0LF_0RA0RB_---1RE") c0.
Proof. solve_cert (NG 0 100000 100000 2 2 8 0 true). Time Qed.

Lemma nonhalt12054: ~halts (TM_from_str "1RB1RF_1LC0RA_---1LD_0RD0LE_1LA0LF_0LB1RB") c0.
Proof. solve_cert (NG 0 1000000 1000000 15 1 8 0 true). Time Qed.





Lemma nonhalt12066: ~halts (TM_from_str "1RB0RC_1RC1LB_1LD1RE_1RF0LB_0RA0RD_---1RA") c0.
Proof. solve_cert (NG 0 30000 30000 2 2 6 0 true). Time Qed.

Lemma nonhalt12067: ~halts (TM_from_str "1RB1RA_1LC0RD_---1LD_1RE1LF_0LC0RA_0LD1LB") c0.
Proof. solve_cert (NG 0 1000000 1000000 11 2 2 0 true). Time Qed.

Lemma nonhalt12070: ~halts (TM_from_str "1RB0RF_1LC0RD_1LA1LB_---1RE_0RA1LE_1RC0LB") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 2 8 0 true). Time Qed.

Lemma nonhalt12071: ~halts (TM_from_str "1RB1RF_1RC0RE_0LD---_0LE1LD_1RF0LB_1RA1RE") c0.
Proof. solve_cert (NG 0 300000 300000 12 0 6 0 true). Time Qed.

Lemma nonhalt12072: ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_1LE0LB_1RF0RB_1LA1RD") c0.
Proof. solve_cert (NG 0 100000 100000 10 2 12 0 true). Time Qed.

Lemma nonhalt12073: ~halts (TM_from_str "1RB1RA_0LC0RA_---0LD_1LE1RF_1RA0LF_1LC0RE") c0.
Proof. solve_cert (NG 0 30000 30000 8 2 4 0 true). Time Qed.


Lemma nonhalt12076: ~halts (TM_from_str "1RB0RC_1LC1RB_1RE0LD_0LB0LA_0RA0RF_1RC---") c0.
Proof. solve_cert (NG 0 30000 30000 13 2 2 0 true). Time Qed.


Lemma nonhalt12078: ~halts (TM_from_str "1RB0LC_1LC0RF_1RF1LD_1RE1LC_---1RA_0RA1RE") c0.
Proof. solve_cert (NG 0 30000 30000 8 2 6 0 true). Time Qed.

Lemma nonhalt12079: ~halts (TM_from_str "1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1RE---") c0.
Proof. solve_cert (NG 0 300000 300000 9 2 6 0 true). Time Qed.

Lemma nonhalt12080: ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RD_1RE1RD_1LF0LB_---0LA") c0.
Proof. solve_cert (NG 0 100000 100000 8 1 2 0 true). Time Qed.

Lemma nonhalt12082: ~halts (TM_from_str "1RB0LC_1RC1RB_1LD1RF_1LE1LA_1RA0LD_0RE---") c0.
Proof. solve_cert (NG 0 100000 100000 16 1 8 0 true). Time Qed.

Lemma nonhalt12086: ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0LF_1LE0LB_0LA1LC_0RA---") c0.
Proof. solve_cert (NG 0 300000 300000 10 1 12 0 true). Time Qed.

Lemma nonhalt12089: ~halts (TM_from_str "1RB0LD_0RC1RA_1LD---_1LE1LD_1RF1LA_1LA0RF") c0.
Proof. solve_cert (NG 0 30000 30000 8 2 12 0 true). Time Qed.




Lemma nonhalt12101: ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB1LF_1LB---") c0.
Proof. solve_cert (NG 0 30000 30000 16 2 8 0 true). Time Qed.

Lemma nonhalt12106: ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0RC_0LE0LA_1RF0LC_0RA---") c0.
Proof. solve_cert (NG 0 30000 30000 8 2 4 0 true). Time Qed.



Lemma nonhalt12112: ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1LF_0LF0LE_---0LC_1RD1RA") c0.
Proof. solve_cert (NG 0 30000 30000 16 2 8 0 true). Time Qed.

Lemma nonhalt12115: ~halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC1LE_0LC---") c0.
Proof. solve_cert (NG 0 30000 30000 16 2 8 0 true). Time Qed.

Lemma nonhalt12119: ~halts (TM_from_str "1RB1RA_1RC1RD_1RD0RB_1LE0LA_---0LF_0LF1LD") c0.
Proof. solve_cert (NG 0 100000 100000 3 2 6 0 true). Time Qed.

Lemma nonhalt12121: ~halts (TM_from_str "1RB0RB_1LC1LF_1LD1LC_1RE0LC_---0RF_1RA0RD") c0.
Proof. solve_cert (NG 0 100000 100000 2 2 6 0 true). Time Qed.

Lemma nonhalt12122: ~halts (TM_from_str "1RB1RA_1LC0RC_0RA0LD_0LB1LE_1LC0LF_0RA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 13 1 2 0 true). Time Qed.

Lemma nonhalt12123: ~halts (TM_from_str "1RB0RE_1LC0RA_0LD1LC_1LA0LB_1RF1RB_1RA---") c0.
Proof. solve_cert (NG 0 30000 30000 12 1 8 0 true). Time Qed.



Lemma nonhalt12128: ~halts (TM_from_str "1RB0LD_1RC0RC_1LA1RA_0LF0LE_1LC1LD_---0LC") c0.
Proof. solve_cert (NG 0 100000 100000 7 2 4 0 true). Time Qed.

Lemma nonhalt12130: ~halts (TM_from_str "1RB0RD_1LC0RA_0LD1LC_1RE0LC_0RF---_1RA0LD") c0.
Proof. solve_cert (NG 0 100000 100000 15 2 8 0 true). Time Qed.


Lemma nonhalt12134: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0LE0LA_1RC1RF_0RA---") c0.
Proof. solve_cert (NG 0 30000 30000 8 2 12 0 true). Time Qed.

Lemma nonhalt12137: ~halts (TM_from_str "1RB0LF_0LC0LE_1RA1RD_0RE---_1RF0RC_1LA0LF") c0.
Proof. solve_cert (NG 0 100000 100000 15 0 12 0 true). Time Qed.


Lemma nonhalt12140: ~halts (TM_from_str "1RB1RD_1RC0RE_0LC1LD_1LA0LE_1LF0RA_0LB---") c0.
Proof. solve_cert (NG 0 300000 300000 14 2 12 0 true). Time Qed.


Lemma nonhalt12144: ~halts (TM_from_str "1RB1LD_1LC0LA_1RD1RC_0LE0RC_---1LF_0LB1LF") c0.
Proof. solve_cert (NG 0 100000 100000 7 1 6 0 true). Time Qed.


Lemma nonhalt12146: ~halts (TM_from_str "1RB---_1LC1RE_1LF0LD_1RA0LE_1LC0RB_0LA1LE") c0.
Proof. solve_cert (NG 0 30000 30000 8 2 4 0 true). Time Qed.

Lemma nonhalt12148: ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RF_1LA1LB_---1LC_1LB0RB") c0.
Proof. solve_cert (NG 0 300000 300000 7 2 2 0 true). Time Qed.



Lemma nonhalt12155: ~halts (TM_from_str "1RB0LD_0RC0LE_1RD0RD_1LA1RE_0LA0RF_1RA---") c0.
Proof. solve_cert (NG 0 100000 100000 15 0 12 0 true). Time Qed.


Lemma nonhalt12158: ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_1LA0LD_0RB1RF_0RC---") c0.
Proof. solve_cert (NG 0 100000 100000 3 2 6 0 true). Time Qed.



Lemma nonhalt12165: ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RD0RF_1RC---") c0.
Proof. solve_cert (NG 0 300000 300000 16 2 4 0 true). Time Qed.




Lemma nonhalt12173: ~halts (TM_from_str "1RB1LE_0LC0RF_1LA0RD_1RC1LB_0LB1LD_0RD---") c0.
Proof. solve_cert (NG 0 100000 100000 13 0 12 0 true). Time Qed.

Lemma nonhalt12174: ~halts (TM_from_str "1RB1LC_1RC0LB_0RD0RF_1LD1RE_0RA1LB_---1RA") c0.
Proof. solve_cert (NG 0 30000 30000 4 1 6 0 true). Time Qed.

Lemma nonhalt12177: ~halts (TM_from_str "1RB1LD_1RC0RE_0LA1RF_1RE0LB_1LC0RD_---1RA") c0.
Proof. solve_cert (NG 0 300000 300000 14 1 4 0 true). Time Qed.

Lemma nonhalt12178: ~halts (TM_from_str "1RB---_1LC1LD_1RF0LD_1LE0LB_1LA0RF_0RE0RC") c0.
Proof. solve_cert (NG 0 30000 30000 9 1 8 0 true). Time Qed.






Lemma nonhalt12190: ~halts (TM_from_str "1RB0RC_1RC1RF_1LD0RA_1LE1RD_0LA0LD_---0RE") c0.
Proof. solve_cert (NG 0 300000 300000 11 0 8 0 true). Time Qed.



Lemma nonhalt12194: ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RB_---0LE_0LA1LA_1LD0RE") c0.
Proof. solve_cert (NG 0 100000 100000 6 1 2 0 true). Time Qed.

Lemma nonhalt12195: ~halts (TM_from_str "1RB0LB_1LC0RA_0LE0LD_0LE---_1LA0RF_1RE0RF") c0.
Proof. solve_cert (NG 0 100000 100000 11 1 12 0 true). Time Qed.

Lemma nonhalt12196: ~halts (TM_from_str "1RB0LA_1LC1RC_1RF1LD_1LA0RE_0LC0RD_1RD---") c0.
Proof. solve_cert (NG 0 100000 100000 12 2 4 0 true). Time Qed.

Lemma nonhalt12197: ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RB_0LE1LD_1RF0LD_0RA---") c0.
Proof. solve_cert (NG 0 100000 100000 14 1 8 0 true). Time Qed.



Lemma nonhalt12210: ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0RE1LE_1LB1LF_1RE1RB") c0.
Proof. solve_cert (NG 0 100000 100000 7 2 4 0 true). Time Qed.



Lemma nonhalt12218: ~halts (TM_from_str "1RB0LA_0LC0LF_1LE0RD_1LB0RF_1RF1LA_---0RC") c0.
Proof. solve_cert (NG 0 100000 100000 2 2 8 0 true). Time Qed.

Lemma nonhalt12220: ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RA_1LA1RF_1LA1LC_1RA---") c0.
Proof. solve_cert (NG 0 300000 300000 13 2 12 0 true). Time Qed.

Lemma nonhalt12224: ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RA_---1LE_0RC1LF_1LA0LC") c0.
Proof. solve_cert (NG 0 100000 100000 1 2 6 0 true). Time Qed.

Lemma nonhalt12226: ~halts (TM_from_str "1RB1LD_0LC1RF_0LD1LB_0LE0RE_1RE1RA_---1LC") c0.
Proof. solve_cert (NG 0 30000 30000 8 2 6 0 true). Time Qed.


Lemma nonhalt12229: ~halts (TM_from_str "1RB1RB_0LC1RD_1RA1LC_1RA0RE_0RF0LB_0RA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 7 2 4 0 true). Time Qed.

Lemma nonhalt12235: ~halts (TM_from_str "1RB0LF_0LC1RE_1RD0LB_1RA0RF_1LA---_1RC0LC") c0.
Proof. solve_cert (NG 0 100000 100000 7 2 4 0 true). Time Qed.

Lemma nonhalt12238: ~halts (TM_from_str "1RB0LE_0LC0RA_1LF1RD_1RE---_0RB1RC_1RA0LF") c0.
Proof. solve_cert (NG 0 300000 300000 13 2 12 0 true). Time Qed.

Lemma nonhalt12242: ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA---_0RF0LD_0LC0RA") c0.
Proof. solve_cert (NG 0 100000 100000 13 0 12 0 true). Time Qed.

Lemma nonhalt12243: ~halts (TM_from_str "1RB0LB_1LC1LE_1LA0RD_1RB1RC_1LF1RE_---1RC") c0.
Proof. solve_cert (NG 0 100000 100000 7 2 4 0 true). Time Qed.




Lemma nonhalt12248: ~halts (TM_from_str "1RB1RA_1LC0RA_0RD0LD_1RE1LE_1LF0LC_---1LA") c0.
Proof. solve_cert (NG 0 300000 300000 10 0 0 0 true). Time Qed.



Lemma nonhalt12253: ~halts (TM_from_str "1RB0RA_0LC0LD_0LE1LD_1LC0RE_1RA1LF_1LB---") c0.
Proof. solve_cert (NG 0 300000 300000 7 2 12 0 true). Time Qed.

Lemma nonhalt12254: ~halts (TM_from_str "1RB0RE_1RC0RA_0LD1RA_1RB1LC_1LC1RF_---0RC") c0.
Proof. solve_cert (NG 0 300000 300000 5 2 6 0 true). Time Qed.

Lemma nonhalt12256: ~halts (TM_from_str "1RB1LB_1LC1LE_1RD0LC_0RE---_1RA1RF_1RD0RA") c0.
Proof. solve_cert (NG 0 100000 100000 14 2 12 0 true). Time Qed.

Lemma nonhalt12258: ~halts (TM_from_str "1RB0LE_1RC0RE_1RD0RA_0LE1LC_0LA0RF_1LE---") c0.
Proof. solve_cert (NG 0 1000000 1000000 14 0 6 0 true). Time Qed.



Lemma nonhalt12265: ~halts (TM_from_str "1RB1LD_0RC1RA_1LC1LA_1RE0LD_0RF---_0RC0RF") c0.
Proof. solve_cert (NG 0 30000 30000 16 2 8 0 true). Time Qed.

Lemma nonhalt12268: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA1LE_0LA---") c0.
Proof. solve_cert (NG 0 30000 30000 16 2 8 0 true). Time Qed.


Lemma nonhalt12271: ~halts (TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB1RD_0RB---") c0.
Proof. solve_cert (NG 0 30000 30000 16 2 8 0 true). Time Qed.



Lemma nonhalt12275: ~halts (TM_from_str "1RB0RF_1RC1LD_1RD1RA_1LB0LE_0RC0LE_---0RD") c0.
Proof. solve_cert (NG 0 100000 100000 12 1 12 0 true). Time Qed.



Lemma nonhalt12280: ~halts (TM_from_str "1RB1LD_1LC0RD_1LD0LB_1RE0LE_1RF0RA_0LD---") c0.
Proof. solve_cert (NG 0 300000 300000 14 2 12 0 true). Time Qed.

Lemma nonhalt12282: ~halts (TM_from_str "1RB0LE_1LC0RB_1LF1LD_0RA0LC_1RA---_0LD1LA") c0.
Proof. solve_cert (NG 0 1000000 1000000 14 0 12 0 true). Time Qed.


Lemma nonhalt12285: ~halts (TM_from_str "1RB0RD_0LC0LA_1LD1RC_1RE0LB_0RA0RF_1RD---") c0.
Proof. solve_cert (NG 0 30000 30000 13 2 2 0 true). Time Qed.

Lemma nonhalt12286: ~halts (TM_from_str "1RB1LA_0RC0RC_1LC0LD_0RE0LF_1RA---_1LD0LA") c0.
Proof. solve_cert (NG 0 100000 100000 7 2 4 0 true). Time Qed.

Lemma nonhalt12287: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC0RF_0RC---") c0.
Proof. solve_cert (NG 0 30000 30000 16 2 8 0 true). Time Qed.


Lemma nonhalt12292: ~halts (TM_from_str "1RB---_1RC0LD_1RD0RF_1LB1LE_0LB0RE_1RB1RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 14 0 6 0 true). Time Qed.

Lemma nonhalt12293: ~halts (TM_from_str "1RB0LF_1RC0RD_1RD---_0RE1RD_0LF1RA_1LA1LF") c0.
Proof. solve_cert (NG 0 30000 30000 8 2 12 0 true). Time Qed.



Lemma nonhalt12299: ~halts (TM_from_str "1RB0LA_1RC---_1RD1RE_0RE0RC_1LF1RD_1LA0LF") c0.
Proof. solve_cert (NG 0 30000 30000 8 2 12 0 true). Time Qed.

Lemma nonhalt12300: ~halts (TM_from_str "1RB---_1RC0LD_1RD1RF_1LB1LE_0LB0RE_0LF0RA") c0.
Proof. solve_cert (NG 0 1000000 1000000 12 1 4 0 true). Time Qed.

Lemma nonhalt12302: ~halts (TM_from_str "1RB---_1LC1RE_1RE0LD_1LC0LF_1RD1RF_1RB0RA") c0.
Proof. solve_cert (NG 0 30000 30000 10 0 2 0 true). Time Qed.


Lemma nonhalt12307: ~halts (TM_from_str "1RB0RD_1LB0RC_0RB1LD_0LE---_1RC0LF_1LA0LA") c0.
Proof. solve_cert (NG 0 100000 100000 14 2 12 0 true). Time Qed.

Lemma nonhalt12309: ~halts (TM_from_str "1RB0RD_0LC1RD_1RA1LB_1RA0RE_1LB1RF_---0RB") c0.
Proof. solve_cert (NG 0 30000 30000 3 1 6 0 true). Time Qed.

Lemma nonhalt12310: ~halts (TM_from_str "1RB0RE_1RC1LE_1LD0RF_---0RB_1LB0LC_1RA1RF") c0.
Proof. solve_cert (NG 0 100000 100000 4 1 6 0 true). Time Qed.






Lemma nonhalt12323: ~halts (TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB1RE_0RB---") c0.
Proof. solve_cert (NG 0 30000 30000 16 2 8 0 true). Time Qed.

Lemma nonhalt12325: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_1RA---") c0.
Proof. solve_cert (NG 0 30000 30000 16 2 8 0 true). Time Qed.

Lemma nonhalt12326: ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE1RF_0RA0RE_1LE---") c0.
Proof. solve_cert (NG 0 30000 30000 16 2 8 0 true). Time Qed.

Lemma nonhalt12332: ~halts (TM_from_str "1RB---_1RC0RA_1RD0LF_0RE0LE_1RF0RB_1LC0LF") c0.
Proof. solve_cert (NG 0 30000 30000 16 2 8 0 true). Time Qed.


Lemma nonhalt12334: ~halts (TM_from_str "1RB1RB_1LC0RE_---0LD_1LA1LF_1RF1RA_1LD0LB") c0.
Proof. solve_cert (NG 0 1000000 1000000 15 2 0 0 true). Time Qed.

Lemma nonhalt12341: ~halts (TM_from_str "1RB0RE_1LC0LA_1LD0LC_1RA0LF_1RD---_0LA0LF") c0.
Proof. solve_cert (NG 0 1000000 1000000 1 1 6 0 true). Time Qed.


Lemma nonhalt12345: ~halts (TM_from_str "1RB0LD_0RC1RD_0LD1RA_1LE1RB_---0LF_1LA1LF") c0.
Proof. solve_cert (NG 0 300000 300000 2 2 4 0 true). Time Qed.





Lemma nonhalt12356: ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0LD_1RE0RF_1LA1RB_1RE---") c0.
Proof. solve_cert (NG 0 100000 100000 11 1 2 0 true). Time Qed.

Lemma nonhalt12359: ~halts (TM_from_str "1RB0LB_1LC0RF_---1LD_0LE0LA_1LF1LD_1RB1RA") c0.
Proof. solve_cert (NG 0 100000 100000 15 0 12 0 true). Time Qed.

Lemma nonhalt12361: ~halts (TM_from_str "1RB0RE_1LC1RB_1RD0LB_0RA1LD_0RF1RE_---1RC") c0.
Proof. solve_cert (NG 0 100000 100000 3 2 6 0 true). Time Qed.


Lemma nonhalt12364: ~halts (TM_from_str "1RB---_1RC0RC_0LD0RF_0RE1LD_0LF0LE_1RA0RB") c0.
Proof. solve_cert (NG 0 100000 100000 2 2 8 0 true). Time Qed.

Lemma nonhalt12365: ~halts (TM_from_str "1RB1RA_1LC0RA_0LA0LD_0LE0LC_0RE1RF_0RB---") c0.
Proof. solve_cert (NG 0 100000 100000 2 2 8 0 true). Time Qed.




Lemma nonhalt12371: ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB1LF_0RB0LE_1RE---") c0.
Proof. solve_cert (NG 0 300000 300000 10 0 6 0 true). Time Qed.

Lemma nonhalt12372: ~halts (TM_from_str "1RB1LA_1LC1RE_0RD0LB_---1RE_0LA1RF_0RE0RC") c0.
Proof. solve_cert (NG 0 100000 100000 5 2 6 0 true). Time Qed.

Lemma nonhalt12373: ~halts (TM_from_str "1RB---_1LC0RC_1RD1LA_1LE0RF_0LB1LD_0RC0LD") c0.
Proof. solve_cert (NG 0 1000000 1000000 3 2 8 0 true). Time Qed.

Lemma nonhalt12374: ~halts (TM_from_str "1RB0LB_0RC0RD_1LC1LA_1RB0LE_0LF0RC_---1LD") c0.
Proof. solve_cert (NG 0 100000 100000 5 2 6 0 true). Time Qed.

Lemma nonhalt12379: ~halts (TM_from_str "1RB0RA_0RC1RD_1LD0LA_1RE0LF_---1RC_1LC1LF") c0.
Proof. solve_cert (NG 0 1000000 1000000 6 2 6 0 true). Time Qed.


Lemma nonhalt12382: ~halts (TM_from_str "1RB0LD_1RC---_1LD1RF_0LF1RE_0RB1RD_0LA0RC") c0.
Proof. solve_cert (NG 0 100000 100000 2 2 6 0 true). Time Qed.

Lemma nonhalt12385: ~halts (TM_from_str "1RB0LE_1RC0RE_1LD1LC_1LA0LC_0RB0LF_1RE---") c0.
Proof. solve_cert (NG 0 300000 300000 6 2 6 0 true). Time Qed.

Lemma nonhalt12387: ~halts (TM_from_str "1RB0LC_1LA1RC_0RD1LE_1LB1RD_1LF0LB_---1LD") c0.
Proof. solve_cert (NG 0 100000 100000 15 2 8 0 true). Time Qed.

Lemma nonhalt12388: ~halts (TM_from_str "1RB0LF_1RC1LD_1LD0RA_1RC1LE_1LC1LF_0LC---") c0.
Proof. solve_cert (NG 0 100000 100000 15 2 8 0 true). Time Qed.

Lemma nonhalt12389: ~halts (TM_from_str "1RB---_0RC0LB_1LD0RE_1LE0LF_1RC1RB_1LC1LA") c0.
Proof. solve_cert (NG 0 300000 300000 8 0 6 0 true). Time Qed.


Lemma nonhalt12392: ~halts (TM_from_str "1RB0RD_0RC0LB_0LD1RF_1RE0RD_1LE1LB_---1RA") c0.
Proof. solve_cert (NG 0 100000 100000 6 2 2 0 true). Time Qed.

Lemma nonhalt12394: ~halts (TM_from_str "1RB1RD_1LC0LA_1LD1LC_1RA0LE_1LB1LF_---0RA") c0.
Proof. solve_cert (NG 0 30000 30000 9 2 8 0 true). Time Qed.

Lemma nonhalt12396: ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_0RD0LE_1LB---_0RB0LF") c0.
Proof. solve_cert (NG 0 300000 300000 8 2 6 0 true). Time Qed.


Lemma nonhalt12398: ~halts (TM_from_str "1RB1RA_1RC0RA_1LD0RE_1LA0LE_0LD0RF_1LE---") c0.
Proof. solve_cert (NG 0 300000 300000 5 2 6 0 true). Time Qed.


Lemma nonhalt12401: ~halts (TM_from_str "1RB0LB_0RC0RB_1LD0RF_1LE---_1RE0LF_0LD1LA") c0.
Proof. solve_cert (NG 0 300000 300000 6 0 12 0 true). Time Qed.


























































































































































































































































































































































































































































































































































































































































































































































































































































