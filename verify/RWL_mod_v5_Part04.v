From BusyCoq Require Import CTL62.

Ltac solve_cert := Nsolve_cert.



















































































































































































































































































































































































































































































































































































































































































Lemma nonhalt77077: ~halts (TM_from_str "1RB0RA_1LC---_0LD0LC_0RE1RA_1RE1RF_1LD1LA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 320 1 5 4 0). Time Qed.

Lemma nonhalt77078: ~halts (TM_from_str "1RB---_1LC0RB_1RF1LD_0LE0LD_1RE0RB_0RA1RC") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 320 1 5 4 0). Time Qed.

Lemma nonhalt77079: ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1LD1LE_1LF0LF_0LA0LF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 320 1 5 4 0). Time Qed.

Lemma nonhalt77080: ~halts (TM_from_str "1RB0LE_0RC0RB_0LD1LE_1LD0LA_1LA1LF_---1RD") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 320 1 5 4 0). Time Qed.

Lemma nonhalt77081: ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LC_0RE1RA_1RE0RB_---1LE") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 320 1 5 4 0). Time Qed.

Lemma nonhalt77082: ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1LD1LE_1LF0LF_0LA0LE") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 320 1 5 4 0). Time Qed.

Lemma nonhalt77086: ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1LD1LC_1LF0RF_---1RA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 4 320 1 3 4 0). Time Qed.

Lemma nonhalt77088: ~halts (TM_from_str "1RB1LA_1LC1RE_1RD0LB_---1RE_0LA1RF_0RE0RC") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 4 320 1 3 4 0). Time Qed.


Lemma nonhalt77095: ~halts (TM_from_str "1RB0LA_1RC1RE_0LD0RD_1LD1LA_---0RF_0RD0RF") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 4 320 1 6 4 0). Time Qed.

Lemma nonhalt77096: ~halts (TM_from_str "1RB0LA_0LC1RD_1LE1LA_0RC0RD_1LF---_1LC0LC") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 4 320 1 6 4 0). Time Qed.

Lemma nonhalt77109: ~halts (TM_from_str "1RB1LE_0LC1RD_0RA1LD_1LA0RD_---0LF_0LB0RD") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 3 320 1 6 6 0). Time Qed.

Lemma nonhalt77110: ~halts (TM_from_str "1RB---_0LC1LF_1LC0LD_1RE0LF_0RB0RE_1LD1RA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 2 320 1 5 4 0). Time Qed.

Lemma nonhalt77111: ~halts (TM_from_str "1RB1LF_1LC0RA_0LD0LC_0RE1RA_1RE0RB_1LD---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 2 320 1 5 4 0). Time Qed.


Lemma nonhalt77113: ~halts (TM_from_str "1RB0RB_0RC0RA_1LD---_0LE0LD_0RF1RC_1RF1RA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 2 320 1 5 4 0). Time Qed.

Lemma nonhalt77114: ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1LD1LE_0LA1LF_0LE0LF") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 2 320 1 5 4 0). Time Qed.


Lemma nonhalt77116: ~halts (TM_from_str "1RB0RB_0RC0RB_1LD---_0LE0LD_0RF1RC_1RF1RA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 2 320 1 5 4 0). Time Qed.

Lemma nonhalt77117: ~halts (TM_from_str "1RB1RD_0LC1LD_1LC1LA_1LE0LD_1RF---_0RB0RF") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 2 320 1 5 4 0). Time Qed.

Lemma nonhalt77122: ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RB1RE_---0RF_1RB0RC") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 4 320 2 5 3 0). Time Qed.



Lemma nonhalt77125: ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RB_1LE0LA_0LA0RD_---0RE") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 4 320 2 5 3 0). Time Qed.



Lemma nonhalt77129: ~halts (TM_from_str "1RB0RE_0LC0LA_1RE1LD_1LB---_0LF0RA_1LF0RC") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 1 320 2 6 4 0). Time Qed.

Lemma nonhalt77132: ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0LE1LE_1RE0LF_1LB0RA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 2 320 2 6 3 0). Time Qed.

Lemma nonhalt77135: ~halts (TM_from_str "1RB1RC_0LA1RA_0LD0RE_0RA1LC_---0RF_1LB1RF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 4 320 2 3 4 0). Time Qed.

Lemma nonhalt77139: ~halts (TM_from_str "1RB1LB_1RC0LB_1LA1RD_1RF0RE_1LC0RC_0RC---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 3 320 2 3 4 0). Time Qed.

Lemma nonhalt77140: ~halts (TM_from_str "1RB---_1RC0RE_1LD0RA_0LE0LC_0RB0LF_1LD0RD") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 5 320 2 3 4 0). Time Qed.


Lemma nonhalt77142: ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RF_1LA0LC_1LD---_1RB0LD") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 5 320 2 3 4 0). Time Qed.




Lemma nonhalt77146: ~halts (TM_from_str "1RB0LE_1LC1RA_---1LD_0RB1LF_1RD1LA_0LD0LA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 8 320 2 6 4 0). Time Qed.



Lemma nonhalt77160: ~halts (TM_from_str "1RB0RA_1RC---_1LD1RF_1RA1LE_0LC0LE_1RF0RA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 4 320 2 6 3 0). Time Qed.

Lemma nonhalt77161: ~halts (TM_from_str "1RB0RE_0LC0RD_0LD1LC_1LE1LE_1RF0LD_---1RA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 10 320 2 3 4 0). Time Qed.

Lemma nonhalt77171: ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1RF_0LE1LD_1RE1RA_---0RD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 2 1 2 1). Time Qed.

Lemma nonhalt77174: ~halts (TM_from_str "1RB0LB_0LC0RF_1LC1LD_1LE0LC_1LA---_1RA1LA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 2 1 2 1). Time Qed.


Lemma nonhalt77177: ~halts (TM_from_str "1RB0LE_1RC---_1RD0LD_1LE0RF_0LA1LE_0RE0RA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 2 12 0). Time Qed.


Lemma nonhalt77181: ~halts (TM_from_str "1RB1RF_1LC---_0RD1RC_0RE1RA_1LE0LA_0LE1RD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 1 3 0). Time Qed.

Lemma nonhalt77184: ~halts (TM_from_str "1RB1LD_1RC1RF_0RD1LE_0LE---_1LF0RA_1RE0LC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 2 16 0). Time Qed.

Lemma nonhalt77185: ~halts (TM_from_str "1RB1LB_0RC---_1RD0RE_1LE0LA_1LF0RF_0RD0LD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 2 8 0). Time Qed.

Lemma nonhalt77186: ~halts (TM_from_str "1RB0LD_1LC0RB_0LF0RD_1LA0LE_1LB---_0RA1LD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 1 3 0). Time Qed.

Lemma nonhalt77187: ~halts (TM_from_str "1RB0LF_0LC0RC_1RE0RD_0RB---_1RF0RA_1LA1LE") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 14 320 3 2 8 0). Time Qed.

Lemma nonhalt77188: ~halts (TM_from_str "1RB0RA_0RC0RE_1RD---_0LE1LF_1RA1LD_1LE0LF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 2 16 0). Time Qed.

Lemma nonhalt77190: ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RB_1LE---_1LA0RA_0LB0LC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 2 12 0). Time Qed.

Lemma nonhalt77191: ~halts (TM_from_str "1RB1RD_0RC---_1LC1RA_1LF0RE_1LE0LA_0RD0LF") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 24 320 2 1 4 0). Time Qed.















Lemma nonhalt77206: ~halts (TM_from_str "1RB0RA_1LC0RA_0LF0RD_1RB0LE_1LB---_1LA0LD") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 24 320 2 1 2 0). Time Qed.











Lemma nonhalt77219: ~halts (TM_from_str "1RB---_0LB1LC_0LD1LB_1LE0RF_1RF0LA_1RD0RF") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 24 320 2 1 4 0). Time Qed.

Lemma nonhalt77220: ~halts (TM_from_str "1RB1RD_1LC0RF_1RD1LD_0RE0LB_---1RF_1RA1LD") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 24 320 2 1 4 0). Time Qed.


Lemma nonhalt77222: ~halts (TM_from_str "1RB0LD_0RC0LE_1RD0RE_1LA0LD_1RA1RF_0LC---") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 24 320 2 1 2 0). Time Qed.




Lemma nonhalt77227: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LE_1RC1RF_0LA---") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 24 320 2 1 2 0). Time Qed.



Lemma nonhalt77231: ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE1LF_1LB0RB_---0RA") c0.
Proof. solve_cert (RWL_mod 1000001 3000000 3000000 21 320 2 1 8 0). Time Qed.

Lemma nonhalt77232: ~halts (TM_from_str "1RB0RE_0LC0LB_1RF1RD_1RE---_1LB0RC_0RA0RA") c0.
Proof. solve_cert (RWL_mod 1000001 3000000 3000000 21 320 2 1 6 0). Time Qed.



Lemma nonhalt77235: ~halts (TM_from_str "1RB1RE_1LC0RC_1RA1LD_0LC0LB_1RF0RA_---0RD") c0.
Proof. solve_cert (RWL_mod 1000001 3000000 3000000 21 320 2 1 6 0). Time Qed.

Lemma nonhalt77236: ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RA_0LA0LC_1RF0RB_---0RD") c0.
Proof. solve_cert (RWL_mod 1000001 3000000 3000000 21 320 2 1 6 0). Time Qed.


Lemma nonhalt77238: ~halts (TM_from_str "1RB1RF_1LC1RA_---0LD_0LE1LE_0RF0LA_0RA0LB") c0.
Proof. solve_cert (RWL_mod 1000001 3000000 3000000 21 320 2 1 3 0). Time Qed.


Lemma nonhalt77240: ~halts (TM_from_str "1RB0LF_1LC0LC_1RA0LD_1RE0LB_1RF---_0RC0RE") c0.
Proof. solve_cert (RWL_mod 1000001 3000000 3000000 24 320 2 1 16 0). Time Qed.


Lemma nonhalt77242: ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RC_0LF1LE_0LA0LE_---0RA") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 56 3200 2 1 4 0). Time Qed.

Lemma nonhalt77243: ~halts (TM_from_str "1RB---_0RC1RF_1LD1RA_1RE0LD_0RB1LF_1RE0LC") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 42 3200 2 1 16 0). Time Qed.

Lemma nonhalt77244: ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE1LE_0LB0LF_0LB---") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 56 3200 2 1 4 0). Time Qed.

Lemma nonhalt77245: ~halts (TM_from_str "1RB1LA_0RC0RF_1RD0LE_1RE0RA_1LC0LE_0RC---") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 56 3200 2 1 4 0). Time Qed.

Lemma nonhalt77246: ~halts (TM_from_str "1RB1RB_0RC0RF_1RD0LE_1RE0RA_1LC0LE_0RC---") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 56 3200 2 1 4 0). Time Qed.


Lemma nonhalt77248: ~halts (TM_from_str "1RB1LB_0LC0RC_0LD1LC_1RE1LE_0RF0LA_---1RA") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 30 3200 2 1 4 0). Time Qed.

Lemma nonhalt77249: ~halts (TM_from_str "1RB0LA_1LC1RD_0RD1RC_0RE1RF_1LE0LA_---1RB") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 18 3200 2 1 4 0). Time Qed.

Lemma nonhalt77250: ~halts (TM_from_str "1RB0LA_0RC1RD_0RD1RF_1RE1LA_1LF1RB_---1LD") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 30 3200 2 1 4 0). Time Qed.

Lemma nonhalt77251: ~halts (TM_from_str "1RB1LE_1LC1RD_---1LA_0RF1RA_1RD0LE_0RA1RC") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 30 3200 2 1 4 0). Time Qed.

Lemma nonhalt77252: ~halts (TM_from_str "1RB0RE_0LC1RA_0LD1LC_1LA1LF_---1RD_1LB0RF") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 28 3200 2 1 4 0). Time Qed.

Lemma nonhalt77253: ~halts (TM_from_str "1RB1LD_1LC0LF_0LA0LD_1RE1LB_1RA---_0LD0RA") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 28 3200 2 1 2 0). Time Qed.

Lemma nonhalt77254: ~halts (TM_from_str "1RB---_1RC1LE_1LD0LF_0LB0LE_1RA1LC_0LE0RB") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 28 3200 2 1 2 0). Time Qed.

Lemma nonhalt77255: ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RD_1LE1RA_1LC---_0RD0LC") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 28 3200 2 1 2 0). Time Qed.

Lemma nonhalt77256: ~halts (TM_from_str "1RB1LD_1RC---_1RD1LA_1LE0LF_0LC0LA_0LA0RC") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 28 3200 2 1 2 0). Time Qed.

Lemma nonhalt77257: ~halts (TM_from_str "1RB---_0RC0RB_1RD0LF_0RE0RA_1RF0LE_1LC1LB") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 60 3200 2 1 3 0). Time Qed.

Lemma nonhalt77258: ~halts (TM_from_str "1RB0RF_0RC1RA_1RD0LE_1LE0LD_0RB0LD_0RE---") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 42 3200 2 1 3 0). Time Qed.


Lemma nonhalt77262: ~halts (TM_from_str "1RB0RF_0RC1RA_1RD0RA_1LE0LD_0RB0LD_0RD---") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 60 3200 2 1 2 0). Time Qed.




Lemma nonhalt77266: ~halts (TM_from_str "1RB---_0RC1LE_1RD0LF_0LB0LD_1RF0RE_1RA1LC") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 36 3200 2 1 6 0). Time Qed.

Lemma nonhalt77267: ~halts (TM_from_str "1RB0RA_1RC1LE_1RD---_0RE1LA_1RF0LB_0LD0LF") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 36 3200 2 1 6 0). Time Qed.





Lemma nonhalt77272: ~halts (TM_from_str "1RB0LF_0RC0RE_0RD0LD_1LA1RF_1RD---_1LC0RC") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 36 3200 2 1 6 0). Time Qed.

Lemma nonhalt77273: ~halts (TM_from_str "1RB0LC_0LA0RF_1LD0RD_0RE0LE_1LA1RC_1RE---") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 36 3200 2 1 6 0). Time Qed.


Lemma nonhalt77275: ~halts (TM_from_str "1RB0RA_1LC0RE_1RD0LB_1LA0LD_1RC1RF_0LC---") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 36 3200 2 1 6 0). Time Qed.

Lemma nonhalt77276: ~halts (TM_from_str "1RB0RC_1LC0RA_1RA0LD_0LE1LF_0LB0LD_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 18 3200 2 1 6 0). Time Qed.

Lemma nonhalt77277: ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_0RF1RE_0LA---_0RA0RD") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 18 3200 2 1 6 0). Time Qed.

Lemma nonhalt77278: ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE1LD_0RA0RF_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 56 3200 2 1 6 0). Time Qed.

Lemma nonhalt77279: ~halts (TM_from_str "1RB0LC_1LC0RA_1LA1LD_1RE0LB_---1RF_1RE0RB") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 35 3200 2 1 6 0). Time Qed.

Lemma nonhalt77280: ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LB_0LE0LA_1RA0LF_0LC---") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 28 3200 2 1 6 0). Time Qed.

Lemma nonhalt77281: ~halts (TM_from_str "1RB1LC_1LA0RE_0LD---_1LB1RD_1LE0RF_0RB0LC") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 32 3200 2 1 6 0). Time Qed.

Lemma nonhalt77282: ~halts (TM_from_str "1RB1RE_1LC0RA_0LF0LD_1LE---_0LB0LE_1LA0RF") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 48 3200 2 1 3 0). Time Qed.

Lemma nonhalt77283: ~halts (TM_from_str "1RB0LA_1LC1LF_1RD0LB_0RA0RE_1RF---_0RC0RF") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 48 3200 2 1 3 0). Time Qed.

Lemma nonhalt77284: ~halts (TM_from_str "1RB0LD_0RC0RE_1RD0LC_1LA1LF_1RF---_0RA0RF") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 48 3200 2 1 3 0). Time Qed.

Lemma nonhalt77285: ~halts (TM_from_str "1RB1LF_1LC0LD_1RD0LB_1LF1RE_0RA---_1RF0RC") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 48 3200 2 1 6 0). Time Qed.

Lemma nonhalt77286: ~halts (TM_from_str "1RB1LE_1LB0LC_1LA0RD_1RC0RA_0LF---_1LD1RB") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 48 3200 2 1 6 0). Time Qed.

Lemma nonhalt77287: ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LA_0RF0LE_1RA1LE_---1RD") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 60 3200 2 1 8 0). Time Qed.

Lemma nonhalt77288: ~halts (TM_from_str "1RB0LC_1LC1LF_1RD0LB_0RF0RE_0RC---_1RA0RF") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 60 3200 2 1 8 0). Time Qed.

Lemma nonhalt77289: ~halts (TM_from_str "1RB0RE_0LC0RA_1LF1RD_1LE---_1RA0LB_1LA0LD") c0.
Proof. solve_cert (RWL_mod 1001 3000000 3000000 56 3200 2 1 8 0). Time Qed.





