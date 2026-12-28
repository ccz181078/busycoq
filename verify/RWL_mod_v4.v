From BusyCoq Require Import CTL62.

Lemma nonhalt60249: ~halts (TM_from_str "1RB0LD_0LC0RF_1RA1LD_1RE1LE_1LA1RA_---0RC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 1 4 0). Time Qed.

Lemma nonhalt60306: ~halts (TM_from_str "1RB1RF_0LC1RD_1LF0RD_0RE---_1LB1RF_1RA0LF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 1 4 0). Time Qed.

Lemma nonhalt60586: ~halts (TM_from_str "1RB0LA_1LC0RE_0LD1LB_1RE---_1RF1RE_1LA1RB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 15 320 2 2 1 0). Time Qed.

Lemma nonhalt61232: ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0LF_1LA0RC_1LD0RD_1LB---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 6 320 2 3 4 0). Time Qed.

Lemma nonhalt61508: ~halts (TM_from_str "1RB---_1RC1RF_1LD1LD_1LE0LD_0RB0LC_0RD1RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 7 320 2 2 3 0). Time Qed.

Lemma nonhalt61784: ~halts (TM_from_str "1RB0LA_0RC1RA_0LD1RE_1LA0LE_1RD0RF_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 10 320 2 2 1 0). Time Qed.


Lemma nonhalt61971: ~halts (TM_from_str "1RB0LA_0RC1RA_0LD1RE_1LA1LE_1RD0RF_---0RB") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 10 320 2 2 1 0). Time Qed.

Lemma nonhalt62024: ~halts (TM_from_str "1RB1LE_1LC1RE_1RD0LC_0LB1RF_0RD0RE_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 10 320 2 2 1 0). Time Qed.


Lemma nonhalt62444: ~halts (TM_from_str "1RB0LA_0RC1RA_0LD1RE_1LA0LA_0RF---_1LC0RB") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 10 320 2 2 1 0). Time Qed.





Lemma nonhalt63443: ~halts (TM_from_str "1RB1LA_1RC0LB_0RD---_1RE1LF_0RF1RF_1LD1RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 7 320 2 2 3 0). Time Qed.


Lemma nonhalt63616: ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RF_1LE---_1LB0LE_1RA0RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 320 2 3 4 0). Time Qed.

Lemma nonhalt63698: ~halts (TM_from_str "1RB1LC_1RC1RC_1RD1LE_0LA0RA_1LF0LA_---1RC") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 7 320 2 2 3 0). Time Qed.


Lemma nonhalt64276: ~halts (TM_from_str "1RB0RA_1RC0RA_1LD1RE_---1LC_0LF0LE_1RF0RB") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 320 2 1 3 0). Time Qed.

Lemma nonhalt64316: ~halts (TM_from_str "1RB0RB_1LC---_0LD0LC_1RD0RE_1LB1RF_0RA1LD") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 320 2 1 3 0). Time Qed.


Lemma nonhalt64319: ~halts (TM_from_str "1RB---_0RC0RB_1LC0LD_1RA1LE_0LF1RC_1LA0LA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 320 2 1 3 0). Time Qed.

Lemma nonhalt64335: ~halts (TM_from_str "1RB1RE_0RC0RB_1LC0LD_1RA0LE_1RC0LF_0LA---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 320 2 1 3 0). Time Qed.

Lemma nonhalt64338: ~halts (TM_from_str "1RB1RD_1LC0RF_0RD0LC_0LB0LE_1RE0RA_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 320 2 1 3 0). Time Qed.

Lemma nonhalt64364: ~halts (TM_from_str "1RB---_0RC0RB_1LC0LD_1RA1LE_0LA1RF_1LA0LF") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 320 2 1 3 0). Time Qed.

Lemma nonhalt64590: ~halts (TM_from_str "1RB0LA_1RC---_1RD0RF_1LE0RC_1RA0LD_1RE1RF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 3 0). Time Qed.

Lemma nonhalt64713: ~halts (TM_from_str "1RB1LF_0RC0RB_0RD1LA_1LE1LF_0LE0RA_1LC---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 3 320 2 3 8 0). Time Qed.


Lemma nonhalt64864: ~halts (TM_from_str "1RB0RA_1LC---_0LD0LC_1RD0RE_1LB1RF_0RB1LA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 320 2 1 3 0). Time Qed.


Lemma nonhalt65243: ~halts (TM_from_str "1RB0LB_0RC0RD_1LA1LE_0LC1RB_1LC0RF_---1RE") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 320 2 2 6 0). Time Qed.


Lemma nonhalt65288: ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RC_1LA---_1LC0LF_0LC1RB") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 320 2 2 6 0). Time Qed.



Lemma nonhalt65438: ~halts (TM_from_str "1RB1RA_1LC1LF_---0LD_1RE0LE_0RA0LB_0RC1LF") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 320 2 2 6 0). Time Qed.




Lemma nonhalt65532: ~halts (TM_from_str "1RB---_1LC0RF_0RE1LD_0LE1LD_1RA0LE_1RE0RC") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 320 2 2 6 0). Time Qed.

Lemma nonhalt65535: ~halts (TM_from_str "1RB0RE_1RC0LB_1RD---_1LE0RA_0RB1LF_0LB1LF") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 320 2 2 6 0). Time Qed.


Lemma nonhalt65621: ~halts (TM_from_str "1RB0LE_0LC0RA_1LA0RD_1RC1LB_1LC1LF_1LC---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 320 2 2 6 0). Time Qed.

Lemma nonhalt65626: ~halts (TM_from_str "1RB0LE_0LC0RA_1LA0RD_1RC1LB_1LC1LF_1LD---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 320 2 2 6 0). Time Qed.

Lemma nonhalt65627: ~halts (TM_from_str "1RB0LE_0LC0RA_1LA0RD_1RC1LB_1LC1LF_0LD---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 320 2 2 6 0). Time Qed.


Lemma nonhalt65644: ~halts (TM_from_str "1RB1RF_1RC0RF_1RD---_1LE0RC_0LE1LA_0RF0RD") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 320 2 2 6 0). Time Qed.

Lemma nonhalt65662: ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RC_1RC0LE_0RA1LE_---0RB") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 320 2 2 6 0). Time Qed.

Lemma nonhalt65911: ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_1LE0LB_1RA0LD_1RA0LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 3 3 0). Time Qed.

Lemma nonhalt66279: ~halts (TM_from_str "1RB0RC_1RC1RA_1LD0LA_0RB0LE_---1LF_0LC0LF") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 24 320 2 1 3 0). Time Qed.

Lemma nonhalt66285: ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RF_1RE0LE_1RA1LA_0RE---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 24 320 2 1 3 0). Time Qed.

Lemma nonhalt66368: ~halts (TM_from_str "1RB1RD_1LC0RE_1LE1LD_1LB0RA_1RD1LF_0LB---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 16 320 2 1 6 0). Time Qed.

Lemma nonhalt67228: ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LD_0RB1RE_0LF---_1LC0LF") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 14 320 2 2 2 0). Time Qed.

Lemma nonhalt67302: ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_0LE0RA_1RA1LF_0LC---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 2 16 0). Time Qed.

Lemma nonhalt67368: ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1RE1LF_1LF0LB_1LD0LE") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 320 2 2 4 0). Time Qed.



Lemma nonhalt67466: ~halts (TM_from_str "1RB0RC_0RC---_1LC0LD_0LE0LD_0RA0RF_1RF1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 1 320 2 3 4 0). Time Qed.

Lemma nonhalt67530: ~halts (TM_from_str "1RB1LC_1LC0LD_1LA0LB_1LF0RE_1RD1RE_---0LA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 320 2 2 4 0). Time Qed.



Lemma nonhalt67915: ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RB_1LE0RE_1LA0LF_1LD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 3 320 2 1 6 0). Time Qed.


Lemma nonhalt67949: ~halts (TM_from_str "1RB0RA_1LB0LC_1RA1LD_1RF1LE_0LF---_0RF1LC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 1 320 2 3 4 0). Time Qed.

Lemma nonhalt67955: ~halts (TM_from_str "1RB1LA_0RC0LE_1LB1RD_1RE1RC_0LA1RF_0RD---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 1 320 2 2 8 0). Time Qed.


Lemma nonhalt67996: ~halts (TM_from_str "1RB0RA_1LC0LE_0RD0LD_1LB1RA_---1LF_1LF0LC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 1 320 2 3 4 0). Time Qed.



Lemma nonhalt68038: ~halts (TM_from_str "1RB0LE_1LB1LC_1LA0LD_1RE1LB_1RF---_1RC0RF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 1 320 2 3 4 0). Time Qed.


Lemma nonhalt68167: ~halts (TM_from_str "1RB0LC_1LA1RB_1RD0LE_1RE---_1LC1LF_1RF0RA") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 1 320 2 3 8 0). Time Qed.


Lemma nonhalt68242: ~halts (TM_from_str "1RB0LE_1RC1LE_0RD0RC_1LD0LA_1RD0LF_0LB---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 10 320 2 1 3 0). Time Qed.

Lemma nonhalt68267: ~halts (TM_from_str "1RB1RE_0RC0RC_1LC1LD_1RA0LD_---0RF_0RB0RD") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 24 320 2 1 3 0). Time Qed.

Lemma nonhalt68503: ~halts (TM_from_str "1RB0RA_0LC1LC_1RA1LD_0LC0LE_0RC1LF_1LB---") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 23 320 2 1 4 0). Time Qed.




Lemma nonhalt68558: ~halts (TM_from_str "1RB0LE_1RC1RB_0LD1RA_0LA1LD_0LF0RB_---1LE") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 320 2 2 4 0). Time Qed.



Lemma nonhalt68685: ~halts (TM_from_str "1RB1RA_1RC0LF_1RD0LC_1RE---_1RF0RA_1LB0RE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 3 0). Time Qed.


Lemma nonhalt68803: ~halts (TM_from_str "1RB1RA_0LC1RD_0LD1LC_1RA0LE_0LF0RA_---1LE") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 320 2 2 4 0). Time Qed.

Lemma nonhalt68822: ~halts (TM_from_str "1RB0RC_1LA0RA_1RA1LD_0LE---_1LB0LF_1LE0LC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 12 0). Time Qed.




Lemma nonhalt68918: ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_0LE0LA_0RA1LA_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 6 0). Time Qed.


Lemma nonhalt69012: ~halts (TM_from_str "1RB1LE_1RC---_0RD0RC_1LD0LA_0LB1RF_1LB0LF") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 320 2 1 3 0). Time Qed.


Lemma nonhalt69057: ~halts (TM_from_str "1RB0RA_1LC1LF_0LD1LB_1LE1LA_1LA0LB_---1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 3 0). Time Qed.


Lemma nonhalt69068: ~halts (TM_from_str "1RB---_1LC0LB_1LD1RC_1LF0RE_0RA1RD_0RC0LF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 6 320 2 3 4 0). Time Qed.


Lemma nonhalt69171: ~halts (TM_from_str "1RB0RA_1LC1LB_0LD0LB_0LE0LF_0LF---_1RF1RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 320 2 1 3 0). Time Qed.

Lemma nonhalt69184: ~halts (TM_from_str "1RB0LE_1RC1RA_0RD0RC_1LD0LA_0LF1LB_1LA---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 320 2 1 3 0). Time Qed.

Lemma nonhalt69199: ~halts (TM_from_str "1RB0LA_0RC0RB_1LC0LD_1RA1LE_1LF1RC_1LD---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 320 2 1 3 0). Time Qed.

Lemma nonhalt69205: ~halts (TM_from_str "1RB0LF_1RC---_1RD0RE_1LE0LD_0RA1LC_1RF1RE") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 320 2 1 3 0). Time Qed.

Lemma nonhalt69222: ~halts (TM_from_str "1RB1RD_1LC0LF_0RA0LB_1RE0RF_---0RF_1LB0RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 6 320 2 1 3 0). Time Qed.

Lemma nonhalt69231: ~halts (TM_from_str "1RB0RC_1LC0LB_0RD1LA_1RF0LE_1RE1RC_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 320 2 1 3 0). Time Qed.

Lemma nonhalt69233: ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0RD_1LE---_0RA1LF_0LE1LF") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 320 2 2 4 0). Time Qed.

Lemma nonhalt69255: ~halts (TM_from_str "1RB0RF_1LC0RA_1RD0LB_1RE0LD_1RA---_1RC1RF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 3 0). Time Qed.

Lemma nonhalt69278: ~halts (TM_from_str "1RB1RD_0RC0RB_1LC0LD_1RA0LE_0LF1LA_1LD---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 320 2 1 3 0). Time Qed.

Lemma nonhalt69301: ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1RE0LC_1RA0LE_1RD1RF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 3 0). Time Qed.


Lemma nonhalt69327: ~halts (TM_from_str "1RB1RC_1RC0RD_1LD0LC_1RF1RE_---1LC_0RA1RD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 3 0). Time Qed.

Lemma nonhalt69349: ~halts (TM_from_str "1RB0LA_0LC1LF_1LE0RD_1LB0RC_1LF---_1RC1LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 3 0). Time Qed.




Lemma nonhalt69637: ~halts (TM_from_str "1RB1RD_1RC---_0LA0RC_1LE0LE_0LF1LD_1LB1LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 3 0). Time Qed.

Lemma nonhalt69644: ~halts (TM_from_str "1RB1RA_1LC0RD_1LF0LD_1LE1RB_0RA0LC_---0LB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 3 0). Time Qed.

Lemma nonhalt69692: ~halts (TM_from_str "1RB0LA_1RC1LF_0RD0RC_1LE0LA_1LD0LB_---1RD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 3 0). Time Qed.

Lemma nonhalt69707: ~halts (TM_from_str "1RB0LE_1RC0LF_1RD1LB_1LA0RA_0LA1LA_---1LC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 3 320 2 1 4 0). Time Qed.



Lemma nonhalt69802: ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 9 320 2 3 3 0). Time Qed.

Lemma nonhalt69818: ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0LB_1LA0LA_1RE0LF_---0RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 4 320 2 2 3 0). Time Qed.


Lemma nonhalt69858: ~halts (TM_from_str "1RB1RF_1RC0RD_0LD0RE_0LE1LD_0RA1LC_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 12 320 2 2 6 0). Time Qed.

Lemma nonhalt69859: ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RB_1LA0RB_0LD---_1LF0LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 6 320 2 2 6 0). Time Qed.


Lemma nonhalt69900: ~halts (TM_from_str "1RB0RF_1LC0LB_0LD0LB_1RE0RD_0RA0RD_0RC---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 24 320 2 1 3 0). Time Qed.


Lemma nonhalt70245: ~halts (TM_from_str "1RB0RE_1LC0RE_1RE0LD_0LB---_0RA0RF_1LF0LC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 6 320 2 2 6 0). Time Qed.

Lemma nonhalt70347: ~halts (TM_from_str "1RB1RE_1LC0LA_1LE0LD_0RB1LD_1RA0LF_---0RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 6 320 2 2 6 0). Time Qed.



Lemma nonhalt70448: ~halts (TM_from_str "1RB1LD_1RC0RE_0LD---_1RE1LA_1RF0LD_0RA0RD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 6 320 2 2 6 0). Time Qed.


Lemma nonhalt70940: ~halts (TM_from_str "1RB1RC_1LB1RA_1RD0RB_1RE0LD_1LF---_0LA1LF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 3 320 2 1 4 0). Time Qed.








Lemma nonhalt71179: ~halts (TM_from_str "1RB1LA_1RC0LD_1RD0RA_1LE1LB_1RF0LA_---0RE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 2 4 0). Time Qed.



Lemma nonhalt71363: ~halts (TM_from_str "1RB0RB_1LC0RF_---0LD_1LE0LE_1RE0LF_1RA1RF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 6 320 2 3 4 0). Time Qed.

Lemma nonhalt71453: ~halts (TM_from_str "1RB0LE_1RC1RA_0RD1RF_1LE0RE_0LA0LC_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 6 320 2 1 3 0). Time Qed.



Lemma nonhalt71486: ~halts (TM_from_str "1RB0LB_0RC0RE_1LD0RB_1LE1LC_0LA1LF_0LD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 3 320 2 2 4 0). Time Qed.

Lemma nonhalt71498: ~halts (TM_from_str "1RB0RD_1RC1LC_1RD0RE_1LE1LD_1RF0LD_---0RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 6 320 2 1 3 0). Time Qed.

Lemma nonhalt71537: ~halts (TM_from_str "1RB1RF_0RC1RA_1RD1RE_1RE0RA_1LA0LE_---1LE") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 16 320 2 2 1 0). Time Qed.

Lemma nonhalt71553: ~halts (TM_from_str "1RB1LF_1LC0RE_1RE1LD_0LB0LE_1LA0RC_1LE---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 6 320 2 1 3 0). Time Qed.

Lemma nonhalt71561: ~halts (TM_from_str "1RB1RF_1LC0RA_1LA0RD_1LB1LE_0LD---_0RB0LF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 6 320 2 1 3 0). Time Qed.

Lemma nonhalt71574: ~halts (TM_from_str "1RB0RF_0LC1RE_1RF1LD_0RD0LE_1LC0RA_---1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 6 320 2 1 3 0). Time Qed.

Lemma nonhalt71705: ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LB_1LA0RE_1RC1RB_1LD---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 24 320 2 1 3 0). Time Qed.



Lemma nonhalt71826: ~halts (TM_from_str "1RB0RC_1LC1LB_1RF0RD_1LE1RD_0RE0LB_---1RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 320 2 3 6 0). Time Qed.

Lemma nonhalt71898: ~halts (TM_from_str "1RB0RF_1LC0RA_0LE1LD_0LB---_1LA0LC_0RA0RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 12 320 2 3 8 0). Time Qed.



Lemma nonhalt72032: ~halts (TM_from_str "1RB1RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 6 320 2 1 3 0). Time Qed.

Lemma nonhalt72080: ~halts (TM_from_str "1RB---_0RC0RE_1RD0RB_1LE0LD_0RF1LD_1RA0LF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 3 320 2 2 8 0). Time Qed.


Lemma nonhalt72165: ~halts (TM_from_str "1RB0LC_0RC0LA_1RD0LA_1RE---_0LE1RF_1LB0RF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 2 4 0). Time Qed.



Lemma nonhalt72252: ~halts (TM_from_str "1RB0LC_1LA0RD_1RA1LE_0RE1RF_0LC0LA_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 6 0). Time Qed.

Lemma nonhalt72326: ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0RD_0RC0RB_1LB1LF_1RD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 2 4 0). Time Qed.


Lemma nonhalt72338: ~halts (TM_from_str "1RB0RE_1LC0RF_1RC0LD_0LC1RE_0RA1RE_---0LB") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 320 2 1 4 0). Time Qed.

Lemma nonhalt72375: ~halts (TM_from_str "1RB0RA_1LB0RC_1LE1LD_0LC1RB_1RA1LF_---0LB") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 24 320 2 1 3 0). Time Qed.


Lemma nonhalt72462: ~halts (TM_from_str "1RB0RF_1LC0LC_0LD0LB_1RE0RD_0RA0RD_0RC---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 24 320 2 1 3 0). Time Qed.

Lemma nonhalt72463: ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LC_---1LE_1LA1LF_0RF0LB") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 24 320 2 1 3 0). Time Qed.

Lemma nonhalt72475: ~halts (TM_from_str "1RB0RD_0LC0RE_1LA1LD_1LC0LA_---1RF_0RA0RF") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 24 320 2 1 3 0). Time Qed.

Lemma nonhalt72491: ~halts (TM_from_str "1RB1LB_0RC1LC_1RD1RE_1LB0LD_0RF0RB_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 22 320 2 1 4 0). Time Qed.



Lemma nonhalt72566: ~halts (TM_from_str "1RB0LB_1RC1LB_1LA1RD_0RC1RE_0RF1LA_---0RC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 6 0). Time Qed.

Lemma nonhalt72603: ~halts (TM_from_str "1RB1RC_1LC1RF_1RE0LD_1LC0LC_0RA1RE_0RD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 24 320 2 2 8 0). Time Qed.

Lemma nonhalt72614: ~halts (TM_from_str "1RB1RE_1LC0LC_0LA1LD_1RE1LE_0LF0RA_---1LC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 22 320 2 2 6 0). Time Qed.

Lemma nonhalt72624: ~halts (TM_from_str "1RB0LD_1RC0RE_1LD---_1LA1LD_1RF1RA_1LB0RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 12 320 2 1 6 0). Time Qed.

Lemma nonhalt72697: ~halts (TM_from_str "1RB0RD_1RC0RF_1LD0RB_0LE0LC_1LA0LD_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 3 0). Time Qed.



Lemma nonhalt72818: ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RE_1LC0RB_---1LD_0LE0LD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 8 0). Time Qed.

Lemma nonhalt72827: ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_1RE---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 9 320 2 1 4 0). Time Qed.



Lemma nonhalt72925: ~halts (TM_from_str "1RB1LD_0RC0RE_1LD0RB_1LE1LC_0LA1LF_0LD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 3 320 2 2 4 0). Time Qed.


Lemma nonhalt72997: ~halts (TM_from_str "1RB1LC_1LC0RB_1RE0LD_1LA1LD_0RF1RC_1LD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 15 320 2 1 1 0). Time Qed.

Lemma nonhalt73003: ~halts (TM_from_str "1RB0LE_1RC1RA_0RD1RF_1LE1RB_0LA0LC_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 3 320 2 2 4 0). Time Qed.


Lemma nonhalt73020: ~halts (TM_from_str "1RB0RD_1RC1RE_0LD1LC_1LE1LD_1RF0LC_---0RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 12 0). Time Qed.

Lemma nonhalt73058: ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LA_1RF0LE_1RA1LE_---0RD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 2 4 0). Time Qed.

Lemma nonhalt73064: ~halts (TM_from_str "1RB1LC_0LC0RF_0LE0LD_1LE---_1LA1LF_0RB0RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 15 320 2 1 1 0). Time Qed.




Lemma nonhalt73093: ~halts (TM_from_str "1RB1RF_1LC0RA_0LE0LD_0LB---_1RF1LD_0RA1LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 6 0). Time Qed.

Lemma nonhalt73142: ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LB_1LE0LC_1RA0RC_0RE---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 10 320 2 3 4 0). Time Qed.

Lemma nonhalt73146: ~halts (TM_from_str "1RB1RA_1LC1RD_1RD0LC_1LE0RA_0LF1LD_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 15 320 2 1 1 0). Time Qed.


Lemma nonhalt73188: ~halts (TM_from_str "1RB1LB_1LC0RF_1LF0LD_1RE0LA_0RF---_1RA0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 17 320 2 3 12 0). Time Qed.


Lemma nonhalt73208: ~halts (TM_from_str "1RB---_0RC1RF_1LD1RA_0LE0RC_1RA0LD_0RD0LC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 15 320 2 1 1 0). Time Qed.

Lemma nonhalt73241: ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RA_1LE0RC_1LA0LE_1LC---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 6 0). Time Qed.

Lemma nonhalt73249: ~halts (TM_from_str "1RB0RF_1RC0LB_0RD0LB_1LD1RE_0RA1LC_---0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 15 320 2 1 1 0). Time Qed.


Lemma nonhalt73271: ~halts (TM_from_str "1RB0LE_1RC---_0RD1RF_1LE1RB_0LA0RD_0RE0LD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 15 320 2 1 1 0). Time Qed.



Lemma nonhalt73391: ~halts (TM_from_str "1RB0RF_1RC0LB_0RD1RE_1LD1RE_0RA1LB_---0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 15 320 2 1 1 0). Time Qed.



Lemma nonhalt73405: ~halts (TM_from_str "1RB---_0RC0RB_1LC1LD_1LE1RE_0LF0LE_1LA1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 14 320 2 1 3 0). Time Qed.


Lemma nonhalt73458: ~halts (TM_from_str "1RB0LE_1LC0RE_1LD0LB_0LE1RA_1LF0RA_1RD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 6 0). Time Qed.

Lemma nonhalt73501: ~halts (TM_from_str "1RB1LD_1LC0RA_0LF0RD_0RB0LE_1LB---_1LA0LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 15 320 2 3 2 0). Time Qed.


Lemma nonhalt73552: ~halts (TM_from_str "1RB0RA_1LC1RA_0LE1LD_1LB0LC_1LA0LF_---0LC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 6 0). Time Qed.

Lemma nonhalt73581: ~halts (TM_from_str "1RB0LE_1LC1RF_---0LD_1RE0RA_1LA1LB_1RD0RD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 6 0). Time Qed.


Lemma nonhalt73606: ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1RF_1LB1RE_---0RC_0RA1LB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 15 320 2 1 1 0). Time Qed.




Lemma nonhalt73696: ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1LE_0LA0LC_0RD0RE_0LE---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 5 320 2 2 16 0). Time Qed.



Lemma nonhalt73719: ~halts (TM_from_str "1RB---_0RC1LB_0RD1RC_1LE0RE_0LF1RF_1RA0LC") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 1 320 2 3 6 0). Time Qed.

Lemma nonhalt73726: ~halts (TM_from_str "1RB1LC_0LC0RF_1LE0LD_0LE1LD_1LF---_0RB1LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 4 0). Time Qed.

Lemma nonhalt73735: ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE0LB_1RD---_0RB1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 24 320 2 1 4 0). Time Qed.


Lemma nonhalt73856: ~halts (TM_from_str "1RB0LA_0RC1RD_1LC1LA_---0RE_0LA1RF_1RA0RE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 10 320 2 2 6 0). Time Qed.

Lemma nonhalt73884: ~halts (TM_from_str "1RB0LA_0RC0RE_0LD1RE_1LA0RB_1RD0RF_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 3 0). Time Qed.

Lemma nonhalt73887: ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1LA_1LD0LE_1LA0LF_0LE---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 320 2 1 4 0). Time Qed.


Lemma nonhalt73896: ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RC_1LD0LE_1LA0RF_0LB---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 14 320 2 1 3 0). Time Qed.

Lemma nonhalt73901: ~halts (TM_from_str "1RB---_1RC1RB_1LD1RE_1RE0LD_1LF0RB_0LA1LE") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 10 320 2 1 2 0). Time Qed.

Lemma nonhalt73902: ~halts (TM_from_str "1RB0RE_1LC0LD_0LE1LA_---1LB_1RF0RC_1RA1RE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 4 0). Time Qed.

Lemma nonhalt73930: ~halts (TM_from_str "1RB1RE_1RC0RE_1LD0LF_0LE1LB_1RA0RD_---1LC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 4 0). Time Qed.




Lemma nonhalt74174: ~halts (TM_from_str "1RB0RA_1RC1LA_1RD---_1LE1RE_1RA0LF_1LD0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 3 4 0). Time Qed.


Lemma nonhalt74248: ~halts (TM_from_str "1RB1RA_1LC1RF_1RD1LD_1RA1LE_---1LF_0RB0LC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 2 4 0). Time Qed.


Lemma nonhalt74262: ~halts (TM_from_str "1RB0RC_0LC0RE_1LD1LC_1RE0LF_---0RA_1RF0LC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 12 320 2 1 1 0). Time Qed.

Lemma nonhalt74277: ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0RF_1LE0RB_0LE1LA_0LD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 12 320 2 1 1 0). Time Qed.

Lemma nonhalt74310: ~halts (TM_from_str "1RB---_0LC1LF_1RD1LB_1RE0RD_0RA0RC_1LC0LF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 18 320 2 1 8 0). Time Qed.

Lemma nonhalt74316: ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RF_1LE1LD_1LA1LC_---0RB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 1 0). Time Qed.



Lemma nonhalt74350: ~halts (TM_from_str "1RB0LF_0RC0RF_1LD0LE_0LC---_1LA1LB_0RB0RB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 6 0). Time Qed.





Lemma nonhalt74408: ~halts (TM_from_str "1RB0LB_1LA0LC_1LE1RD_0RC0RD_1LB1LF_0LE---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 3 0). Time Qed.

Lemma nonhalt74443: ~halts (TM_from_str "1RB0LD_1RC0LB_1RD0LE_0RE0LC_1LF0RE_1LA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 12 320 2 1 1 0). Time Qed.

Lemma nonhalt74474: ~halts (TM_from_str "1RB1RD_1LC0RD_1RE0RA_1RC0LF_1LF---_1LD1LF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 14 320 2 2 4 0). Time Qed.

Lemma nonhalt74478: ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LB_1LE0LC_1RB1RA_---1LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 1 2 0). Time Qed.



Lemma nonhalt74532: ~halts (TM_from_str "1RB0RD_1RC1RA_1LD0RF_---0LE_1LA1LF_1RC0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 1 0). Time Qed.

Lemma nonhalt74546: ~halts (TM_from_str "1RB---_0RC0LC_1LD1RE_1RE1LE_1RF0LD_0RB1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 2 4 0). Time Qed.

Lemma nonhalt74567: ~halts (TM_from_str "1RB1LD_0RC0LB_1RD---_1RE0LF_1LA0RA_0LD0RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 3 4 0). Time Qed.




Lemma nonhalt74625: ~halts (TM_from_str "1RB0RF_1LC1RD_1LA1LC_---1RE_0RA1RE_0RA0LB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 2 3 0). Time Qed.

Lemma nonhalt74626: ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1LA_0LA0LE_0RA1LF_1LC---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 1 8 0). Time Qed.

Lemma nonhalt74628: ~halts (TM_from_str "1RB1LD_1RC0LA_1RD0RB_0LE1LA_1RB1LF_---0LB") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 320 2 2 12 0). Time Qed.

Lemma nonhalt74670: ~halts (TM_from_str "1RB1RF_0RC1RA_1RD1RE_1RE0RA_0LA0LE_1LE---") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 16 320 2 2 1 0). Time Qed.

Lemma nonhalt74724: ~halts (TM_from_str "1RB1RA_1LC0RF_---0LD_1LE0LA_1RF1LB_0RA1RF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 6 0). Time Qed.

Lemma nonhalt74747: ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1RF_0RE0LE_1LA1RB_1RD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 2 4 0). Time Qed.

Lemma nonhalt74769: ~halts (TM_from_str "1RB---_1RC0RF_0RD0LF_1LE1RB_1LC1LA_0RB0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 24 320 2 3 4 0). Time Qed.

Lemma nonhalt74774: ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LD_0RE0LE_1LC0RF_0LC---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 1 320 2 2 12 0). Time Qed.

Lemma nonhalt74776: ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RE_1LB1RF_0LA1LB_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 12 320 2 2 4 0). Time Qed.


Lemma nonhalt74789: ~halts (TM_from_str "1RB1LE_0RC0RB_1LC0LD_1RA0LE_1RC0LF_0LA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 3 0). Time Qed.

Lemma nonhalt74792: ~halts (TM_from_str "1RB0RA_0RC1RF_1LC1RD_1RA1LE_1RB0LE_---0RB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 3 0). Time Qed.

Lemma nonhalt74831: ~halts (TM_from_str "1RB1RA_1LC0RF_0LD1LB_1RE0LE_0RA1LE_---0RD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 3 320 2 1 6 0). Time Qed.

Lemma nonhalt74833: ~halts (TM_from_str "1RB1LE_0RC0LD_1RD1RE_1LB0LD_1RA0RF_---0RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 16 320 2 2 6 0). Time Qed.

Lemma nonhalt74842: ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1RA_1LB0RE_---1LC_0RD0RC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 1 1 0). Time Qed.




Lemma nonhalt74972: ~halts (TM_from_str "1RB0LA_0LC1RF_---0LD_1LE0RF_1LA0LB_0RA0RE") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 16 320 2 3 12 0). Time Qed.



Lemma nonhalt74999: ~halts (TM_from_str "1RB1LD_1LC0RF_0RA0LB_1LE---_1RB1LF_0LA0RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 2 320 2 1 12 0). Time Qed.


Lemma nonhalt75021: ~halts (TM_from_str "1RB0RA_1LC1LA_1RE1LD_0LB0LD_1RF1RC_1LA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 3 0). Time Qed.

Lemma nonhalt75028: ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RA_0LE1RD_---0LF_1LB1RB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 2 4 0). Time Qed.

Lemma nonhalt75034: ~halts (TM_from_str "1RB1RF_1RC1LB_1RD0RA_0LE0LB_---1LD_0RC0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 24 320 2 3 12 0). Time Qed.



Lemma nonhalt75092: ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RA_1LC0RC_0LA0LE_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 3 0). Time Qed.





Lemma nonhalt75144: ~halts (TM_from_str "1RB0RC_1LA0RA_1RE1LD_0LC0LD_1RA1RF_0RE---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 3 0). Time Qed.

Lemma nonhalt75154: ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RA_0LE0LC_0LA1LE_0LD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 8 0). Time Qed.

Lemma nonhalt75163: ~halts (TM_from_str "1RB0RA_0LC0RD_1RD1LC_0RE1LB_---1RF_1RA0RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 17 320 2 2 2 0). Time Qed.



Lemma nonhalt75178: ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1LC1RE_0RC0RF_0RD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 3 0). Time Qed.



Lemma nonhalt75189: ~halts (TM_from_str "1RB0RF_1LC0LB_0RD1LB_1RE0LD_1RF---_0RA0RC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 3 320 2 2 8 0). Time Qed.

Lemma nonhalt75203: ~halts (TM_from_str "1RB0RA_1RC1RF_1RD1LE_1LC---_1LA0LC_1RE1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 24 320 2 1 4 0). Time Qed.

Lemma nonhalt75210: ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0LE_1RA0LC_1RD0RB_0RE---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 24 320 2 1 4 0). Time Qed.


Lemma nonhalt75237: ~halts (TM_from_str "1RB0RB_0RC0RA_1RD0RF_1LE0LD_1RC0LD_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 18 320 2 3 2 0). Time Qed.


Lemma nonhalt75262: ~halts (TM_from_str "1RB0RF_0RC1RC_0RD1LA_1LD1RE_1RA0LE_---0RC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 3 0). Time Qed.

Lemma nonhalt75276: ~halts (TM_from_str "1RB0LA_0RC0RB_1RD1RB_0LE1RA_---1LF_1LD1RD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 14 320 2 2 6 0). Time Qed.


Lemma nonhalt75282: ~halts (TM_from_str "1RB0RA_0RC---_1RD0LF_0LD1RE_1LF1RA_1RB0LC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 2 4 0). Time Qed.

Lemma nonhalt75283: ~halts (TM_from_str "1RB0LC_1RC0RB_1LA0LD_1LE0RA_0LB1LF_0RD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 1 4 0). Time Qed.



Lemma nonhalt75296: ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LD_0RE0LF_1RA1RE_---1LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 3 4 0). Time Qed.

Lemma nonhalt75300: ~halts (TM_from_str "1RB1LF_0RC0RA_1LD0LC_0LE0LC_1LA0LF_0LB---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 24 320 2 1 4 0). Time Qed.

Lemma nonhalt75306: ~halts (TM_from_str "1RB0LF_1LC0RF_1LD0LC_0LE0LD_1RE0RA_0RC---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 14 320 2 1 3 0). Time Qed.

Lemma nonhalt75309: ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RC_1LC0LE_0LB0LA_---1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 1 1 0). Time Qed.

Lemma nonhalt75311: ~halts (TM_from_str "1RB0RB_1LC0RF_---0LD_0LE0LE_1RE0LF_1RA1RF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 6 320 2 1 4 0). Time Qed.

Lemma nonhalt75313: ~halts (TM_from_str "1RB0LC_1RC1RA_1LD1LE_---1LC_0LF0RB_1LA1RC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 6 320 2 1 4 0). Time Qed.


Lemma nonhalt75330: ~halts (TM_from_str "1RB0LD_1LC0RE_1RA1LD_1RB1LA_0RF1RC_---1RB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 9 320 2 1 12 0). Time Qed.

Lemma nonhalt75335: ~halts (TM_from_str "1RB0RB_1LC0RA_1LD0LB_0LE1LF_1RE1RC_0LB---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 12 320 2 2 4 0). Time Qed.

Lemma nonhalt75336: ~halts (TM_from_str "1RB0LA_1LC1RE_1LA0RD_---1LB_1RA0RF_0RC0RB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 1 1 0). Time Qed.

Lemma nonhalt75338: ~halts (TM_from_str "1RB1RF_1RC0RD_1LB0RB_1RA1LE_0LD0LE_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 24 320 2 1 4 0). Time Qed.

Lemma nonhalt75342: ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LA_1LF1RF_0RA0LB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 6 320 2 1 4 0). Time Qed.




Lemma nonhalt75349: ~halts (TM_from_str "1RB0RD_1LC1LE_1RF0LD_1RE1LD_1RA0LB_---0RC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 2 4 0). Time Qed.

Lemma nonhalt75357: ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RC_1LA0RF_0LA0LE_---0RB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 24 320 2 2 2 0). Time Qed.

Lemma nonhalt75359: ~halts (TM_from_str "1RB---_1RC0LE_1LD0RD_1RF0LE_0LC0LE_0LF0RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 24 320 2 1 4 0). Time Qed.


Lemma nonhalt75368: ~halts (TM_from_str "1RB0LF_0RC1RA_1LD0RD_0LE1RD_1LA1LE_---0LC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 3 320 2 1 6 0). Time Qed.

Lemma nonhalt75374: ~halts (TM_from_str "1RB0LE_1LC1LE_1RE0LD_0LB---_1LB0RF_0RA1RE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 16 320 2 1 4 0). Time Qed.

Lemma nonhalt75380: ~halts (TM_from_str "1RB0LB_1LC1LD_1LE0RD_0RC1RC_1LA0LF_1LB---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 3 0). Time Qed.



Lemma nonhalt75394: ~halts (TM_from_str "1RB0LB_1LC0RD_1LE0RD_0RC1RC_1LA0LF_1LB---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 3 0). Time Qed.


Lemma nonhalt75400: ~halts (TM_from_str "1RB0LE_1LC0RB_1RA1LD_1LB0LF_---1RC_0LA0LC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 1 1 0). Time Qed.

Lemma nonhalt75401: ~halts (TM_from_str "1RB0LD_0RC0RA_0RD1RC_1LE0RF_1LA0LE_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 12 0). Time Qed.

Lemma nonhalt75402: ~halts (TM_from_str "1RB1RE_1LC1RF_0LD1LB_1RE---_1LA0LE_0RA0RF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 3 0). Time Qed.


Lemma nonhalt75412: ~halts (TM_from_str "1RB1LC_1RC0RC_1RD0LC_1LA1RE_---0RF_0RB1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 1 4 0). Time Qed.


Lemma nonhalt75430: ~halts (TM_from_str "1RB---_1RC0LB_0RD0RF_0LE1RF_1LB0RC_1RE0RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 3 0). Time Qed.

Lemma nonhalt75440: ~halts (TM_from_str "1RB0RC_1RC0RA_0LD1LC_1RA1LE_0LF0LC_---0RD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 3 0). Time Qed.

Lemma nonhalt75443: ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1LD_1RA0LC_---1RD_0RE0RD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 3 0). Time Qed.

Lemma nonhalt75452: ~halts (TM_from_str "1RB0RB_0LC0RA_0RF1LD_0LE1LB_0LB0LF_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 3 3 0). Time Qed.

Lemma nonhalt75455: ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0RF_1LE---_0LB0LA_1RA1RD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 2 4 0). Time Qed.


Lemma nonhalt75469: ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_1RF0LE_1RD0LD_1LD0RB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 3 8 0). Time Qed.



Lemma nonhalt75512: ~halts (TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RE1RB_0LF1RC_---1LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 23 320 2 2 2 0). Time Qed.



Lemma nonhalt75543: ~halts (TM_from_str "1RB---_1LC0RC_1RD0LD_0LE1RF_1LC1LD_0RD0RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 1 320 2 2 12 0). Time Qed.


Lemma nonhalt75547: ~halts (TM_from_str "1RB0LE_1RC0RC_1RD---_1LA1RE_1LF0RF_0RD0LD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 16 320 2 1 4 0). Time Qed.

Lemma nonhalt75552: ~halts (TM_from_str "1RB0RF_1RC0LB_0RD1RE_1LD1LB_---1LF_0LB1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 10 320 2 2 6 0). Time Qed.

Lemma nonhalt75553: ~halts (TM_from_str "1RB1RF_1LC1LF_1LD1LC_0LE0LD_1RA0RA_---1RE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 3 320 2 1 6 0). Time Qed.



Lemma nonhalt75591: ~halts (TM_from_str "1RB1LC_1LA---_1LD0LA_1RE0RD_1RA1RF_1RC1RD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 16 320 2 3 6 0). Time Qed.

Lemma nonhalt75603: ~halts (TM_from_str "1RB0LB_1LA0RC_0RD0RF_1LE0RB_1LE0RA_---1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 5 320 2 1 4 0). Time Qed.

Lemma nonhalt75615: ~halts (TM_from_str "1RB1RC_1LC1RE_0RA0LD_1LE0LD_1RF0LB_---1RC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 18 320 2 3 3 0). Time Qed.

Lemma nonhalt75643: ~halts (TM_from_str "1RB0LB_0RC1LB_1RD1RC_1LE0RF_0LA1LD_---0RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 3 320 2 1 6 0). Time Qed.





Lemma nonhalt75663: ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RD_0LE1RC_1LC0RA_---0RB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 6 0). Time Qed.

Lemma nonhalt75665: ~halts (TM_from_str "1RB0RA_1LC0RC_1RA0LD_1LE0LF_1RE0LB_1LC---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 6 0). Time Qed.

Lemma nonhalt75667: ~halts (TM_from_str "1RB0RF_1LB0RC_1RD0LD_1LE0RA_1LC0LE_1RD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 6 0). Time Qed.

Lemma nonhalt75670: ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1LA0LB_1RF1RA_---1RD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 6 0). Time Qed.



Lemma nonhalt75679: ~halts (TM_from_str "1RB1RF_1LC1RD_1RA0LD_0LE1RB_1LB0RC_---0RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 6 0). Time Qed.



Lemma nonhalt75698: ~halts (TM_from_str "1RB0RD_1LC0RB_0LD0LB_1RE1RB_1RF1RA_---1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 22 320 2 2 6 0). Time Qed.

Lemma nonhalt75699: ~halts (TM_from_str "1RB0RD_0LC0RA_1LD0LC_1RA0LE_1LC0RF_1RE---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 6 0). Time Qed.

Lemma nonhalt75700: ~halts (TM_from_str "1RB---_1LC0RA_1LD0LC_1RE0LB_1RF0RD_0LC0RE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 6 0). Time Qed.

Lemma nonhalt75722: ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_0LE0LB_1LF---_0RB1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 24 320 2 1 4 0). Time Qed.

