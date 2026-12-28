From BusyCoq Require Import CTL62.



Lemma nonhalt44278: ~halts (TM_from_str "1RB---_0RC0RE_1LC1LD_0LE0LF_1LA0RB_1LD0LF") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 4 320 2 1 3 0). Time Qed.

Lemma nonhalt45671: ~halts (TM_from_str "1RB1LC_0LA1RA_0LD1LF_1LE0RD_1RB0LE_---1LD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt49156: ~halts (TM_from_str "1RB0RF_1LC0RF_0LD0LC_1RE1RB_1RE0RA_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 3000 3000 5 320 2 1 2 0). Time Qed.


Lemma nonhalt53008: ~halts (TM_from_str "1RB0RA_0LC1RC_1LD1LA_1LA0LE_1LF1LF_1LB---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 6 0). Time Qed.

Lemma nonhalt53036: ~halts (TM_from_str "1RB0LE_1RC0RE_0RD0RC_1LA0LA_1LF1LA_0LD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt53245: ~halts (TM_from_str "1RB---_0RC0RE_1LC1LD_0LE0LF_1LA0RB_1LB0LF") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 4 320 2 1 3 0). Time Qed.

Lemma nonhalt53451: ~halts (TM_from_str "1RB1LD_0RC0RA_1LD0RE_0LA0LD_1RF---_1RA0RE") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 4 320 2 1 3 0). Time Qed.

Lemma nonhalt53477: ~halts (TM_from_str "1RB---_0RC0RE_1LC1LD_0LE0LF_1LA0RB_1LB0LD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt53512: ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RF_0LA0LC_1LA---_0RF1RB") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 4 320 2 1 3 0). Time Qed.

Lemma nonhalt53568: ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RB_1LE1RF_1LA0LC_0RD---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 4 320 2 1 3 0). Time Qed.


Lemma nonhalt54535: ~halts (TM_from_str "1RB---_0RC0RE_1LC1LD_0LE0LF_1LA0RB_1LD0LD") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 4 320 2 1 3 0). Time Qed.

Lemma nonhalt54676: ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0RB_1LE0LC_0LA0LD_0LA---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 4 320 2 1 3 0). Time Qed.


Lemma nonhalt55441: ~halts (TM_from_str "1RB---_1RC0RA_1RD1LF_0RE0RC_1LF0RA_0LC0LF") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 4 320 2 1 3 0). Time Qed.


Lemma nonhalt55563: ~halts (TM_from_str "1RB0LA_0LC1RF_1LC1LD_1LE0LA_1LA---_0RB0RF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt55605: ~halts (TM_from_str "1RB1RF_1RC0RC_1LD0LA_0RA0LE_---1LC_1RD1RB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 20 320 2 1 3 0). Time Qed.

Lemma nonhalt55639: ~halts (TM_from_str "1RB0LE_1RC0RC_1LB1RD_1LE1LB_---1LF_0LC0LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt55711: ~halts (TM_from_str "1RB1LB_1LC1RF_0LD0LC_1RD0RE_1LA0RE_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt55712: ~halts (TM_from_str "1RB---_0RC1RF_1RD0RA_1LE1RD_0RB0LD_1RB0LC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.


Lemma nonhalt55779: ~halts (TM_from_str "1RB1LD_0RC1RC_1LA1RE_0LA0RE_0RD0LF_1RD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt55807: ~halts (TM_from_str "1RB1RF_1RC1RA_0RD0LB_1RE0RB_1LF1LA_---0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt55836: ~halts (TM_from_str "1RB1RC_1LB0RA_1LD1RB_1LE0LC_1RC1LF_1LD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt55848: ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0RD_0RB1RE_0RF0LE_0LD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.


Lemma nonhalt55953: ~halts (TM_from_str "1RB0LA_1LC1RF_1LD1LC_0LE0LD_1LA---_0RF1RB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.



Lemma nonhalt56136: ~halts (TM_from_str "1RB0LE_1LC1RA_---0RD_0RB1LE_1LD1LF_0LE1RC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.


Lemma nonhalt56196: ~halts (TM_from_str "1RB1LE_0LC1RF_---0LD_1LE0LB_1RF0LA_1LA0RF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.


Lemma nonhalt56247: ~halts (TM_from_str "1RB0LE_1RC0RE_0RD0RC_1LA0LA_1LF0RF_0LD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt56319: ~halts (TM_from_str "1RB1LC_0LB0RC_1LD0RD_1LE1RF_1RB0LE_---1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt56386: ~halts (TM_from_str "1RB1RC_1LB0RA_1LD1RB_1LE0LC_1RC1LF_0LA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.


Lemma nonhalt56560: ~halts (TM_from_str "1RB1RE_0LC1RA_1RD1LC_0RA0LB_0LF0RD_---0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt56611: ~halts (TM_from_str "1RB0RA_0RC1LD_1RD0RE_1LB0LF_---1RD_0LB0LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt56662: ~halts (TM_from_str "1RB0LB_1LC1RE_0LF0LD_1LA1RB_0RB1RB_---0LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt56701: ~halts (TM_from_str "1RB0LA_0LB0RC_1LD0RD_1LA1RE_1RF0RD_0LA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt56726: ~halts (TM_from_str "1RB---_0LC1LE_1LC1LD_1LA1RE_1RF0LE_0RB0RF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.


Lemma nonhalt56736: ~halts (TM_from_str "1RB0LF_0RC0RB_0RD1RB_1RE0LE_0LA1LE_1LD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt56819: ~halts (TM_from_str "1RB0LA_1LC1RC_1RE1LD_0LB---_0RF0RE_1LF0LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt56856: ~halts (TM_from_str "1RB1LE_1LC1RD_0LA1LA_0RB0LE_0LD0RF_1LD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt56883: ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LE_1LE1RC_0LF1LA_1RD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.



Lemma nonhalt56947: ~halts (TM_from_str "1RB1LA_0RC0LD_1RD1RE_0LA1RC_0LF0RB_---0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.


Lemma nonhalt56955: ~halts (TM_from_str "1RB0LB_1LC0RE_---0LD_1RA1LF_0LA0RF_1LA1LD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt57029: ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LF_1LE1RC_0LC1LA_---1LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.


Lemma nonhalt57128: ~halts (TM_from_str "1RB---_1LC0LB_1LF1RD_0LA1RE_1LB0RE_0RD0LD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt57136: ~halts (TM_from_str "1RB1RC_1LC0RA_0LE0RD_1LB1LD_1LA0LF_1LC---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.


Lemma nonhalt57297: ~halts (TM_from_str "1RB---_0LC0RF_1RD1LB_0RE1RE_1LC1RF_0RB0LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.


Lemma nonhalt57343: ~halts (TM_from_str "1RB0RB_1RC0LC_0LD0RF_1RE1LD_---1RA_0RE1LF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt57355: ~halts (TM_from_str "1RB1RF_0RC1RE_0RD0LA_1LE1RA_0LD1LA_---0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt57357: ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_0RB0LA_---0RF_1LB1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt57513: ~halts (TM_from_str "1RB---_1RC0RF_1LC0LD_1RE0LE_1RD1LB_1RB1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 6 320 2 2 2 0). Time Qed.

Lemma nonhalt57638: ~halts (TM_from_str "1RB0RD_0RC---_1RD1RA_1RE1LE_1LF1LC_1RB0LF") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 7 320 2 2 3 0). Time Qed.


Lemma nonhalt58260: ~halts (TM_from_str "1RB---_1RC0RB_1LD0RA_1LE0LD_0RF0LD_1LA1RE") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 4 320 2 1 4 0). Time Qed.

Lemma nonhalt58298: ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0RB_1RF0LE_1LD1LA_---1RA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 4 320 2 1 4 0). Time Qed.

Lemma nonhalt58363: ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1RD_1LB0RA_0RB0LB_0LA---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 7 320 2 2 6 0). Time Qed.

Lemma nonhalt58533: ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RF_1LA1LC_1LD0RE_---0LB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 1 4 0). Time Qed.



Lemma nonhalt59204: ~halts (TM_from_str "1RB0RA_1LC0RF_0RE0LD_1LC0LD_1LF1RC_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 4 320 2 1 4 0). Time Qed.


Lemma nonhalt59541: ~halts (TM_from_str "1RB0RE_1LC1RA_0LA0LD_1LA1RB_0RF0LC_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 5 320 2 1 4 0). Time Qed.


Lemma nonhalt59923: ~halts (TM_from_str "1RB1LD_1LC1RD_---1RB_1RE1LF_0LA0RA_1LB0LA") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 7 320 2 2 3 0). Time Qed.

Lemma nonhalt59944: ~halts (TM_from_str "1RB0RC_0LC0LB_1RE1RD_1LB---_0RF1RC_1RA1RB") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 8 320 2 2 3 0). Time Qed.
