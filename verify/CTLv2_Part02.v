From BusyCoq Require Import CTL62.




















Lemma nonhalt23: ~halts (TM_from_str "1RB1RA_1LC0RE_1LD1LB_0RA0LE_1LD0LF_0LB---") c0.
Proof. solve_cert (CPS_LRU 1000000001 400000 400000 4 3200 2 6 0 0). Time Qed.



Lemma nonhalt26: ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LB_0LF0RD_1RD---") c0.
Proof. solve_cert (CPS_LRU 100000001 400000 400000 20 3200 2 6 0 0). Time Qed.







Lemma nonhalt35: ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0RF_1RE1LE_1RF0LD_---1RA") c0.
Proof. solve_cert (CPS_LRU 10000001 1600000 1600000 8 3200 1 3 0 0). Time Qed.



Lemma nonhalt38: ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1RC1LC_---1RA_1RC0RA") c0.
Proof. solve_cert (CPS_LRU 10000001 1600000 1600000 4 3200 1 3 0 0). Time Qed.

Lemma nonhalt40: ~halts (TM_from_str "1RB1LD_1LC0RB_1RD0LB_1LE0RC_1RD1LF_1LA---") c0.
Proof. solve_cert (CPS_LRU 10000001 1600000 1600000 4 3200 1 3 0 0). Time Qed.

Lemma nonhalt42: ~halts (TM_from_str "1RB1RE_1RC---_1LD0RC_1LE1LD_1RF0LE_0RC1RA") c0.
Proof. solve_cert (CPS_LRU 10000001 1600000 1600000 6 3200 1 3 0 0). Time Qed.

Lemma nonhalt44: ~halts (TM_from_str "1RB0LE_0LC1RD_1RD1LA_1LE0RB_---1LF_1LC1LF") c0.
Proof. solve_cert (CPS_LRU 10000001 1600000 1600000 8 3200 1 3 0 0). Time Qed.



Lemma nonhalt48: ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LC_1LA1RB_1LA0LE_0RB---") c0.
Proof. solve_cert (CPS_LRU 10000001 1600000 1600000 6 3200 1 3 0 0). Time Qed.




Lemma nonhalt54: ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LC_1LC1RB_1RD1LF_---0LC") c0.
Proof. solve_cert (RWL_mod 1000001 400000 400000 4 3200 2 1 4 0). Time Qed.


Lemma nonhalt56: ~halts (TM_from_str "1RB0RA_1LC0LC_1RD0LB_0RF1RE_0RD0RE_1RA---") c0.
Proof. solve_cert (RWL_mod 1000001 400000 400000 4 3200 2 1 4 0). Time Qed.

Lemma nonhalt57: ~halts (TM_from_str "1RB0RA_1LC0LC_1RD0LB_0RF1RE_0RD0LB_1RA---") c0.
Proof. solve_cert (RWL_mod 1000001 400000 400000 4 3200 2 1 4 0). Time Qed.

Lemma nonhalt58: ~halts (TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1RB") c0.
Proof. solve_cert (RWL_mod 1000001 400000 400000 5 3200 2 1 4 0). Time Qed.

Lemma nonhalt59: ~halts (TM_from_str "1RB0RA_1LC0LC_1RD0LB_0RF1RE_0RD1RC_1RA---") c0.
Proof. solve_cert (RWL_mod 1000001 400000 400000 4 3200 2 1 4 0). Time Qed.

Lemma nonhalt60: ~halts (TM_from_str "1RB0RA_1LC0LC_1RD0LB_0RF1RE_0RD1LA_1RA---") c0.
Proof. solve_cert (RWL_mod 1000001 400000 400000 4 3200 2 1 4 0). Time Qed.


Lemma nonhalt62: ~halts (TM_from_str "1RB0RB_1LC0RE_1LF0LD_1RA0LB_1LD1RB_---1LD") c0.
Proof. solve_cert (RWL_mod 1000001 400000 400000 4 3200 2 1 4 0). Time Qed.

Lemma nonhalt63: ~halts (TM_from_str "1RB0RD_1LC0LC_1RD0LB_1RF1RE_0RC---_0RA1RD") c0.
Proof. solve_cert (RWL_mod 1000001 400000 400000 4 3200 2 1 4 0). Time Qed.

Lemma nonhalt64: ~halts (TM_from_str "1RB1LE_0RC1LC_1RD1RF_1LA0RB_1RC0LE_---1RE") c0.
Proof. solve_cert (RWL_mod 1000001 400000 400000 3 3200 2 1 4 0). Time Qed.

Lemma nonhalt65: ~halts (TM_from_str "1RB0RF_1LC1LD_---0LD_1RA0LE_1LB1RE_0RD1RF") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 4 3200 2 2 12 0). Time Qed.

Lemma nonhalt66: ~halts (TM_from_str "1RB1LD_1RC0LD_0LA0RE_1LF1LC_1RD0RD_1LA---") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 6 0). Time Qed.

Lemma nonhalt67: ~halts (TM_from_str "1RB0RF_1LC1LE_1RD0LB_---1RE_1LC0RA_1RC1LF") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 6 0). Time Qed.




Lemma nonhalt71: ~halts (TM_from_str "1RB---_0LC1LB_1LE0RD_1RC1RD_0LA0LF_1RA0LD") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 2 3200 2 2 6 0). Time Qed.




Lemma nonhalt75: ~halts (TM_from_str "1RB0LE_0RC0RF_1LD---_0RA1RD_1LA1LE_1LC0RE") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 2 3200 2 2 6 0). Time Qed.


Lemma nonhalt77: ~halts (TM_from_str "1RB0RC_1LC1RF_1LD1LD_1RE1LB_---1RA_0RE0LC") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 6 0). Time Qed.



Lemma nonhalt82: ~halts (TM_from_str "1RB0LA_1LC1RD_0RF1LA_---0RE_0RC0LA_0LB1RA") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 3 3200 1 3 8 0). Time Qed.

Lemma nonhalt83: ~halts (TM_from_str "1RB0RC_1RC---_1LD0RE_0LA1RA_0RD0LF_1LE0LF") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 1 3 8 0). Time Qed.


Lemma nonhalt85: ~halts (TM_from_str "1RB0LB_0LC1RE_1LF1RD_0LB0RA_0RB1RC_---1LA") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.




Lemma nonhalt89: ~halts (TM_from_str "1RB---_1RC1LF_1RD1RE_1LC0RA_0LD0LB_1LF0LE") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 4 3200 2 2 8 0). Time Qed.


Lemma nonhalt91: ~halts (TM_from_str "1RB0LD_1RC1RF_0LA1LA_1LC1RE_0RB0RA_---1RD") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.


Lemma nonhalt93: ~halts (TM_from_str "1RB0LB_1LC1RD_---1LA_0RB1RE_1LC1RF_0RE0RA") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.


Lemma nonhalt95: ~halts (TM_from_str "1RB0LE_1LC1RD_---1LA_1LC1RE_0LB1RF_0RB0RA") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.

Lemma nonhalt96: ~halts (TM_from_str "1RB1LC_1LA1RD_1RB0LE_---1RE_1LA1RF_0RB0RC") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.


Lemma nonhalt98: ~halts (TM_from_str "1RB1RC_0LA1RA_1LD1RF_---1LE_1RB0LC_0RB0RE") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.

Lemma nonhalt99: ~halts (TM_from_str "1RB0LB_1LC1RD_---1LA_0RB1RE_0LE1RF_1LC0RA") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.




Lemma nonhalt103: ~halts (TM_from_str "1RB0LB_0LC1RC_0LD1RD_1LE1RF_---1LA_0RB0RA") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.

Lemma nonhalt104: ~halts (TM_from_str "1RB0LD_0LC1RC_0RB1RD_1LE1RF_---1LA_0LB0RA") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.



Lemma nonhalt107: ~halts (TM_from_str "1RB1LE_0LC1RC_---1RD_1LA1RF_1RB0LD_0RB0RE") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.



Lemma nonhalt110: ~halts (TM_from_str "1RB0LD_0RC1RC_0LC1RD_1LE1RF_---1LA_0RB0RA") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.









Lemma nonhalt120: ~halts (TM_from_str "1RB0LB_1LC1RD_---1LA_0RB1RE_1LC1RF_1RA0RA") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.

Lemma nonhalt121: ~halts (TM_from_str "1RB1LD_1LC0RD_0RA1LA_1RF1LE_0LC0LB_---1RB") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.


Lemma nonhalt123: ~halts (TM_from_str "1RB1LD_1LC0RD_0RC1LA_1RF1LE_0LC0LB_---1RB") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.


Lemma nonhalt125: ~halts (TM_from_str "1RB0LE_1LC1RF_---1LD_1RE0LB_1LA1RA_0RE0RD") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.

Lemma nonhalt126: ~halts (TM_from_str "1RB0LB_1LC1RD_---1LA_0RB1RE_1LC1RF_1LA0RA") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.


Lemma nonhalt129: ~halts (TM_from_str "1RB0LD_1LC1RC_1LE1RD_1LF1RE_0RB0RA_---1LA") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.


Lemma nonhalt131: ~halts (TM_from_str "1RB0LD_0LC1RC_0RA1RD_1LE1RF_---1LA_0RB0LB") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.



Lemma nonhalt134: ~halts (TM_from_str "1RB0LD_0LC1RC_1LE1RD_0LB1RF_---1LA_0RB0RA") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.

Lemma nonhalt135: ~halts (TM_from_str "1RB0LD_0LB1RC_0LC1RD_1LE1RF_---1LA_0RB0RA") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.


Lemma nonhalt137: ~halts (TM_from_str "1RB0LB_0LC1RE_1LF1RD_0LE0RA_0RB1RC_---1LA") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.







Lemma nonhalt144: ~halts (TM_from_str "1RB0LF_0LC1RD_---1LA_1LE1RF_0RB0RA_1LC1RE") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 6 3200 2 2 8 0). Time Qed.


Lemma nonhalt146: ~halts (TM_from_str "1RB1LD_1RC0RD_1LD0RF_1RE0LD_0LA0RB_0RA---") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 4 3200 2 1 8 0). Time Qed.

Lemma nonhalt147: ~halts (TM_from_str "1RB0RC_1LC0RF_1RD0LC_0LE0RA_1RA1LC_0RE---") c0.
Proof. solve_cert (RWL_mod 0 1600000 1600000 4 3200 2 1 8 0). Time Qed.






















































































































































































































































































































































































