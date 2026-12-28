From BusyCoq Require Import CTL62.

Lemma nonhalt21545: ~halts (TM_from_str "1RB1RE_0LC0LF_1LE1LD_0LB---_0RA0LD_1LA0RE") c0.
Proof. solve_cert (RWL_mod 1001 10000 10000 3 320 2 2 3 0). Time Qed.

Lemma nonhalt29796: ~halts (TM_from_str "1RB0RA_0LC0RA_1LD1LB_1LE1LC_0LF---_0RA0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.


Lemma nonhalt30353: ~halts (TM_from_str "1RB---_0RC1RD_1RD1LF_1RE0RA_1LC0LE_1RB1RE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt30552: ~halts (TM_from_str "1RB0LA_1LC---_1RD0LD_1LB0RE_0RF0RD_1LF0LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt30752: ~halts (TM_from_str "1RB0LD_0LC1RF_1LC1LD_1LE0LA_1LA---_0RB0RF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.

Lemma nonhalt30876: ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RB_0RE1LB_1LF---_1LA0LD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt30914: ~halts (TM_from_str "1RB1RF_0RC1RD_1RD1LA_1RE0RA_1LC0LE_---0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt31071: ~halts (TM_from_str "1RB0RD_1LB1LC_1LD1RE_1RA0LE_1RD1LF_---0LC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt31081: ~halts (TM_from_str "1RB---_1LC1RC_0RA1LD_0LE0LD_1RE0RF_1LA0RF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt31381: ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1LE0LC_1LF0LD_0LA1RD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt31573: ~halts (TM_from_str "1RB1RE_1LC0RD_1RD0LB_0LA1RA_0RF1LB_---1RE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt31785: ~halts (TM_from_str "1RB1RF_1RC1RE_0RD---_1RE1LA_1RF0RB_1LD0LF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt32100: ~halts (TM_from_str "1RB0LC_1LA1RD_0LB1LE_0RE---_0LA0RF_1RB1RC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt32354: ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RB_1LA0LA_---0LF_1LB1RC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.


Lemma nonhalt32388: ~halts (TM_from_str "1RB0LA_0RC0RB_0LD1LA_1LD1LE_1LF1RA_0LA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt32595: ~halts (TM_from_str "1RB0LD_1RC0LA_1LD0RE_1LB0LD_1RF---_0RB0RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt32659: ~halts (TM_from_str "1RB0RA_1RC1LA_1RD---_1LE1RE_1RA0LF_1LE0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt32851: ~halts (TM_from_str "1RB0RA_1LB1LC_0LD0LC_1RE0LF_0RD---_1RF1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt32908: ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RF_0LA---_0LA1LE_1RC1RF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt32994: ~halts (TM_from_str "1RB1LB_1LC0RD_0LD0LC_1RD1RE_1RF1LB_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt33031: ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RE_1LE---_1RC1RE_0LA1LF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.


Lemma nonhalt33204: ~halts (TM_from_str "1RB---_1LC1RC_1RE0LD_1LC0LC_1RF0RE_1RA1LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.



Lemma nonhalt33550: ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE0RF_0RD0RA_---1RD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt33553: ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1LE0LC_0LF1RC_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt33713: ~halts (TM_from_str "1RB0RF_0RC1LF_1LD---_1LE0LB_1RF0LD_1RA0RE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt34217: ~halts (TM_from_str "1RB1LE_0RC1LA_1LD0RD_0LA1LB_0LB0LF_0LD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt34239: ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1LA_1LE---_1LF0LC_1RA0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt34382: ~halts (TM_from_str "1RB0LA_1LC0RD_1LA0LB_0RE0RB_1LE1RF_---1LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt34604: ~halts (TM_from_str "1RB---_1LC1LB_0LD0LC_1RD1RE_0RA1RF_1RC0RF") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt34643: ~halts (TM_from_str "1RB1RD_0RC---_1RD1LF_1RE0RA_1LC0LE_1RA1RE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt34692: ~halts (TM_from_str "1RB---_0RC---_1RD0LF_1RE0RA_1LC0LE_1RC0LE") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.



Lemma nonhalt35190: ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_1LC---_0RF0RB_1LF0LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt35282: ~halts (TM_from_str "1RB0RA_1LC---_0RE1LD_0LE0LD_1RC0LF_1RF1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt35375: ~halts (TM_from_str "1RB0RA_1LC1RA_0RB0LD_1LE0LC_1RC1LF_---0LA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt35399: ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_---1LC") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt35558: ~halts (TM_from_str "1RB1RE_1LC1RA_0LD0LC_1RD1LA_1RF0RE_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt35775: ~halts (TM_from_str "1RB1LB_1LC---_0LD0LC_1RD1RE_1RF1LF_0RA0RD") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.

Lemma nonhalt35988: ~halts (TM_from_str "1RB---_0RC1LE_1RD0LF_1RE0RA_1LC0LE_1RC1RA") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 4 320 2 1 2 0). Time Qed.



Lemma nonhalt36289: ~halts (TM_from_str "1RB0LA_1RC1LC_1RD1LA_0LC1RE_0RF0RE_0RD---") c0.
Proof. solve_cert (RWL_mod 1001 30000 30000 2 320 2 2 3 0). Time Qed.
