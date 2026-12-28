From BusyCoq Require Import CTL62.

Ltac solve_cert := Nsolve_cert.
































































































































































































































































































































































































































































Lemma nonhalt76697: ~halts (TM_from_str "1RB0RB_1LC0RA_1LA0LD_1LE---_0LF1RF_0LB0LF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 3 320 3 1 6 0). Time Qed.

Lemma nonhalt76698: ~halts (TM_from_str "1RB1LA_0LC0RD_1LA1RC_1RF0RE_1LE1LB_---0RB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 2 12 0). Time Qed.


Lemma nonhalt76704: ~halts (TM_from_str "1RB0RF_1LC1RF_0LD0LB_1RE0RD_0RA0RD_0RC---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 24 320 3 1 8 0). Time Qed.


Lemma nonhalt76713: ~halts (TM_from_str "1RB1RA_1LC0RF_0LB1LD_0LE0LD_1LA---_0RB0RD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 2 4 0). Time Qed.


Lemma nonhalt76719: ~halts (TM_from_str "1RB---_1RC0LF_1RD0LF_1RE0RA_1LF0RB_0LB1LC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 2 8 0). Time Qed.


Lemma nonhalt76722: ~halts (TM_from_str "1RB0RC_1LC0LD_0RD0LD_0LB1RE_0RF---_0RA0RD") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 24 320 3 2 8 0). Time Qed.

Lemma nonhalt76727: ~halts (TM_from_str "1RB0RA_1LC0RC_1RA1LD_0LC1LE_1LC0LF_1LA---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 8 320 3 1 8 0). Time Qed.

Lemma nonhalt76732: ~halts (TM_from_str "1RB0RD_1RC0LF_0LD0RA_1RC0LE_1LB1LE_---1LD") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 15 320 3 2 16 0). Time Qed.

Lemma nonhalt76733: ~halts (TM_from_str "1RB---_1RC0RC_0LD0RB_0RA1LE_0LF1LC_0LC0LA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 2 4 0). Time Qed.

Lemma nonhalt76741: ~halts (TM_from_str "1RB---_0LC1RF_1LE0RD_0RB1RC_1RD0LE_0RC0RA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 2 4 0). Time Qed.

Lemma nonhalt76743: ~halts (TM_from_str "1RB0LF_1LC1RB_---1LD_1LA1RE_0RF0RD_0LD0LB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 1 4 0). Time Qed.

Lemma nonhalt76744: ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RE_0LE1LA_1RA0LD_1RE---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 2 12 0). Time Qed.

Lemma nonhalt76745: ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_0LB0LF_0RA1LB_0LE---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 2 12 0). Time Qed.

Lemma nonhalt76749: ~halts (TM_from_str "1RB---_1RC0RD_1LD1RE_0LF0LC_0LE0RA_0RB0RE") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 2 12 0). Time Qed.

Lemma nonhalt76752: ~halts (TM_from_str "1RB---_1LC0RB_1LD0LD_0RE1LE_1LA0LF_1RF1RB") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 3 320 3 2 16 0). Time Qed.


Lemma nonhalt76754: ~halts (TM_from_str "1RB0LA_1RC1RD_0RD1RF_1LE0RF_1LA---_0LF1RA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 22 320 3 2 4 0). Time Qed.

Lemma nonhalt76756: ~halts (TM_from_str "1RB1RC_1LC0RA_1RD0LB_---0RE_1LE0RF_0LE1LB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 1 8 0). Time Qed.

Lemma nonhalt76757: ~halts (TM_from_str "1RB0LE_0LC1RF_1LA0RD_1RC0RB_0RB0LC_1RE---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 1 8 0). Time Qed.

Lemma nonhalt76758: ~halts (TM_from_str "1RB0LF_1LC0RE_0RA1LD_1LE---_0LC0RA_1LA0LC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 1 8 0). Time Qed.

Lemma nonhalt76760: ~halts (TM_from_str "1RB1RA_1LC0RA_1LF1LD_1RE0RF_---1RA_1RD0LC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 1 8 0). Time Qed.

Lemma nonhalt76764: ~halts (TM_from_str "1RB1LC_0LA0RC_1RD1LE_---1RA_0RF1LB_0LA0RE") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 21 320 3 2 6 0). Time Qed.

Lemma nonhalt76767: ~halts (TM_from_str "1RB1LD_1LC0RF_1LE0RA_0LC---_1LA1LB_1RC1RB") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 15 320 3 2 16 0). Time Qed.

Lemma nonhalt76768: ~halts (TM_from_str "1RB1LC_1LA0RC_1RD1LE_---0RE_0RA0LF_1RA0LA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 14 320 3 2 8 0). Time Qed.

Lemma nonhalt76769: ~halts (TM_from_str "1RB0LE_1LC0RA_0RD1LB_1LA1RD_1LF0RA_---0LD") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 14 320 3 2 16 0). Time Qed.

Lemma nonhalt76770: ~halts (TM_from_str "1RB0LB_1LC0RF_1LE0LD_0LB0LF_1RF---_1RA1LD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 10 320 3 1 4 0). Time Qed.

Lemma nonhalt76774: ~halts (TM_from_str "1RB0RE_1RC1RF_0LD1LF_---1LE_1RF0LE_1RA0LC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 1 8 0). Time Qed.



Lemma nonhalt76778: ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RB_0LE1RA_0LC1LD_---1LC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 2 16 0). Time Qed.



Lemma nonhalt76781: ~halts (TM_from_str "1RB1LC_1LC1RF_1LC0LD_1LE0LD_1LA---_0RA0RF") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 6 320 3 2 3 0). Time Qed.


Lemma nonhalt76783: ~halts (TM_from_str "1RB1RC_1LC1RF_1RE0LD_1LE1LC_1RA0LB_0RE---") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 15 320 3 2 16 0). Time Qed.

Lemma nonhalt76785: ~halts (TM_from_str "1RB1LA_1LC0RE_1RD0LB_0LA1RC_1RF0LB_---0RA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 14 320 3 2 16 0). Time Qed.

Lemma nonhalt76786: ~halts (TM_from_str "1RB1LA_1RC0RF_1LD1RF_---1LE_1LC0LA_1RE0RE") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 18 320 3 1 16 0). Time Qed.

Lemma nonhalt76787: ~halts (TM_from_str "1RB0RD_1LC1LE_1LD1LB_1RA1LD_1LF0RF_---0LB") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 15 320 3 2 16 0). Time Qed.

Lemma nonhalt76793: ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_1LE1RF_0RA1RD_---0LC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 2 12 0). Time Qed.

Lemma nonhalt76794: ~halts (TM_from_str "1RB1RC_0LA0LF_1RD---_0RE0LE_1RF0RA_1LB0LF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 10 320 3 1 4 0). Time Qed.

Lemma nonhalt76795: ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RA_1RC1RE_0LA0RF_0LC---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 2 12 0). Time Qed.

Lemma nonhalt76797: ~halts (TM_from_str "1RB0LA_1RC0LE_1RD0RA_1RE1RB_0LF1LB_---1LA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 18 320 3 1 16 0). Time Qed.

Lemma nonhalt76799: ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RA_0RA1LF_0LC---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 1 4 0). Time Qed.

Lemma nonhalt76800: ~halts (TM_from_str "1RB1RE_0LC0RC_1LE0RD_1LB---_1RA0RF_1RE0LD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 4 320 3 1 16 0). Time Qed.






Lemma nonhalt76809: ~halts (TM_from_str "1RB1LE_0LC1LF_1LD0RC_1RE0LB_---1RC_1LA1LD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 1 8 0). Time Qed.

Lemma nonhalt76810: ~halts (TM_from_str "1RB0LE_1RC0LE_1RD0RF_1LE0RA_0LA1LB_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 1 8 0). Time Qed.


Lemma nonhalt76812: ~halts (TM_from_str "1RB0RF_0RC---_1LD1RF_1LE0RE_1RA0LC_0RE0RC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 10 320 3 1 4 0). Time Qed.

Lemma nonhalt76814: ~halts (TM_from_str "1RB1RE_0LC0RA_0LD1LC_1LA1LE_1RF0LB_---1RB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 21 320 3 2 6 0). Time Qed.

Lemma nonhalt76815: ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RE_1LF0LE_1LA0LC_0LB---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 18 320 3 1 16 0). Time Qed.


Lemma nonhalt76818: ~halts (TM_from_str "1RB0RB_1LC0RF_1RC0LD_0LC1RE_0RA---_1RE1LA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 21 320 3 2 6 0). Time Qed.


Lemma nonhalt76822: ~halts (TM_from_str "1RB1LF_0LC1LA_1LE0RD_1RC1RA_1LD0LB_---0RD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 2 12 0). Time Qed.





Lemma nonhalt76831: ~halts (TM_from_str "1RB---_0RC0LC_1RD0RF_1LE0LD_0LF0LD_1RE1RA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 21 320 3 2 4 0). Time Qed.

Lemma nonhalt76834: ~halts (TM_from_str "1RB1LD_1LC1RA_1LE1RD_---0RB_0LA0LF_1LC0LE") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 21 320 3 2 4 0). Time Qed.

Lemma nonhalt76835: ~halts (TM_from_str "1RB0RD_1LC0LB_0LD0LB_1RC1RE_1RF---_0RA0LA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 10 320 3 1 4 0). Time Qed.



Lemma nonhalt76839: ~halts (TM_from_str "1RB0LB_1LC0RE_0LA1LD_1LA1LE_0RB0LF_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 2 12 0). Time Qed.



Lemma nonhalt76869: ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_0RC0RF_0LB1RC_0RE---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 2 12 0). Time Qed.

Lemma nonhalt76870: ~halts (TM_from_str "1RB0LE_1LC0LF_1LD1LB_0RA0LA_1RD---_1LB0RE") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 4 320 3 1 16 0). Time Qed.

Lemma nonhalt76871: ~halts (TM_from_str "1RB0LF_0RC1LD_0RD1RC_1LE0LF_1LB---_1RA0LA") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 21 320 3 1 16 0). Time Qed.

Lemma nonhalt76872: ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RC_1LA0LC_0RD---_0RC1RB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 4 320 3 1 16 0). Time Qed.



Lemma nonhalt76875: ~halts (TM_from_str "1RB1LE_1RC0RE_1RD---_1LA0LD_0RB0LF_1RA1RC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 10 320 3 1 4 0). Time Qed.

Lemma nonhalt76876: ~halts (TM_from_str "1RB0LA_1LC---_1LF0LD_1RD0RE_0RC0RF_1LB1RA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 2 320 3 2 6 0). Time Qed.

Lemma nonhalt76877: ~halts (TM_from_str "1RB0LC_1RC---_1LD1LE_1LF0LC_0LA0RE_0LE0LB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 2 320 3 2 6 0). Time Qed.



Lemma nonhalt76880: ~halts (TM_from_str "1RB1RD_1RC0RA_0RD0RF_0RE0LD_1LF0RA_1LA---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 2 320 3 2 6 0). Time Qed.

Lemma nonhalt76881: ~halts (TM_from_str "1RB0LC_1RC1LE_1LA1LD_0LA0RD_---1LF_0LD0LB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 2 320 3 2 6 0). Time Qed.


Lemma nonhalt76883: ~halts (TM_from_str "1RB0RF_0RC0RE_0RD0LC_1LE0RF_1LF---_1RA1RC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 2 320 3 2 6 0). Time Qed.

Lemma nonhalt76884: ~halts (TM_from_str "1RB0LA_1LB0LC_1RC0RD_0RB0RE_1LE1RF_---0LA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 2 320 3 2 6 0). Time Qed.

Lemma nonhalt76885: ~halts (TM_from_str "1RB1RD_1LC0LC_0RA0LB_1RE1RF_1RA0RD_0LE---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 2 320 3 2 6 0). Time Qed.

Lemma nonhalt76886: ~halts (TM_from_str "1RB0RB_0LC0RA_1LA1LD_1LE1LF_1LC0LD_0RE---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 2 320 3 2 6 0). Time Qed.


Lemma nonhalt76888: ~halts (TM_from_str "1RB0LA_1LB0LC_1RD0RE_1RC---_0RB0RF_1LF1RA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 2 320 3 2 6 0). Time Qed.

Lemma nonhalt76889: ~halts (TM_from_str "1RB0RE_1RC1RE_1LD0LD_0RB0LC_1RA1RF_0LA---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 2 320 3 2 6 0). Time Qed.

Lemma nonhalt76890: ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1RD_---1RE_0RF0RC_0RB0LF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 2 320 3 2 6 0). Time Qed.




Lemma nonhalt76895: ~halts (TM_from_str "1RB1LE_1RC0RD_1RD0RA_1LD1RA_0LF1LA_---0LA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 1 6 0). Time Qed.

Lemma nonhalt76896: ~halts (TM_from_str "1RB---_1LC1LD_1LF0RD_0RF1RE_1RC1RB_1LA0LB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 1 6 0). Time Qed.





Lemma nonhalt76901: ~halts (TM_from_str "1RB0LD_1RC1RF_1LD---_1LE1LD_0RB1LA_1RA0RE") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 1 6 0). Time Qed.

Lemma nonhalt76902: ~halts (TM_from_str "1RB0RC_0RC1RF_1LD1RA_0LE0LF_---1LF_0LA0LC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 1 6 0). Time Qed.


Lemma nonhalt76905: ~halts (TM_from_str "1RB1LE_1LB0RC_0RF1RD_0RB1LA_0LF---_1LA0LC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 1 6 0). Time Qed.

Lemma nonhalt76906: ~halts (TM_from_str "1RB0RC_0RC0LC_1LD1RE_1LB0LF_0RA1RC_---1LC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 1 6 0). Time Qed.




Lemma nonhalt76913: ~halts (TM_from_str "1RB1LF_1RC0RE_1RD0RA_1LE0LA_---1RA_0LD1LA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 1 6 0). Time Qed.

Lemma nonhalt76914: ~halts (TM_from_str "1RB1LC_0RC0LC_1LD1RE_1LB0LA_0RF1RC_---0RC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 1 6 0). Time Qed.

Lemma nonhalt76916: ~halts (TM_from_str "1RB---_0RC1RF_1LD1RA_0LE0LF_0RA1LF_0LD0LC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 1 6 0). Time Qed.


Lemma nonhalt76919: ~halts (TM_from_str "1RB0RA_1RC0LB_1RD---_0RE1RF_1LE0LB_1RF1RA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 5 320 3 2 3 0). Time Qed.

Lemma nonhalt76920: ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LC_1LD1LE_0LF---_1LB0LE") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 5 320 3 2 3 0). Time Qed.

Lemma nonhalt76921: ~halts (TM_from_str "1RB---_0RC1RE_1LC0LD_1RA0LD_1RE1RF_1RD0RF") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 5 320 3 2 3 0). Time Qed.

Lemma nonhalt76922: ~halts (TM_from_str "1RB1RA_1LC1RD_1LA0LC_1RD1RE_0RF---_1RC0RE") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 5 320 3 2 3 0). Time Qed.

Lemma nonhalt76923: ~halts (TM_from_str "1RB1RF_0RC0RB_1LD1LE_1RD0LC_1RF1LC_---0RA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 4 320 3 1 16 0). Time Qed.

Lemma nonhalt76924: ~halts (TM_from_str "1RB0LA_1LC1RE_0LD1LB_1LA---_0RF0RE_1LF0LA") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 5 320 3 2 3 0). Time Qed.

Lemma nonhalt76925: ~halts (TM_from_str "1RB0LD_1RC0RE_1LD---_1LF1RE_0RA0RD_1LA0RA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 10 320 3 1 4 0). Time Qed.


Lemma nonhalt76928: ~halts (TM_from_str "1RB1LC_1RC0LA_1RD1RE_1LB0RE_0RB0LF_---0LB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 2 12 0). Time Qed.


Lemma nonhalt76931: ~halts (TM_from_str "1RB0RD_1LC0RA_1LA0LB_1RE0LF_1RA0LA_0LD---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 15 320 3 1 3 0). Time Qed.

Lemma nonhalt76932: ~halts (TM_from_str "1RB0LB_1RC1RD_1RD1LB_1LE0RA_---0LF_0LE0LA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 2 8 0). Time Qed.

Lemma nonhalt76933: ~halts (TM_from_str "1RB0LA_1RC1RE_1LD0LE_---1LA_1LC1RF_0RE0RB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 2 8 0). Time Qed.


Lemma nonhalt76935: ~halts (TM_from_str "1RB0RF_1RC0RE_0RD0RB_1LE0RA_0LA0LE_0LD---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 8 320 3 1 6 0). Time Qed.

Lemma nonhalt76936: ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0LF_1LE0LB_0LA0LD_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 8 320 3 1 6 0). Time Qed.

Lemma nonhalt76937: ~halts (TM_from_str "1RB0RD_0RC0RA_1LD0RE_0LE0LD_1RA0RF_0LC---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 8 320 3 1 6 0). Time Qed.



Lemma nonhalt76940: ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1RD_0LB1LE_---0LB_1RC0RC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 8 320 3 1 6 0). Time Qed.

Lemma nonhalt76941: ~halts (TM_from_str "1RB0LD_1LC1RA_0RD1LA_1RE1LE_1RF0LC_---0RC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 8 320 3 1 6 0). Time Qed.

Lemma nonhalt76943: ~halts (TM_from_str "1RB0RE_1RC0RA_0LC1LD_1RE0LB_1LC0RF_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 18 320 3 1 4 0). Time Qed.

Lemma nonhalt76944: ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1LF_1RE0LA_1RB1LE_---0RB") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 5 320 3 1 4 0). Time Qed.




Lemma nonhalt76948: ~halts (TM_from_str "1RB0RD_1LC1LE_0RF0LD_1RE1LD_1RA0LB_---1RC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 20 320 3 2 6 0). Time Qed.

Lemma nonhalt76949: ~halts (TM_from_str "1RB0LC_0LC1RF_1LE0LD_1LC0RE_1RD0RA_0RD---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 22 320 3 2 4 0). Time Qed.

Lemma nonhalt76950: ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0RF_1LA1LC_---1RA_1RD0RD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 1 4 0). Time Qed.

Lemma nonhalt76951: ~halts (TM_from_str "1RB0RA_0RC0RE_1LD---_0LE1LF_1RA1LD_1LE0LF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 2 16 0). Time Qed.

Lemma nonhalt76952: ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_0LC0LD_1RF0RA_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 14 320 3 1 8 0). Time Qed.

Lemma nonhalt76953: ~halts (TM_from_str "1RB---_0LC0RE_1LA1LD_1LB0LB_1LD1RF_1LC1RE") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 10 320 3 2 6 0). Time Qed.

Lemma nonhalt76955: ~halts (TM_from_str "1RB1RD_1LC1RE_0RF1RA_1LE0RC_---1LF_1RD0LF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 1 8 0). Time Qed.

Lemma nonhalt76956: ~halts (TM_from_str "1RB0LE_1LC0RF_1LA0RD_1RC1LE_0LB---_1RC0RC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 8 320 3 1 6 0). Time Qed.



Lemma nonhalt76959: ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0RF_1LE---_1RA0LE_0LF1RE") c0.
Proof. solve_cert (RWL_mod 1001 300000 300000 22 320 3 1 4 0). Time Qed.

Lemma nonhalt76960: ~halts (TM_from_str "1RB1LD_1RC1LE_0RD0RF_1LA1RE_---0LA_1RB0RC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 21 320 3 2 4 0). Time Qed.



Lemma nonhalt76963: ~halts (TM_from_str "1RB---_0RC0RB_0RD1LD_1LE1LA_0LF0LE_1LC1RB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 10 320 3 2 6 0). Time Qed.


Lemma nonhalt76965: ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LA_0RB0RF_0RA---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 5 320 3 2 4 0). Time Qed.

Lemma nonhalt76966: ~halts (TM_from_str "1RB0LB_1LC0RF_0LD1LC_1RE0LC_1RA---_0RC0RD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 2 12 0). Time Qed.


Lemma nonhalt76968: ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LD_0RB1RB_0LC0LF_0LB---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 5 320 3 2 4 0). Time Qed.

Lemma nonhalt76969: ~halts (TM_from_str "1RB0RE_1LC0LA_1RA0LD_0LC0LB_1RC0RF_1RE---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 2 12 0). Time Qed.


Lemma nonhalt76971: ~halts (TM_from_str "1RB1LE_0RC0RA_1LD0RF_1RA---_1RE0LF_0LE0RD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 1 4 0). Time Qed.

Lemma nonhalt76972: ~halts (TM_from_str "1RB---_1RC0LC_1LD0RF_0LE1LD_1RA0LD_0RD0RE") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 2 12 0). Time Qed.


Lemma nonhalt76974: ~halts (TM_from_str "1RB0RD_1LC0RE_1RA0LD_0LC1LC_0RA0RF_0RC---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 5 320 3 2 4 0). Time Qed.

Lemma nonhalt76975: ~halts (TM_from_str "1RB0RD_1LC0RA_1LA0LB_1RE0LC_0LC1RF_0RB---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 1 4 0). Time Qed.

Lemma nonhalt76976: ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RE_0RA1LC_0RF0LD_1RC---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 1 4 0). Time Qed.

Lemma nonhalt76977: ~halts (TM_from_str "1RB1RA_1LC0RB_0LD1LD_0LE1LF_0RA1LB_1LE---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 21 320 3 2 4 0). Time Qed.

Lemma nonhalt76978: ~halts (TM_from_str "1RB---_1RC0RA_1RD0LF_1RE0RB_1LC0LD_0LC0LE") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 2 12 0). Time Qed.


Lemma nonhalt76980: ~halts (TM_from_str "1RB---_1RC1LE_0RD0RB_1LA0RF_1RE0LF_0LE0RA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 2 12 0). Time Qed.

Lemma nonhalt76981: ~halts (TM_from_str "1RB0LA_0RC1LD_0RD1RC_1LE0LF_1LB---_1RA0LA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 18 320 3 1 16 0). Time Qed.

Lemma nonhalt76982: ~halts (TM_from_str "1RB0LD_0LC1RA_1LF0RD_0LE0RB_1LA---_0LA1LC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 1 4 0). Time Qed.

Lemma nonhalt76983: ~halts (TM_from_str "1RB1RE_0RC0RB_1RD1LF_0LA1RA_1LF---_0LD0LF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 1 4 0). Time Qed.

Lemma nonhalt76984: ~halts (TM_from_str "1RB1LE_1LC0RB_1LD1LD_0RA0LC_1LF---_0LD1LA") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 1 4 0). Time Qed.

Lemma nonhalt76985: ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RA_1LB0LC_0LB0LD_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 6 320 3 2 12 0). Time Qed.

Lemma nonhalt76986: ~halts (TM_from_str "1RB1RB_0LC0RA_1LF1RD_1RE---_0RB1RC_1RA0LF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 1 4 0). Time Qed.

Lemma nonhalt76987: ~halts (TM_from_str "1RB0LE_1LC1RA_1RF1LD_1LA0LA_1LF0RA_---0LB") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 1 4 0). Time Qed.


Lemma nonhalt76991: ~halts (TM_from_str "1RB0LE_1RC---_1LD0RC_1LF1LA_0RE1LC_0LA1LE") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 1 4 0). Time Qed.


Lemma nonhalt76994: ~halts (TM_from_str "1RB0LF_1LC0RF_---0LD_1LE1LA_0RA0LB_1RA1RE") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 20 320 3 2 6 0). Time Qed.



Lemma nonhalt76997: ~halts (TM_from_str "1RB0RE_1RC---_0LD1RA_0LA1LD_1LF0RF_1LC0RF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 16 320 3 1 4 0). Time Qed.

Lemma nonhalt76998: ~halts (TM_from_str "1RB0LA_1RC0RB_0RD1RA_1LE1RB_0LF1LC_---1LE") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 20 320 3 2 6 0). Time Qed.


Lemma nonhalt77000: ~halts (TM_from_str "1RB0RC_0RC0LE_1RD1RA_1LB1LC_1LF0LE_---1LD") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 20 320 3 2 6 0). Time Qed.


Lemma nonhalt77002: ~halts (TM_from_str "1RB0LA_0RC0LE_0LD1RE_1LA0RE_1RD0RF_1RA---") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 24 320 3 1 3 0). Time Qed.

Lemma nonhalt77004: ~halts (TM_from_str "1RB0LC_1RC1RB_0LD0RB_---1LE_1LA0LF_0LB1LF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 8 320 3 1 3 0). Time Qed.

Lemma nonhalt77007: ~halts (TM_from_str "1RB0LD_0RC1RC_1LA0RF_---0LE_1LF0RC_0LA1LF") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 2 320 3 1 8 0). Time Qed.

Lemma nonhalt77012: ~halts (TM_from_str "1RB0LB_1LC0LB_1RD0LB_0RA1RE_0RF---_0RD1RC") c0.
Proof. solve_cert (RWL_mod 1001 1000000 1000000 12 320 3 1 16 0). Time Qed.


Lemma nonhalt77024: ~halts (TM_from_str "1RB0LD_0LC1RE_1LC1LD_1LA0LA_---0RF_0RB0RF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 320 1 3 4 0). Time Qed.


Lemma nonhalt77034: ~halts (TM_from_str "1RB0LA_0LC1RE_1LC1LD_1LA0LA_---0RF_0RB0RF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 320 1 3 4 0). Time Qed.



Lemma nonhalt77063: ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RE_1RE---_0LF1RA_0RA1LF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 4 320 1 6 3 0). Time Qed.

Lemma nonhalt77068: ~halts (TM_from_str "1RB0LD_1LC0RC_1LE0RD_1LA0RB_0LF---_1LD0RB") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 4 320 1 6 3 0). Time Qed.

Lemma nonhalt77072: ~halts (TM_from_str "1RB1LE_0RC1RA_1RD---_1LA0RD_0LF0LE_1RF0RD") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 320 1 5 4 0). Time Qed.




Lemma nonhalt77076: ~halts (TM_from_str "1RB---_0RC0RB_0LD1LF_1LD1LE_0LF1RF_1LA0LF") c0.
Proof. solve_cert (RWL_mod 1001 100000 100000 2 320 1 5 4 0). Time Qed.























































































































































