From BusyCoq Require Import Individual62.
From BusyCoq Require Import RRBA.
From BusyCoq Require Import TMAddOneSymbol.
Module BB62' := TMAddOneSymbolCtx BB62.
Module RRBA62 := RRBA BB62'.
Module BB62'spec := TMAddOneSymbol BB62.
Require Import NArith.
Require Import String.


Ltac solve_loop1''' min_b mid_d n_skip k T :=
  rewrite halts_halts';
  apply BB62'spec.from_nonhalt;
  rewrite <-RRBA62.TM.halts_halts';
  apply (RRBA62.decide_loop1_spec' _ (min_b,mid_d) n_skip k T);
  native_cast_no_check (eq_refl true).
Ltac solve_loop1'' min_b n_skip k T := solve_loop1''' min_b 8 n_skip k T.
Ltac solve_loop1' n_skip k T := solve_loop1'' 8 n_skip k T.
Ltac solve_loop1_0 T := solve_loop1' 1%nat O T.
Ltac solve_loop1 := solve_loop1_0 1000%N.

Close Scope sym.

Lemma tm20: ~halts (TM_from_str "1RB---_0RC1LD_1RD1RF_1LE1LB_0RA0LE_1RC0LD") c0.
Proof. solve_loop1. Time Qed.

Lemma tm38: ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_1RE---_1LF0RB_0RD1LA") c0.
Proof. solve_loop1. Time Qed.

Lemma tm75: ~halts (TM_from_str "1RB0RA_0LB0LC_1LD1LE_1RA1RD_0RA0LF_---1LC") c0.
Proof. solve_loop1. Time Qed.


Lemma tm142: ~halts (TM_from_str "1RB1RE_0LC0RD_1LA1LC_0LA1LD_0RF0RE_---0RB") c0.
Proof. solve_loop1. Time Qed.

Lemma tm177: ~halts (TM_from_str "1RB1RA_1LC1LE_0RA0LD_0RB1RD_0LF0LE_---0LC") c0.
Proof. solve_loop1. Time Qed.


Lemma tm191: ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0RD_1RA1RC_1LB1LF_1LE---") c0.
Proof. solve_loop1. Time Qed.

Lemma tm211: ~halts (TM_from_str "1RB0LB_0LC1RE_---1LD_0LE1LA_1RF0RA_1RB1LE") c0.
Proof. solve_loop1. Time Qed.


Lemma tm245: ~halts (TM_from_str "1RB1LB_1RC1LC_1LA0RD_---1RE_0LF1RC_0LB1LF") c0.
Proof. solve_loop1. Time Qed.

Lemma tm253: ~halts (TM_from_str "1RB---_1LC0RE_0RA1LD_1RE0LC_1RF1RD_0RA1RB") c0.
Proof. solve_loop1. Time Qed.

Lemma tm256: ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LD_1LB1LA_1RC1RF_1RE---") c0.
Proof. solve_loop1. Time Qed.


Lemma tm292: ~halts (TM_from_str "1RB1RF_1LC1LF_0RD0LC_1RE---_0RA1RF_1RA0LB") c0.
Proof. solve_loop1. Time Qed.

Lemma tm312: ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RE_1LC1LB_1RA1RF_1RE---") c0.
Proof. solve_loop1. Time Qed.


Lemma tm362: ~halts (TM_from_str "1RB0LD_0RC1RC_1RD1RA_0LE1LE_0RF1LA_---1RB") c0.
Proof. solve_loop1. Time Qed.


Lemma tm376: ~halts (TM_from_str "1RB0LB_0LC1RE_---1LD_1LE1RF_1RD1LF_0RA0RD") c0.
Proof. solve_loop1. Time Qed.


Lemma tm378: ~halts (TM_from_str "1RB0RE_0LC1LF_1RC0RD_1LB1RA_0LB1RE_---0LA") c0.
Proof. solve_loop1. Time Qed.

Lemma tm397: ~halts (TM_from_str "1RB1LC_1LA1RC_0LD0LA_1LE0RE_0RF1LB_---1RA") c0.
Proof. solve_loop1. Time Qed.




Lemma tm509: ~halts (TM_from_str "1RB1RF_1RC0LE_1RD0LE_1LB0RA_1LD1LC_1RA---") c0.
Proof. solve_loop1. Time Qed.


Lemma tm523: ~halts (TM_from_str "1RB1LC_1LA1RC_0LD0LA_1LE0RE_1RF1RA_---1LD") c0.
Proof. solve_loop1. Time Qed.

Lemma tm532: ~halts (TM_from_str "1RB1LC_0LA0RF_1LD1RB_1LE---_1LA1RA_0RB0LF") c0.
Proof. solve_loop1. Time Qed.

Lemma tm556: ~halts (TM_from_str "1RB1RD_0LC0RB_1LA1LC_0RF0RE_0LA1LE_---0RD") c0.
Proof. solve_loop1. Time Qed.

Lemma tm575: ~halts (TM_from_str "1RB1LD_0RC1RF_1LC0LA_0LA0LE_0RB1LE_---0RD") c0.
Proof. solve_loop1. Time Qed.



Lemma tm655: ~halts (TM_from_str "1RB0LD_1RC1RA_0LD1RE_0RE1LA_1LD1RF_---0RB") c0.
Proof. solve_loop1. Time Qed.

Lemma tm718: ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_0RB0RE_1LF1RA_---0LA") c0.
Proof. solve_loop1_0 2000%N. Time Qed.

Lemma tm743: ~halts (TM_from_str "1RB---_0RC0LB_0RD1LB_1LC1RE_1RD0LF_1LA1LE") c0.
Proof. solve_loop1. Time Qed.

Lemma tm786: ~halts (TM_from_str "1RB1LC_1LB1RA_0LD0RA_0RA0LE_---0LF_0RC0LC") c0.
Proof. solve_loop1. Time Qed.


Lemma tm851: ~halts (TM_from_str "1RB---_0RC1LC_1LD0RB_1LE1RF_0LA0LD_0RD0RE") c0.
Proof. solve_loop1. Time Qed.

Lemma tm862: ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0RA_1RA0LE_0RB1LD_1LE---") c0.
Proof. solve_loop1. Time Qed.

Lemma tm864: ~halts (TM_from_str "1RB0LE_1LC0RC_0RF1RD_---1LA_0LB1LE_0LA1RA") c0.
Proof. solve_loop1. Time Qed.


Lemma tm898: ~halts (TM_from_str "1RB1LF_1LC0RA_1RE1LD_1LE---_1RA0RC_0LA0LE") c0.
Proof. solve_loop1. Time Qed.

Lemma tm899: ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RF_0LA0RB_0RC1LA_1LE---") c0.
Proof. solve_loop1. Time Qed.

Lemma tm942: ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RB_0LA1RB_---1LF_0LD1LA") c0.
Proof. solve_loop1. Time Qed.


Lemma tm1008: ~halts (TM_from_str "1RB---_1LC0LF_1LE1RD_0RC0RB_1RF0LC_1LB1RA") c0.
Proof. solve_loop1. Time Qed.


Lemma tm1092: ~halts (TM_from_str "1RB1LE_1LC0RA_1RA0RD_0RF1LB_0LA0LC_---1RD") c0.
Proof. solve_loop1. Time Qed.



Lemma tm1131: ~halts (TM_from_str "1RB1LC_1LB1RA_---0LD_0RE0LE_0LF0RE_0RA0LC") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1157: ~halts (TM_from_str "1RB1RF_1LC1LB_0RD0LC_1RE---_0RA1LE_1RA0LE") c0.
Proof. solve_loop1. Time Qed.




Lemma tm1201: ~halts (TM_from_str "1RB0LB_0RC1LB_1LD0RE_1LA---_0LD1RF_0RA1RC") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1205: ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LE1LE_0RF0LB_---1RB") c0.
Proof. solve_loop1. Time Qed.


Lemma tm1228: ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LF1LE_0RF0LB_---1RB") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1248: ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RF_1LA0RB_0RC1LA_1LE---") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1263: ~halts (TM_from_str "1RB0LE_1LC1RA_0LF0LD_0RA1RD_0RB1LE_---0LC") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1273: ~halts (TM_from_str "1RB1LD_0RC1RF_1LD0LA_1LC0LE_0RB1LE_---0RD") c0.
Proof. solve_loop1. Time Qed.





Lemma tm1376: ~halts (TM_from_str "1RB1LC_1RC0RE_0LA1LD_0RB1LC_---1RF_0RD1RB") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1398: ~halts (TM_from_str "1RB0LC_1RC1RA_1LD1LA_0RE0LD_1RF---_0RB1RA") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1401: ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RB0LE_0RF0LD_0RC---") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1404: ~halts (TM_from_str "1RB1RA_1LB1LC_1LD0LF_0RE1RF_---0RD_0LC0RA") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1460: ~halts (TM_from_str "1RB0LF_0LC---_0LA1RD_0RE0LD_1LB0RD_0LB1RD") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1461: ~halts (TM_from_str "1RB0RF_1LC0RE_1RE0LD_0RA1LC_1RA1RC_1LB---") c0.
Proof. solve_loop1. Time Qed.


Lemma tm1469: ~halts (TM_from_str "1RB0LD_1RC1RA_0LD1RF_0RE1LA_1RE0RB_1LD---") c0.
Proof. solve_loop1. Time Qed.




Lemma tm1595: ~halts (TM_from_str "1RB1RA_1LC1LD_0RA0LC_0LF0LE_0RB1RE_---0LD") c0.
Proof. solve_loop1. Time Qed.



Lemma tm1620: ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_0RE---_0LE0LF_1LE1RC") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1635: ~halts (TM_from_str "1RB0LC_1LC0RE_1LD1LB_1LA1LF_0LD1RB_1RE---") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1637: ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0LA_1LC---_0RE0LF_0RB1LF") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1638: ~halts (TM_from_str "1RB0LB_0LC1LD_---1LD_1LE1RF_1RD1LF_0RA0RD") c0.
Proof. solve_loop1. Time Qed.



Lemma tm1649: ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0RB_0RE---_0LE0LF_1LE1RA") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1691: ~halts (TM_from_str "1RB0LF_0RC1LD_1LA0RB_0LC1LE_0LE1RA_---1RB") c0.
Proof. solve_loop1. Time Qed.




Lemma tm1737: ~halts (TM_from_str "1RB0LF_0LC---_0LA1RD_1LC0RE_0RD0LE_0LB1RD") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1748: ~halts (TM_from_str "1RB1LD_0RC1RF_1LC0LA_1LD0LE_0RB1LE_---0RD") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1776: ~halts (TM_from_str "1RB1LD_0RC1RF_1LC0LA_---0LE_0RB1LE_0RF0LE") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1790: ~halts (TM_from_str "1RB---_1LC0RC_0LD1RC_1RA0LE_0RA1LF_0LB1LD") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1806: ~halts (TM_from_str "1RB0RE_0LC1LD_1RA1LB_0RA1LB_---1RF_0RD1RA") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1854: ~halts (TM_from_str "1RB1RD_1RC---_0RD1LE_1RE1RA_1LF1LC_0RE0LF") c0.
Proof. solve_loop1. Time Qed.

Lemma tm1885: ~halts (TM_from_str "1RB1LF_0RC0RA_1LD---_0LE1RE_1RA0LD_0LA0LB") c0.
Proof. solve_loop1. Time Qed.



Lemma tm1888: ~halts (TM_from_str "1RB1RA_1LC1LB_0RD0LC_1RE1RA_1RF0RE_1LD---") c0.
Proof. solve_loop1'' 22 0 1 4000%N. Time Qed.

Lemma tm1892: ~halts (TM_from_str "1RB1RF_1RC1RD_1RD---_1LE0RA_0RC1LF_1RA0LE") c0.
Proof. solve_loop1'' 20 0 1 2000%N. Time Qed.

Lemma tm1893: ~halts (TM_from_str "1RB---_1LC0RE_0RA1LD_1RE0LC_1RF1RD_1RA1RB") c0.
Proof. solve_loop1'' 20 0 1 2000%N. Time Qed.

Lemma tm1894: ~halts (TM_from_str "1RB1RC_1RC---_1LD0RF_0RB1LE_1RF0LD_1RA1RE") c0.
Proof. solve_loop1'' 20 0 1 2000%N. Time Qed.

Lemma tm1899: ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF1RB_0LC---") c0.
Proof. solve_loop1_0 8000%N. Time Qed.



Lemma tm1902: ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RE_1RE---_1LF0RB_0RD1LA") c0.
Proof. solve_loop1''' 24 10 0 1 8000%N. Time Qed.

Lemma tm1903: ~halts (TM_from_str "1RB1RC_1RC0RB_0LD1RE_0LE1LD_1RF0RC_1RA---") c0.
Proof. solve_loop1'' 20 0 1 8000%N. Time Qed.
