From BusyCoq Require Import Individual62 EqvBackSymbol.
Require Import String NArith.
Local Open Scope nat_scope.

Module TM1.
Definition tm := TM_from_str "1RB0LA_1RC1RA_0RD0RB_1LE0RE_0LF---_1RB1LA".
Definition tm' := TM_from_str "1RB0LA_1RC1RA_0RD0RB_1LE0RF_0LE1LA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 14 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM1.

Module TM2.
Definition tm := TM_from_str "1LB0LC_1RC0LD_0RD0RC_1LE0RA_0LA0LF_0RE---".
Definition tm' := TM_from_str "1LB0LC_1RC0LD_0RD0RC_1LE0RA_0LA1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM2.

Module TM3.
Definition tm := TM_from_str "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RC---".
Definition tm' := TM_from_str "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM3.

Module TM4.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LC0RD_1RA---_0RF0LA_0LA1RC".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0RF_0RC0LA_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM4.

Module TM5.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0RF_0RC0LE_0LA---".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LC0RD_1RA---_0RF0LE_0LA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM5.

Module TM6.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LC0RD_1RA---_0RF0LE_0LA1RC".
Definition tm' := TM_from_str "1LB0RF_1RC0LF_0LA1RD_0LD0RE_1RA---_0RC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM6.

Module TM7.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0RF_0RC0LE_0LC---".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM7.

Module TM8.
Definition tm := TM_from_str "1LB---_1RC0LF_0LA0RD_1RE1LB_1LF0RF_0RC0LA".
Definition tm' := TM_from_str "1LB---_1RC0LF_0LE0RD_1RE1LB_1LB0RF_0RC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM8.

Module TM9.
Definition tm := TM_from_str "1LB---_1RC0LF_0LA0RD_1RE1RA_0LD0RF_0RC0LA".
Definition tm' := TM_from_str "1LB---_1RC0LF_0LA0RD_1RE1RA_1LF0RF_0RC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM9.

Module TM10.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RE_0RC0LF_0RC---".
Definition tm' := TM_from_str "1LB---_1RC0LF_0LA0RD_1RE1RF_1LF0RF_0RC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM10.

Module TM11.
Definition tm := TM_from_str "1RB0LD_0LC1RE_1LA0RD_0RB0LC_0LE0RF_1RC---".
Definition tm' := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM11.

Module TM12.
Definition tm := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_1LB---".
Definition tm' := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM12.

Module TM13.
Definition tm := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_1LB---".
Definition tm' := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM13.

Module TM14.
Definition tm := TM_from_str "1RB0RF_0RC0LB_1RD---_1RE0LD_1LA0RA_1LD1LF".
Definition tm' := TM_from_str "1RB0RF_0RC1RE_1RD---_1RE0LD_1LA0RA_1LD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM14.

Module TM15.
Definition tm := TM_from_str "1LB1LA_0RC0LB_1RF0RD_0RE1RC_1LC---_1RA0LD".
Definition tm' := TM_from_str "1LB---_0RC0LB_1RE0RD_1RA1RC_1RF0LD_1LB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM15.

Module TM16.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD0LA_1RA1RE_0LE0RF_0LC---".
Definition tm' := TM_from_str "1LB0RC_1LC0LA_0RD0LA_0LB1RE_0LE0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM16.

Module TM17.
Definition tm := TM_from_str "1LB0RD_1LC1LE_1RD0RA_1LE1RA_0LF---_1LA1RB".
Definition tm' := TM_from_str "1LB0RD_1LC1LE_1RD0RA_1LB1RA_0LF---_1LA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM17.

Module TM18.
Definition tm := TM_from_str "1RB1LC_1LA1RD_0LD---_0LE1LE_0LB0RF_1RB0RF".
Definition tm' := TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LE---_0LF1LF_0LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM18.

Module TM19.
Definition tm := TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LE---_0LF1LF_0LB0RA".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_1RA1LD_0LE---_0LF1LF_0LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM19.

Module TM20.
Definition tm := TM_from_str "1LB0RD_0LC1LA_1RD0LE_1RB1RE_0RA0RF_0LD---".
Definition tm' := TM_from_str "1LB0RD_0LC---_1RD0LF_0RE1LD_0LA1RF_0RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM20.

Module TM21.
Definition tm := TM_from_str "1LB0RD_0LC---_1RD0LF_0RE1LB_0LA1RF_0RA1RB".
Definition tm' := TM_from_str "1LB0RD_0LC---_1RD0LF_0RE0LF_1LC1RF_0RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM21.

Module TM22.
Definition tm := TM_from_str "1RB1LE_0LC0RD_1LA0RD_1RC1RF_0LF---_0LB1LB".
Definition tm' := TM_from_str "1RB1LE_0LC0RD_1LA0RD_1RC0RD_0LF---_0LB1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM22.

Module TM23.
Definition tm := TM_from_str "1RB1LE_0LC0RD_1LA0RD_1RC0RD_0LF---_0LB1LB".
Definition tm' := TM_from_str "1RB1LF_0LC0RE_1LA1RD_0LB1LB_1RC0RE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM23.

Module TM24.
Definition tm := TM_from_str "1RB1LF_0LC0RE_1LA1RD_0LB1LB_1RC0RE_0LD---".
Definition tm' := TM_from_str "1RB1LF_0LC0RE_1LA1RD_0LB1LB_1RC1RD_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM24.

Module TM25.
Definition tm := TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RB_1RF0LD_0RB---".
Definition tm' := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_1RF1LC_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM25.

Module TM26.
Definition tm := TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RB_1RF0LD_1LE---".
Definition tm' := TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RB_1RF0LD_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM26.

Module TM27.
Definition tm := TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RB_1RF0LD_1LA---".
Definition tm' := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_1RF1LC_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM27.

Module TM28.
Definition tm := TM_from_str "1LB1LB_0LC0LA_1LD0LC_1RE0RD_1LB1RF_1RD---".
Definition tm' := TM_from_str "1LB1RE_0LC0LF_1LD0LC_1RA0RD_1RD---_1RF1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM28.

Module TM29.
Definition tm := TM_from_str "1LB0RD_0LC0LF_0LD0LA_1RE0LD_1RF---_0RA1RA".
Definition tm' := TM_from_str "1LB0RD_0LC1LB_0LD0LA_1RE0LD_1RF---_0RA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM29.

Module TM30.
Definition tm := TM_from_str "1LB1LA_1RC0LB_1LD0RD_1RE0RA_0RF0LE_1RB---".
Definition tm' := TM_from_str "1LB1LA_1RC0LB_1LD0RD_1RE0RA_0RF1RC_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM30.

Module TM31.
Definition tm := TM_from_str "1LB0RC_0LC0LF_1LD0LE_1RE0LA_0RA0RE_1LD---".
Definition tm' := TM_from_str "1LB0RC_0LC1LF_1LD0LE_1RE0LA_0RA0RE_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM31.

Module TM32.
Definition tm := TM_from_str "1RB---_1LC0RD_1RF0LD_0RE0LB_0LB1RF_0LF0RA".
Definition tm' := TM_from_str "1RB---_1LC0RD_1RE0LD_0RE0LB_0LB1RF_0LF0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM32.

Module TM33.
Definition tm := TM_from_str "1RB---_1LC0RD_1RE0LD_0RE0LB_0LB1RF_0LF0RA".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM33.

Module TM34.
Definition tm := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LE---".
Definition tm' := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM34.

Module TM35.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LF0RA_1LC---".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM35.

Module TM36.
Definition tm := TM_from_str "1RB---_1LC0RD_1RE0LD_0RE0LD_0LB1RF_0LF0RA".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM36.

Module TM37.
Definition tm := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LD---".
Definition tm' := TM_from_str "1RB---_1LC0RD_1RF0LD_0RE0LD_0LB1RF_0LF0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM37.

Module TM38.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LC---".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM38.

Module TM39.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LC---".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM39.

Module TM40.
Definition tm := TM_from_str "1RB1RD_1LC0RC_0RF0LD_1LE---_1RF0LC_0LD0RA".
Definition tm' := TM_from_str "1RB1RC_0LA0RE_1LD---_1RF0LE_0RF0LC_0LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM40.

Module TM41.
Definition tm := TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RE_0RA0RB_0LA---".
Definition tm' := TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RE_0RA0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM41.

Module TM42.
Definition tm := TM_from_str "1RB1LD_1LC1RF_1LA1LD_0RE1RE_0RA0LC_0RD---".
Definition tm' := TM_from_str "1RB1LF_1LC1RE_0RA0LD_1LA1LF_0RF---_0RC1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM42.

Module TM43.
Definition tm := TM_from_str "1RB1LF_1LC1RE_0RA0LD_1LA1LF_0RF---_0RC1RC".
Definition tm' := TM_from_str "1RB1LF_1LC1RE_0RA0LD_1LA0LD_0RF---_0RC1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM43.

Module TM44.
Definition tm := TM_from_str "1RB1LF_1LC1RE_0RA0LD_1LA0LD_0RF---_0RC1RC".
Definition tm' := TM_from_str "1RB1LC_1LA1RF_0RD1RD_0RA0LE_1LA0LE_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM44.

Module TM45.
Definition tm := TM_from_str "1LB1RE_0LC0RE_1RD0LA_0RA0RD_0RF0LE_1RD---".
Definition tm' := TM_from_str "1LB1RE_0LC0RB_1RD0LA_0RA0RD_0RF0LE_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM45.

Module TM46.
Definition tm := TM_from_str "1LB1RE_0LC0RB_1RD0LA_0RA0RD_0RF0LE_1RD---".
Definition tm' := TM_from_str "1LB1RE_0LC0RB_1RD0LA_0RA0RD_0RF0RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM46.

Module TM47.
Definition tm := TM_from_str "1LB1RF_0LC1LC_1RD0LD_0RE0RA_1LA0RB_---0RB".
Definition tm' := TM_from_str "1LB1RF_0LC1LC_1RD0LD_0RE0RA_1LA0RB_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM47.

Module TM48.
Definition tm := TM_from_str "1LB1RC_1RA1LD_1RA0RA_1RF0LE_0LD1LB_---0LE".
Definition tm' := TM_from_str "1LB1RC_1RA1LE_0LD0RA_---1RB_1RD0LF_0LE1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM48.

Module TM49.
Definition tm := TM_from_str "1LB1RA_1RC0LF_---0RD_1LE0RE_1RA0RB_1LA1LF".
Definition tm' := TM_from_str "1LB1RA_1RC0LE_---0RD_1LE0RF_1LA1LE_1RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM49.

Module TM50.
Definition tm := TM_from_str "1RB1RE_0RC0RA_1LD0RF_0LD1LE_1RA0LE_0LE---".
Definition tm' := TM_from_str "1RB1RF_0RC0RA_1LD0RD_0LE---_1RA1LF_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM50.

Module TM51.
Definition tm := TM_from_str "1LB1LA_0RC0LB_1RF0RD_0RE1RC_0LC---_1RA1RF".
Definition tm' := TM_from_str "1LB1LA_0RC0LB_1RF0RD_1RE1RC_0LB---_1RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM51.

Module TM52.
Definition tm := TM_from_str "1RB1RA_1LC1LB_0RD0LC_1RA0RE_1RF1RD_0LC---".
Definition tm' := TM_from_str "1RB0LE_1LC1LB_0RD0LC_1RA0RE_0RF1RD_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM52.

Module TM53.
Definition tm := TM_from_str "1LB0RD_0LC1RF_1RD1LC_1RE0LF_---1RA_1RF0RA".
Definition tm' := TM_from_str "1LB0RD_0LC1LA_1RD1LC_1RE0LF_---1RA_1RF0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM53.

Module TM54.
Definition tm := TM_from_str "1RB0LB_1RC1LC_1LD1RE_---0LA_1LB0RF_1RA0LF".
Definition tm' := TM_from_str "1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM54.

Module TM55.
Definition tm := TM_from_str "1LB0RC_1LC1RF_0LD1LD_1RE0LE_0RA0RB_---1RE".
Definition tm' := TM_from_str "1LB1RE_1LC1RF_0LD1LD_1RE0LE_0RA0RB_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM55.

Module TM56.
Definition tm := TM_from_str "1RB0RF_0LB1RC_1LD1RA_1LA0LE_0RC1LD_0RC---".
Definition tm' := TM_from_str "1RB---_1LC1RE_1LA0LD_0RE1LC_1LC1RF_1RB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM56.

Module TM57.
Definition tm := TM_from_str "1LB1RF_1RC1LF_1LA1RD_1LE0RC_---1LC_0RA0LD".
Definition tm' := TM_from_str "1LB1LB_1RC1LF_1LA1RD_1LE0RC_---1LC_1RC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM57.

Module TM59.
Definition tm := TM_from_str "1LB1LD_0LC1LF_1RD0LF_1RE---_0RF0RE_0LA1RE".
Definition tm' := TM_from_str "1LB1LD_0LC1LE_1RD0LE_1RB---_0LA1RF_0RE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 30 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM59.

Module TM60.
Definition tm := TM_from_str "1LB1RC_1LC0RE_1LD1LF_1RE0RB_0LD1RB_0LA---".
Definition tm' := TM_from_str "1LB1RC_1LC0RE_1LD1LF_1RE0RB_1LF1RB_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 31 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM60.

Module TM61.
Definition tm := TM_from_str "1RB---_1RC0LC_0LD0RF_1LB1LE_0LC1LE_1RB0RA".
Definition tm' := TM_from_str "1LB---_1RC0RA_1RD0LD_0LE0RB_1LC1LF_0LD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 33 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM61.

Module TM62.
Definition tm := TM_from_str "1LB1RE_1RB1RC_1LD0RE_---0LB_1LF1RA_1LF0LD".
Definition tm' := TM_from_str "1LB1RE_1RB1RC_1LD0RE_---0LB_1LF1RA_0LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 33 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM62.

Module TM63.
Definition tm := TM_from_str "1LB0LF_0RC1LA_0RD1RD_1LE1RC_0LB0LC_---1LE".
Definition tm' := TM_from_str "1LB0LF_0RC1LA_0RD1RD_1LE1RC_0LB0LC_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 34 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM63.

Module TM64.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RB_1RA---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 35 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM64.

Module TM65.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0RD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 35 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM65.

Module TM66.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF1RB_0RD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 35 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM66.

Module TM67.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0RA---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RB_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 35 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM67.

Module TM68.
Definition tm := TM_from_str "1LB0RD_1LC---_0RA1RD_0RF1LE_0LD0LE_1RC1RB".
Definition tm' := TM_from_str "1LB---_0LC0LB_0RD1LB_1RE1RA_0RF1RC_1LA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 43 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM68.

Module TM69.
Definition tm := TM_from_str "1LB1RA_0LC1RE_0RC0LD_1RE1LD_1RF0RA_1RB---".
Definition tm' := TM_from_str "1RB0LC_0LA1RD_1RD1LC_1RE0RF_1RB---_1LB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 43 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM69.

Module TM70.
Definition tm := TM_from_str "1RB0LE_1RC0RF_1RD---_0LA1RB_1RB1LE_1LD1RF".
Definition tm' := TM_from_str "1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 44 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM70.

Module TM71.
Definition tm := TM_from_str "1RB1LA_0RC1RE_1LD0LA_0LA0RC_1RF0RD_---0RB".
Definition tm' := TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LC0LA_1RF0RC_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 47 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM71.

Module TM72.
Definition tm := TM_from_str "1RB1LA_1RC0RD_1LA---_1RE1RD_1LF0LA_---0LE".
Definition tm' := TM_from_str "1RB1LA_1LC0RD_1LA1RC_1RE1RD_1LF0LA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 50 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM72.

Module TM73.
Definition tm := TM_from_str "1RB1LA_1LC0RD_1LA1RC_1RE1RD_1LF0LA_---0LE".
Definition tm' := TM_from_str "1RB1LA_1RC0RD_1LC1LA_1RE1RD_1LF0LA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 50 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM73.

Module TM74.
Definition tm := TM_from_str "1RB1LA_1RC0RD_1LC1LA_1RE1RD_1LF0LA_---0LE".
Definition tm' := TM_from_str "1RB1LB_1RC1LB_1LB0RD_1RE1RD_1LF0LA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 50 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM74.

Module TM75.
Definition tm := TM_from_str "1RB1LB_1RC1LB_1LB0RD_1RE1RD_1LF0LA_---0LE".
Definition tm' := TM_from_str "1RB1LA_0RC0RD_1LC1RA_1RE1RD_1LF0LA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 50 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM75.

Module TM76.
Definition tm := TM_from_str "1RB1LA_0RC0RD_1LC1RA_1RE1RD_1LF0LA_---0LE".
Definition tm' := TM_from_str "1RB1LA_1RC0RD_1LC1RA_1RE1RD_1LF0LA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 50 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM76.

Module TM77.
Definition tm := TM_from_str "1RB1LA_1RC0RD_1LC1RA_1RE1RD_1LF0LA_---0LE".
Definition tm' := TM_from_str "1RB1LA_0RC0RD_1LC1LA_1RE1RD_1LF0LA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 50 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM77.

Module TM78.
Definition tm := TM_from_str "1RB0RE_1RC0LE_1LD1LC_0RA0LD_1RF1RA_0LD---".
Definition tm' := TM_from_str "1RB1RE_1RC---_1LD1LC_0RE0LD_1RF0RA_1RC1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 70 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM78.

Module TM79.
Definition tm := TM_from_str "1LB0RF_1RC0LF_0LA1RD_0LD0RE_1RA---_0RC0LF".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0RF_0RC0LA_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 15 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM79.

Module TM80.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LA_0LB---".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 15 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM80.

Module TM81.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LF0RD_1RA1RF_0RC0LA_1LB---".
Definition tm' := TM_from_str "1LB---_1RC0LF_0LA0RD_1RE1RA_1LB0RF_0RC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 15 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM81.

Module TM82.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LE_0RE---".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LA_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 15 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM82.

Module TM83.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LA_0RC---".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LE_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 15 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM83.

Module TM84.
Definition tm := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0LD---".
Definition tm' := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 16 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM84.

Module TM85.
Definition tm := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LE---".
Definition tm' := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 16 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM85.

Module TM86.
Definition tm := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0RD---".
Definition tm' := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 16 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM86.

Module TM87.
Definition tm := TM_from_str "1LB---_1LC0RF_1RD0LF_0LB0RE_1RB1RA_0RD0LF".
Definition tm' := TM_from_str "1LB---_1LC0RF_1RD0LF_0LB0RE_1RB1RA_0RD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 18 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM87.

Module TM88.
Definition tm := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LB---".
Definition tm' := TM_from_str "1RB---_1LC0RD_1RF0LD_0RE0LD_0LB1RF_0LF0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM88.

Module TM89.
Definition tm := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LE---".
Definition tm' := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM89.

Module TM90.
Definition tm := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LE---".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM90.

Module TM91.
Definition tm := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LA---".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM91.

Module TM92.
Definition tm := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0RD---".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM92.

Module TM93.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0RE---".
Definition tm' := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM93.

Module TM94.
Definition tm := TM_from_str "1RB0LE_0LC0RD_1LA0LD_1RC1RF_0RB0LC_0RE---".
Definition tm' := TM_from_str "1RB0LE_0LC0RD_1LA0LD_1RC1RF_0RB0LE_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 21 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM94.

Module TM95.
Definition tm := TM_from_str "1LB---_0RC1LF_0RD1RC_1LE1RB_1LD0RF_0LB0LA".
Definition tm' := TM_from_str "1LB---_0RC1LF_0RD1RC_1LE1RB_1LD0RD_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 44 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM95.

Module TM96.
Definition tm := TM_from_str "1LB0RB_1RC0RF_0RD0LC_1RE---_1RA0LE_1LE1LF".
Definition tm' := TM_from_str "1LB0RB_1RC0RD_0RF1RA_1LE1LD_1RA0LE_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 11 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM96.

Module TM97.
Definition tm := TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA0RA_1LA1LF_1LE---".
Definition tm' := TM_from_str "1LB0LF_1RC1LA_1RD0RC_0RE0RA_1LF---_1LA1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM97.

Module TM98.
Definition tm := TM_from_str "1LB0RE_0LC0LA_0RC1LD_1LE---_0RF1RA_1LA1RF".
Definition tm' := TM_from_str "1LB0RE_0LC0LA_0RD1LD_1LE---_0RF1RA_1LA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM98.

Module TM99.
Definition tm := TM_from_str "1LB0RC_1RC0LB_0RD1LB_0LA1RE_0RA1RF_0LB---".
Definition tm' := TM_from_str "1LB0RD_0LC---_1RD0LF_0RE0LF_0LA1RF_0RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM99.

Module TM100.
Definition tm := TM_from_str "1RB0LD_1LC1RF_1RA0LB_1LE1RD_---1LA_0RB0RC".
Definition tm' := TM_from_str "1RB1LD_1LC1RE_1RA0LB_1LF1LA_0RB0RC_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM100.

Module TM101.
Definition tm := TM_from_str "1RB1LC_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---".
Definition tm' := TM_from_str "1RB1LE_1LC0RC_0RF0LD_1LE---_1RF0LC_0LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM101.

Module TM102.
Definition tm := TM_from_str "1RB1RD_1LC0RD_1RE0LD_0RE1LF_0LB0RA_0RC---".
Definition tm' := TM_from_str "1RB1RC_1LC0RC_0RF0LD_1LE---_1RF0LC_0LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM102.

Module TM103.
Definition tm := TM_from_str "1RB0RA_1LC1RE_1LD0LC_0LE0RE_1RA0RF_0LC---".
Definition tm' := TM_from_str "1RB0RA_1LC1RE_1LD0LC_1RE0LE_1RA0RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM103.

Module TM104.
Definition tm := TM_from_str "1RB0RA_1LC1RE_1LD0LC_1RE0LE_1RA0RF_0LC---".
Definition tm' := TM_from_str "1RB0RA_1LC1RE_1LD0LC_0LE0LE_1RA0RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM104.

Module TM105.
Definition tm := TM_from_str "1RB---_1RC1RA_1RD0RB_1LE1RC_1LF0LE_0LA0LC".
Definition tm' := TM_from_str "1RB---_1RC1RA_1RD0RB_1LE1RC_1LF0LE_1LC0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM105.

Module TM106.
Definition tm := TM_from_str "1RB0LC_1RC1LE_1LA1RD_0RC0RA_1LF1LB_---0RD".
Definition tm' := TM_from_str "1RB0LC_1RC0LE_1LA1RD_0RC0RA_1LF1RE_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM106.

Module TM107.
Definition tm := TM_from_str "1RB0RE_1LC1LD_0RA0LC_1RA0LB_1RF---_0LC1RD".
Definition tm' := TM_from_str "1RB---_1LC1RF_0RD0LC_1RE0RA_1LC1LF_1RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 37 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM107.

Module TM108.
Definition tm := TM_from_str "1RB---_1LC1RF_0RD0LC_1RE0RA_1LC1LF_1RD0LE".
Definition tm' := TM_from_str "1RB0RE_1LC1LD_0RA0LC_1RA0LB_1RF---_1LD1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 37 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM108.

Module TM109.
Definition tm := TM_from_str "1RB0RB_1LC1RB_0RF0LD_1RE1LD_0RE1RA_---1RC".
Definition tm' := TM_from_str "1LB0RB_1LC1RB_0RD0LE_---1RC_1RF1LE_0RF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 37 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM109.

Module TM110.
Definition tm := TM_from_str "1RB1LA_0RC0RF_1LD0LA_1LE0LC_---1RA_1RC1RF".
Definition tm' := TM_from_str "1RB1LA_1RC0RE_1LD0LF_---1LA_1RF1RE_1LC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 50 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM110.

Module TM111.
Definition tm := TM_from_str "1LB1RA_1RA0LC_1RD1LC_1LA1RE_1RF0RA_---0RD".
Definition tm' := TM_from_str "1LB1RA_0RB0LC_1RD1LC_1LA1RE_1RF0RA_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 51 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM111.

Module TM112.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD1RC_0RD0LA_1RF0RC_---0RB".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LC0LA_1RF0RC_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 52 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM112.

Module TM113.
Definition tm := TM_from_str "1RB1LA_1LC0RA_0LD1RC_---0LE_0LF1LE_1RA1LB".
Definition tm' := TM_from_str "1RB1LA_1LC0RA_0LD1RC_---0LE_0LF1LE_1RF1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 74 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM113.

Module TM114.
Definition tm := TM_from_str "1LB0RA_1LC1LA_1LD1LF_1RE---_1RB0RF_0LB1RE".
Definition tm' := TM_from_str "1LB0RA_1LC1LA_1LD1LF_1RE---_0RA0RF_0LB1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 2 224 16 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM114.
