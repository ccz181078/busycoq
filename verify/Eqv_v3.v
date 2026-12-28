From BusyCoq Require Import Individual62 EqvBackSymbol.
Require Import String NArith.
Local Open Scope nat_scope.

Module TM1.
Definition tm := TM_from_str "1RB---_0RC0RF_0RD0RA_1RE0RD_1LF0LE_1RC0LE".
Definition tm' := TM_from_str "1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 12 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM1.

Module TM2.
Definition tm := TM_from_str "1RB---_1LC1LB_1LD0LB_1RE0RB_1RF0RE_0RA0RC".
Definition tm' := TM_from_str "1RB---_1LC1LB_1LD0LB_1RE1LC_1RF0RE_0RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 12 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM2.

Module TM3.
Definition tm := TM_from_str "1RB---_1LC1LB_1LD0LB_1RE0RB_1RF0RE_1RA0RC".
Definition tm' := TM_from_str "1RB---_1LC1LB_1LD0LB_1RE1LC_1RF0RE_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 12 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM3.

Module TM4.
Definition tm := TM_from_str "1LB0LA_1RC0LA_0RF0RD_1RE---_0RC0RB_1RA0RF".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RF0RD_1RE---_0RC0RB_1RA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 12 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM4.

Module TM5.
Definition tm := TM_from_str "1LB1LE_1RC1LE_1LB1RD_0RE---_0RF1RF_0RB0LA".
Definition tm' := TM_from_str "1LB1RC_1RA1LD_0RD---_0RE1RF_0RB0LA_0RB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 12 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM5.

Module TM6.
Definition tm := TM_from_str "1LB1RC_1RA1LD_0RD---_0RE1RF_0RB0LA_0RB0LB".
Definition tm' := TM_from_str "1LB1LE_1RC1LE_1LA1RD_0RE---_0RF1RF_0RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 12 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM6.

Module TM7.
Definition tm := TM_from_str "1LB1LE_1RC1LE_1LA1RD_0RE---_0RF1RF_0RB0LA".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_1LB1RD_0RE---_0RF1RF_0RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 12 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM7.

Module TM8.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1LB1RD_0RE---_0RF1RF_0RB0LA".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_1LA1RD_0RE---_0RF1RF_0RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 12 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM8.

Module TM9.
Definition tm := TM_from_str "1LB1LE_1RC0LA_1LA1RD_0RE---_0RF1RF_0RB0LA".
Definition tm' := TM_from_str "1LB0LA_1RC1LE_1LA1RD_0RE---_0RF1RF_0RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 12 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM9.

Module TM10.
Definition tm := TM_from_str "1LB1RC_1RA0LF_0RD---_0RE1RE_0RB0LF_1LB1LD".
Definition tm' := TM_from_str "1LB1RC_1RA1LD_0RD---_0RE1RE_0RB0LF_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 12 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM10.

Module TM11.
Definition tm := TM_from_str "1LB0RD_0LC0RC_1RD0LA_1RE1RF_0RA1RC_1LB---".
Definition tm' := TM_from_str "1LB0RD_0LC0RC_1RD0LA_1RE0RF_0RA1RC_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 13 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM11.

Module TM12.
Definition tm := TM_from_str "1RB0RD_1RC---_1LD1LC_1LE0LC_1RF1LD_1RA0RF".
Definition tm' := TM_from_str "1RB0RD_1RC---_1LD1LC_1LE0LC_1RF0RC_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 14 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM12.

Module TM13.
Definition tm := TM_from_str "1RB0RF_0RC1RE_1LD0RA_0LE0RE_1RA0LC_0LC---".
Definition tm' := TM_from_str "1RB1RF_0RC1RE_1LD0RA_0LE0RE_1RA0LC_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 14 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM13.

Module TM14.
Definition tm := TM_from_str "1LB0LB_0RC0LA_1RD1RD_0RE1RB_1RA1RF_1RD---".
Definition tm' := TM_from_str "1RB---_0RC1RE_1RD1RA_1LE0LE_0RF0LD_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM14.

Module TM15.
Definition tm := TM_from_str "1RB---_0RC1RE_1RD1RA_1LE0LE_0RF0LD_1RB0LE".
Definition tm' := TM_from_str "1RB0LF_0RC1RE_1RD1RA_1LE0LE_0RA0LD_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM15.

Module TM16.
Definition tm := TM_from_str "1RB0LF_0RC1RE_1RD1RA_1LE0LE_0RA0LD_0RA---".
Definition tm' := TM_from_str "1LB1RC_0RA0LE_0RD1RB_1RE1RF_1LB0LB_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM16.

Module TM17.
Definition tm := TM_from_str "1LB1RC_0RA0LE_0RD1RB_1RE1RF_1LB0LB_1RC---".
Definition tm' := TM_from_str "1LB0LB_0RC0LA_1RE1LD_0RA---_0RF1RB_1RA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM17.

Module TM18.
Definition tm := TM_from_str "1LB0LB_0RC0LA_1RE1LD_0RA---_0RF1RB_1RA1RC".
Definition tm' := TM_from_str "1LB0LC_0RA0LA_0RD0LA_1RE---_0RF1RB_1RA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM18.

Module TM19.
Definition tm := TM_from_str "1RB0RE_1RC0RA_0RD0LC_1LE1RF_1LC---_0LF1RA".
Definition tm' := TM_from_str "1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM19.

Module TM20.
Definition tm := TM_from_str "1RB0RA_1RC0RE_1RD1LF_1LB---_1RA0LF_1LE1LF".
Definition tm' := TM_from_str "1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM20.

Module TM21.
Definition tm := TM_from_str "1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LE".
Definition tm' := TM_from_str "1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM21.

Module TM22.
Definition tm := TM_from_str "1LB0LA_0RB1LC_1RD0LA_1RE0RD_1RA1RF_---0RC".
Definition tm' := TM_from_str "1LB0LA_1RC1LE_1RD0RC_1RA1RF_1RC0LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM22.

Module TM23.
Definition tm := TM_from_str "1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LB_1LC---".
Definition tm' := TM_from_str "1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM23.

Module TM24.
Definition tm := TM_from_str "1RB0LD_0RC0RE_1RD0LF_1LA0LD_1RF---_0RB0RA".
Definition tm' := TM_from_str "1RB0LD_0RC0RE_1RD0RC_1LA0LD_1RF---_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM24.

Module TM25.
Definition tm := TM_from_str "1RB---_0RC0RE_1RD1RA_1LE0LD_1RB0LF_1LD0RE".
Definition tm' := TM_from_str "1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM25.

Module TM26.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC0LD_1LC0RD".
Definition tm' := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC0LD_0RD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM26.

Module TM27.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC0LD_0RD0LC".
Definition tm' := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC0LD_0RD0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM27.

Module TM28.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC0LD_0RD0RD".
Definition tm' := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD0RD_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM28.

Module TM29.
Definition tm := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD0RD_0RC---".
Definition tm' := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RF_1LC0RD_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM29.

Module TM30.
Definition tm := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RF_1LC0RD_0RC---".
Definition tm' := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD0LC_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM30.

Module TM31.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC0LD_0RD1RB".
Definition tm' := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM31.

Module TM32.
Definition tm := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LE---".
Definition tm' := TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA---_0RF0RD_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM32.

Module TM33.
Definition tm := TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA---_0RF0RD_0LA0RB".
Definition tm' := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM33.

Module TM34.
Definition tm := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_0RC---".
Definition tm' := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM34.

Module TM35.
Definition tm := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_1LD---".
Definition tm' := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM35.

Module TM36.
Definition tm := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_0LC---".
Definition tm' := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0LE1RF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM36.

Module TM37.
Definition tm := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0LE1RF_0RD---".
Definition tm' := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM37.

Module TM38.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC0LD_0RD1RE".
Definition tm' := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RB_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM38.

Module TM39.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC0LD_0RD1RB".
Definition tm' := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM39.

Module TM40.
Definition tm := TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LA---".
Definition tm' := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_0RF0RD_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM40.

Module TM41.
Definition tm := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_0RF0RD_0LA0RB".
Definition tm' := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_0RF1RB_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM41.

Module TM42.
Definition tm := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_0RF1RB_0LA0RB".
Definition tm' := TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM42.

Module TM43.
Definition tm := TM_from_str "1RB0LE_0RC0RE_1LD1RA_0LA1RF_0RC0RD_0LC---".
Definition tm' := TM_from_str "1RB0LE_0RC0RE_1LD1RA_0LA1RF_0RC0RD_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM43.

Module TM44.
Definition tm := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_1RF0LF_0RB---".
Definition tm' := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_1RF1LC_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM44.

Module TM45.
Definition tm := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_1RF1LC_1LB---".
Definition tm' := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_1RF1LC_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM45.

Module TM46.
Definition tm := TM_from_str "1LB0LF_1RC1RE_1LA1RD_0LB---_0RB0LA_1LE1RF".
Definition tm' := TM_from_str "1LB0LE_1RC1RF_1LA1RD_0RB---_1LF1RE_0RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM46.

Module TM47.
Definition tm := TM_from_str "1RB0RA_1RC0RE_1RD---_1LE1LD_1LF0LD_1RA0RD".
Definition tm' := TM_from_str "1RB0RA_1RC0RE_1RD---_1LE1LD_1LF0LD_1RA1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM47.

Module TM48.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1LA0RE_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RA0RE_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM48.

Module TM49.
Definition tm := TM_from_str "1RB1LE_1RC0RB_1RD0RE_1LC---_1LA0LF_1LE1LF".
Definition tm' := TM_from_str "1RB1LE_1RC0RB_1RD0RE_0LA---_1LA0LF_1LE1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM49.

Module TM50.
Definition tm := TM_from_str "1RB1LE_1RC0RB_1RD0RE_0LA---_1LA0LF_1LE1LF".
Definition tm' := TM_from_str "1RB1LF_1RC0RB_0RD0RF_0LE---_1LF1LE_1LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM50.

Module TM51.
Definition tm := TM_from_str "1RB1LF_1RC0RB_0RD0RF_0LE---_1LF1LE_1LA0LE".
Definition tm' := TM_from_str "1RB0RF_1RC0RB_1RD0RE_1LC---_1LA0LF_1LE1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM51.

Module TM52.
Definition tm := TM_from_str "1RB0RF_1RC0RB_1RD0RE_1LC---_1LA0LF_1LE1LF".
Definition tm' := TM_from_str "1RB0RE_1RC0RB_0RD0RF_0LE---_1LF1LE_1LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM52.

Module TM53.
Definition tm := TM_from_str "1LB0LC_1RC0LD_0RD0RC_1LE0RA_0LA1LF_1RC---".
Definition tm' := TM_from_str "1LB0LE_0RC0LF_0LA1LD_1RE---_0RF0RE_1LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM53.

Module TM54.
Definition tm := TM_from_str "1LB0LE_0RC0LF_0LA1LD_1RE---_0RF0RE_1LC0RA".
Definition tm' := TM_from_str "1LB0LC_1RC0LD_0RD0RC_1LE0RA_0LA1LF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM54.

Module TM55.
Definition tm := TM_from_str "1LB0LC_1RC0LD_0RD0RC_1LE0RA_0LA1LF_1RB---".
Definition tm' := TM_from_str "1LB0LC_1RC0LD_0RD0RC_1LE0RA_0LA0LF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM55.

Module TM56.
Definition tm := TM_from_str "1LB0LC_1RC0LD_0RD0RC_1LE0RA_0LA1LF_1RA---".
Definition tm' := TM_from_str "1LB0LC_1RC0LD_0RD0RC_1LE0RA_0LA0LF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM56.

Module TM57.
Definition tm := TM_from_str "1LB0LC_1RC0LD_0RD0RC_1LE0RA_0LA0LF_0RD---".
Definition tm' := TM_from_str "1LB0LC_1RC0LD_0RD0RC_1LE0RA_0LA1LF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM57.

Module TM58.
Definition tm := TM_from_str "1LB0LC_1RC0LD_0RD0RC_1LE0RA_0LA1LF_0LA---".
Definition tm' := TM_from_str "1LB0LC_1RC0LD_0RD0RC_1LE0RA_0LA1LF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM58.

Module TM59.
Definition tm := TM_from_str "1LB0LC_1RC0LD_0RD0RC_1LE0RA_0LA1LF_0RA---".
Definition tm' := TM_from_str "1LB0LC_1RC0LD_0RD0RC_1LE0RA_0RE1LF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM59.

Module TM60.
Definition tm := TM_from_str "1LB0LC_1RC0LD_0RD0RC_1LE0RA_0LA0LF_1LB---".
Definition tm' := TM_from_str "1LB0LC_1RC0LD_0RD0RC_1LE0RA_0LA0LF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM60.

Module TM61.
Definition tm := TM_from_str "1LB0LA_1RC0RF_0LD0RB_1LA1RE_0RD---_1RB0LD".
Definition tm' := TM_from_str "1LB0LA_1RC0RE_0RD0RB_1LA1RF_1RB0LD_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM61.

Module TM62.
Definition tm := TM_from_str "1LB0LA_1RC0RE_0RD0RB_1LA1RF_1RB0LD_0RD---".
Definition tm' := TM_from_str "1LB0LA_1RC0RE_0RD0RB_1LA0RF_1RB0LD_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM62.

Module TM63.
Definition tm := TM_from_str "1LB0LA_1RC0RE_0RD0RB_1LA0RF_1RB0LF_1LA---".
Definition tm' := TM_from_str "1LB0LA_1RC0RE_0RD0RB_1LA0RF_1RB0LD_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM63.

Module TM64.
Definition tm := TM_from_str "1LB0LA_1RC0RE_0RD0RB_1LA0RF_1RB0LD_1LA---".
Definition tm' := TM_from_str "1LB0LA_1RC0RE_0RD0RB_1LA0RF_1RB0LD_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM64.

Module TM65.
Definition tm := TM_from_str "1LB0LA_1RC0RE_0RD0RB_1LA1RF_1RB0LD_1RB---".
Definition tm' := TM_from_str "1LB0LA_1RC0RE_0RD0RB_1LA1RE_1RB0LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM65.

Module TM66.
Definition tm := TM_from_str "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LB---".
Definition tm' := TM_from_str "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM66.

Module TM67.
Definition tm := TM_from_str "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LC---".
Definition tm' := TM_from_str "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM67.

Module TM68.
Definition tm := TM_from_str "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LE---".
Definition tm' := TM_from_str "1RB0LC_0RC1RE_1RD0RF_0LB0RA_1LF---_0LA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM68.

Module TM69.
Definition tm := TM_from_str "1RB0LC_0RC1RE_1RD0RF_0LB0RA_1LF---_0LA0LF".
Definition tm' := TM_from_str "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM69.

Module TM70.
Definition tm := TM_from_str "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LC---".
Definition tm' := TM_from_str "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM70.

Module TM71.
Definition tm := TM_from_str "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LA---".
Definition tm' := TM_from_str "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM71.

Module TM72.
Definition tm := TM_from_str "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RC---".
Definition tm' := TM_from_str "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM72.

Module TM73.
Definition tm := TM_from_str "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LC---".
Definition tm' := TM_from_str "1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM73.

Module TM74.
Definition tm := TM_from_str "1LB0LA_1RC0RB_1LD0RB_0LA0LE_1LF---_0LD0LC".
Definition tm' := TM_from_str "1LB0RF_1RC0RB_1LD0RB_0LA0LE_1LF---_0LD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM74.

Module TM75.
Definition tm := TM_from_str "1RB1RF_1LC0LB_1RE0LD_1LB0RC_0RA0RC_1RE---".
Definition tm' := TM_from_str "1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM75.

Module TM76.
Definition tm := TM_from_str "1LB1LF_1RC0RB_1RE0LD_---1RB_0LA1LD_1LE1LF".
Definition tm' := TM_from_str "1LB1LE_1RC0RB_1RD1RC_0LA1LF_1LD1LE_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM76.

Module TM77.
Definition tm := TM_from_str "1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0LB---".
Definition tm' := TM_from_str "1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM77.

Module TM78.
Definition tm := TM_from_str "1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB1LF_0RD---".
Definition tm' := TM_from_str "1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB1LF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM78.

Module TM79.
Definition tm := TM_from_str "1LB1RE_1RC1LE_1RE1RD_1RC1LA_1LF0RA_---0LA".
Definition tm' := TM_from_str "1LB1RE_1RC1LE_1RE1RD_1RC0RA_1LF0RA_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM79.

Module TM80.
Definition tm := TM_from_str "1LB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_1RB---".
Definition tm' := TM_from_str "1LB1LF_1LC0LA_1RD0RA_1RE0RD_1LB0RB_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM80.

Module TM81.
Definition tm := TM_from_str "1LB1LF_1LC0LA_1RD0RA_1RE0RD_1LB0RB_1LB---".
Definition tm' := TM_from_str "1LB---_1LC0LF_1RD1LB_1RE0RD_1LB0RB_1LB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM81.

Module TM82.
Definition tm := TM_from_str "1LB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0RE---".
Definition tm' := TM_from_str "1LB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM82.

Module TM83.
Definition tm := TM_from_str "1LB0LE_1RC1LD_1RA0RC_1LA0LB_1LF1RC_1LD---".
Definition tm' := TM_from_str "1LB0LE_1RC1LD_1RA0RC_1LA0LB_0LF1RC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM83.

Module TM84.
Definition tm := TM_from_str "1LB0LE_1RC1LD_1RA0RC_1LA0LB_0LF1RC_1RA---".
Definition tm' := TM_from_str "1LB0LE_1RC1LD_1RA0RC_1LA0LB_0LF1RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM84.

Module TM85.
Definition tm := TM_from_str "1LB0LD_1RC1LF_0RD0RC_0LE0LB_1RA---_1LA0LB".
Definition tm' := TM_from_str "1LB0LD_1RC1LF_0RD0RC_1LE0LB_1LF---_1LA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM85.

Module TM86.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1RD0RD_1LA0LE_1LD1LF_0LE---".
Definition tm' := TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA0RA_1LA0LF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM86.

Module TM87.
Definition tm := TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA0RA_1LA0LF_1RE---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1RD0RD_1LA0LE_1LD1LF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM87.

Module TM88.
Definition tm := TM_from_str "1LB0LF_1RC0RF_1RD0RC_1RE0RA_1LD---_1LA1LF".
Definition tm' := TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE0RA_1LD---_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM88.

Module TM89.
Definition tm := TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE0RA_1LD---_1LA1LF".
Definition tm' := TM_from_str "1LB0LF_1RC0RF_1RD0RC_0RE0RA_0LF---_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM89.

Module TM90.
Definition tm := TM_from_str "1LB0LF_1RC0RF_1RD0RC_0RE0RA_0LF---_1LA1LF".
Definition tm' := TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE0RA_0LB---_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM90.

Module TM91.
Definition tm := TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE0RA_0LB---_1LA1LF".
Definition tm' := TM_from_str "1LB0LF_1RC1LA_1RD0RC_0RE0RA_0LF---_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM91.

Module TM92.
Definition tm := TM_from_str "1LB0LA_1RC0LC_1RE0RD_1RC1RF_1LA0LD_1RC---".
Definition tm' := TM_from_str "1LB0LA_1RC0LC_1RE0RD_1RC0RF_1LA1RC_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM92.

Module TM93.
Definition tm := TM_from_str "1LB0LA_1RC0LC_1RE0RD_1RC0RF_1LA1RC_1LC---".
Definition tm' := TM_from_str "1LB0LA_1RC0LC_1RE0RD_1RC1RF_1LA1RC_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM93.

Module TM94.
Definition tm := TM_from_str "1LB1RF_1LC0LB_1RD0RE_0RA0RC_1RC0LA_0RA---".
Definition tm' := TM_from_str "1LB1RF_1LC0LB_1RD0RE_0LA0RC_1RC0LA_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM94.

Module TM95.
Definition tm := TM_from_str "1LB1RF_1LC0LB_1RD0RE_0LA0RC_1RC0LA_0RA---".
Definition tm' := TM_from_str "1LB0RF_1LC0LB_1RD0RE_0RA0RC_1RC0LA_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM95.

Module TM96.
Definition tm := TM_from_str "1LB---_1LC0LB_1RD0RE_0RF0RC_1RC0LF_1LB0RA".
Definition tm' := TM_from_str "1LB0RF_1LC0LB_1RD0RE_0RA0RC_1RC0LF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM96.

Module TM97.
Definition tm := TM_from_str "1LB0RF_1LC0LB_1RD0RE_0RA0RC_1RC0LF_1LB---".
Definition tm' := TM_from_str "1LB0RF_1LC0LB_1RD0RE_0RA0RC_1RC0LA_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM97.

Module TM98.
Definition tm := TM_from_str "1LB1RF_1LC0LB_1RD0RE_0RA0RC_1RC0LA_1RC---".
Definition tm' := TM_from_str "1LB1RE_1LC0LB_1RD0RE_0RA0RC_1RC0LF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM98.

Module TM99.
Definition tm := TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0RE_0RD0LF_1LC---".
Definition tm' := TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0RF_0RD---_0RD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM99.

Module TM100.
Definition tm := TM_from_str "1LB0RB_1RC1RB_1LD1RA_0LF0RE_---1LD_0LA1LE".
Definition tm' := TM_from_str "1LB0RB_1RC1RB_1LD1RA_1RF0LE_0LA1LF_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM100.

Module TM101.
Definition tm := TM_from_str "1LB0RB_1RC1RB_1LD1RA_1RF0LE_0LA1LF_---1LD".
Definition tm' := TM_from_str "1LB0RB_1RC1RB_1LD1RA_0LE0LE_0LA1LF_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM101.

Module TM102.
Definition tm := TM_from_str "1RB1LF_1LC1RB_0LE1LD_1LB0RD_1RF---_1LA0LA".
Definition tm' := TM_from_str "1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM102.

Module TM103.
Definition tm := TM_from_str "1LB0RA_1RC0LE_1RE1RD_0RC0LA_1LD1RF_0RD---".
Definition tm' := TM_from_str "1LB1RB_1RC0LE_0RD0LA_1RE1RC_1LC1RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM103.

Module TM104.
Definition tm := TM_from_str "1RB0RC_1LC1RE_0LE0LD_1LC0LD_0RA0RF_1RA---".
Definition tm' := TM_from_str "1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM104.

Module TM105.
Definition tm := TM_from_str "1LB1LC_0LC---_0RD0LF_1RE1RD_0RA0RB_1LC0LC".
Definition tm' := TM_from_str "1LB1RD_0LC---_0RD0LF_1RE1RD_0RA0RB_1LC0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM105.

Module TM106.
Definition tm := TM_from_str "1RB0RE_1RC0RB_1RD0RF_1RE---_1LF1LE_1LA0LE".
Definition tm' := TM_from_str "1RB1LF_1RC0RB_1RD0RF_1RE---_1LF1LE_1LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM106.

Module TM107.
Definition tm := TM_from_str "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RA---".
Definition tm' := TM_from_str "1RB---_0RC0RB_1LD0RE_0LE1LA_1LF0LB_0RD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM107.

Module TM108.
Definition tm := TM_from_str "1RB---_0RC0RB_1LD0RE_0LE1LA_1LF0LB_0RD0LC".
Definition tm' := TM_from_str "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM108.

Module TM109.
Definition tm := TM_from_str "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RB---".
Definition tm' := TM_from_str "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM109.

Module TM110.
Definition tm := TM_from_str "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RE---".
Definition tm' := TM_from_str "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM110.

Module TM111.
Definition tm := TM_from_str "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RC---".
Definition tm' := TM_from_str "1RB0LC_0RC0RB_1LD0RF_0RD1LE_0LF---_1LA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM111.

Module TM112.
Definition tm := TM_from_str "1RB0LC_0RC0RB_1LD0RF_0RD1LE_0LF---_1LA0LB".
Definition tm' := TM_from_str "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM112.

Module TM113.
Definition tm := TM_from_str "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LE---".
Definition tm' := TM_from_str "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM113.

Module TM114.
Definition tm := TM_from_str "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RD---".
Definition tm' := TM_from_str "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM114.

Module TM115.
Definition tm := TM_from_str "1LB---_1RC0LF_0LA0RD_1RE1LB_1LB0RF_0RC0LA".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1LB_0RC1LF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM115.

Module TM116.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1LB_0RC1LF_0RB---".
Definition tm' := TM_from_str "1LB---_1RC0LF_0LE0RD_1RE1LB_1LB0RF_0RC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM116.

Module TM117.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LE_1LA---".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0RF_0RC0LE_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM117.

Module TM118.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0RF_0RC0LE_0LE---".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0RF_0RC0LE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM118.

Module TM119.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LE_1LB---".
Definition tm' := TM_from_str "1LB---_1RC0LF_0LA0RD_1RE1RA_1LF0RF_0RC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM119.

Module TM120.
Definition tm := TM_from_str "1LB---_1RC0LF_0LA0RD_1RE1RA_1LF0RF_0RC0LF".
Definition tm' := TM_from_str "1LB---_1RC0LF_0LA0RD_1RE1RA_0LD0RF_0RC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM120.

Module TM121.
Definition tm := TM_from_str "1LB---_1RC0LF_0LA0RD_1RE1RA_0LD0RF_0RC0LF".
Definition tm' := TM_from_str "1LB---_1RC0LF_0LA0RD_1RE1RA_1LB0RF_0RC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM121.

Module TM122.
Definition tm := TM_from_str "1LB0LD_1RC0LE_0LA0RD_1RA1RF_0RC0LE_0RE---".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LE_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM122.

Module TM123.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RE_0RC0LF_1LB---".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM123.

Module TM124.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LF_0RC---".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RE_0RC1LF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM124.

Module TM125.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RE_0RC1LF_0RB---".
Definition tm' := TM_from_str "1LB---_1RC0LF_0LA0RD_1RE1RF_1LB0RF_0RC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM125.

Module TM126.
Definition tm := TM_from_str "1LB---_1RC0LF_0LA0RD_1RE1RF_1LB0RF_0RC0LA".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RE_0RC0LF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM126.

Module TM127.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LF_1LB---".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LF0RD_1RA1RF_0RC0LF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM127.

Module TM128.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LF0RD_1RA1RF_0RC0LF_1LB---".
Definition tm' := TM_from_str "1LB---_1RC0LF_0LA0RD_1RE1RA_0LD0RF_0RC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM128.

Module TM129.
Definition tm := TM_from_str "1LB0LE_0RB1LC_1RD1LA_1RF0RE_0LC1RD_1LB---".
Definition tm' := TM_from_str "1LB---_1RC1LE_1RA0RD_0LE1RC_1RC1LF_1LB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM129.

Module TM130.
Definition tm := TM_from_str "1LB0LF_1RC1LE_1RA0RD_0LB1RC_1RC1LA_0LE---".
Definition tm' := TM_from_str "1LB0LF_1RC1LE_1RA0RD_0LE1RC_1RC1LA_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM130.

Module TM131.
Definition tm := TM_from_str "1LB0LF_1RC1LE_1RA0RD_0LE1RC_1RC1LA_0LE---".
Definition tm' := TM_from_str "1LB0LF_0RB1LC_1RD1LA_1RA0RE_0LC1RD_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM131.

Module TM132.
Definition tm := TM_from_str "1RB1LD_0RC0LF_0RD1RF_1RE0LE_1LA1LE_---1RB".
Definition tm' := TM_from_str "1RB1LE_1LC0RD_---1RB_0RE1RC_1RF0LF_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM132.

Module TM133.
Definition tm := TM_from_str "1LB0LA_1RC0RF_1RE1RD_0RB---_1LA1RB_0RB0LE".
Definition tm' := TM_from_str "1LB0LA_1RC0RD_1RE1RD_0RB0LF_1LA1RB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM133.

Module TM134.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1RE1RD_0RC---_1RF0RB_1LA0RD".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_1RE1RD_0RC---_1RF0RB_1LB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM134.

Module TM135.
Definition tm := TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1LB_1RA---".
Definition tm' := TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM135.

Module TM136.
Definition tm := TM_from_str "1RB0RE_0RC1RA_1LD1LA_1LB0LC_1RF1RC_---0LB".
Definition tm' := TM_from_str "1RB0RE_0RC1RA_1LD1LA_1LB0LC_1RF1RC_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM136.

Module TM137.
Definition tm := TM_from_str "1LB1RC_1RA1LB_1RD0RA_1LE0RF_1RB0LE_1RA---".
Definition tm' := TM_from_str "1LB1RC_1RA1LB_1RD0RA_1LE0RF_1RF0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM137.

Module TM138.
Definition tm := TM_from_str "1RB0LA_1RC1RA_0RD0RB_1LE1RF_0LE1LA_1RC---".
Definition tm' := TM_from_str "1RB0LA_1RC1RA_0RD0RB_1LE0RF_0LE1LA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM138.

Module TM139.
Definition tm := TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE---_1RF0RA_1RA1RA".
Definition tm' := TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE---_1RF1LA_1RA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM139.

Module TM140.
Definition tm := TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE---_1RF1LF_1RA1RC".
Definition tm' := TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE---_1RF0RA_1RA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM140.

Module TM141.
Definition tm := TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE---_1RF0RA_1RA1RC".
Definition tm' := TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE---_1RF1LA_1RA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM141.

Module TM142.
Definition tm := TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE---_1RF1LA_1RA0RB".
Definition tm' := TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE---_1RF0RA_1RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM142.

Module TM143.
Definition tm := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF1LE_0RB---_0RA1RC".
Definition tm' := TM_from_str "1RB1RF_1LC0LC_0RD0LB_1RE0LC_0RA1RC_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM143.

Module TM144.
Definition tm := TM_from_str "1RB1RF_1LC0LC_0RD0LB_1RE0LC_0RA1RC_1RE---".
Definition tm' := TM_from_str "1RB1RE_1LC0LD_0RB0LB_0RE0LB_1RF---_0RA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM144.

Module TM145.
Definition tm := TM_from_str "1RB1RE_1LC0LD_0RB0LB_0RE0LB_1RF---_0RA1RC".
Definition tm' := TM_from_str "1RB1RF_1LC0LC_0RD0LB_1LC1RE_0RA1RC_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM145.

Module TM146.
Definition tm := TM_from_str "1RB1RF_1LC0LC_0RD0LB_1LC1RE_0RA1RC_1RE---".
Definition tm' := TM_from_str "1RB1RF_1LC0LC_0RD0LB_1RE1RE_0RA1RC_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM146.

Module TM147.
Definition tm := TM_from_str "1RB1RF_1LC0LC_0RD0LB_1RE1RE_0RA1RC_1RE---".
Definition tm' := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM147.

Module TM148.
Definition tm := TM_from_str "1LB1RC_0LC0LE_0RD0RF_1RA0RB_1LB0LE_1RD---".
Definition tm' := TM_from_str "1LB0LA_0LC0LA_0RD0RF_1RE0RB_1LA1RC_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM148.

Module TM149.
Definition tm := TM_from_str "1LB0RE_1LC1RF_0RD0LC_1LA1RD_1RB0RE_---1LC".
Definition tm' := TM_from_str "1LB0RE_1LC0RF_0RD0LC_1LA1RD_1RB0RE_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM149.

Module TM150.
Definition tm := TM_from_str "1LB0LE_1LC0RC_1RD1LF_1RE0RD_1LA0LB_0LE---".
Definition tm' := TM_from_str "1LB0RC_1LC0RC_1RD1LF_1RE0RD_1LA0LB_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM150.

Module TM151.
Definition tm := TM_from_str "1LB0RC_1LC0RC_1RD1LF_1RE0RD_1LA0LB_0LE---".
Definition tm' := TM_from_str "1LB0LE_1LC0RC_1RD0LF_1RE0RD_1LA0LB_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM151.

Module TM152.
Definition tm := TM_from_str "1LB1LA_1LC0LA_1RD0RA_1RE0RD_0RF0RB_0LA---".
Definition tm' := TM_from_str "1LB1LA_1LC0LA_1RD1LB_1RE0RD_1RF0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM152.

Module TM153.
Definition tm := TM_from_str "1LB1LA_1LC0LA_1RD1LB_1RE0RD_1RF0RB_0LC---".
Definition tm' := TM_from_str "1LB1LA_1LC0LA_1RD1LB_1RE0RD_0RF0RB_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM153.

Module TM154.
Definition tm := TM_from_str "1LB1LA_1LC0LA_1RD1LB_1RE0RD_0RF0RB_0LA---".
Definition tm' := TM_from_str "1LB1LA_1LC0LA_1RD0RA_1RE0RD_1RF0RB_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM154.

Module TM155.
Definition tm := TM_from_str "1LB0LF_1LC1LE_1RD1LA_1RA0RD_0LA---_0LA0RC".
Definition tm' := TM_from_str "1LB0LE_1LC1LE_1RD1LA_1RA0RD_0LA0RF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM155.

Module TM156.
Definition tm := TM_from_str "1LB0LF_1RC1LA_1RD0RC_0RE0RA_1RF---_1LA1LF".
Definition tm' := TM_from_str "1LB0LF_1RC0RF_1RD0RC_0RE0RA_1RF---_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM156.

Module TM157.
Definition tm := TM_from_str "1LB1LF_1LC1LD_1RB---_0LA1RE_0RF0RD_1LA0RF".
Definition tm' := TM_from_str "1LB1LF_1LC1LE_1RD---_0RF0RE_0LA1RD_1LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM157.

Module TM158.
Definition tm := TM_from_str "1LB0RD_1LC1LE_1RA1LC_1LA0RC_0LF---_0RD1LB".
Definition tm' := TM_from_str "1LB0RD_1RC1LE_1RA1LC_1LA0RC_0LF---_0RD1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM158.

Module TM159.
Definition tm := TM_from_str "1LB0LF_1RC1LC_0RE0RD_0RB1RC_1LA1LE_0LB---".
Definition tm' := TM_from_str "1LB0LF_1RC1LC_0RE0RD_0RB0LD_1LA1LE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM159.

Module TM160.
Definition tm := TM_from_str "1LB0LF_1RC1LE_0RE0RD_0RB1RC_1LA0RD_0LB---".
Definition tm' := TM_from_str "1LB0LF_1RC1LE_0RE0RD_0RB0LD_1LA0RD_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM160.

Module TM161.
Definition tm := TM_from_str "1RB1LE_0RC0LB_1LD0RA_0LA0LD_0LF0RB_1LD---".
Definition tm' := TM_from_str "1RB1LE_0RC0LB_1LD0RA_0LA0LD_0LF0LA_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM161.

Module TM162.
Definition tm := TM_from_str "1LB0LA_1LC1LF_1RD0RC_0LD1RE_1LA0RC_---0LE".
Definition tm' := TM_from_str "1LB0LA_1LC1LF_1RD0RC_1LA1RE_1LA0RC_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM162.

Module TM163.
Definition tm := TM_from_str "1LB0RF_1LC1RD_1RB1RE_1RE0RD_0RA0LE_0RD---".
Definition tm' := TM_from_str "1LB1RF_1LC1RD_1RB1RE_1RE0RD_0RA0LE_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM163.

Module TM164.
Definition tm := TM_from_str "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA1LD_---1LD".
Definition tm' := TM_from_str "1RB1LE_0RC1RC_1LD0RD_0LE0LA_1RF0LB_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM164.

Module TM165.
Definition tm := TM_from_str "1RB1LE_0RC1RC_1LD0RD_0LE0LA_1RF0LB_1RB---".
Definition tm' := TM_from_str "1RB---_0RC1RC_1LD0RD_0LE0LF_1RA1LD_1RB1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM165.

Module TM166.
Definition tm := TM_from_str "1RB---_0RC1RC_1LD0RD_0LE0LF_1RA1LD_1RB1LE".
Definition tm' := TM_from_str "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM166.

Module TM167.
Definition tm := TM_from_str "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA1LD_---0LB".
Definition tm' := TM_from_str "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM167.

Module TM168.
Definition tm := TM_from_str "1LB0LA_0LC0LE_0RD---_1RE1RD_1RF0RD_1LA1RE".
Definition tm' := TM_from_str "1LB0LA_1LC0LD_1RB---_1RF0RE_1RD1RE_1LA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM168.

Module TM169.
Definition tm := TM_from_str "1LB0LA_1LC0LD_1RB---_1RF0RE_1RD1RE_1LA1RD".
Definition tm' := TM_from_str "1LB0LA_1LC0LE_0RD---_1LA1RE_1RD0RF_1RE1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM169.

Module TM170.
Definition tm := TM_from_str "1LB0LA_1LC0LE_0RD---_1LA1RE_1RD0RF_1RE1RF".
Definition tm' := TM_from_str "1LB0LA_1LC0LD_1RB---_1RF0RE_1RD1RE_1LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM170.

Module TM171.
Definition tm := TM_from_str "1LB0LA_1LC0LD_1RB---_1RF0RE_1RD1RE_1LA0LE".
Definition tm' := TM_from_str "1LB0LA_0LC0LE_0RD---_1RE1RD_1RF0RD_1LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM171.

Module TM172.
Definition tm := TM_from_str "1LB1LC_1RC0RE_1LF0RD_0LA1LD_1RB1RE_---1RD".
Definition tm' := TM_from_str "1LB1LC_1RC0RE_1LF0RD_0LA1LD_1RB1RE_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM172.

Module TM173.
Definition tm := TM_from_str "1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_1LB---".
Definition tm' := TM_from_str "1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM173.

Module TM174.
Definition tm := TM_from_str "1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0RA---".
Definition tm' := TM_from_str "1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM174.

Module TM175.
Definition tm := TM_from_str "1RB0LC_1RC0RB_1LD0RE_1LA0LD_1RB0RF_1LA---".
Definition tm' := TM_from_str "1RB0LC_1RC0RB_1LD0RE_1LA0LD_1RB1RF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM175.

Module TM176.
Definition tm := TM_from_str "1RB0LC_1RC0RB_1LD0RE_1LA0LD_1RB1RF_0RB---".
Definition tm' := TM_from_str "1RB0RF_1RC0RB_1LD0RA_1LE0LD_1RB0LC_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM176.

Module TM177.
Definition tm := TM_from_str "1LB---_1LC0LE_1RD1LF_1RE0RD_0RF0RD_0LB0LA".
Definition tm' := TM_from_str "1LB---_1LC0LD_1RD1LF_0RF0RE_1RD0RE_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM177.

Module TM178.
Definition tm := TM_from_str "1RB0LC_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---".
Definition tm' := TM_from_str "1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM178.

Module TM179.
Definition tm := TM_from_str "1LB1RE_1LC0LB_1LD0LE_1RA---_1RA0RF_1RE0RB".
Definition tm' := TM_from_str "1LB1RF_1LC0LB_0LD0LF_1RE---_1RF0RB_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM179.

Module TM180.
Definition tm := TM_from_str "1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RE".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_1LA0LA_0LF0RE_0RD1RB_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM180.

Module TM181.
Definition tm := TM_from_str "1RB1LC_1LA1RD_1LA0LA_0LF0RE_0RD1RB_---0RA".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_1LA0LA_1LF0RE_0RF1RB_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM181.

Module TM182.
Definition tm := TM_from_str "1RB1LC_1LA1RD_1LA0LA_1LF0RE_0RF1RB_---0RE".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_1LA0LA_1LF0RE_0RD1RB_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM182.

Module TM183.
Definition tm := TM_from_str "1RB1LC_1LA1RD_1LA0LA_1RB0RE_0RF1RB_---0RE".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_1LA0LA_1LF0RE_0RD1RB_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM183.

Module TM184.
Definition tm := TM_from_str "1RB1LC_1LA1RD_1LA0LA_1LF0RE_0RD1RB_---1RE".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_1LA0LA_0LF0RE_0RD1RB_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM184.

Module TM185.
Definition tm := TM_from_str "1LB1RF_1LC0LB_1RD1LC_1RA1RE_1RC0RD_0LD---".
Definition tm' := TM_from_str "1LB1RF_1LC0LB_1RD1LC_1RA1RE_1RC0RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM185.

Module TM186.
Definition tm := TM_from_str "1LB1RF_1LC0LB_1RD1LC_1RA1RE_1RC0RD_1RC---".
Definition tm' := TM_from_str "1LB1RF_1LC0LB_1RD1LC_1RA1RE_0LA0RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM186.

Module TM187.
Definition tm := TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LD_1RA---".
Definition tm' := TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1LA_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM187.

Module TM188.
Definition tm := TM_from_str "1RB1RA_0RC1RF_1RD---_0LE1LE_1RA1LD_1LD0LF".
Definition tm' := TM_from_str "1RB0RD_0RC1RF_1RD---_0LE1LE_1RA1LD_1LD0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM188.

Module TM189.
Definition tm := TM_from_str "1LB1LA_1LC0LA_1RD0RA_1RE0RD_1RF0RB_1RA---".
Definition tm' := TM_from_str "1LB1LA_1LC0LA_1RD1LB_1RE0RD_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM189.

Module TM190.
Definition tm := TM_from_str "1RB0LF_1RC0RB_1LD0LE_1LE0LC_1LA0RA_1RC---".
Definition tm' := TM_from_str "1RB1LF_1RC0RB_1LD0LE_1LE0LC_1LA0RA_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM190.

Module TM191.
Definition tm := TM_from_str "1RB1LF_1RC0RB_1LD0LE_1LE0LC_1LA0RA_0LC---".
Definition tm' := TM_from_str "1RB1LE_1RC0RB_1LD0LF_1LF0RA_0LC---_1LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM191.

Module TM192.
Definition tm := TM_from_str "1LB0RE_1RC1LD_1RA0RC_1LA1LE_0LF0LB_1RD---".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_1RA0RC_1LA1LE_1LF0LB_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM192.

Module TM193.
Definition tm := TM_from_str "1LB0RE_1RC1LD_1RA0RC_1LA1LE_1LF0LB_0RE---".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_1RA0RC_1LA1LE_0LF0LB_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM193.

Module TM194.
Definition tm := TM_from_str "1LB---_0LC1LA_0RD0LE_1LE1LF_0LF0RF_1RC1LB".
Definition tm' := TM_from_str "1LB---_0LC1LA_0RD0LE_1LE1RC_0LF0RF_1RC1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM194.

Module TM195.
Definition tm := TM_from_str "1LB1RD_0LC1LB_1LD1LF_1RE0RD_0LC1LA_0LE---".
Definition tm' := TM_from_str "1LB1RD_0LC0RE_1LD1LF_1RE0RD_0LC1LA_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM195.

Module TM196.
Definition tm := TM_from_str "1LB1RD_0LC1LE_1LD1LF_1RE0RD_0LC1LA_0LE---".
Definition tm' := TM_from_str "1LB1RE_0RB1LC_0LD1LA_1LE1LF_1RC0RE_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM196.

Module TM197.
Definition tm := TM_from_str "1LB1LE_0LC0LA_1RD1LF_0RD1RE_1LA0RE_1LB---".
Definition tm' := TM_from_str "1LB1LE_0LC0LA_1RD0LF_0RD1RE_1LA0RE_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM197.

Module TM198.
Definition tm := TM_from_str "1RB0RC_1LC0LB_1RD1LD_1LA0RE_1RF0RE_0RC---".
Definition tm' := TM_from_str "1RB1LA_1LC0LB_1RD1LD_1LA0RE_1RF0RE_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM198.

Module TM199.
Definition tm := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LD---".
Definition tm' := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM199.

Module TM200.
Definition tm := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LC---".
Definition tm' := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM200.

Module TM201.
Definition tm := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1LA---".
Definition tm' := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM201.

Module TM202.
Definition tm := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LB---".
Definition tm' := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM202.

Module TM203.
Definition tm := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1LD---".
Definition tm' := TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM203.

Module TM204.
Definition tm := TM_from_str "1LB0RE_1LC0LA_1LD1LF_1RA0LC_1RB1RA_1LC---".
Definition tm' := TM_from_str "1LB0RE_1LC0LA_1LD0LF_1RA0LC_1RB1RA_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM204.

Module TM205.
Definition tm := TM_from_str "1LB0RD_1LC0LA_0LD0LB_1RE0LF_1RB0RE_0RC---".
Definition tm' := TM_from_str "1LB0RD_1LC0LA_0LD0LB_1RE0LF_1RB0RE_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM205.

Module TM206.
Definition tm := TM_from_str "1LB0RD_1LC0LA_0LD0LB_1RE0LF_1RB0RE_1RE---".
Definition tm' := TM_from_str "1LB0RF_1LC0LA_0LD0LB_1RE0LF_1RB0RE_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM206.

Module TM207.
Definition tm := TM_from_str "1LB---_1LC0LF_0LD0LB_1RE1LA_1RB0RE_1LB0RD".
Definition tm' := TM_from_str "1LB0RF_1LC0LA_0LD0LB_1RE1LA_1RB0RE_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM207.

Module TM208.
Definition tm := TM_from_str "1LB0RD_1LC0LA_0LD0LB_1RE1LF_1RB0RE_0LD---".
Definition tm' := TM_from_str "1LB0RD_1LC0LA_0RD0LB_1RF1LE_0LD---_1RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM208.

Module TM209.
Definition tm := TM_from_str "1LB0RD_1LC0LA_0RD0LB_1RF1LE_0LD---_1RB0RF".
Definition tm' := TM_from_str "1LB0RD_1LC0LA_0LD0LB_1RE0LF_1RB0RE_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM209.

Module TM210.
Definition tm := TM_from_str "1LB---_0RC0LE_1LE1RD_0RE0RA_0LF0RB_1RB0LB".
Definition tm' := TM_from_str "1RB---_0RC0RA_0LD0RE_1RE0LE_0RF0LC_1LC1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM210.

Module TM211.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0LA_0RB1RC_0LA---".
Definition tm' := TM_from_str "1LB---_0LC0RD_1RD1RA_0RE0LE_1LB1RF_0RB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM211.

Module TM212.
Definition tm := TM_from_str "1RB0RF_1LC0LF_1LD0LC_1LE0LA_1LF---_1RA1RF".
Definition tm' := TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE0LA_1LF---_1RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM212.

Module TM213.
Definition tm := TM_from_str "1RB1RF_1LC1LF_---1LD_1LE0RA_1LF1LB_1RD0LD".
Definition tm' := TM_from_str "1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM213.

Module TM214.
Definition tm := TM_from_str "1RB0LB_0RC0LE_1RD0RC_1LB0RE_0LA0RF_0LA---".
Definition tm' := TM_from_str "1RB0LE_0RC---_1RD0RC_1LE0RF_0RC0LF_0LA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM214.

Module TM215.
Definition tm := TM_from_str "1RB0LE_0RC---_1RD0RC_1LE0RF_0RC0LF_0LA1RB".
Definition tm' := TM_from_str "1RB0LB_0RC0LE_1RD0RC_1LB0RE_0LA1RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM215.

Module TM216.
Definition tm := TM_from_str "1RB0LB_0RC0LE_1RD0RC_1LB0RE_0LA1RF_0RC---".
Definition tm' := TM_from_str "1RB0LB_0RC0LE_1RD0RC_1LB0RE_0LA1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM216.

Module TM217.
Definition tm := TM_from_str "1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1RD---".
Definition tm' := TM_from_str "1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM217.

Module TM218.
Definition tm := TM_from_str "1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_0LB---".
Definition tm' := TM_from_str "1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM218.

Module TM219.
Definition tm := TM_from_str "1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_0LB---".
Definition tm' := TM_from_str "1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM219.

Module TM220.
Definition tm := TM_from_str "1RB0LB_0RC0LE_1RD0RF_1LB0RE_0LA0RE_1RD---".
Definition tm' := TM_from_str "1RB0LB_0RC0LE_1RD0RF_1LB0RE_0LA0RE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM220.

Module TM221.
Definition tm := TM_from_str "1RB0LB_0RC0LE_1RD0RF_1LB0RE_0LA1RB_1RD---".
Definition tm' := TM_from_str "1RB0LB_0RC0LE_1RD0RF_1LB0RE_0LA1RB_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM221.

Module TM222.
Definition tm := TM_from_str "1LB0RC_1LC1RF_0LD1LD_1RE0LE_0RA0RB_---0RC".
Definition tm' := TM_from_str "1LB0RC_1LC---_0LD1LD_1RE0LE_0RA0RF_1LC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM222.

Module TM223.
Definition tm := TM_from_str "1LB0RC_1LC---_0LD1LD_1RE0LE_0RA0RF_1LC1RA".
Definition tm' := TM_from_str "1LB1RE_1LC---_0LD1LD_1RE0LE_0RA0RF_1LC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM223.

Module TM224.
Definition tm := TM_from_str "1LB1RE_1LC---_0LD1LD_1RE0LE_0RA0RF_1LC1RA".
Definition tm' := TM_from_str "1LB1RE_1LC1RF_0LD1LD_1RE0LE_0RA0RB_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM224.

Module TM225.
Definition tm := TM_from_str "1LB1RE_1LC1RF_0LD1LD_1RE0LE_0RA0RB_---0RC".
Definition tm' := TM_from_str "1LB0RC_1LC1RF_0LD1LD_1RE0LE_0RA0RB_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM225.

Module TM226.
Definition tm := TM_from_str "1RB0RA_0RC0LB_1LD0RF_1LE1RA_1RD1RB_0RA---".
Definition tm' := TM_from_str "1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM226.

Module TM227.
Definition tm := TM_from_str "1RB1RC_1LC1RF_0RA0LD_1LE0RD_1RA0LB_0RC---".
Definition tm' := TM_from_str "1RB1RC_1LC1RF_0RA0LD_1LE1RE_1RC0LB_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM227.

Module TM228.
Definition tm := TM_from_str "1RB0RF_0LC1RF_0LD1LC_0RE0LA_0LF---_1RA1RD".
Definition tm' := TM_from_str "1RB0RF_0LC1RF_0LD1LC_1RE0LA_1RB---_1RA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM228.

Module TM229.
Definition tm := TM_from_str "1RB0RF_1LC1RA_0LE0LD_0LB1LC_1RA0RA_0RE---".
Definition tm' := TM_from_str "1RB0RF_1LC1RA_0LE0LD_0LB0RD_1RA0RA_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 21 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM229.

Module TM230.
Definition tm := TM_from_str "1RB---_1LB0LC_0LD0RA_0LE1RA_0RF0LC_1RE1RC".
Definition tm' := TM_from_str "1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM230.

Module TM231.
Definition tm := TM_from_str "1LB1RA_1LC0RE_1LD1RF_0RA0LD_1RC0RE_---1LD".
Definition tm' := TM_from_str "1LB1RA_1LC0RE_1LD0RF_0RA0LD_1RC0RE_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM231.

Module TM232.
Definition tm := TM_from_str "1LB1LA_1RC0LF_0RD0RC_1LE0RE_0LB1LE_0LA---".
Definition tm' := TM_from_str "1LB1LA_1RC0LF_0RD0RC_1LE0RE_0LB0LC_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM232.

Module TM233.
Definition tm := TM_from_str "1RB0RA_1LC0RC_1LE0LD_1LC0LF_1RA1LC_0RB---".
Definition tm' := TM_from_str "1RB0RA_1LC0RC_1LE0LD_1LC0LF_1RA1LC_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM233.

Module TM234.
Definition tm := TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RB_1RF0LD_1LB---".
Definition tm' := TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RB_1RF0LD_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM234.

Module TM235.
Definition tm := TM_from_str "1LB0LA_1RC0RD_1RD0RB_1RE0LE_1LA0RF_1LB---".
Definition tm' := TM_from_str "1LB0LA_1RC0RF_1RF0LD_1LA1RE_0RB---_1RD0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM235.

Module TM236.
Definition tm := TM_from_str "1LB0LA_1RC0RF_1RF0LD_1LA1RE_0RB---_1RD0LD".
Definition tm' := TM_from_str "1LB0LA_1RC0RD_1RD0RB_1RE0LE_1LA1RF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM236.

Module TM237.
Definition tm := TM_from_str "1RB1LC_1LA1RD_1LA0LA_1LF0RE_0RD1RB_---1LB".
Definition tm' := TM_from_str "1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM237.

Module TM238.
Definition tm := TM_from_str "1LB0LC_0RC1RD_1LA1LD_1RB0RE_1RF1RC_---1RB".
Definition tm' := TM_from_str "1LB0LC_0RC1RD_1LA1LD_1RB0RE_1RF1RC_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM238.

Module TM239.
Definition tm := TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RA1LD_0LB0RA_1RD---".
Definition tm' := TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RA1LD_1RD0RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM239.

Module TM240.
Definition tm := TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RA1LD_1RD0RA_1RD---".
Definition tm' := TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RA1LD_1RD0RA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM240.

Module TM241.
Definition tm := TM_from_str "1LB1LA_1LC0LA_1RD0LE_---1LE_0RF1RE_1RB1RC".
Definition tm' := TM_from_str "1LB1LA_1LC0LA_1RD0LE_---1RE_0RF1RE_1RB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM241.

Module TM242.
Definition tm := TM_from_str "1RB1RE_1RC1LB_0RD1RA_1LA---_1LF0RC_0RD0LF".
Definition tm' := TM_from_str "1RB1RE_1RC1LB_1RD1RA_1LB---_1LF0RC_1RD0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM242.

Module TM243.
Definition tm := TM_from_str "1RB1RA_0RC1RF_1RD---_0LE1LE_1RA1LD_1RD0LF".
Definition tm' := TM_from_str "1RB0RD_0RC1RF_1RD---_0LE1LE_1RA1LD_1RD0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM243.

Module TM244.
Definition tm := TM_from_str "1RB0RD_0RC1RC_1RD0LF_0LE1LE_1RA1LD_---0LC".
Definition tm' := TM_from_str "1RB1RA_0RC1RC_1RD0LF_0LE1LE_1RA1LD_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM244.

Module TM245.
Definition tm := TM_from_str "1LB1LA_1RC0RF_1LA1RD_1RB1RE_1LD0RC_---0LA".
Definition tm' := TM_from_str "1LB1LA_1RC0RF_1LA1RD_1RB1RE_0RC0RC_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM245.

Module TM246.
Definition tm := TM_from_str "1LB1LA_1RC0RF_1LA1RD_1RB1RE_0RC0RC_---0LA".
Definition tm' := TM_from_str "1LB1LA_1RC0RF_1LA1RD_1RB1RE_0RC0LD_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM246.

Module TM247.
Definition tm := TM_from_str "1LB0RD_0LC---_0RD0LF_1RE1RD_0RA1RE_0LB1LA".
Definition tm' := TM_from_str "1LB0RD_0LC---_0RD0LF_1RE1RD_0RA0LD_0LB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM247.

Module TM248.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD0LA_1RA1RE_0LE0RF_1RA---".
Definition tm' := TM_from_str "1LB0RC_1LC0LA_0RD0LA_1RA1RE_0LE0RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM248.

Module TM249.
Definition tm := TM_from_str "1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0LC---".
Definition tm' := TM_from_str "1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM249.

Module TM250.
Definition tm := TM_from_str "1LB0RD_0LC---_1RD0LF_0RE0LD_0LA1RF_0RA1RB".
Definition tm' := TM_from_str "1LB0RD_0LC---_1RD0LF_0RE0LA_0LA1RF_0RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM250.

Module TM251.
Definition tm := TM_from_str "1LB0RD_0LC---_1RD0LF_0RE0LF_0LA1RF_0RA1RB".
Definition tm' := TM_from_str "1LB0RD_0LC---_1RD0LF_0RE1LB_0LA1RF_0RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM251.

Module TM252.
Definition tm := TM_from_str "1LB0RD_0LC---_1RD0LF_0RE1RF_0LA1RF_0RA1RB".
Definition tm' := TM_from_str "1LB0RD_0LC---_1RD0LF_0RE1LD_0LA1RF_0RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM252.

Module TM253.
Definition tm := TM_from_str "1RB0RA_0RC0RF_1RD0LC_1LE---_1LF1LE_1RA0LE".
Definition tm' := TM_from_str "1RB0RA_0RC0RF_1RD1LD_1LE---_1LF1LE_1RA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM253.

Module TM254.
Definition tm := TM_from_str "1RB0RC_1LC1LD_1RD0LB_1LF1RE_1RA0RE_---0LB".
Definition tm' := TM_from_str "1RB0RC_1LC1LD_1RD0LB_0LF1RE_1RA0RE_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM254.

Module TM255.
Definition tm := TM_from_str "1RB0RA_1LC0RD_---0LD_1LE0LF_1RA1LB_0LF1RB".
Definition tm' := TM_from_str "1RB0RA_1LC0RD_---1RD_1LF1LE_1RE0LD_1RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM255.

Module TM256.
Definition tm := TM_from_str "1RB0RA_1LC0RD_---1RD_1LF1LE_1RE0LD_1RA1LB".
Definition tm' := TM_from_str "1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RF0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM256.

Module TM257.
Definition tm := TM_from_str "1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RF0LD".
Definition tm' := TM_from_str "1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM257.

Module TM258.
Definition tm := TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA0LA_1RA0RF_1LA---".
Definition tm' := TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA0LA_1RA1RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM258.

Module TM259.
Definition tm := TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA0LA_1RA1RF_1RA---".
Definition tm' := TM_from_str "1RB0RE_1LC0LE_1LD0LC_1RA0LA_1RA1RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM259.

Module TM260.
Definition tm := TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA0LA_1RA1RF_1RB---".
Definition tm' := TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA0LA_1RA1RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM260.

Module TM261.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LD0RD_1LA0LE_1LD1LF_0RA---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LD0RD_1LA0LE_1LD1LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM261.

Module TM262.
Definition tm := TM_from_str "1RB1LA_1RC1LD_1LA0RE_1RF0LA_0LA0RD_---0RD".
Definition tm' := TM_from_str "1RB1LA_1RC1LD_1LA0RE_1RE0LA_0LF0RD_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM262.

Module TM263.
Definition tm := TM_from_str "1RB0LF_1RC0RB_0RD0RA_1RE1LE_1LF---_1LA1LF".
Definition tm' := TM_from_str "1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM263.

Module TM264.
Definition tm := TM_from_str "1RB0LA_1RC1LB_1LB1RD_1RE0RC_1LA0RF_1RC---".
Definition tm' := TM_from_str "1RB0LA_1RC---_1LD1RE_1RC1LD_1RF0RC_1LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM264.

Module TM265.
Definition tm := TM_from_str "1LB1RD_1LC0LB_1RA0LE_1RC1RE_0RF0RA_1LD---".
Definition tm' := TM_from_str "1LB---_1LC0LB_1RD0LF_1LB1RE_1RC1RF_0RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM265.

Module TM266.
Definition tm := TM_from_str "1LB---_1LC0LB_1RD0LF_1LB1RE_1RC1RF_0RA0RD".
Definition tm' := TM_from_str "1LB1RD_1LC0LB_1RA0LE_1RC1RE_1RF0RA_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM266.

Module TM267.
Definition tm := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_0RF0LF_0RB---".
Definition tm' := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_0RF1LC_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM267.

Module TM268.
Definition tm := TM_from_str "1LB1LA_0RC0LB_1RF0RD_1RE1RC_0LD---_1RA1RF".
Definition tm' := TM_from_str "1LB1LA_0RC0LB_1RF0RD_0RE1RC_1LC---_1RA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM268.

Module TM269.
Definition tm := TM_from_str "1RB0LD_1RC0RE_1LA0RB_0LF1LA_1RC---_0RA0LA".
Definition tm' := TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LF0RE_0LC---_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM269.

Module TM270.
Definition tm := TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LF0RE_0LC---_0RA0LA".
Definition tm' := TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LF1LA_0LC---_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM270.

Module TM271.
Definition tm := TM_from_str "1LB0RD_1RC0LF_0RE0LD_1RC1RD_1RA---_0LB1LA".
Definition tm' := TM_from_str "1LB0RF_1RC0LE_0RD1RC_1RA---_0LB1LA_1RC1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM271.

Module TM272.
Definition tm := TM_from_str "1RB0RA_1RC0RE_1LD---_1RA1LE_1LD0LF_1LE0LA".
Definition tm' := TM_from_str "1RB0RA_0RC0RE_1LD---_1LE0LA_1LF0LD_1RA1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM272.

Module TM273.
Definition tm := TM_from_str "1LB---_1RC1LE_0RE0RD_0LB0RC_1LA0LF_1RC1LB".
Definition tm' := TM_from_str "1LB---_1RC1LE_0RE0RD_0LB0RC_1LA0LF_0RD1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM273.

Module TM274.
Definition tm := TM_from_str "1LB---_1RC1LE_0RE0RD_0LB0RC_1LA0LF_0RD1LB".
Definition tm' := TM_from_str "1LB---_1RC1LE_0RE0RD_1LC0RC_1LA0LF_1RC1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM274.

Module TM275.
Definition tm := TM_from_str "1LB---_1RC1LE_0RE0RD_1LC0RC_1LA0LF_1RC1LB".
Definition tm' := TM_from_str "1LB---_1RC1LF_0RF0RD_0LE0RC_1RC1LB_1LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM275.

Module TM276.
Definition tm := TM_from_str "1LB0RE_1LC1LB_1RD0LA_1RA1RC_0RC0RF_0RC---".
Definition tm' := TM_from_str "1LB0RE_1LC1LB_1RD0LA_1RA1RC_0RC1RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM276.

Module TM277.
Definition tm := TM_from_str "1LB0RA_1LC1LA_1LD1LE_1RC---_0LB1RF_1RB0RE".
Definition tm' := TM_from_str "1LB0RA_1LC1LA_1LD1LF_1RE---_1RB0RF_0LB1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM277.

Module TM278.
Definition tm := TM_from_str "1LB0LD_0LC1LF_1RD---_0RE1RE_1LA1RD_1RD0RF".
Definition tm' := TM_from_str "1LB1LA_0LC1LF_1RD---_0RE1RE_1LA1RD_1RD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM278.

Module TM279.
Definition tm := TM_from_str "1LB0LD_0LC1LC_1RD0RF_0RE1RE_1LA1RD_---0RC".
Definition tm' := TM_from_str "1LB1LA_0LC1LC_1RD0RF_0RE1RE_1LA1RD_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM279.

Module TM280.
Definition tm := TM_from_str "1LB0LD_0LC1LF_1RD---_0RE1RE_1LA0RB_1RD0RF".
Definition tm' := TM_from_str "1LB1LA_0LC1LF_1RD---_0RE1RE_1LA0RB_1RD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM280.

Module TM281.
Definition tm := TM_from_str "1LB0LD_0LC1LC_1RD0RF_0RE1RE_1LA0RB_---0RC".
Definition tm' := TM_from_str "1LB1LA_0LC1LC_1RD0RF_0RE1RE_1LA0RB_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM281.

Module TM282.
Definition tm := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_1RF1LC_0LD---".
Definition tm' := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_0RF1LC_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM282.

Module TM283.
Definition tm := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_0RF1LC_1LC---".
Definition tm' := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_1RF0LE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM283.

Module TM284.
Definition tm := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_1RF0LE_0LD---".
Definition tm' := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_0RF0LE_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM284.

Module TM285.
Definition tm := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_0RF0LE_1LC---".
Definition tm' := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_1RF1LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM285.

Module TM286.
Definition tm := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_1RF1LF_1LA---".
Definition tm' := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_1RF1LC_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM286.

Module TM287.
Definition tm := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_0RF1LC_1LB---".
Definition tm' := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_1RF1LC_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM287.

Module TM288.
Definition tm := TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RB_0RF0LD_1LC---".
Definition tm' := TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RB_1RF0LD_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM288.

Module TM289.
Definition tm := TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RB_1RF0LD_0LD---".
Definition tm' := TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RB_1RF0LD_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM289.

Module TM290.
Definition tm := TM_from_str "1RB---_1LC1RE_1RD0LC_0LE0RE_1RF1LD_1RB0RA".
Definition tm' := TM_from_str "1RB---_1LC1RE_1LD0LC_0LE0LE_1RF1LD_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM290.

Module TM291.
Definition tm := TM_from_str "1RB---_1LC1RE_1LD0LC_0LE0LE_1RF1LD_1RB0RA".
Definition tm' := TM_from_str "1RB0RF_1LC1RE_1LD0LC_1RE0LE_1RA1LD_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM291.

Module TM292.
Definition tm := TM_from_str "1RB0RF_1LC1RE_1LD0LC_1RE0LE_1RA1LD_1RB---".
Definition tm' := TM_from_str "1RB---_1LC1RE_1RD0LC_0LE0LE_1RF1LD_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM292.

Module TM293.
Definition tm := TM_from_str "1RB---_1LC1RE_1RD0LC_0LE0LE_1RF1LD_1RB0RA".
Definition tm' := TM_from_str "1RB0RF_1LC1RE_1LD0LC_0LE0RE_1RA1LD_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM293.

Module TM294.
Definition tm := TM_from_str "1RB1RA_1LC1LB_0RD0LC_1RA0RE_1RF1RD_1RA---".
Definition tm' := TM_from_str "1RB1RA_1LC1LB_0RD0LC_1RA0RE_1RF1RD_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM294.

Module TM295.
Definition tm := TM_from_str "1LB0RB_0RC0LE_1LD1RC_0RD1RA_1LA1LF_0RB---".
Definition tm' := TM_from_str "1LB0RB_0RC0LE_1LD1RC_0RD1RA_1LA0LF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM295.

Module TM296.
Definition tm := TM_from_str "1LB0RB_0RC0LE_1LD1RC_0RD1RA_1LA0LF_1RE---".
Definition tm' := TM_from_str "1LB0RB_0RC0LE_1RA1RD_0RB1RD_1LA1LF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM296.

Module TM297.
Definition tm := TM_from_str "1LB0RB_0RC0LE_1RA1RD_0RB1RD_1LA1LF_0RB---".
Definition tm' := TM_from_str "1LB0RB_0RC0LE_1LD1RC_0RD1RA_1LA0LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM297.

Module TM298.
Definition tm := TM_from_str "1LB0RB_0RC0LE_1LD1RC_0RD1RA_1LA0LF_1LA---".
Definition tm' := TM_from_str "1LB0RB_0RC0LE_1RA1RD_0RB1RD_1LA0LF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM298.

Module TM299.
Definition tm := TM_from_str "1LB0RB_0RC0LE_1RA1RD_0RB1RD_1LA0LF_1RE---".
Definition tm' := TM_from_str "1LB0RB_0RC0LE_1RA1RD_0RB1RD_1LA0LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM299.

Module TM300.
Definition tm := TM_from_str "1LB0RB_0RC0LE_1RA1RD_0RB0RF_1LA0LE_1LC---".
Definition tm' := TM_from_str "1LB0RB_0RC0LE_1RA1RD_0RB1RF_1LA0LE_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM300.

Module TM301.
Definition tm := TM_from_str "1LB0RB_0RC0LE_1RA1RD_0RB1RF_1LA0LE_0RB---".
Definition tm' := TM_from_str "1LB0RB_0RC0LF_1RA1RD_0LD1RE_0RB---_1LA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM301.

Module TM302.
Definition tm := TM_from_str "1LB0RB_0RC0LF_1RA1RD_0LD1RE_0RB---_1LA0LF".
Definition tm' := TM_from_str "1LB0RB_0RC0LE_1RA1RD_0RB1RF_1LA0LE_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM302.

Module TM303.
Definition tm := TM_from_str "1LB0RB_0RC0LF_1RA1RD_0LD1RE_0RB---_1LA1LE".
Definition tm' := TM_from_str "1LB0RB_0RC0LE_1RA1RD_0RB1RF_1LA1LD_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM303.

Module TM304.
Definition tm := TM_from_str "1LB0RB_0RC0LE_1RA1RD_0RB1RF_1LA1LD_0LC---".
Definition tm' := TM_from_str "1LB0RB_0RC0LE_1RA1RD_0RB1RF_1LA1LF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM304.

Module TM305.
Definition tm := TM_from_str "1LB0RB_0RC0LE_1RA1RD_0RB1RF_1LA1LF_0RB---".
Definition tm' := TM_from_str "1LB0RB_0RC0LE_1RA1RD_0RB1RF_1LA1LD_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM305.

Module TM306.
Definition tm := TM_from_str "1RB1RC_1LA---_0RE1LD_1RF0LC_1RA1RF_1RE0LF".
Definition tm' := TM_from_str "1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM306.

Module TM307.
Definition tm := TM_from_str "1RB1RE_1RC1LD_0RD0RC_1LE0LF_1LB---_1RC0LA".
Definition tm' := TM_from_str "1RB1RE_1RC0LA_0RD0RC_1LE0LB_1LF---_1RC1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM307.

Module TM308.
Definition tm := TM_from_str "1LB1RD_1RC---_1LE0LA_1RC0RD_1RD1LF_1LC0LE".
Definition tm' := TM_from_str "1LB1RB_1RC---_1LD0LA_1RF1LE_1LC0LD_1RC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM308.

Module TM309.
Definition tm := TM_from_str "1RB1RC_0LC1LF_0RF1RD_0LE---_1RA0LC_1LD0RA".
Definition tm' := TM_from_str "1RB1RD_0LC1LE_1RA0LD_0RE1RF_1LB0RA_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM309.

Module TM310.
Definition tm := TM_from_str "1RB0RE_0RC0RA_1LD0RF_1LA0LD_1RA0LC_0LA---".
Definition tm' := TM_from_str "1RB0RE_0RC0RA_1LD1RF_1LA0LD_1RA0LC_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM310.

Module TM311.
Definition tm := TM_from_str "1RB0RE_0RC0RA_1LD1RF_1LA0LD_1RA0LC_0RC---".
Definition tm' := TM_from_str "1RB0RF_0LC0RA_1LE1RD_0RC---_1LA0LE_1RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM311.

Module TM312.
Definition tm := TM_from_str "1RB0RE_0RC0RA_1LD1RF_1LA0LD_1RA0LC_1RA---".
Definition tm' := TM_from_str "1RB0RE_0RC0RA_1LD1RE_1LA0LD_1RA0LF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM312.

Module TM313.
Definition tm := TM_from_str "1LB1LC_1RC0LA_1LA0RD_1RC0RE_0LE0LF_0RB---".
Definition tm' := TM_from_str "1LB1LC_1RC0LA_1LA0RD_1RC0RE_0LE0LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM313.

Module TM314.
Definition tm := TM_from_str "1LB1LC_1RC0LA_1LA0RD_1RC0RE_0LE0LF_0RD---".
Definition tm' := TM_from_str "1LB1LC_1RC0LA_1LA0RD_0LE0RF_0RB---_0LF0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM314.

Module TM315.
Definition tm := TM_from_str "1RB1LC_0LC1RE_1RD1LD_1LA0LC_0RF0RA_---0RE".
Definition tm' := TM_from_str "1RB1LD_1LC1RC_0RF0RA_1RE1LE_1LA0LD_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM315.

Module TM316.
Definition tm := TM_from_str "1RB1LD_1RC1RF_1RD0LB_0LE1LA_---1LA_0RB1RC".
Definition tm' := TM_from_str "1RB1LD_1RC0RF_1RD0RB_0LE1LA_---1LA_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM316.

Module TM317.
Definition tm := TM_from_str "1RB1LD_1RC0RF_1RD0RB_0LE1LA_---1LA_1LB0LA".
Definition tm' := TM_from_str "1RB1LD_1RC1RF_1RD0RB_0LE1LA_---1LA_0RB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM317.

Module TM318.
Definition tm := TM_from_str "1RB1LD_1RC1RF_1RD0RB_0LE1LA_---1LA_0RB1RC".
Definition tm' := TM_from_str "1RB1LD_1RC1RF_1RD0RB_0LE1LA_---1LA_1LF1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM318.

Module TM319.
Definition tm := TM_from_str "1RB1LE_0RC1LE_0RD1LC_1LD0LA_---1LF_1RB0LF".
Definition tm' := TM_from_str "1RB1LE_0RC1LE_0RD0LA_1LD0LA_---1LF_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM319.

Module TM320.
Definition tm := TM_from_str "1RB1LE_0RC1LE_0RD0LA_1LD0LA_---1LF_1RB0LF".
Definition tm' := TM_from_str "1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM320.

Module TM321.
Definition tm := TM_from_str "1RB0LD_1RC0RF_0RD1RA_1LE0RB_0LA0RA_0LD---".
Definition tm' := TM_from_str "1RB0LD_1RC1RF_0RD1RA_1LE0RB_0LA0RA_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM321.

Module TM322.
Definition tm := TM_from_str "1LB1RE_1LC1LA_0RD0RB_1RB1RD_1LF0RA_---0LE".
Definition tm' := TM_from_str "1LB1RE_1LC1LA_0RD1LB_1RB1RD_1LF0RA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM322.

Module TM323.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF0RE_0RD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RB_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM323.

Module TM324.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RB_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0RB_1LD0LF_1RB1LE_1LC0LD_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM324.

Module TM325.
Definition tm := TM_from_str "1RB---_1RC0RB_1LD0LF_1RB1LE_1LC0LD_0LA0RF".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF1RB_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM325.

Module TM326.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF1RB_1RD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RB_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM326.

Module TM327.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RB_1RC---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM327.

Module TM328.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RF_1RC---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF1RB_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM328.

Module TM329.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF0RF_0LA---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RB_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM329.

Module TM330.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF1RB_1RA---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF0RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM330.

Module TM331.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF0RF_0LA---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF1RB_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM331.

Module TM332.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF1RB_1LC---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF1RB_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM332.

Module TM333.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF1RB_1LA---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RB_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM333.

Module TM334.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF1RB_1RE---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM334.

Module TM335.
Definition tm := TM_from_str "1RB1LE_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LC".
Definition tm' := TM_from_str "1RB1LF_0RC0RB_0LD0LA_1RE---_1LA0LC_1LE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM335.

Module TM336.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_0LF0RD_1RB---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM336.

Module TM337.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_1LD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_0LF0RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM337.

Module TM338.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_1RA---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM338.

Module TM339.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_1LC---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM339.

Module TM340.
Definition tm := TM_from_str "1RB---_1RC0RB_1LD1LF_1RB1LE_1LC0LD_1LA0RE".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_0LF0RD_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM340.

Module TM341.
Definition tm := TM_from_str "1RB1LF_0RC0RB_0LD0LA_1RE---_1LA1LC_1LE0LA".
Definition tm' := TM_from_str "1RB1LE_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM341.

Module TM342.
Definition tm := TM_from_str "1RB1LE_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA1LC".
Definition tm' := TM_from_str "1RB1LE_0RC0RB_1LD0LA_1LE---_1LF1RF_1LA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM342.

Module TM343.
Definition tm := TM_from_str "1RB1LE_0RC0RB_1LD0LA_1LE---_1LF1RF_1LA1LC".
Definition tm' := TM_from_str "1RB1LF_0RC0RB_0LD0LA_1RE---_1LA1LC_1LE1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM343.

Module TM344.
Definition tm := TM_from_str "1RB1RE_1LC1LB_1RD0LC_0RA---_0LF0RF_0RA1RA".
Definition tm' := TM_from_str "1RB0RF_1LC1LB_1RD0LC_0RE---_1RB1RA_0RE1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM344.

Module TM345.
Definition tm := TM_from_str "1RB0RF_1LC1LB_1RD0LC_0RE---_1RB1RA_0RE1RE".
Definition tm' := TM_from_str "1RB1RF_1LC1LB_---0LD_1RE0LD_0RA1RA_1RB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM345.

Module TM346.
Definition tm := TM_from_str "1RB1RF_1LC1LB_---0LD_1RE0LD_0RA1RA_1RB0RE".
Definition tm' := TM_from_str "1RB1RF_1LC1LB_---0LD_1RE0LD_0RA1RA_0LE0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM346.

Module TM347.
Definition tm := TM_from_str "1LB1RD_1RC0LA_1LC1LA_1RF0RE_1RA0RB_---0LE".
Definition tm' := TM_from_str "1LB1RD_1RC0LA_1LC1LA_0RF0RE_1RA0RB_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM347.

Module TM348.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1LF0LE_1LC0RA".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1LF0LE_1RC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM348.

Module TM349.
Definition tm := TM_from_str "1LB0LD_0LC1LF_1RD---_0RE1RE_1LA1RD_1LD0RF".
Definition tm' := TM_from_str "1LB1LA_0LC1LF_1RD---_0RE1RE_1LA1RD_1LD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM349.

Module TM350.
Definition tm := TM_from_str "1RB0RE_1RC0RB_1LD0RD_1LA0LE_1LD1LF_1LD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LD0RD_1LA0LE_1LD1LF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM350.

Module TM351.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LD0RD_1LA0LE_1LD1LF_1LD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LD0RD_1LA0LE_1LD0LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM351.

Module TM352.
Definition tm := TM_from_str "1LB1RC_1RA1RD_1RD0RC_0RE0LD_1LA0RF_0RC---".
Definition tm' := TM_from_str "1LB1RC_1RA1RD_1RD0RC_0RE0LD_1LA1RF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM352.

Module TM353.
Definition tm := TM_from_str "1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0RB_---0LC".
Definition tm' := TM_from_str "1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM353.

Module TM354.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1RA0LD_1LC0LE_0LF0RA_---1RC".
Definition tm' := TM_from_str "1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM354.

Module TM355.
Definition tm := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_0RF1LC_0LD---".
Definition tm' := TM_from_str "1RB---_1LC1RE_1LD0LC_1RB0RF_1RD0RB_1RA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM355.

Module TM356.
Definition tm := TM_from_str "1LB1RF_1LC1LD_1RB0LF_---1LE_1RA0LB_1RE0RA".
Definition tm' := TM_from_str "1LB1RE_1LC1LF_1LD0LE_1RA0LB_1RD0RA_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM356.

Module TM357.
Definition tm := TM_from_str "1LB0RE_0LC---_1RC0LD_0LB1LA_1RF1RE_0RA0LE".
Definition tm' := TM_from_str "1LB0RE_0LC---_1RC0LD_0LB1LA_1RF1RE_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM357.

Module TM358.
Definition tm := TM_from_str "1RB0LB_0RC0RD_1LD0RE_0LA0LD_0RF---_1RC1RF".
Definition tm' := TM_from_str "1RB0LB_0RC1RB_1LD0RE_0LA0LD_0RF---_1RC1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM358.

Module TM359.
Definition tm := TM_from_str "1LB---_1LC1LB_1RD0LB_1RE0RD_0RF0RC_1RA0LF".
Definition tm' := TM_from_str "1LB---_1LC1LB_1RD0LB_1RE0RD_0RF0RC_1RA1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM359.

Module TM360.
Definition tm := TM_from_str "1LB0LD_1LC0LA_1RD1LB_1RE0RD_1RF0RB_1LC---".
Definition tm' := TM_from_str "1LB0LD_1LC0LA_1RD1LB_1RE0RD_0RF0RB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM360.

Module TM361.
Definition tm := TM_from_str "1RB1LC_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---".
Definition tm' := TM_from_str "1RB1LC_1LC0RD_1RE0LD_0RE0LF_0LB0RA_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM361.

Module TM362.
Definition tm := TM_from_str "1RB1LC_1LC0RD_1RE0LD_0RE0LF_0LB0RA_1LC---".
Definition tm' := TM_from_str "1RB1LC_1LC0RD_1RE0LD_0RE0LF_0LF0RA_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM362.

Module TM363.
Definition tm := TM_from_str "1RB1LC_1LC0RD_1RE0LD_0RE0LF_0LF0RA_1LC---".
Definition tm' := TM_from_str "1RB1LC_1LC0RD_1RE0LD_0RE1LF_0LB0RA_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM363.

Module TM364.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LD---".
Definition tm' := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM364.

Module TM365.
Definition tm := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LA---".
Definition tm' := TM_from_str "1RB1RE_1LC0RC_0RD0LC_0LE0RA_1LF---_1RD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM365.

Module TM366.
Definition tm := TM_from_str "1RB1RE_1LC0RC_0RD0LC_0LE0RA_1LF---_1RD0LC".
Definition tm' := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LF0RA_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM366.

Module TM367.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LF0RA_1LC---".
Definition tm' := TM_from_str "1RB1RC_0LA0RE_1LD---_1RF0LE_0RF0LE_0LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM367.

Module TM368.
Definition tm := TM_from_str "1RB1RC_0LA0RE_1LD---_1RF0LE_0RF0LE_0LC0RA".
Definition tm' := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM368.

Module TM369.
Definition tm := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LB---".
Definition tm' := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM369.

Module TM370.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LB---".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM370.

Module TM371.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0RD---".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM371.

Module TM372.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LC---".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM372.

Module TM373.
Definition tm := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LA---".
Definition tm' := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LF0RA_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM373.

Module TM374.
Definition tm := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LD---".
Definition tm' := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM374.

Module TM375.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LB---".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM375.

Module TM376.
Definition tm := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LB_1LF0RA_0RD---".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM376.

Module TM377.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0RD---".
Definition tm' := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LB_1LF0RA_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM377.

Module TM378.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LB_1LF0RA_0RD---".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM378.

Module TM379.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LD---".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM379.

Module TM380.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LD---".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM380.

Module TM381.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_1LC---".
Definition tm' := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LF0RA_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM381.

Module TM382.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LF0RA_1LC---".
Definition tm' := TM_from_str "1RB1RC_0LA0RE_1LD---_1RF0LE_0RF0LC_0LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM382.

Module TM383.
Definition tm := TM_from_str "1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_1LC---".
Definition tm' := TM_from_str "1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM383.

Module TM384.
Definition tm := TM_from_str "1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---".
Definition tm' := TM_from_str "1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LF0RA_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM384.

Module TM385.
Definition tm := TM_from_str "1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LF0RA_1LC---".
Definition tm' := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM385.

Module TM386.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---".
Definition tm' := TM_from_str "1RB1RD_1LC0RD_1RE0LD_0RE1LF_0LB0RA_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM386.

Module TM387.
Definition tm := TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RE_0RA0RB_1RD---".
Definition tm' := TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RE_0RA0RB_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM387.

Module TM388.
Definition tm := TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RE_0RA0RF_0LC1RB".
Definition tm' := TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RE_0RA0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM388.

Module TM389.
Definition tm := TM_from_str "1LB0LA_1RC0LE_1RD0RC_1LA0RB_1LA1LF_0LA---".
Definition tm' := TM_from_str "1LB0LA_1RC0LE_1RD0RC_1LA0RB_1LA0LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM389.

Module TM390.
Definition tm := TM_from_str "1LB0LA_1RC0LE_1RD0RC_1LA0RB_1LA0LF_1RD---".
Definition tm' := TM_from_str "1LB0LA_1RC0LE_1RD0RC_1LA0RB_1LA0LF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM390.

Module TM391.
Definition tm := TM_from_str "1LB0LA_1RC0LD_1RD0RC_1LA0RE_1RC1RF_0RC---".
Definition tm' := TM_from_str "1LB---_1RC0LD_1RD0RC_1LE0RF_1LB0LE_1RC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM391.

Module TM392.
Definition tm := TM_from_str "1LB---_1RC0LD_1RD0RC_1LE0RF_1LB0LE_1RC0RA".
Definition tm' := TM_from_str "1LB---_1RC0RA_1RD0RC_1LE0RB_1LF0LE_1RC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM392.

Module TM393.
Definition tm := TM_from_str "1LB---_1RC1LB_1LE1RD_1RB0RC_1RF0LE_1LB0RA".
Definition tm' := TM_from_str "1LB1RF_1RC1LB_1LE1RD_1RB0RC_1RA0LE_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM393.

Module TM394.
Definition tm := TM_from_str "1LB1RF_1RC1LD_0RE1RA_1LB0LB_---1RD_1RA0RC".
Definition tm' := TM_from_str "1LB0LB_1RC1LA_0RE1RD_0LE1RF_---1RA_1RD0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM394.

Module TM395.
Definition tm := TM_from_str "1RB1LF_1LC1RA_1LE0RD_1RC0RD_0RA0LC_0LE---".
Definition tm' := TM_from_str "1RB1LF_1LC1RA_1RD0RC_1LE0RC_0RA0LD_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM395.

Module TM396.
Definition tm := TM_from_str "1RB1LF_1LC1RA_1RD0RC_1LE0RC_0RA0LD_0LE---".
Definition tm' := TM_from_str "1RB---_1LC1RA_1LE0RD_1RC0RD_0LF0LC_0RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM396.

Module TM397.
Definition tm := TM_from_str "1LB1LA_0RC0LB_1RF0RD_0RE1RC_0LF---_1RA0LD".
Definition tm' := TM_from_str "1LB1LA_0RC0LB_1RF0RD_1RE1RC_1LB---_1RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM397.

Module TM398.
Definition tm := TM_from_str "1LB1LA_0RC0LB_1RF0RD_1RE1RC_1LB---_1RA1RF".
Definition tm' := TM_from_str "1LB1LA_0RC0LB_1RF0RD_0RE1RC_0LF---_1RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM398.

Module TM399.
Definition tm := TM_from_str "1LB1LA_0RC0LB_1RF0RD_0RE1RC_0LF---_1RA1RF".
Definition tm' := TM_from_str "1LB---_0RC0LB_1RE0RD_1RA1RC_1RF0LD_1LB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM399.

Module TM400.
Definition tm := TM_from_str "1LB1LD_0RC0RA_1RA1RC_1LA1RE_1LF0RD_---0LE".
Definition tm' := TM_from_str "1LB1LD_0RC1LA_1RA1RC_1LA1RE_1LF0RD_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM400.

Module TM401.
Definition tm := TM_from_str "1RB0LD_1LC0RE_1LA0RD_1LC1LD_---0RF_0RB1RA".
Definition tm' := TM_from_str "1RB0LF_1LC0RD_1LA1LC_---0RE_0RB1RA_1LC1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM401.

Module TM402.
Definition tm := TM_from_str "1LB0LF_1RC1LE_0RD0RC_1LD0LB_1LA0LB_1RD---".
Definition tm' := TM_from_str "1LB1LF_1RC1LE_0RD0RC_1LD0LB_1LA0RA_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM402.

Module TM403.
Definition tm := TM_from_str "1LB1LF_1RC1LE_0RD0RC_1LD0LB_1LA0RA_0LB---".
Definition tm' := TM_from_str "1LB0LF_1RC1LE_0RD0RC_1LD0LB_1LA0RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM403.

Module TM404.
Definition tm := TM_from_str "1LB0LF_1RC1LE_0RD0RC_1LD0LB_1LA0RA_1RD---".
Definition tm' := TM_from_str "1LB1LF_1RC1LE_0RD0RC_1LD0LB_1LA0LB_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM404.

Module TM405.
Definition tm := TM_from_str "1LB1LF_1RC1LE_0RD0RC_1LD0LB_1LA0LB_0LB---".
Definition tm' := TM_from_str "1LB1LF_1RC1LE_0RD0RC_1LD0LB_1LA0LB_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM405.

Module TM406.
Definition tm := TM_from_str "1LB0LF_1RC1LE_0RD0RC_1LD0LB_1LA0LB_1RA---".
Definition tm' := TM_from_str "1LB1LF_1RC1LE_0RD0RC_1LD0LB_1LA0LB_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM406.

Module TM407.
Definition tm := TM_from_str "1LB1LF_1RC1LE_0RD0RC_1LD0LB_1LA0LB_0RB---".
Definition tm' := TM_from_str "1LB1LF_1RC1LE_0RD0RC_1LD0LB_0RA0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM407.

Module TM408.
Definition tm := TM_from_str "1LB1LF_1RC1LE_0RD0RC_1LD0LB_0RA0LB_1LA---".
Definition tm' := TM_from_str "1LB1LF_1RC1LE_0RD0RC_1LD0LB_1LA0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM408.

Module TM409.
Definition tm := TM_from_str "1LB---_1RC1LE_0RD0RC_1LD0LB_1LF0LB_1LB1LA".
Definition tm' := TM_from_str "1LB0LF_1RC1LE_0RD0RC_1LD0LB_1LA0LB_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM409.

Module TM410.
Definition tm := TM_from_str "1LB0LF_1RC1LE_0RD0RC_1LD0LB_1LA0LB_0RE---".
Definition tm' := TM_from_str "1LB---_1RC1LE_0RD0RC_1LD0LB_1LF0LB_0RF1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM410.

Module TM411.
Definition tm := TM_from_str "1RB1LE_1RC0RB_1RD0LF_1LA0LC_1LD0LA_---1RB".
Definition tm' := TM_from_str "1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM411.

Module TM412.
Definition tm := TM_from_str "1LB0LA_1RC0LD_0RD0RB_1LA0RE_1RF---_1LF1RB".
Definition tm' := TM_from_str "1LB0LA_1RC0LD_0RD0RB_1LA0RE_1RF---_0LD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM412.

Module TM413.
Definition tm := TM_from_str "1LB0LA_1RC0LD_0RD0RB_1LA1RE_0LE1RF_0RC---".
Definition tm' := TM_from_str "1LB0LA_1RC0LD_0RD0RB_1LA1RE_0RC1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM413.

Module TM414.
Definition tm := TM_from_str "1LB0LA_1RC0LD_0RD0RB_1LA1RE_0RC1RF_0LD---".
Definition tm' := TM_from_str "1LB0LA_1RC0LD_0RD0RB_1LA1RE_0RC1RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM414.

Module TM415.
Definition tm := TM_from_str "1LB1RA_1RC0LE_1RF1RD_0LA0RC_1RB1LA_---0RA".
Definition tm' := TM_from_str "1LB0RC_1RC0LD_1RF1RA_1RB1LE_1LB1RE_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM415.

Module TM416.
Definition tm := TM_from_str "1RB1RE_0LC0RE_1RD1LC_---1LA_1RA0LF_0RC1LE".
Definition tm' := TM_from_str "1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM416.

Module TM417.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_1LB---".
Definition tm' := TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB1LF_0RB0LE_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM417.

Module TM418.
Definition tm := TM_from_str "1RB1RA_0RC0RD_1LD1RA_0LE---_0RA0LF_1LE0LE".
Definition tm' := TM_from_str "1RB1RA_0RC0RD_1LD1LE_0LE---_0RA0LF_1LE0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM418.

Module TM419.
Definition tm := TM_from_str "1RB0RF_1LC0RD_---1LD_0LE1LD_1LA1LB_1RA1RF".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_---1RD_0LE1LD_1LA1LB_1RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM419.

Module TM420.
Definition tm := TM_from_str "1LB---_1LC0RC_0RD0LF_1LE1RD_0RE1RB_1LB0LA".
Definition tm' := TM_from_str "1LB---_1LC0RC_0RD0LF_1RB1RE_0RC1RE_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM420.

Module TM421.
Definition tm := TM_from_str "1RB0RE_1LC1RA_1LD1LC_1RB0LC_0RF1RB_---1RE".
Definition tm' := TM_from_str "1RB0LC_1LC1RD_1LA1LC_1LF0RE_0RF1RB_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM421.

Module TM422.
Definition tm := TM_from_str "1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA0RE".
Definition tm' := TM_from_str "1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM422.

Module TM423.
Definition tm := TM_from_str "1RB1RD_1LC0RC_1RA1LD_0RE0LB_---1LF_0RF1RC".
Definition tm' := TM_from_str "1RB1RD_1LC0RC_1RA1LD_1RE0LB_---0LF_1RC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM423.

Module TM424.
Definition tm := TM_from_str "1RB1RD_1LC0RC_1RA1LD_1RE0LB_---0LF_1RC0RF".
Definition tm' := TM_from_str "1RB---_1LC0RC_1RF1LD_0RE0LB_---1RC_1RB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM424.

Module TM425.
Definition tm := TM_from_str "1RB---_1LC0RC_1RF1LD_0RE0LB_---1RC_1RB1RD".
Definition tm' := TM_from_str "1RB1RD_1LC0RF_1RA1LD_1RE0LB_---1LB_1RA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM425.

Module TM426.
Definition tm := TM_from_str "1RB1RD_1LC0RF_1RA1LD_1RE0LB_---1LB_1RA1RC".
Definition tm' := TM_from_str "1RB0LF_1LC0RC_1RA1LD_0RE0LB_---1RC_1RD1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM426.

Module TM427.
Definition tm := TM_from_str "1RB0LF_1LC0RC_1RA1LD_0RE0LB_---1RC_1RD1RF".
Definition tm' := TM_from_str "1RB1RD_1LC0RF_1RA1LD_0RE0LB_---1RC_1RA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM427.

Module TM428.
Definition tm := TM_from_str "1RB1RD_1LC0RF_1RA1LD_0RE0LB_---1RC_1RA1RC".
Definition tm' := TM_from_str "1RB1RA_1LC0RC_1RF1LD_0RE0LB_---1RC_0LA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM428.

Module TM429.
Definition tm := TM_from_str "1RB0LC_1LA1RD_1LA0LC_0RE---_0RF1RF_0RA0LC".
Definition tm' := TM_from_str "1RB1LC_1LA1RE_0RD1RF_0RA0LB_0RC---_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM429.

Module TM430.
Definition tm := TM_from_str "1RB1LC_1LA1RE_0RD1RF_0RA0LB_0RC---_0RA0LA".
Definition tm' := TM_from_str "1RB1LC_1LA1RF_0RD1RD_0RA0LE_1LA1LC_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM430.

Module TM431.
Definition tm := TM_from_str "1RB1LC_1LA1RF_0RD1RD_0RA0LE_1LA1LC_0RC---".
Definition tm' := TM_from_str "1RB0LC_1LC1RD_1LA0LC_0RE---_0RF1RF_0RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM431.

Module TM432.
Definition tm := TM_from_str "1RB0LC_1LC1RD_1LA0LC_0RE---_0RF1RF_0RA0LC".
Definition tm' := TM_from_str "1RB0LD_1LC1RE_0RA0LD_1LA0LD_0RF---_0RC1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM432.

Module TM433.
Definition tm := TM_from_str "1RB0LD_1LC1RE_0RA0LD_1LA0LD_0RF---_0RC1RC".
Definition tm' := TM_from_str "1RB1LD_1LC1RF_1LA1LD_0RE1RE_0RA0LC_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM433.

Module TM434.
Definition tm := TM_from_str "1RB0LC_1LC1RF_1LA1LD_0RE1RE_0RA0LC_0RD---".
Definition tm' := TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RE---_0RF1RF_0RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM434.

Module TM435.
Definition tm := TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RE---_0RF1RF_0RA0LC".
Definition tm' := TM_from_str "1RB1LF_1LC1RE_0RA0LD_1LA0LD_0RF---_0RC1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM435.

Module TM436.
Definition tm := TM_from_str "1RB0LD_1LC1RE_0RA0LD_1LA1LF_0RF---_0RC1RC".
Definition tm' := TM_from_str "1RB0LC_1LA1RD_1LA1LE_0RE---_0RF1RF_0RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM436.

Module TM437.
Definition tm := TM_from_str "1RB0LC_1LA1RD_1LA1LE_0RE---_0RF1RF_0RA0LC".
Definition tm' := TM_from_str "1RB1LC_1LA1RF_0RD1RD_0RA0LE_1LA0LE_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM437.

Module TM438.
Definition tm := TM_from_str "1RB0LC_1LC0RF_1LA1LD_0RE0LC_---1LB_1RB0RD".
Definition tm' := TM_from_str "1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 30 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM438.

Module TM439.
Definition tm := TM_from_str "1LB0RF_1RC0LD_1RA1RC_---0LE_1RA1LE_0RA1RC".
Definition tm' := TM_from_str "1LB0RC_1RC0LE_0RA1RD_1RA1RD_---0LF_1RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 30 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM439.

Module TM440.
Definition tm := TM_from_str "1LB0LE_1RC0LA_1RA1RD_1RA---_0LF0RB_0RC1LE".
Definition tm' := TM_from_str "1LB0LE_1RC0LA_0LC1RD_1RA---_0LF0RB_0RD1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 30 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM440.

Module TM441.
Definition tm := TM_from_str "1LB0LE_1RC0LA_0LC1RD_1RA---_0LF0RB_0RD1LE".
Definition tm' := TM_from_str "1LB0LE_1RC0LA_1RA0RD_0LB---_0LF0RB_0RC1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 30 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM441.

Module TM442.
Definition tm := TM_from_str "1LB0LE_1RC0LA_1RA0RD_0LB---_0LF0RB_0RC1LE".
Definition tm' := TM_from_str "1LB0LE_1RC0LA_1RA1RD_1RA---_0LF0RB_0RD1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 30 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM442.

Module TM443.
Definition tm := TM_from_str "1RB1LE_0RC0RA_0RD0RF_1LD1LA_0LA0LE_1RB---".
Definition tm' := TM_from_str "1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 30 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM443.

Module TM444.
Definition tm := TM_from_str "1RB0LA_1RC---_0LD1RD_0RB0RE_0RF1RC_1LF0LA".
Definition tm' := TM_from_str "1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 30 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM444.

Module TM445.
Definition tm := TM_from_str "1RB0RD_1RC---_0LA1RA_0RE1RC_1LE0LF_1RB0LF".
Definition tm' := TM_from_str "1RB0RD_1RC---_0LA1RA_0RE1RC_1LE0LF_0RC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 30 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM445.

Module TM446.
Definition tm := TM_from_str "1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0RC".
Definition tm' := TM_from_str "1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 30 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM446.

Module TM447.
Definition tm := TM_from_str "1RB0RB_1LC0LE_0RF1LD_1RA0LB_1RA0RE_---0RC".
Definition tm' := TM_from_str "1RB0RB_1LC0LE_0RF1LD_1RA0LB_1RA0RD_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 31 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM447.

Module TM448.
Definition tm := TM_from_str "1LB1LE_1RC1LF_1RA0RD_1RE1LD_0LA0RC_0LA---".
Definition tm' := TM_from_str "1LB1LE_1RC1LF_1RA0RD_1RE1LD_0LA0RC_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 31 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM448.

Module TM449.
Definition tm := TM_from_str "1RB1RC_1LA0LE_1RD1RC_1LB0RA_---0LF_1RD1LF".
Definition tm' := TM_from_str "1RB1RC_1RC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 31 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM449.

Module TM450.
Definition tm := TM_from_str "1RB1RC_1RC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF".
Definition tm' := TM_from_str "1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 31 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM450.

Module TM451.
Definition tm := TM_from_str "1RB0LB_0LC1RE_---1LD_0RD1LA_0RF1RF_1RA0LB".
Definition tm' := TM_from_str "1RB0LB_0LC1RE_---1LD_1RB1LA_0RF1RF_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 31 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM451.

Module TM452.
Definition tm := TM_from_str "1RB0LB_0LC1RE_---1LD_1RB1LA_0RF1RF_1RA0LB".
Definition tm' := TM_from_str "1RB1LF_0LC1RD_---1LA_0RE1RE_1RF0LB_1RB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 31 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM452.

Module TM453.
Definition tm := TM_from_str "1RB1LF_0LC1RD_---1LA_0RE1RE_1RF0LB_1RB1LD".
Definition tm' := TM_from_str "1RB1LE_0LC1RE_---1LD_0RD1LA_0RF1RF_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 31 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM453.

Module TM454.
Definition tm := TM_from_str "1RB1LE_0RC0RF_1LD1RD_1LA0LB_1RC0LD_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC1RF_1LD1RD_1LA0LB_1RC0LD_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 31 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM454.

Module TM455.
Definition tm := TM_from_str "1RB---_1RC1LF_1LD1RE_1LB0LD_1RA0RC_0LE0LE".
Definition tm' := TM_from_str "1RB0LE_1RC1LA_1LD1RE_1LB0LD_1RF0RC_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 31 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM455.

Module TM456.
Definition tm := TM_from_str "1LB1RB_1LC0RA_0RD1LF_---1RE_1RB1RE_1LD0LB".
Definition tm' := TM_from_str "1LB0LC_1LC0RA_0RD1LE_1RB1RD_1LF0LB_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 32 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM456.

Module TM457.
Definition tm := TM_from_str "1LB0LC_1LC0RA_0RD1LE_1RB1RD_1LF0LB_---1RD".
Definition tm' := TM_from_str "1LB1RB_1LC0RA_0RD1LE_1RB1RD_1LF0LB_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 32 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM457.

Module TM458.
Definition tm := TM_from_str "1RB0LA_0RC1LA_0LD1RE_1LA0RB_0LE1RF_0RD---".
Definition tm' := TM_from_str "1RB0LA_0RC1LA_0LD1RE_1LA0RB_0RD1RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 32 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM458.

Module TM459.
Definition tm := TM_from_str "1RB0RA_1RC0LE_1LD1RC_1RA1LE_1LF0LD_1LC---".
Definition tm' := TM_from_str "1RB0RA_1LC0LE_1LD1RC_1RA1LE_1LF0LD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 32 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM459.

Module TM460.
Definition tm := TM_from_str "1LB1RB_1LC0LD_0RA1LF_0LE1RD_---1RC_1RA0LB".
Definition tm' := TM_from_str "1LB1RB_1LC0LD_0RA1LE_1LF1RC_1RF0LB_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 32 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM460.

Module TM461.
Definition tm := TM_from_str "1LB1RB_1LC0LD_0RA1LE_1LF1RC_1RF0LB_---1RB".
Definition tm' := TM_from_str "1LB1RB_1LC0LD_0RA1LE_1LF1RC_1RA0LB_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 32 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM461.

Module TM462.
Definition tm := TM_from_str "1LB1RB_1LC0LD_0RA1LE_1LF1RC_1RA0LB_---1RB".
Definition tm' := TM_from_str "1LB1RB_1LC0LD_0RA1LE_0LF1RC_1RA0LB_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 32 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM462.

Module TM463.
Definition tm := TM_from_str "1RB1RA_1RC1LB_1LD0RA_0RA0LE_---0LF_0RC0LB".
Definition tm' := TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LC0LE_---0LF_1RD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 32 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM463.

Module TM464.
Definition tm := TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LC0LE_---0LF_1RD0LB".
Definition tm' := TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RA0LE_---0LF_0RD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 32 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM464.

Module TM465.
Definition tm := TM_from_str "1LB0RD_1RC1LC_---1LA_1RF1LE_0LD1LD_0RA1RA".
Definition tm' := TM_from_str "1LB0RC_0LC1LF_1RD1LE_0RA1RA_0LC1LC_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 32 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM465.

Module TM466.
Definition tm := TM_from_str "1LB0RC_0LC1LF_1RD1LE_0RA1RA_0LC1LC_---1LA".
Definition tm' := TM_from_str "1LB0RC_0RC1LF_1RE1LD_0LC1LC_0RA1RA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 32 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM466.

Module TM467.
Definition tm := TM_from_str "1LB0RE_0LC1LC_0LD1RA_1RD0RA_0RF1RC_---1LD".
Definition tm' := TM_from_str "1LB0RE_0LC1LC_0LD1RA_1RD0RA_1RF1RC_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 32 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM467.

Module TM468.
Definition tm := TM_from_str "1LB0LA_1RC1LF_0RD0RC_0LE0LB_1RA---_1LA1LD".
Definition tm' := TM_from_str "1LB0LA_1RC1LF_0RD0RC_1LE0LB_1LF---_1LA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 32 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM468.

Module TM469.
Definition tm := TM_from_str "1RB1LE_1RC1RA_0LD0LB_1LE1LD_1RF0LA_---0RE".
Definition tm' := TM_from_str "1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 32 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM469.

Module TM470.
Definition tm := TM_from_str "1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---0RA".
Definition tm' := TM_from_str "1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 33 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM470.

Module TM471.
Definition tm := TM_from_str "1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA1LF".
Definition tm' := TM_from_str "1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 33 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM471.

Module TM472.
Definition tm := TM_from_str "1RB0RF_1RC1LC_1LD1RA_---0LE_1RB0LB_1RE0LF".
Definition tm' := TM_from_str "1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 33 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM472.

Module TM473.
Definition tm := TM_from_str "1LB1RE_1LC0LB_1LD0RE_1RA1LD_1RF0RA_1RD---".
Definition tm' := TM_from_str "1LB1RE_1LC0LB_1RD0RE_1RA1LD_1RF0RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 33 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM473.

Module TM474.
Definition tm := TM_from_str "1LB1LC_1RC0RF_1LF0RD_1LE1RB_1RF---_1RD0LA".
Definition tm' := TM_from_str "1LB0RD_1RC0RF_1LF0RD_0LE1RB_1LC---_1RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 33 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM474.

Module TM475.
Definition tm := TM_from_str "1LB0RD_1RC0RF_1LF0RD_0LE1RB_1LC---_1RD0LA".
Definition tm' := TM_from_str "1LB1LC_1RC0RF_1LF0RD_0LE1RB_1LC---_1RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 33 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM475.

Module TM476.
Definition tm := TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0RA0RF_0LB---".
Definition tm' := TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0RA1RF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 34 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM476.

Module TM477.
Definition tm := TM_from_str "1LB0RE_1RC0LB_0LD1RA_0RA1RE_0RF---_0LA1RD".
Definition tm' := TM_from_str "1LB0RF_1RC0LB_0RD1RA_0LA1RE_0RA1RF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 34 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM477.

Module TM478.
Definition tm := TM_from_str "1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD1RF_0LB---".
Definition tm' := TM_from_str "1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD1RF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 34 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM478.

Module TM479.
Definition tm := TM_from_str "1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD1RF_1LA---".
Definition tm' := TM_from_str "1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 34 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM479.

Module TM480.
Definition tm := TM_from_str "1RB0RE_1LC0RA_1RF0RD_---1LE_0LB1LE_1LD1RC".
Definition tm' := TM_from_str "1RB0RE_1LC0RA_1RF1RD_---1LA_0LB1LE_1LE1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 34 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM480.

Module TM481.
Definition tm := TM_from_str "1RB0RE_1LC0RA_1RF1RD_---1LA_0LB1LE_1LE1RC".
Definition tm' := TM_from_str "1RB0RE_1LC0RA_1RF0RD_---1LE_0LB1LE_1LE1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 34 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM481.

Module TM482.
Definition tm := TM_from_str "1RB1RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0LC---".
Definition tm' := TM_from_str "1RB---_1RC0LD_1RD0RF_1LB1LE_0LB0RE_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 34 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM482.

Module TM483.
Definition tm := TM_from_str "1RB0LE_1LB1RC_1RF1RD_1LA0RA_1LC1LD_---1RA".
Definition tm' := TM_from_str "1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 34 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM483.

Module TM484.
Definition tm := TM_from_str "1RB0LA_0RC---_1RD1RE_1LA1LD_0LF0RF_0RC1RC".
Definition tm' := TM_from_str "1RB0LA_0RC1RC_1RD1RF_1LE1LD_---0LA_0LB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 34 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM484.

Module TM485.
Definition tm := TM_from_str "1RB0LA_0RC1RC_1RD1RF_1LE1LD_---0LA_0LB0RB".
Definition tm' := TM_from_str "1RB0LA_0RC1RC_1RD1RF_1LE1LD_---0LA_1RD0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 34 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM485.

Module TM486.
Definition tm := TM_from_str "1RB0LA_0RC1RC_1RD1RF_1LE1LD_---0LA_1RD0RB".
Definition tm' := TM_from_str "1RB0LA_0RC---_1RD1RE_1LA1LD_1RD0RF_0RC1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 34 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM486.

Module TM487.
Definition tm := TM_from_str "1RB1RA_1LC0RC_---0LD_0LE0LF_1RE0RA_0LF1LB".
Definition tm' := TM_from_str "1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 34 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM487.

Module TM488.
Definition tm := TM_from_str "1RB0RE_1RC0LE_1LD1LC_0RA0LD_1RF1RA_1RC---".
Definition tm' := TM_from_str "1RB0RE_1RC0LE_1LD1LC_0RA0LD_0RF1RA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 35 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM488.

Module TM489.
Definition tm := TM_from_str "1RB0RE_1RC0LE_1LD1LC_0RA0LD_0RF1RA_0LA---".
Definition tm' := TM_from_str "1RB0RE_1RC1RB_1LD1LC_0RA0LD_1RF1RA_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 35 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM489.

Module TM490.
Definition tm := TM_from_str "1RB0RE_1RC1RB_1LD1LC_0RA0LD_1RF1RA_0LB---".
Definition tm' := TM_from_str "1RB1RE_1RC---_1LD1LC_0RE0LD_1RF0RA_1RC1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 35 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM490.

Module TM491.
Definition tm := TM_from_str "1RB0RE_1RC0LE_1LD1LC_0RA0LD_1RF1RA_0LC---".
Definition tm' := TM_from_str "1RB0RE_1RC1RB_1LD1LC_0RA0LD_1RF1RA_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 35 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM491.

Module TM492.
Definition tm := TM_from_str "1RB0RE_1RC0LE_1LD1LC_0RA0LD_1RF1RA_1RA---".
Definition tm' := TM_from_str "1RB0RE_1RC1RB_1LD1LC_0RA0LD_1RF1RA_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 35 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM492.

Module TM493.
Definition tm := TM_from_str "1LB1RF_0LC0LB_0RD1RA_1RC0RE_0RA---_1RA1LC".
Definition tm' := TM_from_str "1LB1RF_0LC0LB_0RD1RA_1RC0RE_0RA---_1RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 35 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM493.

Module TM494.
Definition tm := TM_from_str "1LB0RB_0RC1LE_---1RD_1RE0RB_0LF0RD_1LD1LA".
Definition tm' := TM_from_str "1LB0LF_0RC1LE_---1RD_1RE0RB_0LF0RD_1LD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 35 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM494.

Module TM495.
Definition tm := TM_from_str "1LB0LB_1RB0RC_1LD1RC_1LE0LA_1LF1LA_---0RA".
Definition tm' := TM_from_str "1LB0LB_1RB0RC_1LD1RC_1LE0LA_0LF1LA_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 35 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM495.

Module TM496.
Definition tm := TM_from_str "1RB1RF_1LC0RA_1RA0LD_0LE1LC_0RC0LC_0LB---".
Definition tm' := TM_from_str "1RB1RF_1LC0RA_1RA0LD_0LE0RF_0RC0LC_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 36 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM496.

Module TM497.
Definition tm := TM_from_str "1RB1RF_1LC0RA_1RA0LD_0LE0RF_0RC0LC_0LB---".
Definition tm' := TM_from_str "1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 36 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM497.

Module TM498.
Definition tm := TM_from_str "1LB1LE_1RC0RA_1RD0RC_1LA0LF_1LD---_1RC1LB".
Definition tm' := TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0LF_1LD---_1RC1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 36 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM498.

Module TM499.
Definition tm := TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0LF_1LD---_1RC1LB".
Definition tm' := TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0LF_1RF---_1RC1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 36 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM499.

Module TM500.
Definition tm := TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0LF_1RF---_1RC1LB".
Definition tm' := TM_from_str "1LB0LE_1RC1LD_1RD0RC_1LA0LF_1RA---_1RC1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 36 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM500.

Module TM501.
Definition tm := TM_from_str "1LB0LE_1RC1LD_1RD0RC_1LA0LF_1RA---_1RC1LB".
Definition tm' := TM_from_str "1LB1LE_1RC0RF_1RD0RC_1LA0LB_1LD---_0LA1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 36 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM501.

Module TM502.
Definition tm := TM_from_str "1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0LB_---0LD".
Definition tm' := TM_from_str "1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 36 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM502.

Module TM503.
Definition tm := TM_from_str "1LB1LB_0RB1LC_1RD0LE_1LA1RE_1LF0RD_---1LD".
Definition tm' := TM_from_str "1LB1RC_0RB1LC_1RD0LE_1LA1RE_1LF0RD_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 36 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM503.

Module TM504.
Definition tm := TM_from_str "1LB1RC_0RB1LC_1RD0LE_1LA1RE_1LF0RD_---1LD".
Definition tm' := TM_from_str "1LB1RF_1RC1LF_1LA1RD_1LE0RC_---1LC_1RC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 36 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM504.

Module TM505.
Definition tm := TM_from_str "1LB1RF_1RC1LF_1LA1RD_1LE0RC_---1LC_1RC0LD".
Definition tm' := TM_from_str "1LB1LB_1RC1LF_1LA1RD_1LE0RC_---1LC_0RA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 36 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM505.

Module TM506.
Definition tm := TM_from_str "1LB1LB_1RC1LF_1LA1RD_1LE0RC_---1LC_0RA0LD".
Definition tm' := TM_from_str "1LB1LB_1RC1LF_1LA1RD_1LE0RC_---1LC_1RC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 36 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM506.

Module TM507.
Definition tm := TM_from_str "1RB---_1LC1LB_0RD0LC_1RE0RF_1RB0LF_1RA1RD".
Definition tm' := TM_from_str "1RB1RA_1LC1LB_0RD0LC_1RA0RE_1RF1RD_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 37 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM507.

Module TM508.
Definition tm := TM_from_str "1RB1RA_1LC1LB_0RD0LC_1RA0RE_1RF1RD_0LA---".
Definition tm' := TM_from_str "1RB1RA_1LC1LB_0RD0LC_1RA0RE_1RF1RD_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 37 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM508.

Module TM509.
Definition tm := TM_from_str "1RB1RA_1LC1LB_0RD0LC_1RA0RE_1RF1RD_1RB---".
Definition tm' := TM_from_str "1RB1RA_1LC1LB_0RD0LC_1RA0RE_0RF1RD_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 37 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM509.

Module TM510.
Definition tm := TM_from_str "1RB1RA_1LC1LB_0RD0LC_1RA0RE_0RF1RD_0LD---".
Definition tm' := TM_from_str "1RB0LE_1LC1LB_0RD0LC_1RA0RE_0RF1RD_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 37 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM510.

Module TM511.
Definition tm := TM_from_str "1RB0LC_1RC1RF_1LA0LD_0LE0RA_0RF1LD_1RC---".
Definition tm' := TM_from_str "1RB0LC_1RC1RF_1LA0LD_0LE0RA_0RB1LD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 37 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM511.

Module TM512.
Definition tm := TM_from_str "1RB0LC_1RC1RF_1LA0LD_0LE0RA_0RB1LD_1RC---".
Definition tm' := TM_from_str "1RB0LD_0LB1RC_1RD---_1LA0LE_0LF0RA_0RC1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 37 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM512.

Module TM513.
Definition tm := TM_from_str "1RB0LD_0LB1RC_1RD---_1LA0LE_0LF0RA_0RC1LE".
Definition tm' := TM_from_str "1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 37 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM513.

Module TM514.
Definition tm := TM_from_str "1LB1LD_0RC0RA_1LA1RC_1LA1RE_1LF0RD_---0LE".
Definition tm' := TM_from_str "1LB1LD_0RC1LA_1LA1RC_1LA1RE_1LF0RD_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 37 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM514.

Module TM515.
Definition tm := TM_from_str "1LB---_0RC0LB_1LA1RD_1RE1RF_1RB0RF_1RE0RA".
Definition tm' := TM_from_str "1LB---_0RC0LB_1LA1RD_0LD1RE_1RF0RA_1RB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 37 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM515.

Module TM516.
Definition tm := TM_from_str "1LB1RB_1LC0RB_1RA0LD_---0LE_0LF0RC_1RA1LB".
Definition tm' := TM_from_str "1LB1RB_1LC0RB_1RA0LD_---0LE_0LF0RF_1RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 37 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM516.

Module TM517.
Definition tm := TM_from_str "1LB0RA_0LC1LD_0RD1LE_1RA0LB_0LD1LF_0LC---".
Definition tm' := TM_from_str "1LB0RA_0LC1LD_0RD1LE_1RA0LB_0LD0LF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 37 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM517.

Module TM518.
Definition tm := TM_from_str "1RB1RA_1LC1RA_0LD0LC_0RE1RB_1RD0RF_0RB---".
Definition tm' := TM_from_str "1RB1LD_1LC1RA_0LD0LC_0RE1RB_1RD0RF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 38 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM518.

Module TM519.
Definition tm := TM_from_str "1RB1RD_0LC0LA_0RA1LC_1RA1LE_1RF0LD_---0RE".
Definition tm' := TM_from_str "1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 38 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM519.

Module TM520.
Definition tm := TM_from_str "1RB0LE_1LC1LB_0RD0LC_1RA0RE_1RF1RD_0LC---".
Definition tm' := TM_from_str "1RB1RA_1LC1LB_0RD0LC_1RA0RE_1RF1RD_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 39 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM520.

Module TM521.
Definition tm := TM_from_str "1LB1RA_0RB1RC_1LD0RD_0RA0LE_1LC0LF_1RE---".
Definition tm' := TM_from_str "1RB1RE_1LC0RC_0RA0LD_1LB1LF_0RC1RE_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 39 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM521.

Module TM522.
Definition tm := TM_from_str "1RB1RE_1LC0RC_0RA0LD_1LB1LF_0RC1RE_0RC---".
Definition tm' := TM_from_str "1LB1RA_0RB1RC_1LD0RD_0RA0LE_1LC1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 39 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM522.

Module TM523.
Definition tm := TM_from_str "1LB1RC_1LC---_0RD1LF_0RE1LD_0RA1RE_0LC0LB".
Definition tm' := TM_from_str "1LB1RC_1LC---_0RD1LF_0RE1RE_0RA1RE_0LC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 40 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM523.

Module TM524.
Definition tm := TM_from_str "1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RA".
Definition tm' := TM_from_str "1RB0LD_1RC0RB_1RD1RF_1LE0LD_0RE1LA_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 40 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM524.

Module TM525.
Definition tm := TM_from_str "1LB0LC_1RC0LE_1LE0RD_1RA1RB_0RF1LA_1RB---".
Definition tm' := TM_from_str "1LB0LC_1RC0LE_1LE0RD_1RA0LE_0RF1LA_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 40 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM525.

Module TM526.
Definition tm := TM_from_str "1LB0LF_0RC1LA_0RD1RD_1LE1RC_0LB1LE_---1LE".
Definition tm' := TM_from_str "1LB0LF_0RC1LA_0RD1RD_1LE1RC_0LB0LC_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 41 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM526.

Module TM527.
Definition tm := TM_from_str "1LB0LF_0RC1LA_0RD1RD_1LE1RC_0LB1LE_---0LC".
Definition tm' := TM_from_str "1LB0LF_0RC1LA_0RD1RD_1LE1RC_0LB0LC_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 41 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM527.

Module TM528.
Definition tm := TM_from_str "1RB0RB_0LC0RA_1LD1LC_0LE0LF_1RF1LC_0RB---".
Definition tm' := TM_from_str "1RB0RB_0LC0RA_1LD1LC_0LE0LF_1RF1RB_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 41 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM528.

Module TM529.
Definition tm := TM_from_str "1RB---_1LC0LE_1RD0LB_0LD1RA_0LF0RC_0RA1LE".
Definition tm' := TM_from_str "1RB---_1LC0LE_1RD0LB_1RB1RA_0LF0RC_0RA1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 42 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM529.

Module TM530.
Definition tm := TM_from_str "1RB---_1LC0LE_1RD0LB_1RB1RA_0LF0RC_0RA1LE".
Definition tm' := TM_from_str "1RB0RD_1LC0LE_1RA0LB_0LC---_0LF0RC_0RA1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 42 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM530.

Module TM531.
Definition tm := TM_from_str "1RB0RD_1LC0LE_1RA0LB_0LC---_0LF0RC_0RA1LE".
Definition tm' := TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 42 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM531.

Module TM532.
Definition tm := TM_from_str "1LB0LF_1RC0LC_0LE0RD_1RC1RB_0RD1LA_1LB---".
Definition tm' := TM_from_str "1LB---_1RC0LC_0LE0RD_1RC1RB_0RB1LF_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 45 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM532.

Module TM533.
Definition tm := TM_from_str "1LB---_1RC0LC_0LE0RD_1RC1RB_0RB1LF_1LB0LA".
Definition tm' := TM_from_str "1LB---_1RC0LC_0LE0RD_0LE1RB_0RB1LF_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 45 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM533.

Module TM534.
Definition tm := TM_from_str "1LB0LF_1RC0LC_0LE0RD_1RC1RD_0RD1LA_1LB---".
Definition tm' := TM_from_str "1LB0LF_1RC0LC_0LE0RD_1RC1RD_0RB1LA_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 45 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM534.

Module TM535.
Definition tm := TM_from_str "1RB0LF_1LC0LE_1RD1LB_0RA1RD_---1RD_1LA0LD".
Definition tm' := TM_from_str "1RB0LF_1LC1LE_1RD1LB_0RA1RD_---1RF_1LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 47 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM535.

Module TM536.
Definition tm := TM_from_str "1RB0LF_1LC1LE_1RD1LB_0RA1RD_---1RF_1LA0LD".
Definition tm' := TM_from_str "1RB0LF_1LC0LD_1RD1LB_---1RE_0RA1RE_1LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 47 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM536.

Module TM537.
Definition tm := TM_from_str "1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1LB---".
Definition tm' := TM_from_str "1RB0LE_0RC1RB_1LC1RD_0RF0LA_0RD1LE_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 47 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM537.

Module TM538.
Definition tm := TM_from_str "1RB0LE_0RC1RB_1LC1RD_0RF0LA_0RD1LE_1LA---".
Definition tm' := TM_from_str "1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 47 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM538.

Module TM539.
Definition tm := TM_from_str "1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF0RB_---0LA".
Definition tm' := TM_from_str "1RB0RB_1LB0LC_1RD1LC_1RE0RA_1RF0RB_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 48 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM539.

Module TM540.
Definition tm := TM_from_str "1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LD---_0RC1LA".
Definition tm' := TM_from_str "1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 50 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM540.

Module TM541.
Definition tm := TM_from_str "1RB1RD_1LC---_0LF0LD_0RE1LC_1RA1RF_1RE0LF".
Definition tm' := TM_from_str "1RB1RC_1LA---_0RE1LD_0LF0LC_1RA1RF_1RE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 53 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM541.

Module TM542.
Definition tm := TM_from_str "1LB---_0RC1LF_0RD1RC_1LE1RB_1LD0RB_0LB0LA".
Definition tm' := TM_from_str "1LB---_0RC1LF_0RD1RC_1LE1RB_1LD0LB_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 55 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM542.

Module TM543.
Definition tm := TM_from_str "1RB---_0LC1RE_0LD0RB_1RE1LD_1RA0RF_1LB1RF".
Definition tm' := TM_from_str "1RB0LC_0LA1RD_1RD1LC_1RE0RF_1RB---_1LB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 56 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM543.

Module TM544.
Definition tm := TM_from_str "1RB---_0LC1RD_0LE1RD_0RC0RA_0LF1LE_1RA1LC".
Definition tm' := TM_from_str "1RB---_0LB1RC_0RD0RA_0LE1RC_0LF1LE_1RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 58 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM544.

Module TM545.
Definition tm := TM_from_str "1RB---_0LB1RC_0RD0RA_0LE1RC_0LF1LE_1RA1LD".
Definition tm' := TM_from_str "1RB---_0RC1RF_0LD1RF_0LE1LD_1RA1LC_0RC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 58 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM545.

Module TM546.
Definition tm := TM_from_str "1LB1RB_1LC1RB_1RA0LD_1LE1LD_1RF0RA_---0RE".
Definition tm' := TM_from_str "1LB1RB_1LC1RB_1RB0LD_1LE1LD_1RF0RA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 58 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM546.

Module TM547.
Definition tm := TM_from_str "1LB1RA_0LC0LF_1RD0RA_1RE0RC_---1RA_1LC1LF".
Definition tm' := TM_from_str "1LB1RA_0LC0LF_1RD0RA_1RE0RC_---1LA_1LC1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 58 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM547.

Module TM548.
Definition tm := TM_from_str "1LB1RA_1LC0LE_1RD0RA_---1RC_1RC1LF_1LC1LE".
Definition tm' := TM_from_str "1LB1RA_0RC0LC_1RE1LD_1LE1LC_1RF0RA_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 62 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM548.

Module TM549.
Definition tm := TM_from_str "1LB---_0RC1LE_0RD1RC_1LA1RB_0LB0RF_0LA1LF".
Definition tm' := TM_from_str "1LB---_0RC1LE_0RD1RC_1LA1RB_0RF0LA_0LB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 71 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM549.

Module TM550.
Definition tm := TM_from_str "1LB---_0RC1LE_0RD1RC_1LA1RB_0RF0LA_0LB1LF".
Definition tm' := TM_from_str "1LB---_0RC1LE_0RD1RC_1LA1LF_0LB0LA_0RF1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 71 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM550.

Module TM551.
Definition tm := TM_from_str "1LB---_0RC1LE_0RD1RC_1LA1LF_0LB0LA_0RF1RB".
Definition tm' := TM_from_str "1LB0LA_0RC1LE_0RD1RC_1LA1RB_0LB1LF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 71 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM551.

Module TM552.
Definition tm := TM_from_str "1LB0LA_0RC1LE_0RD1RC_1LA1RB_0LB1LF_0RA---".
Definition tm' := TM_from_str "1RB---_0RC1RB_1LD1RE_1LE---_0RB1LF_0LE0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 71 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM552.

Module TM553.
Definition tm := TM_from_str "1RB---_0RC1RB_1LD1RE_1LE---_0RB1LF_0LE0LD".
Definition tm' := TM_from_str "1LB---_0RC1LF_0RD1RC_1LE1RB_0RE1LA_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 71 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM553.

Module TM554.
Definition tm := TM_from_str "1LB0RF_0RC---_0RA0LD_1LE0RC_1RA0LC_1RD1RB".
Definition tm' := TM_from_str "1LB0RF_0RC---_0RA0LD_1LE0LF_1RA0LC_1RD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 57 16 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM554.

Module TM555.
Definition tm := TM_from_str "1RB1RF_1LC0LA_1RE0LD_0RE0LB_1LF0RA_0RD---".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 71 16 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM555.

Module TM556.
Definition tm := TM_from_str "1RB0RF_1LC1RE_0LE0LD_0LB0RD_1RA0LD_0RB---".
Definition tm' := TM_from_str "1RB0RF_1LC1RC_0LE0LD_0LB0RD_1RA1RE_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 91 16 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM556.

Module TM557.
Definition tm := TM_from_str "1RB1RE_1RC0RD_0LC1LD_1RA1LE_0RF0LB_---1RD".
Definition tm' := TM_from_str "1RB1RF_1RC0RE_0LD1RE_---1LE_1RA1LF_0RC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 99 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM557.

Module TM558.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD0LB_1RA0RE_1RC1RF_0RC---".
Definition tm' := TM_from_str "1LB0LE_1LC0LA_0RD0LB_1RA0RE_1RC1RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 233 16 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM558.

Module TM559.
Definition tm := TM_from_str "1RB0LF_0LC---_0LA0RD_1RE0RF_1LA0RC_1LD1LB".
Definition tm' := TM_from_str "1LB0RD_0RC0LE_1RA0LD_0LB0RC_1LC0LF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 631 32 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM559.

Module TM560.
Definition tm := TM_from_str "1RB1RA_1LC0RC_1RF1LD_0RE0LB_---1RC_0LA1RD".
Definition tm' := TM_from_str "1RB1RD_1LC0RC_1RA1LD_0RE0LB_---1RC_------".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM560.

Module TM561.
Definition tm := TM_from_str "1LB---_0RC1LF_0RD1RC_1LE1RB_0RE1LA_0LB0LA".
Definition tm' := TM_from_str "1LB---_0RC1LE_0RD1RC_1LA1RB_0LB0LA_------".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 71 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM561.

Module TM562.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1LA1RD_0RE---_0RF1RF_0RB0LA".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_1LF1RD_0RE---_0RF1RF_0RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 12 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM562.

Module TM563.
Definition tm := TM_from_str "1RB---_1LC1RF_1RD1RC_0LE1RF_0LF1LE_1RA0RD".
Definition tm' := TM_from_str "1RB---_1RC1RF_1RD1RC_0LE1RF_0LF1LE_1RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM563.

Module TM564.
Definition tm := TM_from_str "1LB1LA_0RC1LD_0RD1RC_1LE0LB_1LF---_1RA1LD".
Definition tm' := TM_from_str "1LB1LA_0RC1LD_0RD1RC_1LE0LB_1LF---_1LA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM564.

Module TM565.
Definition tm := TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA0RF_1RD1RE_0RA---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_1LB0RD_1RE1RD_1RC0RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 16 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM565.

Module TM566.
Definition tm := TM_from_str "1RB0RC_1LC1RA_0RE1RD_1LF0RB_---1RD_1LB0LD".
Definition tm' := TM_from_str "1RB0RC_1LC1RA_1RE1RD_1LF0RB_---1LA_1LB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM566.

Module TM567.
Definition tm := TM_from_str "1LB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0RE---".
Definition tm' := TM_from_str "1LB0RB_1LC0LE_1RD1LB_1RA0RD_1LB1LF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM567.

Module TM568.
Definition tm := TM_from_str "1LB1LE_1RC1LD_1RA0RC_1LA0LB_0LF0RD_1LD---".
Definition tm' := TM_from_str "1LB1LE_1RC1LD_1RA0RC_1LA0LB_1LF0RD_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM568.

Module TM569.
Definition tm := TM_from_str "1LB0LF_1RC0LE_1LB0RD_1RC0RD_1LA1LE_0LB---".
Definition tm' := TM_from_str "1LB0LF_1RC0LE_0LD0RC_0RB1RA_1LA1LE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM569.

Module TM570.
Definition tm := TM_from_str "1LB1LA_1RC1LF_0RE0LD_---1RC_0RF1RD_1RA0LA".
Definition tm' := TM_from_str "1LB1LA_1RC1LE_0RD0RD_0RE1RF_1RA0LA_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM570.

Module TM571.
Definition tm := TM_from_str "1LB1RD_1LC0LB_1RA1LE_1RF0RA_0LD0RC_1RC---".
Definition tm' := TM_from_str "1LB1RD_1LC0LB_1RA1LE_1RF0RA_0LD0LD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 17 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM571.

Module TM572.
Definition tm := TM_from_str "1LB1LA_1LC0LF_1RD0LA_0LE0RD_0RC1RB_0LC---".
Definition tm' := TM_from_str "1LB1LA_1LC0LF_1RD0LA_1LC0RE_1RD0RE_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM572.

Module TM573.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1LB_0RC0LF_1LB---".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1LB_0RC0LF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM573.

Module TM574.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LE_0LE---".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM574.

Module TM575.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LE_1LB---".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LE_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM575.

Module TM576.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0RF_0RC0LE_1LD---".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LE_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM576.

Module TM577.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LA_1LA---".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0RF_0RC0LA_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM577.

Module TM578.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0RF_0RC0LA_0RE---".
Definition tm' := TM_from_str "1LB0RE_1RC0LE_1LF0RD_1RA0RF_0RC0LA_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM578.

Module TM579.
Definition tm := TM_from_str "1LB0RE_1RC0LE_1LF0RD_1RA1RF_0RC0LA_0RE---".
Definition tm' := TM_from_str "1LB0LD_1RC0LE_0LA0RD_1RA1RF_0RC0LA_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM579.

Module TM581.
Definition tm := TM_from_str "1RB0RA_1RC---_1LD1RF_1RA1LE_0LC0LE_1RF0RA".
Definition tm' := TM_from_str "1RB0RA_1RC---_1LD0RF_1RA1LE_0LC0LE_1LB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM581.

Module TM582.
Definition tm := TM_from_str "1LB0RD_0LC1RD_1RA0LE_0RA0RB_0LB0LF_---0RE".
Definition tm' := TM_from_str "1LB0RD_0LC1RD_1RA0LE_0RA0RB_0LB0LF_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 20 8 (RWL_mod 1001 1000 1000 1 3200 2 2 2 0). Qed.
End TM582.

Module TM583.
Definition tm := TM_from_str "1LB---_1RC0RD_1RE0LD_0RA1RB_1LF1LE_0RB0LF".
Definition tm' := TM_from_str "1LB---_1RC0RF_1RD1RC_1LE1LD_0RB0LE_0RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM583.

Module TM584.
Definition tm := TM_from_str "1RB0RF_0RC0RF_1RD---_1LE0RA_0LB0LE_1LD1RA".
Definition tm' := TM_from_str "1RB0RF_0RC0RF_1RD---_1LE0RB_0LB0LE_1LD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM584.

Module TM585.
Definition tm := TM_from_str "1RB0RA_1LC0RC_1LE0LD_1LC0LF_1RA1LC_0RB---".
Definition tm' := TM_from_str "1RB0RA_1LC0RC_1LE0LD_1LC1LF_1RA1LC_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 22 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM585.

Module TM586.
Definition tm := TM_from_str "1RB1RC_0LA---_1RD0RA_1RE0LA_1LF1LE_0RC0LF".
Definition tm' := TM_from_str "1RB1RF_1RC---_1RD0LA_1LE1LD_0RF0LE_1RC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM586.

Module TM587.
Definition tm := TM_from_str "1RB1RF_1RC---_1RD0LA_1LE1LD_0RF0LE_1RC0RA".
Definition tm' := TM_from_str "1RB1RF_1LC---_1RD1RC_1LE1LD_0RF0LE_1RC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM587.

Module TM588.
Definition tm := TM_from_str "1RB1RF_1LC---_1RD1RC_1LE1LD_0RF0LE_1RC0RA".
Definition tm' := TM_from_str "1RB1RC_0LA---_1RD0RA_1RE1RD_1LF1LE_0RC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM588.

Module TM589.
Definition tm := TM_from_str "1RB---_1RC0RF_1RD1RC_1LE1LD_0RB0LE_1RA1RB".
Definition tm' := TM_from_str "1RB---_1RC0RF_1RD0LF_1LE1LD_0RB0LE_1RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM589.

Module TM590.
Definition tm := TM_from_str "1RB1LA_1RC1LD_1LA0RE_1RF0LA_0LA0RD_---0RD".
Definition tm' := TM_from_str "1RB1LA_1RC1LD_1LA0RE_1RE0LA_1LF0RD_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 23 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM590.

Module TM591.
Definition tm := TM_from_str "1LB---_1RC1RF_1LD0RD_0RB0LE_1LC0LE_0LF0RA".
Definition tm' := TM_from_str "1LB---_1RC1RF_1LD0RD_0RB0LE_1LC0LE_0RD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM591.

Module TM592.
Definition tm := TM_from_str "1LB0RB_0RC0LE_1RA1RD_0RB0RF_1LA1LD_1LC---".
Definition tm' := TM_from_str "1LB0RB_0RC0LE_1RA1RD_0RB1RF_1LA1LF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM592.

Module TM593.
Definition tm := TM_from_str "1LB1RE_0RC---_1LF0LD_1RE1LC_1RF0RE_1LD0LA".
Definition tm' := TM_from_str "1LB1RB_1RC---_1LD0LA_1RF1LE_1LC0LD_1RC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM593.

Module TM594.
Definition tm := TM_from_str "1LB0RC_0RC---_1LF0LD_1RE1LC_1RF0RE_1LD1LA".
Definition tm' := TM_from_str "1LB0RD_1RC---_1LE1LA_1LC0LE_1RF1LD_1RC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM594.

Module TM595.
Definition tm := TM_from_str "1LB0RD_0RC1LE_---1LD_1RA1RB_1LF0LE_0RF0LA".
Definition tm' := TM_from_str "1LB0RD_1RC1LE_---0RD_1RA1RB_1LF0LE_0RF0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM595.

Module TM596.
Definition tm := TM_from_str "1RB0RA_1LC0RA_0LD0LB_0RE0LB_1RF---_1LA1RE".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0LD0LB_0RE0LB_1RF---_1LB1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM596.

Module TM597.
Definition tm := TM_from_str "1LB1RE_1LC1LF_1LD0LE_1RA0LB_1RD0RA_---1LD".
Definition tm' := TM_from_str "1LB1RE_1LC0LF_1LD0LE_1RA0LB_1RD0RA_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 26 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM597.

Module TM598.
Definition tm := TM_from_str "1LB0RD_1LC1LE_1RD0RA_0LC1RA_0LF---_1LA1RB".
Definition tm' := TM_from_str "1LB0RD_1LC1LE_1RD0RA_1LB1RA_0LF---_1LA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM598.

Module TM599.
Definition tm := TM_from_str "1LB0RA_1RC1LC_0RD1LD_1LE0LB_1LF---_1RA1RB".
Definition tm' := TM_from_str "1LB0RA_1RC1LC_0RD1LD_1LE0LB_1LF---_1RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM599.

Module TM600.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LD---".
Definition tm' := TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LF0RA_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM600.

Module TM601.
Definition tm := TM_from_str "1RB1RF_1LC0LA_1RE0LD_0RE0LD_0LB0RA_0RD---".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 27 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM601.

Module TM602.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LD1RA_0RF0RB_0LB---".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LA1RA_0RF0RB_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 28 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM602.

Module TM603.
Definition tm := TM_from_str "1LB0LF_1LC0RC_0RD0LA_1RB1RE_0RC1RE_1RA---".
Definition tm' := TM_from_str "1LB1LF_1LC0RC_0RD0LA_1RB1RE_0RC1RE_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM603.

Module TM604.
Definition tm := TM_from_str "1LB0RC_1RC0LB_0RD1LB_0LA1RE_0LE1RF_0RA---".
Definition tm' := TM_from_str "1LB0RC_1RC0LB_0RD1LB_0LA1RE_0RA1RF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 29 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM604.

Module TM605.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD0LB_1RA0RE_1RC0RF_1LD---".
Definition tm' := TM_from_str "1LB0LE_1LC0LA_0RD0LB_1RA0RE_1RC1RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 30 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM605.

Module TM606.
Definition tm := TM_from_str "1LB0RF_1RC0LD_1RA1RC_---0LE_1RA1LE_0RA1RC".
Definition tm' := TM_from_str "1LB0RF_1RC0LD_1RA1RC_---0LE_1RA1LE_1RB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 30 8 (NG 0 1000 1000 1 0 2 0 true). Qed.
End TM606.

Module TM607.
Definition tm := TM_from_str "1LB1RD_1LC1LE_0RD1LA_1RA0RA_1LF0LB_---1RB".
Definition tm' := TM_from_str "1LB1RD_1LC1LE_0RD1LA_1RA0RA_1LF0LB_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 32 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM607.

Module TM608.
Definition tm := TM_from_str "1LB1RC_1LC0RE_1LD1LF_1RE0RB_1LC1RB_0LA---".
Definition tm' := TM_from_str "1LB1RC_1LC0RE_1LD1LF_1RE0RB_0LD1RB_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 34 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM608.

Module TM612.
Definition tm := TM_from_str "1RB1LA_1LA0RC_1LD1RC_0LD1LE_1LF0LA_---1RA".
Definition tm' := TM_from_str "1RB1LA_1LA0RC_1LD1RC_0LD1LE_1LF0LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 34 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM612.

Module TM614.
Definition tm := TM_from_str "1RB0RE_1RC1RB_1LD1LC_0RA0LD_0RF1RA_0LA---".
Definition tm' := TM_from_str "1RB1RE_1RC---_1LD1LC_0RE0LD_1RF0RA_1RC1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 35 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM614.

Module TM615.
Definition tm := TM_from_str "1RB0RE_1RC1RB_1LD1LC_0RA0LD_0RF1RA_1LB---".
Definition tm' := TM_from_str "1RB0RE_1RC0LE_1LD1LC_0RA0LD_0RF1RA_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 35 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM615.

Module TM616.
Definition tm := TM_from_str "1RB0RE_1RC0LE_1LD1LC_0RA0LD_0RF1RA_1LB---".
Definition tm' := TM_from_str "1RB0RE_1RC1RB_1LD1LC_0RA0LD_1RF1RA_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 35 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM616.

Module TM617.
Definition tm := TM_from_str "1RB0RE_1RC1RB_1LD1LC_0RA0LD_1RF1RA_1LC---".
Definition tm' := TM_from_str "1RB0RE_1RC0LE_1LD1LC_0RA0LD_1RF1RA_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 35 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM617.

Module TM619.
Definition tm := TM_from_str "1LB1RA_1LC1LE_1RD1LC_0LD0RA_1LF0LC_---0LB".
Definition tm' := TM_from_str "1LB1RA_0LC1LE_1RD0RA_0RA0LC_1LF0LD_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 37 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM619.

Module TM620.
Definition tm := TM_from_str "1LB0LC_1RC0LE_1LE0RD_1RA1RB_0RF1LA_1RB---".
Definition tm' := TM_from_str "1LB0LC_1RC0LE_1LE0RD_1RA1RB_1RF1LA_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 40 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM620.

Module TM621.
Definition tm := TM_from_str "1RB1LA_1RC0RF_1RD---_0LE1RB_0LA0RD_1LD1RF".
Definition tm' := TM_from_str "1RB0LE_1RC0RF_1RD---_0LA1RB_1RB1LE_1LD1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 55 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM621.

Module TM622.
Definition tm := TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RB_0LB---_0RD1RA".
Definition tm' := TM_from_str "1RB0RE_0RC0LB_1LD1RF_0LA0RB_1LA---_0RD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM622.

Module TM623.
Definition tm := TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_0RD1RA_0LA---".
Definition tm' := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA---_0RF1RA_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 15 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM623.

Module TM624.
Definition tm := TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE---_1RF0RA_1RA1RB".
Definition tm' := TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE---_1RF1LA_1RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 18 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM624.

Module TM625.
Definition tm := TM_from_str "1LB1LA_1LC0LA_1RD1LB_1RE0RD_1RF0RB_1LE---".
Definition tm' := TM_from_str "1LB1LA_1LC0LA_1RD1LB_1RE0RD_1RF0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 19 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM625.

Module TM626.
Definition tm := TM_from_str "1LB0RE_1LC1LB_1RD0LA_1RA1RC_0RC1RF_1LD---".
Definition tm' := TM_from_str "1LB0RE_1LC1LB_1RD0LA_1RA1RC_0RC1RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM626.

Module TM627.
Definition tm := TM_from_str "1LB0RA_1LC1LA_1LD1LF_1RE---_1LA0RF_0LB1RE".
Definition tm' := TM_from_str "1LB0RA_1LC1LA_1LD1LE_1RC---_0LB1RF_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM627.

Module TM628.
Definition tm := TM_from_str "1LB0RA_1LC1LA_1LD1LE_1RC---_0LB1RF_0RA0RE".
Definition tm' := TM_from_str "1LB0RA_1LC1LA_1LD1LF_1RE---_0RA0RF_0LB1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 24 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM628.

Module TM629.
Definition tm := TM_from_str "1RB0LE_1LC1LB_0RD0LC_1RA0RE_1RF1RD_0RD---".
Definition tm' := TM_from_str "1RB1RA_1LC1LB_0RD0LC_1RA0RE_1RF1RD_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM629.

Module TM630.
Definition tm := TM_from_str "1RB0LE_1LC1LB_0RD0LC_1RA0RE_1RF1RD_1RC---".
Definition tm' := TM_from_str "1RB1RA_1LC1LB_0RD0LC_1RA0RE_1RF1RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 25 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM630.

Module TM631.
Definition tm := TM_from_str "1LB0LD_1RC1RF_1RE1RD_0RB1LA_1LC---_1RB0LF".
Definition tm' := TM_from_str "1LB0LD_1RC1RF_1RE1RD_0RB1LA_1LA---_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 50 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM631.

Module TM632.
Definition tm := TM_from_str "1RB1RC_0RC---_1RD0RA_1RE0LA_1LF1LE_0RC0LF".
Definition tm' := TM_from_str "1RB1RC_0RC---_1RD0RA_1RE1RD_1LF1LE_0RC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 59 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM632.

Module TM633.
Definition tm := TM_from_str "1LB---_0RC1LF_0RE1RD_0RE1RC_1LA1RB_0LB0LA".
Definition tm' := TM_from_str "1LB---_0RC1LF_0RE1RD_0LD1RC_1LA1RB_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 71 8 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM633.

Module TM634.
Definition tm := TM_from_str "1LB0LE_1LC1LF_1RD1LA_1RB1RD_1LA1RB_---0RE".
Definition tm' := TM_from_str "1LB0LE_1LC0LF_1RD1LA_1RB1RD_1LA1RB_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 62 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM634.

Module TM635.
Definition tm := TM_from_str "1LB0LF_1RC1LD_1RA1RC_1LA0LE_1LD1RA_---0RC".
Definition tm' := TM_from_str "1LB1LF_1RC1LD_1RA1RC_1LA0LE_1LD1RA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 71 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM635.

Module TM636.
Definition tm := TM_from_str "1RB0RD_1LC1RE_1LA0LD_0RE0RF_1LC1RA_0LB---".
Definition tm' := TM_from_str "1RB0RE_0LB1RC_1LD1RA_1LA0LE_0RC0RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 71 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM636.

Module TM637.
Definition tm := TM_from_str "1RB0RE_0LB1RC_1LD1RA_1LA0LE_0RC0RF_0LC---".
Definition tm' := TM_from_str "1RB0RD_1LC1RE_1LA0LD_0RE0RF_1LC1RA_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 71 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM637.

Module TM638.
Definition tm := TM_from_str "1LB0LA_1RC1LE_1RD0RC_0RE0LF_1LA1RD_---1LD".
Definition tm' := TM_from_str "1LB0LA_1RC1LE_1LD0RC_0RE0LF_1LA1RD_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 115 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM638.

Module TM639.
Definition tm := TM_from_str "1RB1LA_0RC1LE_1LC0RD_1LE1RD_1LF0LA_1LB---".
Definition tm' := TM_from_str "1LB0RE_1LC0LF_1LD---_0RA1LB_1LB1RE_1RD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 200 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM639.

Module TM640.
Definition tm := TM_from_str "1RB1LA_1RC0RE_1LD0LF_---1RA_1RF1RE_1LC0LA".
Definition tm' := TM_from_str "1RB1LA_1RC0RE_1LD0LF_---1LA_1RF1RE_1LC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 1 201 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM640.
