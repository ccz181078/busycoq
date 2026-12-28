From BusyCoq Require Import Individual62 EqvBackSymbol.
Require Import String NArith.
Local Open Scope nat_scope.

Module TM1.
Definition tm := TM_from_str "1RB0LA_1RC0RE_0RD---_1LA0LE_1LD1RF_1RA1LB".
Definition tm' := TM_from_str "1RB0LA_1RC0RE_0RD---_1LA1LF_1LD1RF_1RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 32 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM1.

Module TM2.
Definition tm := TM_from_str "1RB1LC_1RC0LB_1RD0RF_0RE---_1LB1LA_1LE1RA".
Definition tm' := TM_from_str "1RB1LC_1RC0LB_1RD0RF_0RE---_1LB0LF_1LE1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 38 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM2.

Module TM3.
Definition tm := TM_from_str "1RB0RD_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---".
Definition tm' := TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 49 16 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM3.

Module TM4.
Definition tm := TM_from_str "1LB0LE_0LC---_1RD1RF_1LA0RD_1RC1LF_1LD1RA".
Definition tm' := TM_from_str "1LB0LE_0LC---_1RD0RE_1LA0RD_1RC1LF_1LD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 54 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM4.

Module TM5.
Definition tm := TM_from_str "1LB1RE_1LC0LA_1RD0LC_1RF0RA_1RC1LD_0RB---".
Definition tm' := TM_from_str "1LB1RE_1LC1LE_1RD0LC_1RF0RA_1RC1LD_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 55 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM5.

Module TM6.
Definition tm := TM_from_str "1LB0LD_1RC---_1LE1RD_1RC0RF_1LA0LE_1RD0RE".
Definition tm' := TM_from_str "1LB0LB_1RC0RE_1LD1RB_1LA0LD_1RB0RF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 56 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM6.

Module TM7.
Definition tm := TM_from_str "1LB0RD_1LC1LD_0RA1RF_0LF1LE_0RA---_1RE0LB".
Definition tm' := TM_from_str "1LB1LD_0RC1RE_1LA0RD_0LE1LF_1RB0LA_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 61 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM7.

Module TM8.
Definition tm := TM_from_str "1LB1LD_0RC1RE_1LA0RD_0LE1LF_1RB0LA_0RC---".
Definition tm' := TM_from_str "1RB0LD_0RC---_1LD0RF_0LE1RD_0RA1LF_0LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 61 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM8.

Module TM10.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1RD0RD_1LA0LE_1LD0LF_1RC---".
Definition tm' := TM_from_str "1RB1LF_1RC0RB_0RD0RF_1LE---_1LF0LB_1LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 64 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM10.

Module TM11.
Definition tm := TM_from_str "1LB0RB_0LC0RE_1LD0LF_1RB1LB_0RA1LB_1LD---".
Definition tm' := TM_from_str "1LB0RB_0LC0RE_1LD0LF_1RB1LB_0RA1LB_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 78 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM11.

Module TM12.
Definition tm := TM_from_str "1RB1LD_1RC1RB_1LA0LF_1LC1LE_1RD0LA_---0RB".
Definition tm' := TM_from_str "1LB0LF_1RC1LD_1RA1RC_1LA1LE_0LB0RD_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 91 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM12.

Module TM13.
Definition tm := TM_from_str "1RB0RA_0RC0RE_1LD---_1LE0LA_1LF0LD_1RA1LE".
Definition tm' := TM_from_str "1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 103 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM13.

Module TM14.
Definition tm := TM_from_str "1LB0LD_1LC0LA_1RD1LB_1RE0RD_0RF0RB_1LA---".
Definition tm' := TM_from_str "1LB0LF_1LC0LA_1RD1LB_1RE0RD_1RB0RB_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 112 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM14.

Module TM15.
Definition tm := TM_from_str "1LB0LF_1RC0LC_0LE0RD_1RC1RD_0RB1LA_1LB---".
Definition tm' := TM_from_str "1LB---_1RC0LC_0LE0RD_0LE1RB_0RB1LF_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 146 16 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM15.

Module TM16.
Definition tm := TM_from_str "1RB0LD_0RC0RA_1LC0LA_---1LE_0LF0RE_0RA0LE".
Definition tm' := TM_from_str "1RB0LD_0RC0RE_1LC0LA_---1LE_0LF0RE_0RA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 183 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM16.

Module TM17.
Definition tm := TM_from_str "1RB1LA_0RC1LD_1LA0RE_1LF0LA_1LD1RE_1LB---".
Definition tm' := TM_from_str "1LB0RC_0RA1LD_1LD1RC_1LE0LF_1LB---_1RB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 209 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM17.

Module TM18.
Definition tm := TM_from_str "1LB1LA_0LC1LF_1RD---_0RE1RE_1LA0RB_1RD0RF".
Definition tm' := TM_from_str "1LB1LA_0LC1LF_1RD---_0RE1RE_1LA1RD_1RD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 44 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM18.

Module TM19.
Definition tm := TM_from_str "1LB1LA_0LC1LC_1RD0RF_0RE1RE_1LA1RD_---0RC".
Definition tm' := TM_from_str "1LB1LA_0LC1LC_1RD0RF_0RE1RE_1LA0RB_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 44 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM19.

Module TM20.
Definition tm := TM_from_str "1RB1RE_0LC---_1LD1LC_0RE0LD_1RF0RA_1RC0LA".
Definition tm' := TM_from_str "1RB1RA_1LC1LB_0RD0LC_1RA0RE_1RF1RD_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 376 16 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM20.

Module TM21.
Definition tm := TM_from_str "1RB0LB_0RC0LE_1RD0RF_1LB0RE_0LA0RE_1RE---".
Definition tm' := TM_from_str "1RB0LB_0RC0LE_1RD0RF_1LB0RE_0LA0RE_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 53 16 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM21.

Module TM22.
Definition tm := TM_from_str "1LB0RD_0RC0LE_1RA0LD_0LB0RD_1LC1LF_0LA---".
Definition tm' := TM_from_str "1LB0RD_0RC0LE_1RA0LD_0LB0RC_1LC1LF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 48 16 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM22.

Module TM23.
Definition tm := TM_from_str "1LB0RD_0RC0LE_1RA0LD_0LB0RC_1LC0LF_0LA---".
Definition tm' := TM_from_str "1LB0RD_0RC0LE_1RA0LD_0LB0RD_1LC0LF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 48 16 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM23.

Module TM24.
Definition tm := TM_from_str "1LB0RD_0RC0LE_1RA0LD_0LB0RC_1LC1LF_0LC---".
Definition tm' := TM_from_str "1LB0RD_0RC0LE_1RA0LD_0LB0RD_1LC1LF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 48 16 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM24.

Module TM25.
Definition tm := TM_from_str "1LB0LB_0RC0RF_0RD1RB_1LE0LE_0LA---_0RB0LD".
Definition tm' := TM_from_str "1LB0RD_0RC0RF_0RD1RB_1LE0LE_0LA---_0RB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 66 16 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM25.

Module TM26.
Definition tm := TM_from_str "1LB0LA_1LC1LD_1RD1RB_0LF1RE_1RB0RC_---1LA".
Definition tm' := TM_from_str "1LB0LA_1LC1LD_1RD1RB_0LF1RE_1RE0RC_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 85 16 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM26.

Module TM27.
Definition tm := TM_from_str "1LB1LE_1RC1RB_1RE0RD_1LA1RC_0LF1LA_---1LA".
Definition tm' := TM_from_str "1LB1LE_1RC1RB_1RE0RD_1RE1RC_0LF1LA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 110 16 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM27.

Module TM28.
Definition tm := TM_from_str "1RB0RF_1LC1LB_1LD1RC_1RE0LB_---0RA_1RC0RD".
Definition tm' := TM_from_str "1RB0RB_1RC0RD_1LD1RC_1RF0LE_1LC1LE_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 3 131 16 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM28.

Module TM29.
Definition tm := TM_from_str "1RB---_0LC1RF_0LD1LC_1RE1LB_1RD0RB_0RB0RA".
Definition tm' := TM_from_str "1RB---_0LC1RF_0LD1LC_1RE1LB_1RD0LD_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 4 117 16 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM29.

Module TM30.
Definition tm := TM_from_str "1RB0RE_1RC1RB_1LD1LC_0RA0LD_1RF1RA_1LC---".
Definition tm' := TM_from_str "1RB0RE_1RC0LE_1LD1LC_0RA0LD_1RF1RA_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_pair 4 368 16 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM30.
