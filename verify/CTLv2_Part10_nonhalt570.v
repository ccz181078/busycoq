From BusyCoq Require Import CTL62.

Lemma nonhalt570: ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LB_0LE0LB_1RA0LF_0LA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 16 60 0 0 true). Time Qed.

Lemma nonhalt571: ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0LE_0RC0LC_1LA1RF_0RA---") c0.
Proof. solve_cert (NG 0 1000000 1000000 16 60 0 0 true). Time Qed.

Lemma nonhalt572: ~halts (TM_from_str "1RB0RE_0LC0RA_1LF1RD_1LE---_1RA0LB_0LE0LD") c0.
Proof. solve_cert (NG 0 1000000 1000000 16 60 0 0 true). Time Qed.

Lemma nonhalt573: ~halts (TM_from_str "1RB---_0RC0LA_1RD1LE_1LC0RF_0LB0LF_0LC0RD") c0.
Proof. solve_cert (NG 0 1000000 1000000 16 60 0 0 true). Time Qed.

Lemma nonhalt577: ~halts (TM_from_str "1RB0RD_1LC1RE_0LD0LB_1RA1LF_1LE0LA_0RB---") c0.
Proof. solve_cert (NG 0 3000000 3000000 7 48 0 0 true). Time Qed.
