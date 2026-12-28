From BusyCoq Require Import CTL62.

Lemma nonhalt578: ~halts (TM_from_str "1RB1LF_1RC0RA_1LD1RE_0LA0LC_1LE0LB_0RC---") c0.
Proof. solve_cert (NG 0 3000000 3000000 7 48 0 0 true). Time Qed.

Lemma nonhalt579: ~halts (TM_from_str "1RB1LD_1LC1RF_1RD0LB_0LE0RC_---1LA_1LE0RB") c0.
Proof. solve_cert (NG 0 3000000 3000000 7 48 0 0 true). Time Qed.

Lemma nonhalt580: ~halts (TM_from_str "1RB1LE_0RC0RA_1LD1RF_1LA0LC_1RE0RD_0LA---") c0.
Proof. solve_cert (NG 0 3000000 3000000 7 48 0 0 true). Time Qed.
