From BusyCoq Require Import CTL62.

Lemma nonhalt581: ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1RE1LB_1RA0LF_0LE1LF") c0.
Proof. solve_cert (RWL_mod 10001 300000 300000 1 3200 4 7 5 0). Time Qed.

Lemma nonhalt582: ~halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA1LE_0RE1LF_0LC---") c0.
Proof. solve_cert (NG 0 4000000 4000000 5 60 0 0 true). Time Qed.

Lemma nonhalt583: ~halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA1LE_0LC1LF_1LD---") c0.
Proof. solve_cert (NG 0 4000000 4000000 5 60 0 0 true). Time Qed.

Lemma nonhalt584: ~halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA1RE_0LF---_0LC1LF") c0.
Proof. solve_cert (NG 0 4000000 4000000 7 56 3 0 true). Time Qed.
