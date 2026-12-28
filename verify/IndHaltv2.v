From BusyCoq Require Import Inductive62.

Ltac native_check_eq :=
match goal with
| |- _ = ?a => native_cast_no_check (eq_refl a)
end.

Ltac solve_hlin_halt_T T :=
  apply (decide_hlin_halt_spec default_config T);
  [ apply Config_WF_simple; reflexivity
  | native_check_eq ].

Ltac solve_hlin_halt :=
  match goal with
  | |- halts_at_trans (TM_from_str ?x) c0 _ =>
    idtac x;
    solve_hlin_halt_T 1000000%N
  end.

Lemma tm97: halts_at_trans (TM_from_str "1RB0LE_1LC1RA_1RE1LD_1LA1LF_1LA0RC_---0LC") c0 (F,0).
Proof. solve_hlin_halt. Time Qed.


Lemma tm100: halts_at_trans (TM_from_str "1RB1LE_1LC0RA_1RD0LB_1RE1LD_0LC1RF_---0RC") c0 (F,0).
Proof. solve_hlin_halt. Time Qed.

Lemma tm101: halts_at_trans (TM_from_str "1RB1RF_1RC0LC_1LD1LC_1RE1LB_---0RA_0LD0RE") c0 (E,0).
Proof. solve_hlin_halt. Time Qed.
