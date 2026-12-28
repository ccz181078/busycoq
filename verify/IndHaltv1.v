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


Lemma tm3544: halts_at_trans (TM_from_str "1RB1LE_0LC0RF_1LD0LD_0RE1LB_1LC1RE_---0RA") c0 (F,0).
Proof. solve_hlin_halt. Time Qed.

Lemma tm4758: halts_at_trans (TM_from_str "1RB1RF_1LC1RD_1LA1LC_1RA0RE_---1RA_0RC0LF") c0 (E,0).
Proof. solve_hlin_halt. Time Qed.

Lemma tm5750: halts_at_trans (TM_from_str "1RB1LE_1RC0RC_1LD0RF_1LA1RD_0LA0LB_---0RD") c0 (F,0).
Proof. solve_hlin_halt. Time Qed.
