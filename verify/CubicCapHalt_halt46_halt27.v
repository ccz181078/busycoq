From BusyCoq Require Import Individual62.
Require Import Lia.
Require Import ZArith.
Require Import String.
From BusyCoq Require Import CubicCap.

Ltac solve_halt :=
  match goal with
  | |- _ = ?x => native_cast_no_check (eq_refl x)
  end.

Definition tm27 := Eval compute in (TM_from_str "1LB1RD_1RC1RD_1LD1RB_0RB1LE_1LF0LA_---0LC").
Lemma halt27:halts tm27 c0.
Proof.
  apply (Cert_WF_halt WF27 9477135357).
  solve_halt.
Time Qed.
