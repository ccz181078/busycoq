From BusyCoq Require Import Individual62.
Require Import Lia.
Require Import ZArith.
Require Import String.
From BusyCoq Require Import CubicCap.
From BusyCoq Require Import CubicCup.

Ltac solve_halt :=
  match goal with
  | |- _ = ?x => native_cast_no_check (eq_refl x)
  end.

Definition tm26 := Eval compute in (TM_from_str "1RB0LB_1RC1LB_0LD1RE_1LA1RD_1RF0RD_---0RB").
Lemma halt26:halts tm26 c0.
Proof.
  apply (Cert_WF_halt WF26 4000000000).
  solve_halt.
Time Qed.
