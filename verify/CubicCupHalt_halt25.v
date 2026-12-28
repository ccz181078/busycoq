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

Definition tm25 := Eval compute in (TM_from_str "1LB1RD_1RC0LC_1RA1LC_1RF0RE_1LB1RE_---1RA").
Lemma halt25:halts tm25 c0.
Proof.
  apply (Cert_WF_halt WF25 4000000000).
  solve_halt.
Time Qed.
