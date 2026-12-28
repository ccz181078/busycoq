From BusyCoq Require Import Individual62.
Require Import Lia.
Require Import ZArith.
Require Import String.
From BusyCoq Require Import CubicCap.

Ltac solve_halt :=
  match goal with
  | |- _ = ?x => native_cast_no_check (eq_refl x)
  end.

Definition tm46 := Eval compute in (TM_from_str "1LB1RC_0RC1LD_1RA1RB_1LE0LF_---0LA_1LC1RB").
Lemma halt46:halts tm46 c0.
Proof.
  apply (Cert_WF_halt WF46 9477135359).
  solve_halt.
Time Qed.
