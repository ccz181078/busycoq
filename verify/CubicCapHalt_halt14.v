From BusyCoq Require Import Individual62.
Require Import Lia.
Require Import ZArith.
Require Import String.
From BusyCoq Require Import CubicCap.

Ltac solve_halt :=
  match goal with
  | |- _ = ?x => native_cast_no_check (eq_refl x)
  end.

Definition tm14 := Eval compute in (TM_from_str "1LB1LC_1RC1LD_0LA1RB_1LE1RE_---0RF_1RA1LC").
Lemma halt14:halts tm14 c0.
Proof.
  apply (Cert_WF_halt WF14 3616249399).
  solve_halt.
Time Qed.
