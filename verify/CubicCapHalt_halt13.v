From BusyCoq Require Import Individual62.
Require Import Lia.
Require Import ZArith.
Require Import String.
From BusyCoq Require Import CubicCap.

Ltac solve_halt :=
  match goal with
  | |- _ = ?x => native_cast_no_check (eq_refl x)
  end.

Definition tm13 := Eval compute in (TM_from_str "1RB1LD_0LC1RA_1LA1LB_1LE1RE_---0RF_1RC1LB").
Lemma halt13:halts tm13 c0.
Proof.
  apply (Cert_WF_halt WF13 3616249401).
  solve_halt.
Time Qed.
