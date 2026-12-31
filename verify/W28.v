From BusyCoq Require Import Individual62.
From BusyCoq Require Import W28Defs W28Machine W28Head W28Eqv.
From Coq Require Import PeanoNat String.

Module TM1.
Definition tm := Eval compute in (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---").

Theorem nonhalt : ~ halts tm c0.
Proof.
  change tm with W28.
  eapply multistep_nonhalt; [exact W28_first_run |].
  apply progress_nonhalt with
    (P := fun c => exists n z, reading_from_first n = Some z /\ c = W28_config z).
  - intros c (n & z & Hz & ->).
    assert (Hs : reading_from_first (S n) = next z).
    { unfold reading_from_first in *. now rewrite Nat.iter_succ, Hz. }
    destruct (next z) as [z'|] eqn:E.
    + exists (W28_config z'). split.
      * now exists (S n), z'.
      * now apply W28_next_run.
    + now apply w28_readings in Hs.
  - now exists O, first_start.
Qed.
End TM1.

Module TM2.
Definition tm := Eval compute in (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RD0RB_0LA0RB_1RA---").

Theorem nonhalt : ~ halts tm c0.
Proof.
  intro H. apply TM1.nonhalt. exact (proj1 eqv_W28_2 H).
Qed.
End TM2.

Module TM3.
Definition tm := Eval compute in (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LB---").

Theorem nonhalt : ~ halts tm c0.
Proof.
  intro H. apply TM2.nonhalt. exact (proj1 eqv_W28_3 H).
Qed.
End TM3.

Print Assumptions TM1.nonhalt.
Print Assumptions TM2.nonhalt.
Print Assumptions TM3.nonhalt.
