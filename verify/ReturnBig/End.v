(* The last pass before the halt is longer than any return: up to 2^d thousand steps. *)
From BusyCoq Require Import Individual62 Return436. From Big Require Import ReturnBig. Import TM436 TM436Big.
Definition ends d w := stopped (more d (bstart w)).
Lemma ends_ok d w : ends d w = true -> halts tm (enter blank (T w)).
Proof.
  destruct (amore d (bstart w)) as [n K]. rewrite astart in K. exact (stopped_ok _ _ _ K).
Qed.
