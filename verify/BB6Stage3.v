From BusyCoq Require Import BB6Holdouts BB6Stage2 BB6Paid.

Theorem bb6_from_stage3 : FinalCorrect.
Proof. exact (bb6_from_stage2 increment_decided). Qed.
