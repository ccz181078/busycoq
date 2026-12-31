From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z52 Cuts.b52 Cuts.z53 Cuts.b53 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
