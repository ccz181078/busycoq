From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z23 Cuts.b23 Cuts.z24 Cuts.b24 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
