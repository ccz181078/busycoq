From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z300 Cuts.b300 Cuts.z301 Cuts.b301 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
