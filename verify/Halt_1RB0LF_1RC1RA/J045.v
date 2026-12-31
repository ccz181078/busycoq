From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z45 Cuts.b45 Cuts.z46 Cuts.b46 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
