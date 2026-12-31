From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z5 Cuts.b5 Cuts.z6 Cuts.b6 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
