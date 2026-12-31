From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z115 Cuts.b115 Cuts.z116 Cuts.b116 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
