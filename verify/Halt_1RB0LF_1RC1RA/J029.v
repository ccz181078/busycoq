From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z29 Cuts.b29 Cuts.z30 Cuts.b30 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
