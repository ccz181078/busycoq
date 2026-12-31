From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z81 Cuts.b81 Cuts.z82 Cuts.b82 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
