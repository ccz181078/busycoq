From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z287 Cuts.b287 Cuts.z288 Cuts.b288 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
