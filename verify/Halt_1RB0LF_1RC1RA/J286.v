From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z286 Cuts.b286 Cuts.z287 Cuts.b287 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
