From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z244 Cuts.b244 Cuts.z245 Cuts.b245 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
