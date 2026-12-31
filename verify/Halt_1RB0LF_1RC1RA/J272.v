From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z272 Cuts.b272 Cuts.z273 Cuts.b273 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
