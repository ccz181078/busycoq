From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z263 Cuts.b263 Cuts.z264 Cuts.b264 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
