From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z227 Cuts.b227 Cuts.z228 Cuts.b228 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
