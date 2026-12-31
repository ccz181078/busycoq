From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z156 Cuts.b156 Cuts.z157 Cuts.b157 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
