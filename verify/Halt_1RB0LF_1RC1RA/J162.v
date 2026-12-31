From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z162 Cuts.b162 Cuts.z163 Cuts.b163 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
