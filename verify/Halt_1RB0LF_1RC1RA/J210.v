From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z210 Cuts.b210 Cuts.z211 Cuts.b211 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
