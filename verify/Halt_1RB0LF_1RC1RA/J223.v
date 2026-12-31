From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z223 Cuts.b223 Cuts.z224 Cuts.b224 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
