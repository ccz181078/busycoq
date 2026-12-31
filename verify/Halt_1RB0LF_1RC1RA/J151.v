From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z151 Cuts.b151 Cuts.z152 Cuts.b152 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
