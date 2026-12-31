From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z190 Cuts.b190 Cuts.z191 Cuts.b191 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
