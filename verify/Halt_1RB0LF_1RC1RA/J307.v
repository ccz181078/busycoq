From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z307 Cuts.b307 Cuts.z308 Cuts.b308 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
