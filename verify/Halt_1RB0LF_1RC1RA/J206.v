From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z206 Cuts.b206 Cuts.z207 Cuts.b207 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
