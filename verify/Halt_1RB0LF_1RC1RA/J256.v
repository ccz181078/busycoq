From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts.
Lemma ok : run_seg Cuts.z256 Cuts.b256 Cuts.z257 Cuts.b257 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
