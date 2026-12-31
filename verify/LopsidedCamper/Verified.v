From BusyCoq.LopsidedCamper Require Import Fast Headers.
Lemma tables_ok : verify (fst tables) (snd tables) = true.
Proof. native_cast_no_check (eq_refl true). Qed.
