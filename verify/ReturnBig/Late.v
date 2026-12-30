(* As [part], but the last word is only read after the run, to save memory. *)
From BusyCoq Require Import Individual62 Return436 BigUint. From Big Require Import ReturnBig. Import TM436 TM436Big.
Definition late n a (b:unit -> bw) := match brun n a with Some w => beqw w (b tt) | None => false end.
Lemma late_ok n a b : late n a b = true -> leads a (b tt).
Proof.
  unfold late. destruct (brun n a) as [w|] eqn:K; [|discriminate].
  intro H. apply beqw_ok in H. rewrite <- H. exact (on_blank _ _ _ (brun_ok _ _ _ K)).
Qed.
