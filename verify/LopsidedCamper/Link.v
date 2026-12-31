From Coq Require Import ZArith Uint63 Bool Lia.
From BusyCoq.LopsidedCamper Require Import Fast Rules273 Steps Sound.
Local Open Scope Z_scope.

Definition done (r:res) :=
  match r with
  | Halt => True
  | Go a b c => exists n, iter n (D a b c) = None
  end.

Definition safe n a b c :=
  (1 <=? Uint63.to_Z b) && (Uint63.to_Z b <=? 2) &&
  (X a b c + 6*Z.of_N n <? L).

Lemma segment {n a b c r} : prog n (Go a b c) = r -> safe n a b c = true ->
  done r -> done (Go a b c).
Proof.
  unfold safe. rewrite !andb_true_iff, !Z.leb_le, Z.ltb_lt. intros E [B H].
  pose proof (proj2 (prog_ok n) a b c B ltac:(lia)) as R.
  rewrite E in R. destruct r as [|d e f].
  - intros _. exists (N.to_nat n). exact R.
  - destruct R as [I _]. intros [k K]. exists (N.to_nat n+k)%nat. now rewrite iter_add,I.
Qed.
