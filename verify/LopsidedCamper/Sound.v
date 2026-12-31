From Coq Require Import ZArith NArith Uint63 Lia.
From BusyCoq.LopsidedCamper Require Import Fast Rules273 Headers Verified Steps State Batch.
Local Open Scope Z_scope.

Definition run3 (f:int->int->int->res) (r:res) :=
  match r with Halt => Halt | Go a b c => f a b c end.
Definition correct n (f:res->res) := f Halt = Halt /\
  forall a b c, good a b c -> X a b c + 6*Z.of_nat n < L ->
     spec (D a b c) (X a b c) n (f (Go a b c)).
Lemma compose n m f g :
  correct n f -> correct m g -> correct (n+m) (fun r => g (f r)).
Proof.
  intros [H F] [I G]. split; [now rewrite H|].
  intros a b c B Y. specialize (F a b c B ltac:(lia)).
  destruct (f (Go a b c)) as [|d e k].
  - rewrite I. cbn [spec] in *. now rewrite iter_add,F.
  - destruct F as [P [Q R]]. eapply spec_more; [exact P|exact R|apply G; [exact Q|lia]].
Qed.

Lemma many n f k : correct n f -> correct (N.to_nat k*n) (N.iter k f).
Proof.
  intros H. induction k using N.peano_ind.
  - split; [auto|]. intros a b c G B. cbn [N.iter N.to_nat Nat.mul spec iter].
    split; [reflexivity|]. split; [exact G|lia].
  - rewrite N2Nat.inj_succ, Nat.mul_succ_l.
    destruct H as [H F]. split.
    + rewrite N.iter_succ, (proj1 IHk). exact H.
    + intros a b c G B. rewrite N.iter_succ.
      exact (proj2 (compose _ _ _ _ IHk (conj H F)) a b c G B).
Qed.

Lemma division n :
  N.to_nat n =
   (N.to_nat (n/28672)*(7*4096) + 7*N.to_nat ((n/7) mod 4096) + N.to_nat (n mod 7))%nat.
Proof.
  pose proof (N.div_mod n 7 ltac:(discriminate)).
  pose proof (N.div_mod (n/7) 4096 ltac:(discriminate)).
  rewrite N.Div0.div_div in H0. change (7*4096)%N with 28672%N in H0.
  lia.
Qed.
Lemma prog_ok n : correct (N.to_nat n) (prog n).
Proof.
  pose proof tables_ok as T. unfold prog. destruct tables as [p t]. cbn [fst snd] in T.
  assert (B:forall k, (k<=4096)%nat -> correct (7*k) (run3 (batch p t k))).
  { intros k K. split; [reflexivity|]. intros. now apply batch_spec. }
  rewrite division.
  pose proof (many _ _ (n/28672)%N (B 4096%nat (Nat.le_refl _))) as M.
  pose proof (N.mod_lt (n/7) 4096 ltac:(discriminate)) as Bound.
  assert (R: correct (N.to_nat (n mod 7)) (run3 (raw (N.to_nat (n mod 7))))).
  { split; [reflexivity|]. exact (raw_spec _). }
  pose proof (compose _ _ _ _ (compose _ _ _ _ M
    (B (N.to_nat ((n/7) mod 4096)) ltac:(lia))) R) as F.
  destruct F as [H G].
  split; [|intros a b c].
  - unfold run3 in H. revert H. cbv beta. destruct (N.iter _ _ Halt); auto.
  - specialize (G a b c). unfold run3 in G. revert G. cbv beta. destruct (N.iter _ _ (Go a b c)); auto.
Qed.
