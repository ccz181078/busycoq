From Coq Require Import ZArith Uint63 Lia.
From BusyCoq.LopsidedCamper Require Import Fast Rules273 Affine Word Steps.
Local Open Scope Z_scope.
Local Notation U := Uint63.to_Z.

Lemma spec_more s s' x x' n m r :
  iter n s = Some s' -> x' <= x+6*Z.of_nat n ->
  spec s' x' m r -> spec s x (n+m) r.
Proof.
  intros I X. destruct r; unfold spec; rewrite iter_add,I; [auto|].
  intros [A [B C]]. repeat split; auto; unfold good in *; lia.
Qed.
Lemma good_step a b c i j k :
  step63 a b c = Go i j k -> good i j k.
Proof.
  unfold step63,good. destruct (_ <? _)%uint63; [|destruct (_ <? _)%uint63];
    intro H; inversion H; subst; vm_compute; split; discriminate.
Qed.
Lemma raw_spec n : forall a b c, good a b c -> X a b c+6*Z.of_nat n<L ->
   spec (D a b c) (X a b c) n (raw n a b c).
Proof.
  induction n as [|n IH]; intros a b c G B.
  - cbn [raw spec iter]. split; [auto|]. split; [auto|lia].
  - cbn [raw]. pose proof (step63_spec a b c ltac:(lia)) as R.
    destruct (step63 a b c) as [|i j k] eqn:E.
    + cbn [spec iter]. now rewrite R.
    + destruct R as [R S]. apply spec_more with (n:=1%nat) (s':=D i j k) (x':=X i j k).
      * cbn [iter]. now rewrite R.
      * lia.
      * apply IH; [eapply good_step; eauto|lia].
Qed.

Lemma encode a b c : good a b c -> X a b c < L ->
  coord (D a b c) (U (a+2*b+ c)%uint63) (U (2* c+3*b)%uint63) /\
  U (a+2*b+ c)%uint63 = X a b c.
Proof.
  unfold good, X, L, coord, D. pose proof (bound a). pose proof (bound c). intros B X0.
  assert (A:U (a+2*b+ c)%uint63 = U a+2*U b+U c) by fit.
  assert (V:U (2* c+3*b)%uint63 = 2*U c+3*U b) by fit.
  rewrite A,V. lia.
Qed.

Lemma decode s x v : coord s (U x) (U v) ->
  match out x v with
  | Halt => False
  | Go a b c => s = D a b c /\ X a b c = U x /\ good a b c
  end.
Proof.
  destruct s as [[a b] c]. unfold coord, out, good, D, X. intros (B & X0 & V).
  pose proof (bound x). pose proof (bound v).
  assert (L1 : U (v land 1)%uint63 = U v mod 2).
  { rewrite land_spec'. change (U 1%uint63) with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. }
  set (j:=(2-(v land 1))%uint63).
  assert (J : U j = Z.of_nat b).
  { unfold j. replace (Z.of_nat b) with (2-U (v land 1)%uint63) by lia. fit. }
  assert (T : U (v-3*j)%uint63 = U v-3*U j) by fit.
  assert (C : U ((v-3*j)>>1)%uint63 = Z.of_nat c).
  { rewrite lsr_spec,T. change (2^U 1%uint63) with 2. lia. }
  set (k:=((v-3*j)>>1)%uint63) in *.
  assert (I : U (x-2*j-k)%uint63 = U x-2*U j-U k) by fit.
  rewrite I,C,J. split; [f_equal; [f_equal|]|]; lia.
Qed.
