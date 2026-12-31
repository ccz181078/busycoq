From Coq Require Import ZArith Uint63 PArray Lia.
From BusyCoq.LopsidedCamper Require Import Fast Rules273 Affine Headers Jump Word Steps State.
Local Open Scope Z_scope.
Local Notation U := Uint63.to_Z.
Local Notation top := 562949953421312.

Definition size s := let '(a,b,c):=(s:(nat*nat*nat)%type) in
  Z.of_nat a+2*Z.of_nat b+Z.of_nat c.
Lemma grows n : forall s t, iter n s = Some t -> size s <= size t.
Proof.
  induction n as [|n IH]; intros s t I; [injection I as ->; lia|].
  cbn [iter] in I. destruct (step273 s) as [r|] eqn:R; [|discriminate].
  eapply Z.le_trans; [|exact (IH r t I)].
  destruct s as [[a b] c]. cbn [step273] in R. destruct (dm3 c).
  destruct (Nat.ltb_spec c (3*a+3)); [|destruct (Nat.ltb_spec c (3*a+5)); [discriminate|]];
    injection R as <-; unfold size; lia.
Qed.
Lemma size_ok s x v : coord s x v -> size s = x.
Proof. destruct s as [[a b] c]. unfold coord,size. lia. Qed.

Lemma jmp_spec p t sh inv n : verify p t = true -> forall x v s,
  coord s (U x) (U v) -> 33554432 <= U x -> U x+42*Z.of_nat n < top ->
  spec s (U x) (7*n)%nat (jmp p t n sh inv x v).
Proof.
  intro OK. induction n as [|n IH]; intros x v s C X Y.
  - pose proof (decode _ _ _ C) as [E [F G]].
    cbn [jmp spec iter]. split; [now rewrite E|]. split; [exact G|lia].
  - set (i:=(((v>>sh)*inv)>>48)%uint63).
    change (spec s (U x) (7*(S n))%nat
      (if skip (PArray.get p i) x v then
         match out x v with
         | Halt => Halt
         | Go a b c =>
           match raw 7 a b c with
           | Halt => Halt
           | Go a' b' c' => jmp p t n sh inv (a'+2*b'+ c')%uint63 (2* c'+3*b')%uint63
           end
         end
       else jmp p t n sh inv (nx t (PArray.get p i) x v) (nv t (PArray.get p i) x v))).
    replace (7*(S n))%nat with (7+7*n)%nat by lia.
    destruct (skip _ _ _) eqn:J.
    + pose proof (decode _ _ _ C) as E.
      destruct (out x v) as [|a b c]; [contradiction|].
      destruct E as [-> [F G]].
      pose proof (raw_spec 7 a b c G ltac:(unfold L; lia)) as R.
      destruct (raw 7 a b c) as [|d e f].
      * unfold spec in *. rewrite iter_add,R. reflexivity.
      * destruct R as [I [G' B]].
        destruct (encode _ _ _ G' ltac:(unfold L; lia)) as [C' E'].
        pose proof (grows _ _ _ I) as M. rewrite (size_ok _ _ _ C), (size_ok _ _ _ C') in M.
        eapply spec_more; [exact I| |apply IH; [exact C'| |]]; lia.
    + destruct (jump_ok _ _ i _ _ _ OK C X ltac:(lia) J) as (w & I & K & B).
      pose proof (grows _ _ _ I) as M. rewrite (size_ok _ _ _ C), (size_ok _ _ _ K) in M.
      eapply spec_more; [exact I| |apply IH; [exact K| |]]; lia.
Qed.

Lemma batch_spec p t n a b c :
  verify p t = true -> (n <= 4096)%nat -> good a b c ->
  X a b c + 6*Z.of_nat (7*n) < L ->
  spec (D a b c) (X a b c) (7*n)%nat (batch p t n a b c).
Proof.
  intros OK N G B. unfold batch.
  destruct (encode _ _ _ G ltac:(lia)) as [C E].
  destruct (orb _ _) eqn:H; [now apply raw_spec|].
  apply Bool.orb_false_iff in H as [H I].
  apply Bool.not_true_iff_false in H,I. rewrite ltb_spec in H. rewrite leb_spec in I.
  apply Z.nlt_ge in H. apply Z.nle_gt in I.
  rewrite <- E. apply jmp_spec; [assumption|assumption|exact H|].
  change (U (a+2*b+ c)%uint63 < 562949953249280) in I. lia.
Qed.
