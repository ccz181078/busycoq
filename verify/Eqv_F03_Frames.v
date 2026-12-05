(** * F03 pair: frame discipline lemmas (mergedL, mergedR, anchoredR) *)

From BusyCoq Require Import Eqv_F03_Defs.
Require Import List Lia PeanoNat Bool.
Import ListNotations.
Import F03D.

Module F03F.

Local Open Scope nat_scope.

Ltac fr := cbn in *; repeat (match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : True |- _ => clear H
  | H : ?a <> ?a |- _ => exfalso; apply H; reflexivity
  | H : ?a = ?b |- _ => discriminate H
  | H : ?a <> ?b -> _ |- _ => specialize (H ltac:(discriminate))
  | H : ?a = ?a -> _ |- _ => specialize (H eq_refl)
  | H : ?a = ?b -> _ |- _ => clear H
  | |- _ /\ _ => split
  | |- True => exact I
  | |- _ -> _ => intro
  | |- ?a <> ?b => discriminate
  end); subst; auto; try lia.

Lemma mergedR_cons_inv t d R : mergedR ((t, d) :: R) -> mergedR R.
Proof. destruct R as [|[t2 d2] R]; fr. Qed.

Lemma anchoredR_cons_inv f R : R <> [] -> anchoredR (f :: R) -> anchoredR R.
Proof. destruct R; [congruence|]. intros _ H; destruct f; exact H. Qed.

Lemma mergedR_pushW001 n R : mergedR R -> mergedR (pushW001 n R).
Proof. destruct R as [|[[] d] [|[t2 d2] R]]; fr. Qed.

Lemma anchoredR_pushW001 n R : anchoredR R -> anchoredR (pushW001 n R).
Proof. destruct R as [|[[] d] [|[t2 d2] R]]; fr. Qed.

Lemma pushW001_ne_nil n R : pushW001 n R <> [].
Proof. destruct R as [|[[] d] R]; cbn; discriminate. Qed.

Lemma mergedR_peelW001 d R : mergedR ((W001, d) :: R) -> mergedR (peelW001 d R).
Proof. destruct d; destruct R as [|[t2 d2] R]; fr. Qed.

Lemma mergedR_bumpZeroR R : mergedR R -> mergedR (bumpZeroR R).
Proof.
  induction R as [|[t d] R IH]; [fr|]. intro H.
  assert (H' := mergedR_cons_inv _ _ _ H).
  destruct t; cbn [bumpZeroR].
  - destruct d; destruct R as [|[t2 d2] R]; fr.
  - specialize (IH H'). destruct (bumpZeroR R) as [|[t2 d2] R2] eqn:E; fr.
  - apply mergedR_pushW001, H'.
  - destruct R as [|[t2 d2] R]; fr.
  - destruct R as [|[t2 d2] R]; fr.
Qed.

Lemma bumpZeroR_ne_nil R : R <> [] -> bumpZeroR R <> [].
Proof. destruct R as [|[[] d] R]; cbn; try congruence; try discriminate. intros _. apply pushW001_ne_nil. Qed.

Lemma anchoredR_bumpZeroR R : mergedR R -> anchoredR R -> anchoredR (bumpZeroR R).
Proof.
  induction R as [|[t d] R IH]; [fr|]. intros Hm Ha.
  assert (Hm' := mergedR_cons_inv _ _ _ Hm).
  destruct t; cbn [bumpZeroR].
  - destruct d; destruct R as [|[t2 d2] R]; fr.
  - destruct R as [|f R]; [cbn in Ha; congruence|].
    specialize (IH Hm' Ha).
    assert (bumpZeroR (f :: R) <> []) by (apply bumpZeroR_ne_nil; discriminate).
    destruct (bumpZeroR (f :: R)); [congruence|]. exact IH.
  - destruct R as [|f R]; [fr|]. apply anchoredR_pushW001. exact Ha.
  - destruct R as [|[t2 d2] R]; fr.
  - destruct R as [|[t2 d2] R]; fr.
Qed.

Lemma mergedR_prependZ00 q R : mergedR R -> mergedR (prependZ00 q R).
Proof.
  induction q as [|q IH]; [auto|]. intro H. specialize (IH H). cbn [prependZ00].
  destruct (prependZ00 q R) as [|[t2 d2] R2]; fr.
Qed.

Lemma anchoredR_prependZ00 q R : R <> [] -> anchoredR R -> anchoredR (prependZ00 q R).
Proof.
  induction q as [|q IH]; [auto|]. intros Hn H. specialize (IH Hn H). cbn [prependZ00].
  destruct q; cbn [prependZ00] in *; destruct R; try congruence; exact IH.
Qed.

Lemma mergedR_pushZerosR c R : mergedR R -> mergedR (pushZerosR c R).
Proof.
  intro H. unfold pushZerosR. apply mergedR_prependZ00.
  destruct (c mod 2 =? 1); auto. apply mergedR_bumpZeroR, H.
Qed.

Lemma anchoredR_pushZerosR c R : R <> [] -> mergedR R -> anchoredR R -> anchoredR (pushZerosR c R).
Proof.
  intros Hn Hm Ha. unfold pushZerosR. apply anchoredR_prependZ00.
  - destruct (c mod 2 =? 1); auto. apply bumpZeroR_ne_nil, Hn.
  - destruct (c mod 2 =? 1); auto. apply anchoredR_bumpZeroR; auto.
Qed.

Lemma pushZerosR_ne_nil c R : R <> [] -> pushZerosR c R <> [].
Proof.
  intros Hn. unfold pushZerosR. destruct (c / 2); cbn [prependZ00]; [|discriminate].
  destruct (c mod 2 =? 1); auto. apply bumpZeroR_ne_nil, Hn.
Qed.

Lemma mergedR_peelZeroR R : mergedR R -> mergedR (snd (peelZeroR R)).
Proof.
  intro H. destruct R as [|[[] d] R]; cbn [peelZeroR snd]; auto.
  - assert (H' := mergedR_peelW001 d R H). destruct (peelW001 d R) as [|[t2 d2] R2]; fr.
  - apply mergedR_bumpZeroR. eapply mergedR_cons_inv; eauto.
  - eapply mergedR_cons_inv; eauto.
  - eapply mergedR_cons_inv; eauto.
  - destruct R as [|[t2 d2] R]; fr.
Qed.

Lemma anchoredR_peelZeroR R : mergedR R -> anchoredR R -> anchoredR (snd (peelZeroR R)).
Proof.
  intros Hm Ha. destruct R as [|[[] d] R]; cbn [peelZeroR snd]; auto.
  - destruct d; destruct R; cbn in *; auto; try discriminate.
  - destruct R as [|f R]; [cbn in Ha; congruence|].
    apply anchoredR_bumpZeroR; [eapply mergedR_cons_inv; eauto|exact Ha].
  - destruct R; [exact I|exact Ha].
  - destruct R; [exact I|exact Ha].
  - destruct R; cbn in *; auto; discriminate.
Qed.

(** Left stack *)

Lemma mergedL_cons_inv f L : mergedL (f :: L) -> mergedL L.
Proof. destruct f, L as [|[] ?]; cbn; tauto. Qed.

Lemma mergedL_pushO1 n L : mergedL L -> mergedL (pushO1 n L).
Proof. destruct L as [|[[] d] [|[t2 d2] L]]; fr. Qed.

Lemma mergedL_pushO01 n L : mergedL L -> mergedL (pushO01 n L).
Proof. destruct L as [|[[] d] [|[t2 d2] L]]; fr. Qed.

Lemma mergedL_pushO01Cnt k L : mergedL L -> mergedL (pushO01Cnt k L).
Proof. destruct k; [auto|apply mergedL_pushO01]. Qed.

Lemma mergedL_peelO1 d L : mergedL ((O1, d) :: L) -> mergedL (peelO1 d L).
Proof. destruct d; [apply mergedL_cons_inv|auto]. Qed.

Lemma mergedL_peelO01 d L : mergedL ((O01, d) :: L) -> mergedL (peelO01 d L).
Proof. destruct d; [apply mergedL_cons_inv|auto]. Qed.

Lemma mergedL_pushZeroFromO1 d L : mergedL ((O1, d) :: L) -> mergedL (pushZeroFromO1 ((O1, d) :: L)).
Proof.
  intro H. cbn [pushZeroFromO1]. apply mergedL_pushO01.
  destruct d; cbn [peelO1]; [eapply mergedL_cons_inv; eauto|exact H].
Qed.

End F03F.
