(** * 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---: the tape vocabulary and the run lemmas

    A port of the Lean framework [tools/lean/TM/Basic.lean] of busy-beaver-explorer to busycoq's own semantics.
    A tape side is busycoq's [Stream sym] (nearest cell first, on both sides), a configuration is busycoq's
    [l {{q}}> r] (the head on the first cell of [r]).  Concrete runs are checked by computation with busycoq's
    [multistep_c]; a word repeated [n] times is crossed by induction ([cross_r], [cross_l]). *)

From Coq Require Import Lists.List. Import ListNotations.
From Coq Require Import Lia PeanoNat.
From BusyCoq Require Export Individual62.
From Coq Require Import String.
Set Default Goal Selector "!".

Definition tm := Eval compute in (TM_from_str "1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---").

Notation "c --> c'" := (c -[ tm ]-> c') (at level 40).
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

Notation Tape := (Stream sym).
Notation blank := (const S0).

(** The word [w] repeated [n] times in front of [s]. *)
Fixpoint rep (n : nat) (w : list sym) (s : Tape) : Tape :=
  match n with
  | O => s
  | S n => w *> rep n w s
  end.

Lemma app_app : forall (v w : list sym) (s : Tape), v *> w *> s = (v ++ w) *> s.
Proof. induction v as [| a v IH]; intros; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma rep_add : forall a b w s, rep (a + b) w s = rep a w (rep b w s).
Proof. induction a as [| a IH]; intros; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma rep_app_comm : forall n w s, rep n w (w *> s) = rep (S n) w s.
Proof. induction n as [| n IH]; intros; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma rep_lpow : forall n w s, rep n w s = w ^^ n *> s.
Proof.
  induction n as [| n IH]; intros; simpl; [reflexivity |].
  rewrite IH, <- app_app. reflexivity.
Qed.

(** Re-bracketing a repeat: [x (y)^n = (y')^n x] when [x ++ y = y' ++ x]. *)
Lemma rep_rotate : forall n (x y y' : list sym), x ++ y = y' ++ x ->
  forall s, x *> rep n y s = rep n y' (x *> s).
Proof.
  induction n as [| n IH]; intros x y y' H s; simpl; [reflexivity |].
  rewrite <- (IH x y y' H). rewrite !app_app, H. reflexivity.
Qed.

(** ** Runs *)

Lemma run_ev : forall n c c', multistep_c tm n c = Some c' -> c -->* c'.
Proof. intros n c c' H. apply evstep_c_spec. eauto. Qed.

Lemma run_pg : forall n c c', multistep_c tm (S n) c = Some c' -> c -->+ c'.
Proof.
  intros n c c' H. apply multistep_c_spec in H. inversion H; subst.
  eapply progress_intro; [eassumption |]. apply evstep_c_spec. exists n. apply multistep_c_spec. assumption.
Qed.

(** Checked by computation: [run n] proves [c -->* c'] and [run1 n] proves [c -->+ c'] for an [n]-step run. *)
Ltac run n := apply (run_ev n); vm_compute; reflexivity.
Ltac run1 n := apply (run_pg n); vm_compute; reflexivity.

(** Chaining, with the middle configuration given. *)
Lemma ee : forall m c c', c -->* m -> m -->* c' -> c -->* c'.
Proof. intros. eapply evstep_trans; eassumption. Qed.
Lemma ep : forall m c c', c -->* m -> m -->+ c' -> c -->+ c'.
Proof. intros. eapply evstep_progress_trans; eassumption. Qed.
Lemma pe : forall m c c', c -->+ m -> m -->* c' -> c -->+ c'.
Proof. intros. eapply progress_evstep_trans; eassumption. Qed.
Lemma pp : forall m c c', c -->+ m -> m -->+ c' -> c -->+ c'.
Proof. intros. eapply progress_trans; eassumption. Qed.
Lemma pg_ev : forall c c', c -->+ c' -> c -->* c'.
Proof. intros. apply progress_evstep. assumption. Qed.

(** Equal tapes. *)
Lemma eq_r : forall q l r r', r = r' -> l {{q}}> r -->* l {{q}}> r'.
Proof. intros. subst. apply evstep_refl. Qed.
Lemma eq_l : forall q l l' r, l = l' -> l {{q}}> r -->* l' {{q}}> r.
Proof. intros. subst. apply evstep_refl. Qed.

(** ** Crossing a repeated word *)

(** To the right: [L u q> w^k R] becomes [L v^k u q> R] (left words written nearest first). *)
Lemma cross_r : forall q (u w v : list sym),
  (forall L R, (u *> L) {{q}}> (w *> R) -->* (u *> v *> L) {{q}}> R) ->
  forall k L R, (u *> L) {{q}}> rep k w R -->* (u *> rep k v L) {{q}}> R.
Proof.
  intros q u w v H k. induction k as [| k IH]; intros L R; simpl; [apply evstep_refl |].
  eapply evstep_trans; [apply H |].
  specialize (IH (v *> L) R). rewrite rep_app_comm in IH. exact IH.
Qed.

(** To the left: [w^k q> u R] becomes [q> u v^k R]. *)
Lemma cross_l : forall q (u w v : list sym),
  (forall L R, (w *> L) {{q}}> (u *> R) -->* L {{q}}> (u *> v *> R)) ->
  forall k L R, rep k w L {{q}}> (u *> R) -->* L {{q}}> (u *> rep k v R).
Proof.
  intros q u w v H k. induction k as [| k IH]; intros L R; simpl; [apply evstep_refl |].
  eapply evstep_trans; [apply H |].
  specialize (IH L (v *> R)). rewrite rep_app_comm in IH. exact IH.
Qed.

(** ** Comparing configurations *)

Lemma pg_conv : forall c1 c2 c1' c2', c1 -->+ c2 -> c1 = c1' -> c2 = c2' -> c1' -->+ c2'.
Proof. intros. subst. assumption. Qed.
Lemma ev_conv : forall c1 c2 c1' c2', c1 -->* c2 -> c1 = c1' -> c2 = c2' -> c1' -->* c2'.
Proof. intros. subst. assumption. Qed.

(** Copies of a repeat's word at its inner end move to its outer end. *)
Lemma rep_out1 : forall n a s, rep n [a] (a >> s) = a >> rep n [a] s.
Proof. intros. exact (eq_sym (rep_rotate n [a] [a] [a] eq_refl s)). Qed.
Lemma rep_out2 : forall n a b s, rep n [a; b] (a >> b >> s) = a >> b >> rep n [a; b] s.
Proof. intros. exact (eq_sym (rep_rotate n [a; b] [a; b] [a; b] eq_refl s)). Qed.
Lemma rep_out3 : forall n a b c s, rep n [a; b; c] (a >> b >> c >> s) = a >> b >> c >> rep n [a; b; c] s.
Proof. intros. exact (eq_sym (rep_rotate n [a; b; c] [a; b; c] [a; b; c] eq_refl s)). Qed.

(** A normal form for tapes: every count split at its sums ([rep_add]), constant repeats unrolled, the rotations
    of the hint database [trot] applied, literal copies of a repeat's word moved to its outer end, and adjacent
    repeats of one word merged again. *)
Create HintDb trot.
Create HintDb tdefs.
Lemma rep_merge : forall a b w s, rep a w (rep b w s) = rep (a + b) w s.
Proof. intros. symmetry. apply rep_add. Qed.

Ltac tnorm :=
  autounfold with tdefs;
  repeat rewrite rep_add;
  cbn [rep Str_app];
  repeat progress (try autorewrite with trot; rewrite ?rep_out1, ?rep_out2, ?rep_out3);
  repeat rewrite rep_merge.

Ltac teq := solve [tnorm; repeat (reflexivity || lia || f_equal)].

(** [conv H]: close [c1' -->+ c2'] (or [-->*]) with [H : c1 -->+ c2] (or [-->*]) when the configurations are
    equal up to [teq]. *)
Ltac conv H :=
  first
  [ exact H
  | eapply pg_conv; [exact H | teq | teq]
  | eapply ev_conv; [exact H | teq | teq]
  | eapply ev_conv; [exact (pg_ev _ _ H) | teq | teq] ].

(** [lia] with the facts [b = 2 * (b / 2) + b mod 2], [b mod 2 < 2] for every [b mod 2] around. *)
Ltac modlia :=
  repeat match goal with
  | |- context [?b mod 2] =>
    let r := fresh "r" in
    pose proof (Nat.div_mod_eq b 2); pose proof (Nat.mod_upper_bound b 2 ltac:(lia)); set (r := b mod 2) in *
  | H : context [?b mod 2] |- _ =>
    let r := fresh "r" in
    pose proof (Nat.div_mod_eq b 2); pose proof (Nat.mod_upper_bound b 2 ltac:(lia)); set (r := b mod 2) in *
  end; lia.
