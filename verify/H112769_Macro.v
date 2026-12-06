(** * The sweep configurations and the clean phase (port of [lean/Macro.lean])

    At the start of every sweep of the main regime the tape is

      0^∞ C> 0 1 0 (110)^p 1111 (110)^x 11100 (100)^y R

    ([cfg p (lv x y R)]): a counter [(110)^p], the marker [1111], the front level and the rest of the tape [R].
    One sweep turns three [100] into four [110]; a phase of [k] sweeps takes [(x, 3k + y)] to [(x + 4k, y)]. *)

From Coq Require Import Lists.List. Import ListNotations.
From Coq Require Import Lia PeanoNat.
From BusyCoq Require Import H112769_Base H112769_Rules.
Set Default Goal Selector "!".
Open Scope nat_scope.

Notation W := [S1; S1; S0].
Notation V := [S1; S0; S0].

(** A level [(110)^x 11100 (100)^y] in front of [R]. *)
Definition lv (x y : nat) (R : Tape) : Tape := rep x W (S1 >> S1 >> S1 >> S0 >> S0 >> rep y V R).

(** The sweep configuration [0^∞ C> 0 1 0 (110)^p 1111 T]. *)
Definition cfg (p : nat) (T : Tape) : Q * tape := blank {{C}}> (S0 >> S1 >> S0 >> rep p W (S1 >> S1 >> S1 >> S1 >> T)).

#[export] Hint Unfold lv cfg : tdefs.

Lemma rot : forall n s, S1 >> S1 >> rep n [S0; S1; S1] s = rep n W (S1 >> S1 >> s).
Proof. intros. exact (rep_rotate n [S1; S1] [S0; S1; S1] W eq_refl s). Qed.
#[export] Hint Rewrite rot : trot.
Lemma rotW1 : forall n s, S1 >> rep n [S1; S0; S1] s = rep n W (S1 >> s).
Proof. intros. exact (rep_rotate n [S1] [S1; S0; S1] W eq_refl s). Qed.
Lemma rotV2 : forall n s, S1 >> S0 >> rep n [S0; S1; S0] s = rep n V (S1 >> S0 >> s).
Proof. intros. exact (rep_rotate n [S1; S0] [S0; S1; S0] V eq_refl s). Qed.
Lemma rotV1 : forall n s, S1 >> rep n [S0; S0; S1] s = rep n V (S1 >> s).
Proof. intros. exact (rep_rotate n [S1] [S0; S0; S1] V eq_refl s). Qed.
#[export] Hint Rewrite rotW1 rotV2 rotV1 : trot.

(** One sweep: three [100] become four [110]. *)
Lemma sweep : forall p x y R, cfg p (lv x (y + 3) R) -->+ cfg p (lv (x + 4) y R).
Proof.
  intros p x y R. destruct x as [| [| x]].
  - pose proof (sweep0 p y R) as h. rewrite rot in h. conv h.
  - pose proof (sweep1 p y R) as h. rewrite rot in h. conv h.
  - pose proof (sweep2 p x y R) as h. rewrite (rot (1 + x)), rot in h. conv h.
Qed.

(** A phase: [k] sweeps take [(x, 3k + y)] to [(x + 4k, y)]. *)
Lemma phase : forall p k x y R, cfg p (lv x (3 * k + y) R) -->* cfg p (lv (x + 4 * k) y R).
Proof.
  intros p k. induction k as [| k IH]; intros x y R.
  - rewrite Nat.add_0_r. apply evstep_refl.
  - eapply evstep_trans.
    + apply pg_ev. replace (3 * S k + y) with (3 * k + y + 3) by lia. apply sweep.
    + replace (x + 4 * S k) with (x + 4 + 4 * k) by lia. apply IH.
Qed.

(** Phase end with two [100] left: the front level is reset, the counter gains 2 and the next level ticks. *)
Lemma end2 : forall p x z w R,
  cfg p (lv (x + 2) 2 (lv (z + 2) (w + 2) R)) -->+ cfg (p + 2) (lv 0 (x + 4) (lv (z + 4) w R)).
Proof. intros. pose proof (reset2 p w x z R) as h. rewrite (rot (1 + z)), rot in h. conv h. Qed.

(** Phase end with no [100] left. *)
Lemma end0 : forall p x z w R,
  cfg p (lv (x + 2) 0 (lv (z + 2) (w + 2) R)) -->+ cfg (p + 2) (lv 0 (x + 2) (lv (z + 4) w R)).
Proof. intros. pose proof (reset0 p w x z R) as h. rewrite (rot (1 + z)), rot in h. conv h. Qed.

(** A clean phase on an empty front block with [y = 0 (mod 3)]: [(p, y) -> (p + 2, 4y/3)], the next level ticks. *)
Lemma cleanA : forall p k z w R,
  cfg p (lv 0 (3 * (k + 1)) (lv (z + 2) (w + 2) R)) -->+ cfg (p + 2) (lv 0 (4 * (k + 1)) (lv (z + 4) w R)).
Proof.
  intros. eapply evstep_progress_trans.
  - pose proof (phase p (k + 1) 0 0 (lv (z + 2) (w + 2) R)) as h.
    rewrite Nat.add_0_r in h. rewrite Nat.add_0_l in h. exact h.
  - pose proof (end0 p (4 * k + 2) z w R) as h. replace (4 * k + 2 + 2) with (4 * (k + 1)) in h by lia. exact h.
Qed.

(** A clean phase on an empty front block with [y = 2 (mod 3)]: [(p, y) -> (p + 2, 4(y - 2)/3 + 2)]. *)
Lemma cleanB : forall p k z w R,
  cfg p (lv 0 (3 * (k + 1) + 2) (lv (z + 2) (w + 2) R)) -->+ cfg (p + 2) (lv 0 (4 * (k + 1) + 2) (lv (z + 4) w R)).
Proof.
  intros. eapply evstep_progress_trans.
  - pose proof (phase p (k + 1) 0 2 (lv (z + 2) (w + 2) R)) as h.
    rewrite Nat.add_0_l in h. exact h.
  - pose proof (end2 p (4 * k + 2) z w R) as h. replace (4 * k + 2 + 4) with (4 * (k + 1) + 2) in h by lia.
    replace (4 * k + 2 + 2) with (4 * (k + 1)) in h by lia. exact h.
Qed.

(** The configuration right after a phase that ends with one [100] left ([y = 1]). *)
Definition cfgOne (p X : nat) (T : Tape) : Q * tape :=
  blank {{C}}> (S0 >> S1 >> S0 >> rep (p + 1) W (S1 >> S0 >> S1 >> S1 >> S1 >> S1 >> rep X V T)).
#[export] Hint Unfold cfgOne : tdefs.

(** Phase end with one [100] left: the start of the [y = 1] regime. *)
Lemma end1 : forall p x z w R,
  cfg p (lv (x + 2) 1 (lv (z + 2) (w + 4) R)) -->+ cfgOne p (x + 4) (lv (z + 4) (w + 2) R).
Proof.
  intros. pose proof (reset1 p w x z R) as h. rewrite (rot (1 + z)) in h.
  assert (e2 : forall S, S1 >> S0 >> S0 >> rep (1 + x) V (S1 >> S0 >> S0 >> S1 >> S0 >> S0 >> S) = rep (x + 4) V S).
  { intros. replace (x + 4) with (3 + (1 + x)) by lia. cbn [rep Nat.add Str_app]. rewrite !rep_out3. reflexivity. }
  rewrite e2 in h. conv h.
Qed.

(** The first part of the [y = 1] regime. *)
Lemma cleanC : forall p k z w R,
  cfg p (lv 0 (3 * (k + 1) + 1) (lv (z + 2) (w + 4) R)) -->+ cfgOne p (4 * k + 6) (lv (z + 4) (w + 2) R).
Proof.
  intros. eapply evstep_progress_trans.
  - pose proof (phase p (k + 1) 0 1 (lv (z + 2) (w + 4) R)) as h.
    rewrite Nat.add_0_l in h. exact h.
  - pose proof (end1 p (4 * k + 2) z w R) as h. replace (4 * k + 2 + 4) with (4 * k + 6) in h by lia.
    replace (4 * k + 2 + 2) with (4 * (k + 1)) in h by lia. exact h.
Qed.

(** What the converted front leaves behind after [counter1]: [(110)^2 11110 (110)^3 11 (100)^(X+2)]. *)
Definition twin (X : nat) (R : Tape) : Tape :=
  rep 2 W (S1 >> S1 >> S1 >> S1 >> S0 >> rep 3 W (S1 >> S1 >> rep (X + 2) V R)).
#[export] Hint Unfold twin : tdefs.

(** The second part of the [y = 1] regime: the counter becomes a new front of [p + 1] with an empty counter. *)
Lemma oneCounter : forall p X R, cfgOne p (X + 6) R -->+ cfg 0 (lv 0 (p + 1) (twin X R)).
Proof. intros. pose proof (counter1 X p R) as h. conv h. Qed.

Lemma cleanC2 : forall p k z w R,
  cfg p (lv 0 (3 * (k + 1) + 1) (lv (z + 2) (w + 4) R)) -->+ cfg 0 (lv 0 (p + 1) (twin (4 * k) (lv (z + 4) (w + 2) R))).
Proof.
  intros. eapply progress_trans; [apply cleanC |]. replace (4 * k + 6) with (4 * k + 6) by lia. apply oneCounter.
Qed.
