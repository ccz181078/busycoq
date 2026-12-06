(** * A clean phase end, with the carry into all the levels behind the front (port of [lean/Front.lean])

    A phase on the front [(110)^(x+2) 11100 (100)^r] (r = 0, 1, 2 left over) ends like this: the head passes the
    counter and the front ([pass]) and enters the first level in state [A]; the carry runs into the levels behind
    ([deep]); the head comes back with a signal and the front finishes ([finish]): the counter gains 2, or the
    [y = 1] regime starts ([cfgOne]), and a level that did not absorb the carry is finished ([finL]).
    [nEnd]: every clean phase end keeps the tape behind the front in [DeepT]. *)

From Coq Require Import Lists.List. Import ListNotations.
From Coq Require Import Lia PeanoNat.
From BusyCoq Require Import H112769_Base H112769_Macro H112769_Carry H112769_TailEnd H112769_Deep H112769_FrontRules.
Set Default Goal Selector "!".
Open Scope nat_scope.

(** The left tape after the front's pass. *)
Definition preL (r p x : nat) : Tape :=
  match r with
  | 0 => preL0 p x
  | 1 => preL1 p x
  | _ => preL2 p x
  end.
#[export] Hint Unfold preL0 preL1 preL2 : tdefs.

Lemma pass : forall r, r <= 2 -> forall p x R, cfg p (lv (x + 2) r R) -->+ preL r p x {{A}}> R.
Proof.
  intros r hr p x R. destruct r as [| [| [| r]]]; [| | | lia]; cbn [preL].
  - pose proof (pre0 p x R) as h. conv h.
  - pose proof (pre1 p x R) as h. conv h.
  - pose proof (pre2 p x R) as h. conv h.
Qed.

(** The level the front finishes for a signal that did not absorb the carry. *)
Definition finL (s : Sig) : list (nat * nat) :=
  match s with
  | Bv (S n) => [(2, n)]
  | Bz (S (S (S (S (S (S n)))))) => [(6, n + 1)]
  | _ => []
  end.

(** The configuration after a clean phase end with [r] left over and signal [s] from the first level. *)
Definition nres (r p x : nat) (s : Sig) (T : Tape) : Q * tape :=
  match r, s with
  | 0, SC => cfg (p + 2) (lv 0 (x + 2) T)
  | 0, _ => cfgOne p (x + 2) T
  | 1, SC => cfgOne p (x + 4) T
  | 1, _ => cfg (p + 2) (lv 0 (x + 2) T)
  | _, _ => cfg (p + 2) (lv 0 (x + 4) T)
  end.

Lemma finish : forall r, r <= 2 -> forall p x s F, Good (s, []) F ->
  preL r p x {{sst s}}> stape s F -->+ nres r p x s (encs (finL s) F).
Proof.
  intros r hr p x s F hg.
  destruct s as [| n | n]; simpl in hg.
  - destruct hg as [T hT]. simpl in hT. subst F.
    destruct r as [| [| [| r]]]; [| | | lia]; cbn [preL nres finL encs sst stape].
    + pose proof (post0C p x T) as h. conv h.
    + pose proof (post1C p x T) as h. conv h.
    + pose proof (post2C p x T) as h. conv h.
  - destruct n as [| m]; [lia |].
    destruct r as [| [| [| r]]]; [| | | lia]; cbn [preL nres finL encs sst stape].
    + pose proof (post0Bv m p x F) as h. conv h.
    + pose proof (post1Bv m p x F) as h. conv h.
    + pose proof (post2Bv m p x F) as h. conv h.
  - destruct n as [| [| [| [| [| [| m]]]]]]; try lia.
    destruct r as [| [| [| r]]]; [| | | lia]; cbn [preL nres finL encs sst stape].
    + pose proof (post0Bz m p x F) as h. conv h.
    + pose proof (post1Bz m p x F) as h. conv h.
    + pose proof (post2Bz m p x F) as h. conv h.
Qed.

(** The three tape ends a carry can run into with no big level before it. *)
Definition Bare (i : nat) : Prop := i = 27 \/ i = 28 \/ i = 30.

Lemma bare_of_cend : forall j, CEnd j -> Bare j.
Proof. unfold CEnd, Bare. intros. lia. Qed.

Lemma t30_eq : encs [(6, 1)] (tl 7) = tl 30.
Proof. cbn [encs tl]. unfold t7, t30. teq. Qed.

Lemma eBare27 : forall X, X {{A}}> tl 27 -->+ X {{B}}> stape (Bz 6) (tl 7).
Proof. intros. pose proof (bare27 X) as h. cbn [tl]. unfold t27, t7. conv h. Qed.

Lemma eBare28 : forall X, X {{A}}> tl 28 -->+ X {{B}}> stape (Bz 7) (tl 7).
Proof. intros. pose proof (bare28 X) as h. cbn [tl]. unfold t28, t7. conv h. Qed.

Lemma eBare30 : forall X, X {{A}}> tl 30 -->+ X {{B}}> stape (Bv 7) (tl 8).
Proof. intros. pose proof (bare30 X) as h. cbn [tl]. unfold t30, t8. conv h. Qed.

(** The tape behind the front: big levels, then one of the 32 tape ends, which is one of [Bare] if there is no
    big level. *)
Definition DeepT (T : Tape) : Prop :=
  exists Ls i, T = encs Ls (tl i) /\ BigL Ls /\ i < 32 /\ (Ls = [] -> Bare i).

Lemma encs_append : forall A B R, encs (A ++ B) R = encs A (encs B R).
Proof. induction A as [| [x y] A IH]; intros; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma big_finL : forall s, Strong s -> forall F, BigL F -> BigL (finL s ++ F).
Proof.
  intros [| n | n] hs F hF; simpl in hs.
  - exact hF.
  - destruct n as [| m]; [lia |]. apply BigL_lv; [bigv | exact hF].
  - destruct n as [| [| [| [| [| [| m]]]]]]; try lia. apply BigL_lv; [bigv | exact hF].
Qed.

Lemma finL_nil : forall s, Strong s -> finL s = [] -> s = SC.
Proof.
  intros [| n | n] hs h; simpl in hs; [reflexivity | |].
  - destruct n as [| m]; [lia | discriminate].
  - destruct n as [| [| [| [| [| [| m]]]]]]; try lia. discriminate.
Qed.

Lemma good_nil : forall s Fs R, Good (s, Fs) R -> Good (s, []) (encs Fs R).
Proof. intros [| n | n] Fs R h; exact h. Qed.

(** A clean phase end keeps the tape behind the front in [DeepT], whatever the carry does. *)
Lemma nEnd : forall r, r <= 2 -> forall p x T, DeepT T ->
  exists s T', DeepT T' /\ cfg p (lv (x + 2) r T) -->+ nres r p x s T'.
Proof.
  intros r hr p x T [Ls [i [-> [hL [hi hb]]]]].
  pose proof (pass r hr p x (encs Ls (tl i))) as h1.
  destruct Ls as [| l Ls].
  - destruct (hb eq_refl) as [-> | [-> | ->]].
    + pose proof (finish r hr p x (Bz 6) (tl 7) ltac:(simpl; lia)) as h3.
      exists (Bz 6), (encs (finL (Bz 6)) (tl 7)). split.
      * exists (@nil (nat * nat)), 30. split; [exact t30_eq |]. split; [exact BigL_nil |]. split; [lia |]. intros _. unfold Bare; lia.
      * eapply progress_trans; [exact h1 |]. eapply progress_trans; [apply eBare27 | exact h3].
    + pose proof (finish r hr p x (Bz 7) (tl 7) ltac:(simpl; lia)) as h3.
      exists (Bz 7), (encs (finL (Bz 7)) (tl 7)). split.
      * exists [(6, 2)], 7. split; [reflexivity |]. split; [apply BigL_lv; [bigv | exact BigL_nil] |].
        split; [lia |]. intros e; discriminate e.
      * eapply progress_trans; [exact h1 |]. eapply progress_trans; [apply eBare28 | exact h3].
    + pose proof (finish r hr p x (Bv 7) (tl 8) ltac:(simpl; lia)) as h3.
      exists (Bv 7), (encs (finL (Bv 7)) (tl 8)). split.
      * exists [(2, 6)], 8. split; [reflexivity |]. split; [apply BigL_lv; [bigv | exact BigL_nil] |].
        split; [lia |]. intros e; discriminate e.
      * eapply progress_trans; [exact h1 |]. eapply progress_trans; [apply eBare30 | exact h3].
  - destruct (deep (l :: Ls) hL ltac:(discriminate) i hi (preL r p x)) as [s [Fs [j [hj [hs [hF [hc h2]]]]]]].
    pose proof (finish r hr p x s (encs Fs (tl j)) (good_nil s Fs _ (good_of_strong s Fs j hj hs))) as h3.
    exists s, (encs (finL s) (encs Fs (tl j))). split.
    + exists (finL s ++ Fs), j. split; [symmetry; apply encs_append |]. split; [apply big_finL; assumption |].
      split; [exact hj |]. intros e. apply app_eq_nil in e as [e1 e2].
      apply bare_of_cend. exact (hc e2 (finL_nil s hs e1)).
    + eapply progress_trans; [exact h1 |]. eapply progress_trans; [exact h2 | exact h3].
Qed.

(** A whole clean phase on an empty front [y = 3(k + 1) + r]. *)
Lemma nPhase : forall r, r <= 2 -> forall p k T, DeepT T ->
  exists s T', DeepT T' /\ cfg p (lv 0 (3 * (k + 1) + r) T) -->+ nres r p (4 * k + 2) s T'.
Proof.
  intros r hr p k T hT.
  destruct (nEnd r hr p (4 * k + 2) T hT) as [s [T' [hT' h2]]].
  exists s, T'. split; [exact hT' |].
  pose proof (phase p (k + 1) 0 r T) as h1.
  replace (0 + 4 * (k + 1)) with (4 * k + 2 + 2) in h1 by lia.
  eapply evstep_progress_trans; [exact h1 | exact h2].
Qed.
