(** * A carry into the big levels and the tape end (port of [lean/Deep.lean])

    The levels behind the front are big ([BigL]) and the tape ends in one of 32 fixed words [tl i]
    ([H112769_TailEnd.v]).  [deep]: a carry entering such a level list in state [A] comes back as a strong signal in
    front of big finished levels and again one of the 32 tape ends.  So the set "big levels, then one of the 32 tape
    ends" is closed under carries, however many levels there are. *)

From Coq Require Import Lists.List. Import ListNotations.
From Coq Require Import Lia PeanoNat.
From BusyCoq Require Import H112769_Base H112769_Macro H112769_Carry H112769_TailEnd.
Set Default Goal Selector "!".
Open Scope nat_scope.

Lemma tl_head : forall j, j < 32 -> exists T, tl j = S1 >> T.
Proof. intros j hj. do 32 (destruct j as [| j]; [eexists; reflexivity |]). lia. Qed.

Lemma good_of_strong : forall s Fs j, j < 32 -> Strong s -> Good (s, Fs) (tl j).
Proof.
  intros [| n | n] Fs j hj h; simpl in h |- *; try lia.
  destruct Fs as [| f Fs]; [apply tl_head; assumption | apply encs_head].
Qed.

(** A left step over a big crossed level keeps the signal strong and the finished levels big. *)
Lemma big_lstep : forall (b : bool) c, 2 <= c -> forall s Fs, Strong s -> BigL Fs ->
  Strong (fst (lstep (b, c) (s, Fs))) /\ BigL (snd (lstep (b, c) (s, Fs))).
Proof.
  intros b c hc [| n | n] Fs hs hF; simpl in hs; destruct b; simpl.
  - split; [lia | exact hF].
  - split; [lia | exact hF].
  - split; [exact I |]. apply BigL_lv; [bigv |]. apply BigL_lv; [bigv | exact hF].
  - destruct n as [| m]; [lia |]. split; [simpl; lia |]. apply BigL_lv; [bigv | exact hF].
  - destruct n as [| m]; [lia |]. split; [exact I |]. apply BigL_lv; [bigv |]. apply BigL_q; [lia | exact hF].
  - destruct n as [| [| [| [| [| [| m]]]]]]; try lia. split; [simpl; lia |]. apply BigL_lv; [bigv | exact hF].
Qed.

(** A left step over a crossed level with a strong signal never comes back as [SC] without a finished level. *)
Lemma lstep_C : forall (b : bool) c s Fs, Strong s ->
  snd (lstep (b, c) (s, Fs)) = [] -> fst (lstep (b, c) (s, Fs)) = SC -> False.
Proof.
  intros b c [| n | n] Fs hs h1 h2; simpl in hs; destruct b; simpl in h1, h2; try discriminate.
  - destruct n as [| m]; [lia | discriminate].
  - destruct n as [| m]; [lia | discriminate].
  - destruct n as [| [| [| [| [| [| m]]]]]]; try lia. discriminate.
Qed.

(** The carry into big levels in front of one of the 32 tape ends. *)
Lemma deep : forall Ls, BigL Ls -> Ls <> [] -> forall i, i < 32 -> forall X,
  exists s Fs j, j < 32 /\ Strong s /\ BigL Fs /\ (Fs = [] -> s = SC -> CEnd j) /\
    X {{A}}> encs Ls (tl i) -->+ X {{sst s}}> stape s (encs Fs (tl j)).
Proof.
  intros Ls hL. induction hL as [| a b Ls hab hL IH | m Ls hm hL IH]; intros hne i hi X.
  - contradiction.
  - unfold BigLv in hab. destruct (Nat.lt_ge_cases b 2) as [hb | hb].
    + (* crossed: a >= 8 *)
      assert (hb' : b mod 2 = b) by (apply Nat.mod_small; lia).
      rewrite hb' in hab.
      destruct (Nat.le_exists_sub 8 a ltac:(lia)) as [c [-> _]].
      assert (hz : exists z : bool * nat, zlev z = (c + 8, b) /\ 2 <= snd z).
      { destruct b as [| [| b]]; [| | lia].
        - exists (false, c + 2). split; [simpl; f_equal; lia | simpl; lia].
        - exists (true, c + 2). split; [simpl; f_equal; lia | simpl; lia]. }
      destruct hz as [[zb zc] [hz hzc]]. simpl in hzc.
      destruct Ls as [| l Ls].
      * destruct (tail_step i hi zb zc hzc) as [s [Fs [j [hj [hs [hF [hc h]]]]]]].
        exists s, Fs, j. repeat split; try assumption.
        specialize (h X). rewrite hz in h. exact h.
      * destruct (IH ltac:(discriminate) i hi (Zl (zb, zc) X)) as [s [Fs [j [hj [hs [hF [_ h2]]]]]]].
        pose proof (rpass (zb, zc) X (encs (l :: Ls) (tl i))) as h1.
        pose proof (lpass (zb, zc) (s, Fs) X (tl j) (good_of_strong s Fs j hj hs)) as h3.
        destruct (big_lstep zb zc hzc s Fs hs hF) as [hs' hF'].
        exists (fst (lstep (zb, zc) (s, Fs))), (snd (lstep (zb, zc) (s, Fs))), j.
        repeat split; try assumption.
        { intros e1 e2. exact (False_ind _ (lstep_C zb zc s Fs hs e1 e2)). }
        rewrite hz in h1. simpl in h1, h3.
        eapply progress_trans; [exact h1 |]. eapply progress_trans; [exact h2 | exact h3].
    + (* tick *)
      destruct (Nat.le_exists_sub 2 b ltac:(lia)) as [b' [-> _]].
      destruct a as [| a].
      * exists SC, ((2, b') :: Ls), i. repeat split; try assumption.
        { apply BigL_lv; [bigv | exact hL]. }
        { intros e; discriminate e. }
        exact (tickO b' X (encs Ls (tl i))).
      * exists SC, ((a + 3, b') :: Ls), i. repeat split; try assumption.
        { apply BigL_lv; [unfold BigLv in *; modlia | exact hL]. }
        { intros e; discriminate e. }
        pose proof (tickG a b' X (encs Ls (tl i))) as h. replace (a + 1) with (S a) in h by lia. exact h.
  - destruct (Nat.le_exists_sub 4 m ltac:(lia)) as [m' [-> _]].
    exists SC, ((6, m') :: Ls), i. repeat split; try assumption.
    { apply BigL_lv; [unfold BigLv in *; modlia | exact hL]. }
    { intros e; discriminate e. }
    exact (tickQ m' X (encs Ls (tl i))).
Qed.
