(** * The y = 1 regime and the block phases, put together; the closed set; the main theorem
    (port of [lean/OneRun.lean])

    [yStage]: from [cfg 0 (lv 0 q (twin X T))] (what [oneCounter] leaves) the front's phase ends against the twin
    levels, the second bouncer runs down ([bnc], by induction) and the copy stage [Cp 0 (2q + 4)] starts.
    [deepF]: a carry into the first level [(a, b)] of the copy stage and everything behind it.
    [absorb1], [absorbZ], [absorbF], [eEnd]: the phases of a block front.
    [Fam]: the configurations the run keeps coming back to; [famStep]: from each of them the run reaches another
    one in at least one step.  [nonhalt]: the machine never halts from blank tape. *)

From Coq Require Import Lists.List. Import ListNotations.
From Coq Require Import Lia PeanoNat.
From BusyCoq Require Import H112769_Base H112769_Macro H112769_Carry H112769_TailEnd H112769_Deep
  H112769_Front H112769_One H112769_Start.
Set Default Goal Selector "!".
Open Scope nat_scope.

(** Equal configurations up to arithmetic in the arguments. *)
Ltac aeq := solve [cbn [encs stape sst fst snd]; repeat match goal with
  | |- ?x = ?x => reflexivity
  | |- @eq nat _ _ => lia
  | |- _ = _ => progress f_equal
  end].
Ltac aconv H :=
  first
  [ exact H
  | eapply pg_conv; [exact H | aeq | aeq]
  | eapply ev_conv; [exact H | aeq | aeq]
  | conv H ].

(** ** The second bouncer *)

Lemma dbl : forall a b c d T, S2c (a + 8) (b + 2) (c + 2) (d + 18) T -->+ S2c (a + 4) (b + 8) (c + 20) d T.
Proof.
  intros. apply (pp (S1c (a + 6) (b + 4) (c + 10) (d + 10) T)).
  - aconv (e_b21 (a + 4) b c (d + 10) T).
  - aconv (e_b12 (a + 2) (b + 2) (c + 8) d T).
Qed.

Lemma lastb : forall b c d T, S2c 4 (b + 2) (c + 2) (d + 18) T -->+ S2c 0 (b + 8) (c + 20) d T.
Proof.
  intros. apply (pp (S1c 2 (b + 4) (c + 10) (d + 10) T)).
  - aconv (e_b21 0 b c (d + 10) T).
  - aconv (e_b12z (b + 2) (c + 8) d T).
Qed.

Lemma bnc : forall j b c d T,
  S2c (4 * j + 4) (b + 2) (c + 2) (d + 18 * j + 18) T -->+ S2c 0 (b + 6 * j + 8) (c + 18 * j + 20) d T.
Proof.
  induction j as [| j IH]; intros b c d T.
  - aconv (lastb b c d T).
  - apply (pp (S2c (4 * j + 4) (b + 8) (c + 20) (d + 18 * j + 18) T)).
    + aconv (dbl (4 * j) b c (d + 18 * j + 18) T).
    + aconv (IH (b + 6) (c + 18) d T).
Qed.

Lemma yeR : forall r, r <= 2 -> forall x X T,
  cfg 0 (lv (x + 4) r (twin (X + 38) T)) -->+ S2c (x + 4) (2 * r + 2) (6 * r + 10) (X + 34 - 6 * r) T.
Proof.
  intros r hr x X T. destruct r as [| [| [| r]]]; [| | | lia].
  - aconv (e_ye0 X x T).
  - aconv (e_ye1 X x T).
  - aconv (e_ye2 X x T).
Qed.

(** From the new front to the copy stage. *)
Lemma yStage : forall q Xt T, q mod 2 = 1 -> 6 * q + 32 <= Xt ->
  cfg 0 (lv 0 q (twin Xt T)) -->+ Cp 0 (2 * q + 4) (enc (6 * q + 14) (Xt - 6 * q - 8) T).
Proof.
  intros q Xt T hq hX.
  destruct (Nat.le_exists_sub 38 Xt ltac:(modlia)) as [X [-> _]].
  destruct (Nat.lt_ge_cases q 3) as [hq3 | hq3].
  - assert (q = 1) by modlia. subst q.
    apply (pp (S2c 0 4 16 (X + 28) T)).
    + aconv (e_ye1z X T).
    + aconv (e_bend 2 14 (X + 8) T).
  - pose proof (Nat.div_mod_eq q 3) as hd. pose proof (Nat.mod_upper_bound q 3 ltac:(lia)) as hr.
    set (r := q mod 3) in *. set (k' := q / 3) in *.
    destruct (Nat.le_exists_sub 1 k' ltac:(lia)) as [k [hk _]].
    apply (ep (cfg 0 (lv (4 * k + 4) r (twin (X + 38) T)))).
    { aconv (phase 0 (k + 1) 0 r (twin (X + 38) T)). }
    apply (pp (S2c (4 * k + 4) (2 * r + 2) (6 * r + 10) (X + 34 - 6 * r) T)).
    { aconv (yeR r ltac:(lia) (4 * k) X T). }
    apply (pp (S2c 0 (2 * r + 6 * k + 8) (6 * r + 18 * k + 28) (X + 34 - 6 * r - 18 * k - 18) T)).
    { aconv (bnc k (2 * r) (6 * r + 8) (X + 34 - 6 * r - 18 * k - 18) T). }
    aconv (e_bend (2 * r + 6 * k + 6) (6 * r + 8 + 18 * k + 18) (X - 6 * r - 18 * k - 4) T).
Qed.

(** ** The carry of the copy stage *)

(** The tape ends that may follow the copy stage's first level directly. *)
Definition T4 (i : nat) : Prop := i = 27 \/ i = 28 \/ i = 30 \/ i = 31.

(** What a carry into the first level [(a, b)] brings back. *)
Definition CopyOut (a b : nat) (s : Sig) (Fs : list (nat * nat)) (j : nat) : Prop :=
  match s with
  | SC => exists a' b' Fs', Fs = (a', b') :: Fs' /\ (Fs' = [] -> T4 j) /\
      ((2 <= b /\ a' = a + 2 /\ b' + 2 = b) \/ (b <= 1 /\ a <= a'))
  | Bv n => b <= 1 /\ a <= n + 1 /\ (Fs = [] -> Bare j)
  | Bz n => b <= 1 /\ a <= n /\ (Fs = [] -> Bare j)
  end.

Lemma deepF : forall a b Ls, BigL Ls -> forall i, i < 32 -> (Ls = [] -> T4 i) -> 8 <= a -> forall X,
  exists s Fs j, j < 32 /\ Strong s /\ BigL Fs /\ CopyOut a b s Fs j /\
    X {{A}}> encs ((a, b) :: Ls) (tl i) -->+ X {{sst s}}> stape s (encs Fs (tl j)).
Proof.
  intros a b Ls hL i hi ht ha X.
  destruct (Nat.le_exists_sub 8 a ha) as [c [-> _]].
  destruct (Nat.lt_ge_cases b 2) as [hb | hb].
  - destruct Ls as [| l Ls].
    + destruct (ht eq_refl) as [-> | [-> | [-> | ->]]]; destruct b as [| [| b]]; try lia; cbn [encs].
      * exists (Bv (c + 7)), (@nil (nat * nat)), 30. split; [lia |]. split; [simpl; lia |]. split; [exact BigL_nil |].
        split; [simpl; split; [lia |]; split; [lia |]; intros _; unfold Bare; lia | apply e_tl27_0].
      * exists SC, [(c + 8, 0)], 31. split; [lia |]. split; [exact I |]. split; [apply BigL_lv; [bigv | exact BigL_nil] |].
        split; [| apply e_tl27_1]. exists (c + 8), 0, (@nil (nat * nat)). split; [reflexivity |]. split; [intros _; unfold T4; lia |]. right; lia.
      * exists (Bv (c + 7)), [(6, 2)], 7. split; [lia |]. split; [simpl; lia |]. split; [apply BigL_lv; [bigv | exact BigL_nil] |].
        split; [simpl; split; [lia |]; split; [lia |]; intros e; discriminate e | apply e_tl28_0].
      * exists SC, [(c + 8, 0); (0, 0); (0, 0); (0, 0); (0, 6)], 7. split; [lia |]. split; [exact I |].
        split; [apply BigL_lv; [bigv |]; apply BigL_q; [lia | exact BigL_nil] |].
        split; [| apply e_tl28_1]. exists (c + 8), 0, [(0, 0); (0, 0); (0, 0); (0, 6)]. split; [reflexivity |]. split; [intros e; discriminate e |]. right; lia.
      * exists (Bv (c + 7)), [(2, 6)], 8. split; [lia |]. split; [simpl; lia |]. split; [apply BigL_lv; [bigv | exact BigL_nil] |].
        split; [simpl; split; [lia |]; split; [lia |]; intros e; discriminate e | apply e_tl30_0].
      * exists SC, [(c + 8, 0); (0, 8)], 8. split; [lia |]. split; [exact I |].
        split; [apply BigL_lv; [bigv |]; apply BigL_lv; [bigv | exact BigL_nil] |].
        split; [| apply e_tl30_1]. exists (c + 8), 0, [(0, 8)]. split; [reflexivity |]. split; [intros e; discriminate e |]. right; lia.
      * exists (Bz (c + 8)), (@nil (nat * nat)), 30. split; [lia |]. split; [simpl; lia |]. split; [exact BigL_nil |].
        split; [simpl; split; [lia |]; split; [lia |]; intros _; unfold Bare; lia | apply e_tl31_0].
      * exists (Bv (c + 9)), (@nil (nat * nat)), 30. split; [lia |]. split; [simpl; lia |]. split; [exact BigL_nil |].
        split; [simpl; split; [lia |]; split; [lia |]; intros _; unfold Bare; lia | apply e_tl31_1].
    + assert (hz : exists zb, zlev (zb, c + 2) = (c + 8, b)).
      { destruct b as [| [| b]]; [exists false | exists true | lia]; simpl; f_equal; lia. }
      destruct hz as [zb hz].
      destruct (deep (l :: Ls) hL ltac:(discriminate) i hi (Zl (zb, c + 2) X)) as [s [Fs [j [hj [hs [hF [hc h2]]]]]]].
      pose proof (rpass (zb, c + 2) X (encs (l :: Ls) (tl i))) as h1.
      pose proof (lpass (zb, c + 2) (s, Fs) X (tl j) (good_of_strong s Fs j hj hs)) as h3.
      destruct (big_lstep zb (c + 2) ltac:(lia) s Fs hs hF) as [hs' hF'].
      exists (fst (lstep (zb, c + 2) (s, Fs))), (snd (lstep (zb, c + 2) (s, Fs))), j.
      split; [exact hj |]. split; [exact hs' |]. split; [exact hF' |]. split.
      * assert (hb' : (zb = false -> b = 0) /\ (zb = true -> b = 1)).
        { destruct zb; simpl in hz; injection hz; intros; split; intros; congruence || lia. }
        destruct hb' as [hb0 hb1].
        destruct s as [| n | n]; simpl in hs; destruct zb; simpl.
        -- specialize (hb1 eq_refl). split; [lia |]. split; [lia |]. intros e. apply bare_of_cend. exact (hc e eq_refl).
        -- specialize (hb0 eq_refl). split; [lia |]. split; [lia |]. intros e. apply bare_of_cend. exact (hc e eq_refl).
        -- specialize (hb1 eq_refl). exists (c + 2 + 6), 0, ((0, n + 1) :: Fs).
           split; [reflexivity |]. split; [intros e; discriminate e |]. right; lia.
        -- specialize (hb0 eq_refl). destruct n as [| m]; [lia |]. simpl.
           split; [lia |]. split; [lia |]. intros e; discriminate e.
        -- specialize (hb1 eq_refl). destruct n as [| m]; [lia |]. simpl.
           exists (c + 2 + 6), 0, ((0, 0) :: (0, 0) :: (0, 0) :: (0, m) :: Fs).
           split; [reflexivity |]. split; [intros e; discriminate e |]. right; lia.
        -- specialize (hb0 eq_refl). destruct n as [| [| [| [| [| [| m]]]]]]; try lia. simpl.
           split; [lia |]. split; [lia |]. intros e; discriminate e.
      * rewrite hz in h1. simpl in h1, h3.
        eapply progress_trans; [exact h1 |]. eapply progress_trans; [exact h2 | exact h3].
  - destruct (Nat.le_exists_sub 2 b hb) as [b' [-> _]].
    exists SC, ((c + 10, b') :: Ls), i. split; [exact hi |]. split; [exact I |].
    split; [apply BigL_lv; [unfold BigLv; modlia | exact hL] |]. split.
    + exists (c + 10), b', Ls. split; [reflexivity |]. split; [exact ht |]. left; lia.
    + aconv (tickG (c + 7) b' X (encs Ls (tl i))).
Qed.

(** ** The phases of a block front *)

Ltac d3 Y := pose proof (Nat.div_mod_eq Y 3); pose proof (Nat.mod_upper_bound Y 3 ltac:(lia)).

Lemma abR : forall r, r <= 2 -> forall m v x R,
  cfg 0 (lv (x + 2) r (Bk (v + 2) (m + 8) R)) -->+ cfg 0 (lv (x + v + 16) (m + r) R).
Proof.
  intros r hr m v x R. destruct r as [| [| [| r]]]; [| | | lia].
  - aconv (e_ab0 m v x R).
  - aconv (e_ab1 m v x R).
  - aconv (e_ab2 m v x R).
Qed.

Lemma pzR : forall r, r <= 2 -> forall m v x R,
  cfg 0 (lv (x + 2) r (Bk 10 0 (Bk (v + 2) (m + 12) R))) -->+ cfg 0 (lv (x + v + 30) (m + 2 + r) R).
Proof.
  intros r hr m v x R. destruct r as [| [| [| r]]]; [| | | lia].
  - aconv (e_pz0 m v x R).
  - aconv (e_pz1 m v x R).
  - aconv (e_pz2 m v x R).
Qed.

Lemma pfR : forall r, r <= 2 -> forall m v x R,
  cfg 0 (lv (x + 2) r (Bk 10 4 (Bk (v + 2) (m + 12) R))) -->+ cfg 0 (lv (x + v + 34) (m + 3 + r) R).
Proof.
  intros r hr m v x R. destruct r as [| [| [| r]]]; [| | | lia].
  - aconv (e_pf0 m v x R).
  - aconv (e_pf1 m v x R).
  - aconv (e_pf2 m v x R).
Qed.

(** The sweeps of a phase, with the count [Y] split as [3 (Y / 3) + Y mod 3]. *)
Lemma phase3 : forall p X Y R, cfg p (lv X Y R) -->* cfg p (lv (X + 4 * (Y / 3)) (Y mod 3) R).
Proof.
  intros. pose proof (phase p (Y / 3) X (Y mod 3) R) as h. rewrite <- (Nat.div_mod_eq Y 3) in h. exact h.
Qed.

(** Sweeps on the front, then the block behind it is absorbed. *)
Lemma absorb1 : forall X Y v M R, 2 <= X + 4 * (Y / 3) -> 2 <= v -> 8 <= M ->
  cfg 0 (lv X Y (Bk v M R)) -->+ cfg 0 (lv (X + 4 * (Y / 3) + v + 12) (M - 8 + Y mod 3) R).
Proof.
  intros X Y v M R h1 hv hM. d3 Y.
  destruct (Nat.le_exists_sub 2 _ h1) as [x [hx _]].
  destruct (Nat.le_exists_sub 2 v hv) as [v' [-> _]].
  destruct (Nat.le_exists_sub 8 M hM) as [m [-> _]].
  pose proof (phase3 0 X Y (Bk (v' + 2) (m + 8) R)) as h. rewrite hx in h.
  apply (ep _ _ _ h). aconv (abR (Y mod 3) ltac:(lia) m v' x R).
Qed.

(** The same with the small block [Bk 10 0] and the block after it. *)
Lemma absorbZ : forall X Y v M R, 2 <= X + 4 * (Y / 3) -> 2 <= v -> 12 <= M ->
  cfg 0 (lv X Y (Bk 10 0 (Bk v M R))) -->+ cfg 0 (lv (X + 4 * (Y / 3) + v + 26) (M - 10 + Y mod 3) R).
Proof.
  intros X Y v M R h1 hv hM. d3 Y.
  destruct (Nat.le_exists_sub 2 _ h1) as [x [hx _]].
  destruct (Nat.le_exists_sub 2 v hv) as [v' [-> _]].
  destruct (Nat.le_exists_sub 12 M hM) as [m [-> _]].
  pose proof (phase3 0 X Y (Bk 10 0 (Bk (v' + 2) (m + 12) R))) as h. rewrite hx in h.
  apply (ep _ _ _ h). aconv (pzR (Y mod 3) ltac:(lia) m v' x R).
Qed.

(** The same with the small block [Bk 10 4] and the block after it. *)
Lemma absorbF : forall X Y v M R, 2 <= X + 4 * (Y / 3) -> 2 <= v -> 12 <= M ->
  cfg 0 (lv X Y (Bk 10 4 (Bk v M R))) -->+ cfg 0 (lv (X + 4 * (Y / 3) + v + 30) (M - 9 + Y mod 3) R).
Proof.
  intros X Y v M R h1 hv hM. d3 Y.
  destruct (Nat.le_exists_sub 2 _ h1) as [x [hx _]].
  destruct (Nat.le_exists_sub 2 v hv) as [v' [-> _]].
  destruct (Nat.le_exists_sub 12 M hM) as [m [-> _]].
  pose proof (phase3 0 X Y (Bk 10 4 (Bk (v' + 2) (m + 12) R))) as h. rewrite hx in h.
  apply (ep _ _ _ h). aconv (pfR (Y mod 3) ltac:(lia) m v' x R).
Qed.

(** The last phase of a block front: sweeps, then the phase end with the carry into everything behind it. *)
Lemma eEnd : forall X Y R, DeepT R -> 2 <= X + 4 * (Y / 3) ->
  exists s T', DeepT T' /\ cfg 0 (lv X Y R) -->+ nres (Y mod 3) 0 (X + 4 * (Y / 3) - 2) s T'.
Proof.
  intros X Y R hR h1. d3 Y.
  pose proof (phase3 0 X Y R) as h.
  replace (X + 4 * (Y / 3)) with (X + 4 * (Y / 3) - 2 + 2) in h by lia.
  destruct (nEnd (Y mod 3) ltac:(lia) 0 (X + 4 * (Y / 3) - 2) R hR) as [s [T' [hT h2]]].
  exists s, T'. split; [exact hT |]. exact (ep _ _ _ h h2).
Qed.

(** ** The closed set *)

(** The configurations the run keeps coming back to: a clean phase start, the start of the [y = 1] regime
    ([cfgOne]), and a copy stage; each with the tape behind it in the closed set [DeepT] (or [BigL]), and with
    the sizes that keep the next stage going. *)
Definition Fam (c : Q * tape) : Prop :=
  (exists p y T, c = cfg p (lv 0 y T) /\ DeepT T /\ p mod 2 = 0 /\ 5 * p + 40 <= y) \/
  (exists p X T, c = cfgOne p X T /\ DeepT T /\ p mod 2 = 0 /\ 6 * p + 44 <= X) \/
  (exists n wa a b Ls i, c = Cp n wa (encs ((a, b) :: Ls) (tl i)) /\ (wa = 6 \/ wa = 10 \/ wa = 14 \/ 18 <= wa) /\
    BigL Ls /\ i < 32 /\ (Ls = [] -> T4 i) /\ 20 <= a /\ 22 <= a + b - b mod 2 /\ 16 <= n + b).

Lemma famNres : forall r, r <= 2 -> forall p x s T, DeepT T -> p mod 2 = 0 ->
  5 * p + 50 <= x + 2 -> 6 * p + 44 <= x + 2 -> Fam (nres r p x s T).
Proof.
  intros r hr p x s T hT hp h1 h2.
  destruct r as [| [| [| r]]]; [| | | lia]; destruct s as [| n | n]; cbn [nres].
  - left. exists (p + 2), (x + 2), T. split; [reflexivity |]. split; [exact hT |]. split; modlia.
  - right; left. exists p, (x + 2), T. split; [reflexivity |]. split; [exact hT |]. split; lia.
  - right; left. exists p, (x + 2), T. split; [reflexivity |]. split; [exact hT |]. split; lia.
  - right; left. exists p, (x + 4), T. split; [reflexivity |]. split; [exact hT |]. split; lia.
  - left. exists (p + 2), (x + 2), T. split; [reflexivity |]. split; [exact hT |]. split; modlia.
  - left. exists (p + 2), (x + 2), T. split; [reflexivity |]. split; [exact hT |]. split; modlia.
  - left. exists (p + 2), (x + 4), T. split; [reflexivity |]. split; [exact hT |]. split; modlia.
  - left. exists (p + 2), (x + 4), T. split; [reflexivity |]. split; [exact hT |]. split; modlia.
  - left. exists (p + 2), (x + 4), T. split; [reflexivity |]. split; [exact hT |]. split; modlia.
Qed.

Lemma eFam : forall X Y R, DeepT R -> 50 <= X -> exists c', Fam c' /\ cfg 0 (lv X Y R) -->+ c'.
Proof.
  intros X Y R hR h. d3 Y.
  destruct (eEnd X Y R hR ltac:(lia)) as [s [T' [hT h2]]].
  eexists. split; [| exact h2]. apply famNres; [lia | exact hT | reflexivity | lia | lia].
Qed.

(** The block fronts that [Cq] makes end their phases in the closed set. *)
Lemma fin1 : forall n v M F, DeepT F -> 13 <= n -> 18 <= v -> 8 <= M ->
  exists c', Fam c' /\ cfg 0 (lv 0 (n + 2) (Bk v M F)) -->+ c'.
Proof.
  intros n v M F hF hn hv hM. d3 (n + 2).
  destruct (eFam (0 + 4 * ((n + 2) / 3) + v + 12) (M - 8 + (n + 2) mod 3) F hF ltac:(lia)) as [c' [hc h]].
  exists c'. split; [exact hc |]. eapply pp; [apply absorb1; lia | exact h].
Qed.

Lemma finZ : forall n v M F, DeepT F -> 13 <= n -> 6 <= v -> 12 <= M ->
  exists c', Fam c' /\ cfg 0 (lv 0 (n + 2) (Bk 10 0 (Bk v M F))) -->+ c'.
Proof.
  intros n v M F hF hn hv hM. d3 (n + 2).
  destruct (eFam (0 + 4 * ((n + 2) / 3) + v + 26) (M - 10 + (n + 2) mod 3) F hF ltac:(lia)) as [c' [hc h]].
  exists c'. split; [exact hc |]. eapply pp; [apply absorbZ; lia | exact h].
Qed.

Lemma finF : forall n v M F, DeepT F -> 13 <= n -> 6 <= v -> 12 <= M ->
  exists c', Fam c' /\ cfg 0 (lv 0 (n + 2) (Bk 10 4 (Bk v M F))) -->+ c'.
Proof.
  intros n v M F hF hn hv hM. d3 (n + 2).
  destruct (eFam (0 + 4 * ((n + 2) / 3) + v + 30) (M - 9 + (n + 2) mod 3) F hF ltac:(lia)) as [c' [hc h]].
  exists c'. split; [exact hc |]. eapply pp; [apply absorbF; lia | exact h].
Qed.

Lemma finG : forall n w v M F, DeepT F -> 13 <= n -> 2 <= w -> 6 <= v -> 12 <= M ->
  exists c', Fam c' /\ cfg 0 (lv 0 (n + 2) (Bk 10 (w + 6) (Bk v M F))) -->+ c'.
Proof.
  intros n w v M F hF hn hw hv hM. d3 (n + 2).
  set (X1 := 0 + 4 * ((n + 2) / 3) + 10 + 12). set (Y1 := w + 6 - 8 + (n + 2) mod 3).
  d3 Y1.
  destruct (eFam (X1 + 4 * (Y1 / 3) + v + 12) (M - 8 + Y1 mod 3) F hF ltac:(lia)) as [c' [hc h]].
  exists c'. split; [exact hc |].
  eapply pp; [apply absorb1; lia |]. eapply pp; [apply absorb1; lia | exact h].
Qed.

Lemma cqFam : forall n wa v0 M F, DeepT F -> (wa = 6 \/ wa = 10 \/ wa = 14 \/ 18 <= wa) ->
  (v0 = 2 \/ v0 = 6) -> 17 <= M -> 15 <= n ->
  exists c', Fam c' /\ Cq (n + 2) (wa - 1) (enc v0 M F) -->+ c'.
Proof.
  intros n wa v0 M F hF hw hv0 hM hn.
  destruct (Nat.le_exists_sub 12 M ltac:(lia)) as [m [-> _]].
  destruct hw as [-> | [-> | [-> | hw]]].
  - destruct (fin1 n (v0 + 18) (m + 3) F hF ltac:(lia) ltac:(lia) ltac:(lia)) as [c' [hc h]].
    exists c'. split; [exact hc |].
    destruct hv0 as [-> | ->]; eapply pp; [exact (e_cq5_2 m n F) | exact h | exact (e_cq5_6 m n F) | exact h].
  - destruct (finZ n (v0 + 4) (m + 9) F hF ltac:(lia) ltac:(lia) ltac:(lia)) as [c' [hc h]].
    exists c'. split; [exact hc |].
    destruct hv0 as [-> | ->]; eapply pp; [exact (e_cq9_2 m n F) | exact h | exact (e_cq9_6 m n F) | exact h].
  - destruct (finF n (v0 + 4) (m + 9) F hF ltac:(lia) ltac:(lia) ltac:(lia)) as [c' [hc h]].
    exists c'. split; [exact hc |].
    destruct hv0 as [-> | ->]; eapply pp; [exact (e_cq13_2 m n F) | exact h | exact (e_cq13_6 m n F) | exact h].
  - destruct (Nat.le_exists_sub 16 wa ltac:(lia)) as [w [-> _]].
    replace (w + 16 - 1) with (w + 15) by lia.
    destruct (finG n w (v0 + 4) (m + 9) F hF ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [c' [hc h]].
    exists c'. split; [exact hc |].
    destruct hv0 as [-> | ->]; eapply pp; [exact (e_cqG2 m n w F) | exact h | exact (e_cqG6 m n w F) | exact h].
Qed.

(** ** Each family comes back to the closed set *)

Lemma stepN : forall p y T, DeepT T -> p mod 2 = 0 -> 5 * p + 40 <= y ->
  exists c', Fam c' /\ cfg p (lv 0 y T) -->+ c'.
Proof.
  intros p y T hT hp hy. d3 y.
  destruct (Nat.le_exists_sub 1 (y / 3) ltac:(lia)) as [k [hk _]].
  pose proof (phase p (k + 1) 0 (y mod 3) T) as h1.
  replace (3 * (k + 1) + y mod 3) with y in h1 by lia.
  replace (0 + 4 * (k + 1)) with (4 * k + 2 + 2) in h1 by lia.
  destruct (nEnd (y mod 3) ltac:(lia) p (4 * k + 2) T hT) as [s [T' [hT' h2]]].
  eexists. split; [| exact (ep _ _ _ h1 h2)].
  apply famNres; [lia | exact hT' | exact hp | lia | lia].
Qed.

Lemma stepOne : forall p X T, DeepT T -> p mod 2 = 0 -> 6 * p + 44 <= X ->
  exists c', Fam c' /\ cfgOne p X T -->+ c'.
Proof.
  intros p X T hT hp hX.
  destruct (Nat.le_exists_sub 6 X ltac:(lia)) as [X' [-> _]].
  pose proof (oneCounter p X' T) as h1.
  pose proof (yStage (p + 1) X' T ltac:(modlia) ltac:(lia)) as h2.
  destruct hT as [Ls [i [-> [hL [hi hb]]]]].
  eexists. split; [| exact (pp _ _ _ h1 h2)].
  right; right. exists 0, (2 * (p + 1) + 4), (6 * (p + 1) + 14), (X' - 6 * (p + 1) - 8), Ls, i.
  split; [reflexivity |]. split; [modlia |]. split; [exact hL |]. split; [exact hi |]. split.
  { intros e. destruct (hb e) as [-> | [-> | ->]]; unfold T4; lia. }
  split; [lia |]. split; [modlia | lia].
Qed.

Lemma bigL_tail : forall a b Ls, BigL ((a, b) :: Ls) -> 1 <= a -> BigL Ls.
Proof. intros a b Ls h ha. inversion h; subst; [assumption | lia]. Qed.

Lemma stepCp : forall n wa a b Ls i, (wa = 6 \/ wa = 10 \/ wa = 14 \/ 18 <= wa) -> BigL Ls -> i < 32 ->
  (Ls = [] -> T4 i) -> 20 <= a -> 22 <= a + b - b mod 2 -> 16 <= n + b ->
  exists c', Fam c' /\ Cp n wa (encs ((a, b) :: Ls) (tl i)) -->+ c'.
Proof.
  intros n wa a b Ls i hw hL hi ht ha hab hnb.
  destruct (Nat.le_exists_sub 2 wa ltac:(lia)) as [w [-> _]].
  pose proof (e_cpx n w (encs ((a, b) :: Ls) (tl i))) as h1.
  destruct (deepF a b Ls hL i hi ht ltac:(lia) (LX n w)) as [s [Fs [j [hj [hs [hF [hout h2]]]]]]].
  destruct s as [| N | N]; cbn [CopyOut] in hout.
  - destruct hout as [a' [b' [Fs' [-> [ht' hcase]]]]].
    cbn [sst stape encs] in h2.
    destruct (enc_head a' b' (encs Fs' (tl j))) as [T' hT']. rewrite hT' in h2.
    pose proof (e_cpC n w T') as h3.
    exists (Cp (n + 2) (w + 2) (S1 >> T')). split.
    + right; right. exists (n + 2), (w + 2), a', b', Fs', j.
      split; [cbn [encs]; rewrite hT'; reflexivity |]. split; [exact hw |].
      split; [exact (bigL_tail a' b' Fs' hF ltac:(lia)) |]. split; [exact hj |]. split; [exact ht' |].
      destruct hcase as [[hb2 [-> hb']] | [hb1 ha']].
      * subst b. split; [lia |]. split; [modlia | lia].
      * split; [lia |]. split; [modlia | modlia].
    + exact (pp _ _ _ h1 (pp _ _ _ h2 h3)).
  - destruct hout as [hb1 [hN hnil]].
    destruct (Nat.le_exists_sub 1 N ltac:(lia)) as [m [-> _]].
    pose proof (e_cpBv m n w (encs Fs (tl j))) as h3.
    destruct (cqFam n (w + 2) 2 m (encs Fs (tl j)) (ex_intro _ Fs (ex_intro _ j (conj eq_refl (conj hF (conj hj hnil)))))
      hw (or_introl eq_refl) ltac:(modlia) ltac:(modlia)) as [c' [hc h4]].
    replace (w + 2 - 1) with (w + 1) in h4 by lia.
    exists c'. split; [exact hc |]. exact (pp _ _ _ h1 (pp _ _ _ h2 (pp _ _ _ h3 h4))).
  - destruct hout as [hb1 [hN hnil]].
    destruct (Nat.le_exists_sub 6 N ltac:(modlia)) as [m [-> _]].
    pose proof (e_cpBz m n w (encs Fs (tl j))) as h3.
    destruct (cqFam n (w + 2) 6 (m + 1) (encs Fs (tl j)) (ex_intro _ Fs (ex_intro _ j (conj eq_refl (conj hF (conj hj hnil)))))
      hw (or_intror eq_refl) ltac:(modlia) ltac:(modlia)) as [c' [hc h4]].
    replace (w + 2 - 1) with (w + 1) in h4 by lia.
    exists c'. split; [exact hc |]. exact (pp _ _ _ h1 (pp _ _ _ h2 (pp _ _ _ h3 h4))).
Qed.

Lemma famStep : forall c, Fam c -> exists c', Fam c' /\ c -->+ c'.
Proof.
  intros c [h | [h | h]].
  - destruct h as (p & y & T & -> & hT & hp & hy). exact (stepN p y T hT hp hy).
  - destruct h as (p & X & T & -> & hT & hp & hX). exact (stepOne p X T hT hp hX).
  - destruct h as (n & wa & a & b & Ls & i & -> & hw & hL & hi & ht & ha & hab & hnb).
    exact (stepCp n wa a b Ls i hw hL hi ht ha hab hnb).
Qed.

(** ** The main theorem *)

(** The machine never halts from blank tape: the run reaches the clean phase start of step 58,429 ([start]), which
    is in the closed set [Fam], and from every configuration of [Fam] the run reaches another one in at least one
    step ([famStep]). *)
Theorem nonhalt : ~ halts tm c0.
Proof.
  apply (multistep_nonhalt tm c0 (cfg 2 (lv 0 72 (lv 12 26 R3)))); [exact start |].
  apply (progress_nonhalt tm Fam); [exact famStep |].
  left. exists 2, 72, (lv 12 26 R3). split; [reflexivity |]. split; [exact start_deep |]. split; [reflexivity | lia].
Qed.
