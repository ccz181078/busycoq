(** * Eqv_F11Shield: 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE halts iff 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE halts

    Neither machine's halting behaviour is decided here; the theorem [eqv] says
    only that they halt together from blank tape.

    The second machine is the first one, started in state E, mirrored and with
    its states renamed ([partner]).  So it is enough to compare two runs of
    [tm]: one from E and one from A.

    After 73 steps from E and 152 steps from A both heads are in state F on the
    first cell of the same right part [1101] (blank tape further right), and the
    parts left of the head are

       E run:  (10)^2 110101011010
       A run:  (10)^2 11010101010101011010

    (left to right, blank tape further left).  The argument cuts the tape just
    left of the head's cell and never looks right of the cut, where the runs
    develop an irregular region that is not understood.

    Left of the cut the tape is always [(10)^m t]: a block that the machine
    lengthens by one pair at each visit to the far left end, followed by a
    short tail [t].  The head can only cross the cut leftwards in states B, E
    and F.  [pairs] lists 26 pairs of tails (with the parity of [m]): the E
    run's and the A run's.  For each pair and each entry state, both runs
    come back across the cut in the same state, leaving the right part as it
    was, with a pair from the list again ([allOK], checked with [vm_compute] using
    [asim], an abstract run in which a whole visit to the block is one step:
    [gadget]).  Such a pair of left parts is a "shield" ([Shield]): whatever
    happens right of the cut, the two runs then halt together
    ([halts_iff_shield]).
*)

From BusyCoq Require Import Individual62.
Require Import Lia PeanoNat List ZArith ZifyNat.
Require Import String.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

Module F11Shield.

(** ** Shields, for any machine *)

Section Shields.
Variable tm : TM.

(** [P Ls Ll] relates two left parts (nearest cell first).  [P] is a shield if,
    whenever the head steps left onto them in a state [q] that some left move
    enters, both runs come back to the cell right of the cut in the same state,
    with the right part unchanged, and with left parts related by [P] again. *)
Definition Shield (P : side -> side -> Prop) : Prop :=
  forall Ls Ll, P Ls Ll ->
  forall s a w q, tm (s, a) = Some (w, L, q) ->
  exists s' Ls' Ll', P Ls' Ll' /\ forall R,
    Ls <{{q}} R -[ tm ]->* Ls' {{s'}}> R /\
    Ll <{{q}} R -[ tm ]->* Ll' {{s'}}> R.

Lemma shield_swap P : Shield P -> Shield (fun x y => P y x).
Proof.
  intros HS Ls Ll HP s a w q Hq.
  destruct (HS Ll Ls HP s a w q Hq) as [s' [Ll' [Ls' [HP' H]]]].
  exists s', Ls', Ll'. split; [exact HP' |].
  intros R. destruct (H R). split; assumption.
Qed.

Lemma step_R_conf s a w s' l r :
  tm (s, a) = Some (w, R, s') ->
  l {{s}}> (a >> r) -[ tm ]-> (w >> l) {{s'}}> r.
Proof. intros H. exact (@step_right tm s s' a w l r H). Qed.

Lemma step_L_conf s a w s' l r :
  tm (s, a) = Some (w, L, s') ->
  l {{s}}> (a >> r) -[ tm ]-> l <{{s'}} (w >> r).
Proof. intros H. exact (@step_left tm s s' a w l r H). Qed.

Lemma shield_fwd P : Shield P ->
  forall n Ls Ll lw R s, P Ls Ll ->
  halts_in tm ((lw *> Ls) {{s}}> R) n ->
  halts tm ((lw *> Ll) {{s}}> R).
Proof.
  intros HS n. induction n as [n IH] using strong_induction.
  intros Ls Ll lw [a R] s HP Hh.
  destruct (tm (s, a)) as [[[w []] s'] |] eqn:Et.
  - destruct lw as [| b lw].
    + (* the head crosses the cut *)
      destruct (HS Ls Ll HP s a w s' Et) as [s'' [Ls' [Ll' [HP' H]]]].
      destruct (H (w >> R)) as [H1 H2].
      destruct (with_counter H1) as [k Hk].
      assert (Hm : ([] *> Ls) {{s}}> (a >> R) -[ tm ]->> S k / Ls' {{s''}}> (w >> R)).
      { econstructor; [apply step_L_conf; exact Et | exact Hk]. }
      pose proof (within_halt _ _ _ _ _ Hh Hm) as Hle.
      pose proof (preceeds_halt _ _ _ _ _ Hh Hm Hle) as Hh'.
      assert (Hl : halts tm (([] *> Ll') {{s''}}> (w >> R))).
      { apply (IH (n - S k) ltac:(lia) Ls' Ll' [] (w >> R) s'' HP' Hh'). }
      eapply halts_step; [eapply halts_evstep; [exact Hl | exact H2] |].
      apply step_L_conf. exact Et.
    + assert (Hst : ((b :: lw) *> Ls) {{s}}> (a >> R) -[ tm ]->
                    (lw *> Ls) {{s'}}> (b >> w >> R)).
      { exact (@step_left tm s s' a w (b >> lw *> Ls) R Et). }
      assert (Hm := multistep_S _ _ _ _ _ Hst (multistep_0 _ _)).
      pose proof (within_halt _ _ _ _ _ Hh Hm) as Hle.
      pose proof (preceeds_halt _ _ _ _ _ Hh Hm Hle) as Hh'.
      eapply halts_step.
      * exact (IH (n - 1) ltac:(lia) Ls Ll lw (b >> w >> R) s' HP Hh').
      * exact (@step_left tm s s' a w (b >> lw *> Ll) R Et).
  - assert (Hst := step_R_conf s a w s' (lw *> Ls) R Et).
    assert (Hm := multistep_S _ _ _ _ _ Hst (multistep_0 _ _)).
    pose proof (within_halt _ _ _ _ _ Hh Hm) as Hle.
    pose proof (preceeds_halt _ _ _ _ _ Hh Hm Hle) as Hh'.
    eapply halts_step.
    + exact (IH (n - 1) ltac:(lia) Ls Ll (w :: lw) R s' HP Hh').
    + exact (step_R_conf s a w s' (lw *> Ll) R Et).
  - apply halted_halts. exact Et.
Qed.

Lemma halts_iff_shield P : Shield P ->
  forall Ls Ll, P Ls Ll -> forall lw R s,
  halts tm ((lw *> Ls) {{s}}> R) <-> halts tm ((lw *> Ll) {{s}}> R).
Proof.
  intros HS Ls Ll HP lw R s. split; intros [n Hn].
  - exact (shield_fwd P HS n Ls Ll lw R s HP Hn).
  - exact (shield_fwd _ (shield_swap P HS) n Ll Ls lw R s HP Hn).
Qed.

End Shields.

(** ** The machines *)

Definition tm := Eval compute in (TM_from_str "1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE").
Definition tm' := Eval compute in (TM_from_str "1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE").

(** [tm'] is [tm] mirrored, with its states renamed. *)
Definition ren (q : Q) : Q :=
  match q with
  | A => D | B => E | C => C | D => F | E => A | F => B
  end.

Lemma partner_perm : Perm (flip tm) tm' ren.
Proof.
  split.
  - intros q s H. destruct q, s; cbv in H |- *; congruence.
  - intros q s s' d q' H. destruct q, s; cbv in H |- *; inversion H; subst; reflexivity.
Qed.

(** [flip (flip tm)] is [tm] state by state (stated this way to avoid
    functional extensionality). *)
Lemma flip_flip_perm : Perm (flip (flip tm)) tm (fun q => q).
Proof.
  split.
  - intros q s H. destruct q, s; cbv in H |- *; congruence.
  - intros q s s' d q' H. destruct q, s; cbv in H |- *; inversion H; subst; reflexivity.
Qed.

Lemma partner : halts tm (E;; tape0) <-> halts tm' c0.
Proof.
  split.
  - intros H. apply flip_halts in H.
    exact (perm_halts _ _ ren E tape0 partner_perm H).
  - intros H. apply (perm_halts' _ _ ren E tape0 partner_perm) in H.
    apply flip_halts in H.
    exact (perm_halts _ _ (fun q => q) E tape0 flip_flip_perm H).
Qed.

(** ** One-step helpers *)

Lemma evR s a w s' l r c :
  tm (s, a) = Some (w, R, s') ->
  (w >> l) {{s'}}> r -[ tm ]->* c ->
  l {{s}}> (a >> r) -[ tm ]->* c.
Proof. intros H1 H2. eapply evstep_step; [exact (step_R_conf tm s a w s' l r H1) | exact H2]. Qed.

Lemma evL s a w s' b l r c :
  tm (s, a) = Some (w, L, s') ->
  l {{s'}}> (b >> w >> r) -[ tm ]->* c ->
  (b >> l) {{s}}> (a >> r) -[ tm ]->* c.
Proof. intros H1 H2. eapply evstep_step; [exact (@step_left tm s s' a w (b >> l) r H1) | exact H2]. Qed.

Lemma evL0 s a w s' r c :
  tm (s, a) = Some (w, L, s') ->
  const S0 {{s'}}> (S0 >> w >> r) -[ tm ]->* c ->
  const S0 {{s}}> (a >> r) -[ tm ]->* c.
Proof. intros H1 H2. eapply evstep_step; [exact (@step_left tm s s' a w (const S0) r H1) | exact H2]. Qed.

Lemma ev_eq (c c' : Q * tape) : c = c' -> c -[ tm ]->* c'.
Proof. intros ->. apply evstep_refl. Qed.

(** ** The block (10)^m *)

(** The block of [m] pairs as a left part: nearest cell first, blank beyond. *)
Definition blk (m : nat) : side := [S0; S1]^^m *> const S0.

(** E sweeps left over [1 0 1 0 ...]. *)
Lemma sweepL j : forall L X,
  ([S1; S0]^^j *> L) {{E}}> (S0 >> X) -[ tm ]->* L {{E}}> (S0 >> [S0; S1]^^j *> X).
Proof.
  induction j as [| j IH]; intros L X.
  - apply evstep_refl.
  - change ((S1 >> S0 >> [S1; S0]^^j *> L) {{E}}> (S0 >> X) -[ tm ]->*
            L {{E}}> (S0 >> S0 >> S1 >> [S0; S1]^^j *> X)).
    eapply evL; [reflexivity |].
    eapply evL; [reflexivity |].
    rewrite <- lpow_shift2. apply IH.
Qed.

(** A sweeps right over [0 1 0 1 ...], through states A B F C. *)
Lemma sweepR j : forall L X,
  L {{A}}> ([S0; S1]^^(2 * j) *> X) -[ tm ]->* ([S0; S1]^^(2 * j) *> L) {{A}}> X.
Proof.
  induction j as [| j IH]; intros L X.
  - apply evstep_refl.
  - replace (2 * S j) with (S (S (2 * j))) by lia.
    change (L {{A}}> (S0 >> S1 >> S0 >> S1 >> [S0; S1]^^(2 * j) *> X) -[ tm ]->*
            (S0 >> S1 >> S0 >> S1 >> [S0; S1]^^(2 * j) *> L) {{A}}> X).
    eapply evR; [reflexivity |].
    eapply evR; [reflexivity |].
    eapply evR; [reflexivity |].
    eapply evR; [reflexivity |].
    pose proof (IH (S0 >> S1 >> S0 >> S1 >> L) X) as H.
    rewrite lpow_shift2, lpow_shift2 in H. exact H.
Qed.

Definition pm (p : bool) : nat := if p then 1 else 0.

Lemma pm_even j p : (2 * j) mod 2 = pm p -> p = false.
Proof. rewrite Nat.mul_comm, Nat.Div0.mod_mul. destruct p; cbn; congruence. Qed.

Lemma pm_odd j p : (2 * j + 1) mod 2 = pm p -> p = true.
Proof. rewrite Nat.add_comm, Nat.mul_comm, Nat.Div0.mod_add. destruct p; cbn; congruence. Qed.

(** **A visit to the block.**  E on the block's right end sweeps to the far
    left end, adds a pair there and comes back, in A if [m] is even and in F
    if [m] is odd. *)
Lemma gadget m p R :
  m mod 2 = pm p ->
  ([S1; S0]^^m *> const S0) {{E}}> (S0 >> R) -[ tm ]->*
  blk (S m) {{if p then F else A}}> R.
Proof.
  intros Hp.
  eapply evstep_trans; [apply sweepL |].
  eapply evL0; [reflexivity |].
  eapply evR; [reflexivity |].
  eapply evR; [reflexivity |].
  destruct (Nat.Even_or_Odd m) as [[j ->] | [j ->]].
  - replace p with false by (symmetry; exact (pm_even j p Hp)).
    eapply evstep_trans; [apply sweepR |].
    apply ev_eq. unfold blk. cbn [lpow].
    change ([S0; S1]^^(2 * j) *> S0 >> S1 >> const S0) with
      ([S0; S1]^^(2 * j) *> S0 >> S1 >> const S0).
    rewrite lpow_shift2. reflexivity.
  - replace p with true by (symmetry; exact (pm_odd j p Hp)).
    replace (2 * j + 1) with (S (2 * j)) by lia.
    change ([S0; S1]^^(S (2 * j)) *> R) with (S0 >> S1 >> [S0; S1]^^(2 * j) *> R).
    rewrite <- lpow_shift2.
    eapply evstep_trans; [apply sweepR |].
    eapply evR; [reflexivity |].
    eapply evR; [reflexivity |].
    apply ev_eq. unfold blk.
    rewrite lpow_shift2. reflexivity.
Qed.

(** The block seen from its right end. *)
Lemma block_tail m : S1 >> [S0; S1]^^m *> const S0 = [S1; S0]^^(S m) *> const S0.
Proof.
  induction m as [| m IH].
  - cbn. rewrite const_unfold at 1. reflexivity.
  - change (S1 >> S0 >> (S1 >> [S0; S1]^^m *> const S0) =
            S1 >> S0 >> ([S1; S0]^^(S m) *> const S0)).
    rewrite IH. reflexivity.
Qed.

Lemma pm_lt p : pm p < 2.
Proof. unfold pm, negb; destruct p; lia. Qed.

Lemma pm_negb_S m p : m mod 2 = pm p -> (S m) mod 2 = pm (negb p).
Proof. unfold pm, negb; destruct p; lia. Qed.

Lemma pm_negb_P m p : (S m) mod 2 = pm p -> m mod 2 = pm (negb p).
Proof. unfold pm, negb; destruct p; lia. Qed.

(** ** The abstract run of a visit *)

(** A run on the left part [lw *> blk m] (only the parity [p] of [m] and a
    lower bound [n] for it are known), with the head on the first cell of
    [rw *> R], until the head leaves [rw] at its right end.  When the head
    steps left onto the block in state E, the whole visit to the block is one
    step ([gadget]).  In another state, the block's last pair is moved into
    the word (a split).  Result: parity, lower bound, word, state. *)
Fixpoint asim (f : nat) (p : bool) (n : nat) (lw rw : list Sym) (s : Q) :
    option (bool * nat * list Sym * Q) :=
  match rw with
  | [] => Some (p, n, lw, s)
  | a :: rw' =>
    match f with
    | O => None
    | S f' =>
      match tm (s, a) with
      | None => None
      | Some (w, R, s') => asim f' p n (w :: lw) rw' s'
      | Some (w, L, s') =>
        match lw with
        | b :: lw' => asim f' p n lw' (b :: w :: rw') s'
        | [] =>
          match s' with
          | E => if 1 <=? n then asim f' (negb p) (S n) [] (w :: rw') (if p then F else A)
                 else None
          | _ => if 2 <=? n then asim f' (negb p) (n - 1) [S1] (S0 :: w :: rw') s'
                 else None
          end
        end
      end
    end
  end.

Lemma asim_sound f : forall p n lw rw s p' n' lw' s',
  asim f p n lw rw s = Some (p', n', lw', s') ->
  forall m, n <= m -> m mod 2 = pm p ->
  (m - n + n') mod 2 = pm p' /\ n' <= m - n + n' /\
  forall R, (lw *> blk m) {{s}}> (rw *> R) -[ tm ]->* (lw' *> blk (m - n + n')) {{s'}}> R.
Proof.
  induction f as [| f IH]; intros p n lw rw s p' n' lw' s' H m Hm Hp.
  - destruct rw; cbn in H; inversion H; subst.
    replace (m - n' + n') with m by lia.
    split; [exact Hp | split; [lia |]]. intros R. apply evstep_refl.
  - destruct rw as [| a rw].
    + cbn in H; inversion H; subst.
      replace (m - n' + n') with m by lia.
      split; [exact Hp | split; [lia |]]. intros R. apply evstep_refl.
    + cbn [asim] in H.
      destruct (tm (s, a)) as [[[w []] s1] |] eqn:Et; [| | discriminate].
      * destruct lw as [| b lw].
        -- destruct m as [| m]; [destruct s1; destruct n; cbn in H; try discriminate; lia |].
           destruct s1;
           try (destruct (2 <=? n) eqn:Hn; [| discriminate];
                apply Nat.leb_le in Hn;
                destruct (IH _ _ _ _ _ _ _ _ _ H m ltac:(lia) (pm_negb_P m p Hp)) as [H1 [H2 H3]];
                replace (m - (n - 1) + n') with (S m - n + n') in * by lia;
                split; [exact H1 | split; [exact H2 |]];
                intros R; eapply evL; [exact Et | exact (H3 R)]).
           (* E: a visit to the block *)
           destruct (1 <=? n) eqn:Hn; [| discriminate].
           apply Nat.leb_le in Hn.
           destruct (IH _ _ _ _ _ _ _ _ _ H (S (S m)) ltac:(lia) (pm_negb_S (S m) p Hp))
             as [H1 [H2 H3]].
           replace (S (S m) - S n + n') with (S m - n + n') in * by lia.
           split; [exact H1 | split; [exact H2 |]].
           intros R. eapply evL; [exact Et |].
           rewrite block_tail.
           eapply evstep_trans; [apply (gadget (S m) p _ Hp) |].
           exact (H3 R).
        -- destruct (IH _ _ _ _ _ _ _ _ _ H m Hm Hp) as [H1 [H2 H3]].
           split; [exact H1 | split; [exact H2 |]].
           intros R. eapply evL; [exact Et | exact (H3 R)].
      * destruct (IH _ _ _ _ _ _ _ _ _ H m Hm Hp) as [H1 [H2 H3]].
        split; [exact H1 | split; [exact H2 |]].
        intros R. eapply evR; [exact Et | exact (H3 R)].
Qed.

(** ** The 26 pairs of tails *)

(** [(parity of m, tail, parity of m, tail)] for the E run and the A run; tails as
    left parts, nearest cell first.  Found by [py/shield.py] in the folder of
    1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE in the busy-beaver-explorer
    repository; the script closes the set under every visit. *)
Definition pairs : list (bool * list Sym * bool * list Sym) := [
  (false, [S0;S0;S0;S0;S1;S0;S1;S0;S1;S0;S1;S1], false, [S0;S0;S0;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1]);
  (false, [S0;S0;S1;S0;S1;S0;S1;S0;S1;S0], false, [S0;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0]);
  (false, [S0;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1], false, [S0;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1]);
  (false, [S0;S1;S0;S0;S1;S0;S1;S0;S1;S0], false, [S0;S1;S0;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0]);
  (false, [S0;S1;S0;S0;S1;S0;S1;S0;S1;S0;S1;S1], false, [S0;S1;S0;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1]);
  (false, [S0;S1;S0;S1;S1;S0;S1;S0;S1;S0], false, [S0;S1;S0;S1;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0]);
  (false, [S0;S1;S0;S1;S1;S0;S1;S0;S1;S0;S1;S1], false, [S0;S1;S0;S1;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1]);
  (false, [S0;S1;S1;S0;S1;S0;S1;S0;S1;S0], false, [S0;S1;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0]);
  (false, [S0;S1;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1], false, [S0;S1;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1]);
  (false, [S1;S0;S0;S0;S1;S0;S1;S0;S1;S0;S1;S1], false, [S1;S0;S0;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1]);
  (false, [S1;S0;S1;S0;S1;S0;S1;S0;S1;S0], false, [S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0]);
  (false, [S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1], false, [S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1]);
  (false, [S1;S1;S0;S0;S1;S0;S1;S0;S1;S0], false, [S1;S1;S0;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0]);
  (false, [S1;S1;S0;S0;S1;S0;S1;S0;S1;S0;S1;S1], false, [S1;S1;S0;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1]);
  (false, [S1;S1;S0;S1;S1;S0;S1;S0;S1;S0], false, [S1;S1;S0;S1;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0]);
  (false, [S1;S1;S0;S1;S1;S0;S1;S0;S1;S0;S1;S1], false, [S1;S1;S0;S1;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1]);
  (false, [S1;S1;S1;S0;S1;S0;S1;S0;S1;S0], false, [S1;S1;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0]);
  (false, [S1;S1;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1], false, [S1;S1;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1]);
  (true, [S0;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1], true, [S0;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1]);
  (true, [S0;S1;S0;S0;S1;S0;S1;S0;S1;S0;S1;S1], true, [S0;S1;S0;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1]);
  (true, [S0;S1;S0;S1;S1;S0;S1;S0;S1;S0;S1;S1], true, [S0;S1;S0;S1;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1]);
  (true, [S0;S1;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1], true, [S0;S1;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1]);
  (true, [S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1], true, [S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1]);
  (true, [S1;S1;S0;S0;S1;S0;S1;S0;S1;S0;S1;S1], true, [S1;S1;S0;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1]);
  (true, [S1;S1;S0;S1;S1;S0;S1;S0;S1;S0;S1;S1], true, [S1;S1;S0;S1;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1]);
  (true, [S1;S1;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1], true, [S1;S1;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1])
].

(** [lw] is the tail [t] followed by [j] more pairs of the block. *)
Definition matchTail (lw t : list Sym) : option nat :=
  let j := (List.length lw - List.length t) / 2 in
  if list_eq_dec BB62.eqb_sym lw (t ++ [S0; S1]^^j) then Some j else None.

Lemma matchTail_eq lw t j : matchTail lw t = Some j -> lw = t ++ [S0; S1]^^j.
Proof.
  unfold matchTail.
  destruct (list_eq_dec BB62.eqb_sym lw _) as [E1 | E1]; intros H; inversion H; subst; exact E1.
Qed.

Definition FUEL : nat := 2000.

Definition e_ps (e : bool * list Sym * bool * list Sym) := let '(x, _, _, _) := e in x.
Definition e_ts (e : bool * list Sym * bool * list Sym) := let '(_, x, _, _) := e in x.
Definition e_pl (e : bool * list Sym * bool * list Sym) := let '(_, _, x, _) := e in x.
Definition e_tl (e : bool * list Sym * bool * list Sym) := let '(_, _, _, x) := e in x.

(** The least block length a pair needs: 2 if its tails begin (at the far
    left) with a 0, else 1. *)
Definition needOf (e : bool * list Sym * bool * list Sym) : nat :=
  match rev (e_ts e) with
  | S0 :: _ => 2
  | _ => 1
  end.

Definition odd (j : nat) : bool := j mod 2 =? 1.

(** The two runs' results agree: same state, and a pair of the list again. *)
Definition agree (r1 r2 : option (bool * nat * list Sym * Q)) : bool :=
  match r1, r2 with
  | Some (ps', ns, lws, ss), Some (pl', nl, lwl, sl) =>
    andb (q_eqb ss sl) (existsb (fun e' =>
      match matchTail lws (e_ts e'), matchTail lwl (e_tl e') with
      | Some js, Some jl =>
        andb (Bool.eqb (xorb ps' (odd js)) (e_ps e'))
        (andb (Bool.eqb (xorb pl' (odd jl)) (e_pl e'))
        (andb (needOf e' <=? ns + js) (needOf e' <=? nl + jl)))
      | _, _ => false
      end) pairs)
  | _, _ => false
  end.

(** One pair and one entry state: both visits come back in the same state,
    with a pair of the list. *)
Definition visitOK (e : bool * list Sym * bool * list Sym) (q : Q) : bool :=
  match e with
  | (ps, a :: ts, pl, b :: tl) =>
    agree (asim FUEL ps (needOf e) ts [a] q) (asim FUEL pl (needOf e) tl [b] q)
  | _ => false
  end.

Definition allOK : bool :=
  forallb (fun e => andb (visitOK e B) (andb (visitOK e E) (visitOK e F))) pairs.

Lemma allOK_true : allOK = true.
Proof. vm_compute. reflexivity. Qed.

(** ** The shield *)

Definition P (Ls Ll : side) : Prop :=
  exists e, In e pairs /\ exists a b,
    needOf e <= a /\ needOf e <= b /\
    a mod 2 = pm (e_ps e) /\ b mod 2 = pm (e_pl e) /\
    Ls = e_ts e *> blk a /\ Ll = e_tl e *> blk b.

Lemma parity_step p x j q :
  x mod 2 = pm p -> Bool.eqb (xorb p (odd j)) q = true -> (x + j) mod 2 = pm q.
Proof.
  unfold odd, pm. intros H1 H2.
  apply Bool.eqb_prop in H2. subst q.
  destruct (Nat.eqb_spec (j mod 2) 1); destruct p; cbn [xorb] in *; lia.
Qed.

Lemma left_moves s a w q : tm (s, a) = Some (w, L, q) -> q = B \/ q = E \/ q = F.
Proof. destruct s, a; cbv; intros H; inversion H; subst; auto. Qed.

Lemma blk_add t j x : (t ++ [S0; S1]^^j) *> blk x = t *> blk (j + x).
Proof. unfold blk. rewrite Str_app_assoc, lpow_add'. reflexivity. Qed.

Lemma agree_sound ps pl ts tl a0 b0 n0 q a b r1 r2 :
  asim FUEL ps n0 ts [a0] q = r1 -> asim FUEL pl n0 tl [b0] q = r2 ->
  agree r1 r2 = true ->
  n0 <= a -> n0 <= b -> a mod 2 = pm ps -> b mod 2 = pm pl ->
  exists s' Ls' Ll', P Ls' Ll' /\ forall R,
    (ts *> blk a) {{q}}> (a0 >> R) -[ tm ]->* Ls' {{s'}}> R /\
    (tl *> blk b) {{q}}> (b0 >> R) -[ tm ]->* Ll' {{s'}}> R.
Proof.
  intros H1 H2 Hv Ha Hb Hpa Hpb.
  destruct r1 as [[[[ps' ns] lws] ss] |]; [| discriminate].
  destruct r2 as [[[[pl' nl] lwl] sl] |]; [| discriminate].
  unfold agree in Hv.
  apply andb_prop in Hv as [Hss Hv].
  destruct (q_eqb_spec ss sl) as [<- | ]; [| discriminate].
  apply existsb_exists in Hv as [e' [He' Hm]].
  destruct (matchTail lws (e_ts e')) as [js |] eqn:Hj1; [| discriminate].
  destruct (matchTail lwl (e_tl e')) as [jl |] eqn:Hj2; [| discriminate].
  apply andb_prop in Hm as [Hq1 Hm].
  apply andb_prop in Hm as [Hq2 Hm].
  apply andb_prop in Hm as [Hn1 Hn2].
  apply Nat.leb_le in Hn1, Hn2.
  destruct (asim_sound _ _ _ _ _ _ _ _ _ _ H1 a Ha Hpa) as [A1 [A2 A3]].
  destruct (asim_sound _ _ _ _ _ _ _ _ _ _ H2 b Hb Hpb) as [B1 [B2 B3]].
  exists ss, (e_ts e' *> blk (js + (a - n0 + ns))), (e_tl e' *> blk (jl + (b - n0 + nl))).
  split.
  - exists e'. split; [exact He' |].
    exists (js + (a - n0 + ns)), (jl + (b - n0 + nl)).
    repeat split; try lia.
    + rewrite Nat.add_comm. exact (parity_step _ _ _ _ A1 Hq1).
    + rewrite Nat.add_comm. exact (parity_step _ _ _ _ B1 Hq2).
  - intros R. split.
    + pose proof (A3 R) as H. rewrite (matchTail_eq _ _ _ Hj1), blk_add in H. exact H.
    + pose proof (B3 R) as H. rewrite (matchTail_eq _ _ _ Hj2), blk_add in H. exact H.
Qed.

(* Let the kernel unfold [visitOK] before [agree] and [asim] when checking [visit]. *)
Strategy expand [visitOK].

Lemma visit e q : visitOK e q = true ->
  forall a b, needOf e <= a -> needOf e <= b ->
  a mod 2 = pm (e_ps e) -> b mod 2 = pm (e_pl e) ->
  exists s' Ls' Ll', P Ls' Ll' /\ forall R,
    (e_ts e *> blk a) <{{q}} R -[ tm ]->* Ls' {{s'}}> R /\
    (e_tl e *> blk b) <{{q}} R -[ tm ]->* Ll' {{s'}}> R.
Proof.
  intros Hv a b Ha Hb Hpa Hpb.
  destruct e as [[[ps [| a0 ts]] pl] [| b0 tl]]; try discriminate Hv.
  exact (agree_sound ps pl ts tl a0 b0 _ q a b _ _ eq_refl eq_refl Hv Ha Hb Hpa Hpb).
Qed.

Lemma shield : Shield tm P.
Proof.
  intros Ls Ll [e [He [a [b [Ha [Hb [Hpa [Hpb [-> ->]]]]]]]]] s x w q Hq.
  pose proof allOK_true as Hall.
  unfold allOK in Hall. rewrite forallb_forall in Hall.
  specialize (Hall e He).
  apply andb_prop in Hall as [HB Hall].
  apply andb_prop in Hall as [HE HF].
  destruct (left_moves s x w q Hq) as [-> | [-> | ->]].
  - exact (visit e B HB a b Ha Hb Hpa Hpb).
  - exact (visit e E HE a b Ha Hb Hpa Hpb).
  - exact (visit e F HF a b Ha Hb Hpa Hpb).
Qed.

(** ** The start *)

Definition tE : list Sym := [S0;S1;S0;S1;S1;S0;S1;S0;S1;S0;S1;S1;S0;S1;S0;S1].
Definition tA : list Sym :=
  [S0;S1;S0;S1;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1;S0;S1;S0;S1].

Lemma start_E : E;; tape0 -[ tm ]->* (tE *> const S0) {{F}}> ([S1;S1;S0;S1] *> const S0).
Proof.
  apply (cconfig_evstep_dec_spec tm ([], [], S0, E) (tE, [S1;S0;S1], S1, F) 100).
  vm_compute. reflexivity.
Qed.

Lemma start_A : c0 -[ tm ]->* (tA *> const S0) {{F}}> ([S1;S1;S0;S1] *> const S0).
Proof.
  apply (cconfig_evstep_dec_spec tm ([], [], S0, A) (tA, [S1;S0;S1], S1, F) 200).
  vm_compute. reflexivity.
Qed.

Lemma P_start : P (tE *> const S0) (tA *> const S0).
Proof.
  exists (false, [S0;S1;S0;S1;S1;S0;S1;S0;S1;S0;S1;S1], false,
          [S0;S1;S0;S1;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S0;S1;S1]).
  split; [vm_compute; tauto |].
  exists 2, 2.
  split; [cbv; lia |]. split; [cbv; lia |].
  split; [reflexivity |]. split; [reflexivity |]. split; reflexivity.
Qed.

(** ** The theorem *)

Lemma halts_E_iff_A : halts tm (E;; tape0) <-> halts tm c0.
Proof.
  rewrite (halts_evstep_iff _ _ _ start_E), (halts_evstep_iff _ _ _ start_A).
  exact (halts_iff_shield tm P shield _ _ P_start [] _ F).
Qed.

(** **1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE halts from blank tape if and
    only if 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE does.** *)
Lemma eqv : halts tm c0 <-> halts tm' c0.
Proof. rewrite <- partner. symmetry. exact halts_E_iff_A. Qed.

End F11Shield.


Print Assumptions F11Shield.eqv.
