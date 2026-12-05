(** * F03 pair: right-stack algebra (port of Lean section 6)

    Port of section 6 ("R-Stack Unary Zero-Counter Identities") of Google
    DeepMind's word-run reduction for 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---
    (cryptids PR 61, file
    BusyBeaver/BB6/Accelerations/WordRunReduction/
    M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RBHHH.lean, Apache 2.0), with the
    few section 2 and section 4 helpers it needs ([rMeasure], frame
    discipline of [pushZerosR] and friends).  Lemma names follow Lean.

    Fuel.  The [ok*] checks of [F03D] take fuel.  [OkEr k c b R ar] and its
    siblings say that some fuel makes the check succeed; by [F03V.fuel_le]
    any larger fuel does too.  A Lean hypothesis [okEr k c b R ar = true]
    becomes [OkEr k c b R ar] (equivalently: [okEr n ... = true] for an
    arbitrary [n]), a Lean conclusion becomes [OkEr ...] (some [n']), and a
    Lean equation between two checks becomes an [<->] between the [Ok*]
    forms.  Lean's [okX ... false = true -> okX ... true = true] keeps the
    fuel.

    Structure.  [all2R_grow_ok] returns the three Lean closure facts as
    [GA]/[GB]/[GC] (stated for any [ar]; Lean uses [false]); its strong
    induction on [rMeasure] is split into [grow_nil_A], [grow_B_nil],
    [grow_B_cons], [grow_Fr], [grow_A_cons] and [grow_C_of_AB].  Lean's
    inline [okEr] unfoldings in the [m = succ] branches reuse
    [okEr_3k2_w01_to_d0011].  The section ends with [all2R_hit_ok],
    [all2R_descent_ok], [empty_R_bounce] and [z00_step_ok]; the last two are
    the statements used by [Eqv_F03_Pres]. *)

From BusyCoq Require Import Eqv_F03_Defs Eqv_F03_Valid.
Require Import List Lia PeanoNat Bool.
Import ListNotations.
Import F03D F03V.

Module F03R.

Local Open Scope nat_scope.

(** [lia] after naming every [x mod k] and [x / k] with their defining facts. *)
Ltac elim_divmod :=
  repeat match goal with
  | |- context [?x mod ?k] =>
      lazymatch k with 0 => fail | _ => idtac end;
      let r := fresh "r" in let q := fresh "q" in
      pose proof (Nat.div_mod_eq x k); pose proof (Nat.mod_upper_bound x k ltac:(lia));
      set (r := x mod k) in *; set (q := x / k) in *; clearbody r q
  | H : context [?x mod ?k] |- _ =>
      lazymatch k with 0 => fail | _ => idtac end;
      let r := fresh "r" in let q := fresh "q" in
      pose proof (Nat.div_mod_eq x k); pose proof (Nat.mod_upper_bound x k ltac:(lia));
      set (r := x mod k) in *; set (q := x / k) in *; clearbody r q
  | |- context [?x / ?k] =>
      lazymatch k with 0 => fail | _ => idtac end;
      let r := fresh "r" in let q := fresh "q" in
      pose proof (Nat.div_mod_eq x k); pose proof (Nat.mod_upper_bound x k ltac:(lia));
      set (r := x mod k) in *; set (q := x / k) in *; clearbody r q
  | H : context [?x / ?k] |- _ =>
      lazymatch k with 0 => fail | _ => idtac end;
      let r := fresh "r" in let q := fresh "q" in
      pose proof (Nat.div_mod_eq x k); pose proof (Nat.mod_upper_bound x k ltac:(lia));
      set (r := x mod k) in *; set (q := x / k) in *; clearbody r q
  end.
Ltac dlia := elim_divmod; lia.

(** ** Measure on the right stack (Lean section 2) *)

Definition rWeight (f : tokR * nat) : nat :=
  match f with
  | (Z00, _) => 2
  | (W01, _) => 2
  | (D011, _) => 3
  | (D0011, _) => 4
  | (W001, d) => 3 * d + 3
  end.

Fixpoint rMeasure (R : list (tokR * nat)) : nat :=
  match R with
  | [] => 0
  | f :: r => rWeight f + rMeasure r
  end.

Lemma rMeasure_pushW001_zero r : rMeasure (pushW001 0 r) = 3 + rMeasure r.
Proof. destruct r as [|[[| | | |] d] r]; cbn; lia. Qed.

Lemma rMeasure_peelW001 d r : rMeasure (peelW001 d r) = 3 * d + rMeasure r.
Proof. destruct d; cbn; lia. Qed.

Lemma rMeasure_bumpZeroR_le R : rMeasure (bumpZeroR R) <= rMeasure R + 1.
Proof.
  induction R as [|[[| | | |] d] r IH]; cbn [bumpZeroR rMeasure rWeight];
    try rewrite rMeasure_peelW001; try rewrite rMeasure_pushW001_zero; cbn; lia.
Qed.

Lemma rMeasure_prependZ00 q R : rMeasure (prependZ00 q R) = 2 * q + rMeasure R.
Proof. induction q; cbn [prependZ00 rMeasure rWeight]; lia. Qed.

Lemma rMeasure_pushZerosR_le cnt R : rMeasure (pushZerosR cnt R) <= cnt + rMeasure R.
Proof.
  unfold pushZerosR. rewrite rMeasure_prependZ00.
  pose proof (Nat.div_mod_eq cnt 2). pose proof (Nat.mod_upper_bound cnt 2).
  pose proof (rMeasure_bumpZeroR_le R).
  destruct (cnt mod 2 =? 1) eqn:E; [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E]; lia.
Qed.

Lemma rMeasure_peelZeroR_lt R : R <> [] -> rMeasure (snd (peelZeroR R)) < rMeasure R.
Proof.
  intro H. destruct R as [|[[| | | |] d] r]; [congruence| | | | |];
    cbn [peelZeroR snd rMeasure rWeight];
    try rewrite rMeasure_peelW001; try pose proof (rMeasure_bumpZeroR_le r); cbn; lia.
Qed.

Lemma rMeasure_peelZeroR_eq1 R :
  fst (peelZeroR R) = 1 -> rMeasure (snd (peelZeroR R)) + 2 <= rMeasure R.
Proof. destruct R as [|[[| | | |] d] r]; cbn; intro H; try discriminate; lia. Qed.

Lemma rMeasure_peelZeroR_le R : rMeasure (snd (peelZeroR R)) <= rMeasure R.
Proof.
  destruct R; [cbn; lia|].
  apply Nat.lt_le_incl, rMeasure_peelZeroR_lt. discriminate.
Qed.

(** ** Frame discipline (Lean section 4, right stack) *)

Lemma mergedR_tail f r : mergedR (f :: r) -> mergedR r.
Proof. destruct f as [t d], r as [|[t2 d2] r]; cbn; tauto. Qed.

Lemma anchoredR_tail f r : anchoredR (f :: r) -> anchoredR r.
Proof. intro H. destruct f, r; [exact I|exact H]. Qed.

Lemma mergedR_head t d r : mergedR ((t, d) :: r) -> t <> W001 -> d = 0.
Proof. destruct r as [|[t2 d2] r]; cbn; tauto. Qed.

Lemma mergedR_cons_fixed t r : t <> W001 -> mergedR r -> mergedR ((t, 0) :: r).
Proof. intros Ht H. destruct r as [|[t2 d2] r]; cbn; intuition congruence. Qed.

Lemma mergedR_cons_W001 d r :
  (forall d' r', r <> (W001, d') :: r') -> mergedR r -> mergedR ((W001, d) :: r).
Proof.
  intros Hn H. destruct r as [|[t2 d2] r]; cbn; [congruence|].
  split; [congruence|split; [intros _ E; subst t2; eapply Hn; reflexivity|exact H]].
Qed.

Lemma ancR_nz t d R : t <> Z00 -> anchoredR R -> anchoredR ((t, d) :: R).
Proof. destruct R; cbn; tauto. Qed.

Lemma anchoredR_cons_ne f R : R <> [] -> anchoredR R -> anchoredR (f :: R).
Proof. destruct R; cbn; [congruence|tauto]. Qed.

Lemma z00_not_last d : anchoredR [(Z00, d)] -> False.
Proof. cbn. tauto. Qed.

Lemma mrgR_pushW001 n R : mergedR R -> mergedR (pushW001 n R).
Proof.
  intro H. destruct R as [|[[| | | |] d] r]; cbn [pushW001].
  - cbn. congruence.
  - destruct r as [|[t2 d2] r]; cbn in *; intuition.
  - apply mergedR_cons_W001; [congruence|exact H].
  - apply mergedR_cons_W001; [congruence|exact H].
  - apply mergedR_cons_W001; [congruence|exact H].
  - apply mergedR_cons_W001; [congruence|exact H].
Qed.

Lemma ancR_pushW001 n R : anchoredR R -> anchoredR (pushW001 n R).
Proof.
  intro H. destruct R as [|[[| | | |] d] r]; cbn [pushW001];
    try (apply ancR_nz; [discriminate|exact H]).
  destruct r; [cbn; discriminate|exact H].
Qed.

Lemma bumpZeroR_ne_nil R : R <> [] -> bumpZeroR R <> [].
Proof.
  destruct R as [|[[| | | |] d] r]; cbn; try congruence.
  destruct r as [|[[| | | |] d2] r]; cbn; congruence.
Qed.

Lemma mrgR_peelW001 d r : mergedR ((W001, d) :: r) -> mergedR (peelW001 d r).
Proof.
  intro H. destruct d; cbn [peelW001]; [eapply mergedR_tail; exact H|].
  destruct r as [|[t2 d2] r]; cbn in *; intuition.
Qed.

Lemma ancR_peelW001 d r : anchoredR ((W001, d) :: r) -> anchoredR (peelW001 d r).
Proof.
  intro H. destruct d; cbn [peelW001]; [eapply anchoredR_tail; exact H|].
  destruct r; cbn in *; tauto.
Qed.

Lemma mrgR_bumpZeroR R : mergedR R -> mergedR (bumpZeroR R).
Proof.
  induction R as [|[[| | | |] d] r IH]; intro H; cbn [bumpZeroR].
  - exact I.
  - apply mergedR_cons_fixed; [discriminate|].
    apply mergedR_cons_fixed; [discriminate|]. apply mrgR_peelW001. exact H.
  - apply mergedR_cons_fixed; [discriminate|]. apply IH. eapply mergedR_tail; exact H.
  - apply mrgR_pushW001. eapply mergedR_tail; exact H.
  - apply mergedR_cons_fixed; [discriminate|]. eapply mergedR_tail; exact H.
  - apply mergedR_cons_fixed; [discriminate|].
    apply mergedR_cons_fixed; [discriminate|]. eapply mergedR_tail; exact H.
Qed.

Lemma ancR_bumpZeroR R : anchoredR R -> anchoredR (bumpZeroR R).
Proof.
  induction R as [|[[| | | |] d] r IH]; intro H; cbn [bumpZeroR].
  - exact I.
  - apply anchoredR_cons_ne; [discriminate|].
    apply ancR_nz; [discriminate|]. apply ancR_peelW001. exact H.
  - destruct r as [|f r]; [exfalso; eapply z00_not_last; exact H|].
    apply anchoredR_cons_ne; [apply bumpZeroR_ne_nil; discriminate|].
    apply IH. exact H.
  - apply ancR_pushW001. eapply anchoredR_tail; exact H.
  - apply ancR_nz; [discriminate|]. eapply anchoredR_tail; exact H.
  - apply anchoredR_cons_ne; [discriminate|].
    apply ancR_nz; [discriminate|]. eapply anchoredR_tail; exact H.
Qed.

Lemma mrgR_prependZ00 q R : mergedR R -> mergedR (prependZ00 q R).
Proof.
  intro H. induction q; cbn [prependZ00]; [exact H|].
  apply mergedR_cons_fixed; [discriminate|exact IHq].
Qed.

Lemma prependZ00_ne_nil q R : R <> [] -> prependZ00 q R <> [].
Proof. destruct q; cbn; congruence. Qed.

Lemma ancR_prependZ00 q R : R <> [] -> anchoredR R -> anchoredR (prependZ00 q R).
Proof.
  intros Hne H. induction q; cbn [prependZ00]; [exact H|].
  apply anchoredR_cons_ne; [apply prependZ00_ne_nil; exact Hne|exact IHq].
Qed.

Lemma mrgR_pushZerosR cnt R : mergedR R -> mergedR (pushZerosR cnt R).
Proof.
  intro H. unfold pushZerosR. apply mrgR_prependZ00.
  destruct (cnt mod 2 =? 1); [apply mrgR_bumpZeroR|]; exact H.
Qed.

Lemma ancR_pushZerosR cnt R : R <> [] -> anchoredR R -> anchoredR (pushZerosR cnt R).
Proof.
  intros Hne H. unfold pushZerosR. destruct (cnt mod 2 =? 1).
  - apply ancR_prependZ00; [apply bumpZeroR_ne_nil; exact Hne|apply ancR_bumpZeroR; exact H].
  - apply ancR_prependZ00; assumption.
Qed.

Lemma pushZerosR_ne_nil cnt R : R <> [] -> pushZerosR cnt R <> [].
Proof.
  intro Hne. unfold pushZerosR. apply prependZ00_ne_nil.
  destruct (cnt mod 2 =? 1); [apply bumpZeroR_ne_nil|]; exact Hne.
Qed.

Lemma mrgR_peelZeroR R : mergedR R -> mergedR (snd (peelZeroR R)).
Proof.
  intro H. destruct R as [|[[| | | |] d] r]; cbn [peelZeroR snd].
  - exact I.
  - apply mergedR_cons_fixed; [discriminate|]. apply mrgR_peelW001. exact H.
  - apply mrgR_bumpZeroR. eapply mergedR_tail; exact H.
  - eapply mergedR_tail; exact H.
  - eapply mergedR_tail; exact H.
  - apply mergedR_cons_fixed; [discriminate|]. eapply mergedR_tail; exact H.
Qed.

Lemma ancR_peelZeroR R : anchoredR R -> anchoredR (snd (peelZeroR R)).
Proof.
  intro H. destruct R as [|[[| | | |] d] r]; cbn [peelZeroR snd].
  - exact I.
  - apply ancR_nz; [discriminate|]. apply ancR_peelW001. exact H.
  - apply ancR_bumpZeroR. eapply anchoredR_tail; exact H.
  - eapply anchoredR_tail; exact H.
  - eapply anchoredR_tail; exact H.
  - apply ancR_nz; [discriminate|]. eapply anchoredR_tail; exact H.
Qed.

(** ** R-stack unary zero-counter identities *)

Lemma pushW001_zero_peelW001 d r :
  mergedR ((W001, d) :: r) -> pushW001 0 (peelW001 d r) = (W001, d) :: r.
Proof.
  intro H. destruct d as [|k].
  - cbn [peelW001]. destruct r as [|[[| | | |] d2] r]; try reflexivity.
    exfalso. cbn in H. destruct H as [_ [H _]]. apply H; reflexivity.
  - cbn. f_equal. f_equal. lia.
Qed.

Lemma bumpZeroR_bumpZeroR R :
  mergedR R -> anchoredR R -> R <> [] -> bumpZeroR (bumpZeroR R) = (Z00, 0) :: R.
Proof.
  induction R as [|[[| | | |] d] r IH]; intros Hm Ha Hne; [congruence| | | | |].
  - cbn [bumpZeroR]. rewrite pushW001_zero_peelW001 by exact Hm. reflexivity.
  - assert (d = 0) by (eapply mergedR_head; [exact Hm|discriminate]). subst d.
    destruct r as [|f r]; [exfalso; eapply z00_not_last; exact Ha|].
    change (bumpZeroR (bumpZeroR ((Z00, 0) :: f :: r))) with
      ((Z00, 0) :: bumpZeroR (bumpZeroR (f :: r))).
    rewrite IH; [reflexivity| |eapply anchoredR_tail; exact Ha|discriminate].
    eapply mergedR_tail; exact Hm.
  - assert (d = 0) by (eapply mergedR_head; [exact Hm|discriminate]). subst d.
    destruct r as [|[[| | | |] d2] r]; cbn; try reflexivity.
    rewrite Nat.add_0_r, Nat.add_1_r. reflexivity.
  - assert (d = 0) by (eapply mergedR_head; [exact Hm|discriminate]). subst d. reflexivity.
  - assert (d = 0) by (eapply mergedR_head; [exact Hm|discriminate]). subst d. reflexivity.
Qed.

Lemma peelZeroR_bumpZeroR R :
  mergedR R -> anchoredR R -> R <> [] -> peelZeroR (bumpZeroR R) = (0, R).
Proof.
  intros Hm Ha Hne. destruct R as [|[[| | | |] d] r]; [congruence| | | | |].
  - cbn. rewrite pushW001_zero_peelW001 by exact Hm. reflexivity.
  - assert (d = 0) by (eapply mergedR_head; [exact Hm|discriminate]). subst d.
    destruct r as [|f r]; [exfalso; eapply z00_not_last; exact Ha|].
    change (peelZeroR (bumpZeroR ((Z00, 0) :: f :: r))) with
      (0, bumpZeroR (bumpZeroR (f :: r))).
    rewrite bumpZeroR_bumpZeroR; [reflexivity| |eapply anchoredR_tail; exact Ha|discriminate].
    eapply mergedR_tail; exact Hm.
  - assert (d = 0) by (eapply mergedR_head; [exact Hm|discriminate]). subst d.
    destruct r as [|[[| | | |] d2] r]; cbn; try reflexivity.
    rewrite Nat.add_0_r, Nat.add_1_r. reflexivity.
  - assert (d = 0) by (eapply mergedR_head; [exact Hm|discriminate]). subst d. reflexivity.
  - assert (d = 0) by (eapply mergedR_head; [exact Hm|discriminate]). subst d. reflexivity.
Qed.

Lemma bumpZeroR_prependZ00 q R : bumpZeroR (prependZ00 q R) = prependZ00 q (bumpZeroR R).
Proof. induction q; cbn [prependZ00 bumpZeroR]; congruence. Qed.

Lemma prependZ00_snoc q R : prependZ00 q ((Z00, 0) :: R) = (Z00, 0) :: prependZ00 q R.
Proof. induction q; cbn [prependZ00]; congruence. Qed.

Lemma pushZerosR_succ cnt R :
  mergedR R -> anchoredR R -> R <> [] ->
  pushZerosR (S cnt) R = bumpZeroR (pushZerosR cnt R).
Proof.
  intros Hm Ha Hne. unfold pushZerosR.
  pose proof (Nat.div_mod_eq cnt 2). pose proof (Nat.mod_upper_bound cnt 2).
  pose proof (Nat.div_mod_eq (S cnt) 2). pose proof (Nat.mod_upper_bound (S cnt) 2).
  rewrite bumpZeroR_prependZ00.
  destruct (cnt mod 2 =? 1) eqn:E; [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E].
  - replace (S cnt mod 2 =? 1) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (S cnt / 2) with (S (cnt / 2)) by lia.
    rewrite bumpZeroR_bumpZeroR by assumption. cbn [prependZ00].
    rewrite prependZ00_snoc. reflexivity.
  - replace (S cnt mod 2 =? 1) with true by (symmetry; apply Nat.eqb_eq; lia).
    replace (S cnt / 2) with (cnt / 2) by lia. reflexivity.
Qed.

Lemma peelZeroR_pushZerosR_succ cnt R :
  mergedR R -> anchoredR R -> R <> [] ->
  peelZeroR (pushZerosR (S cnt) R) = (0, pushZerosR cnt R).
Proof.
  intros Hm Ha Hne. rewrite pushZerosR_succ by assumption.
  apply peelZeroR_bumpZeroR.
  - apply mrgR_pushZerosR; exact Hm.
  - apply ancR_pushZerosR; assumption.
  - apply pushZerosR_ne_nil; exact Hne.
Qed.

Lemma pushZerosR_two_add cnt R :
  mergedR R -> anchoredR R -> R <> [] ->
  pushZerosR (S (S cnt)) R = (Z00, 0) :: pushZerosR cnt R.
Proof.
  intros Hm Ha Hne. rewrite !pushZerosR_succ by assumption.
  apply bumpZeroR_bumpZeroR.
  - apply mrgR_pushZerosR; exact Hm.
  - apply ancR_pushZerosR; assumption.
  - apply pushZerosR_ne_nil; exact Hne.
Qed.

(** ** Checks with some fuel *)

Definition OkBrNormal c b R ar := exists n, okBrNormal n c b R ar = true.
Definition OkBrEp j c b R ar := exists n, okBrEp n j c b R ar = true.
Definition OkErEp k j c b R ar := exists n, okErEp n k j c b R ar = true.
Definition OkFr k c b R ar := exists n, okFr n k c b R ar = true.
Definition OkD0011 k c b R ar := exists n, okD0011 n k c b R ar = true.
Definition OkEr k c b R ar := exists n, okEr n k c b R ar = true.
Definition OkClXs c b R ar := exists n, okClXs n c b R ar = true.

(** ** [ar = false] implies [ar = true] (same fuel) *)

Lemma ok_mono n :
  (forall c b R, okBrNormal n c b R false = true -> okBrNormal n c b R true = true) /\
  (forall j c b R, okBrEp n j c b R false = true -> okBrEp n j c b R true = true) /\
  (forall k j c b R, okErEp n k j c b R false = true -> okErEp n k j c b R true = true) /\
  (forall k c b R, okFr n k c b R false = true -> okFr n k c b R true = true) /\
  (forall k c b R, okD0011 n k c b R false = true -> okD0011 n k c b R true = true) /\
  (forall k c b R, okEr n k c b R false = true -> okEr n k c b R true = true) /\
  (forall c b R, okClXs n c b R false = true -> okClXs n c b R true = true).
Proof.
  induction n as [|n IH].
  { repeat split; intros; discriminate. }
  destruct IH as (I1 & I2 & I3 & I4 & I5 & I6 & I7).
  repeat split; intros;
    match goal with H: _ = true |- _ =>
      cbn [okBrNormal okBrEp okErEp okFr okD0011 okEr okClXs] in H; revert H end;
    cbn [okBrNormal okBrEp okErEp okFr okD0011 okEr okClXs];
    split_all; auto; discriminate.
Qed.

Lemma okBrNormal_mono n c b R :
  okBrNormal n c b R false = true -> okBrNormal n c b R true = true.
Proof. apply ok_mono. Qed.
Lemma okBrEp_mono n j c b R : okBrEp n j c b R false = true -> okBrEp n j c b R true = true.
Proof. apply ok_mono. Qed.
Lemma okErEp_mono n k j c b R :
  okErEp n k j c b R false = true -> okErEp n k j c b R true = true.
Proof. apply ok_mono. Qed.
Lemma okFr_mono n k c b R : okFr n k c b R false = true -> okFr n k c b R true = true.
Proof. apply ok_mono. Qed.
Lemma okD0011_mono n k c b R :
  okD0011 n k c b R false = true -> okD0011 n k c b R true = true.
Proof. apply ok_mono. Qed.
Lemma okEr_mono n k c b R : okEr n k c b R false = true -> okEr n k c b R true = true.
Proof. apply ok_mono. Qed.
Lemma okClXs_mono n c b R : okClXs n c b R false = true -> okClXs n c b R true = true.
Proof. apply ok_mono. Qed.

(** ** Draining a zero counter: [qd] *)

Definition NW (T : list (tokR * nat)) := forall d' r', T <> (W001, d') :: r'.

Definition qd (m d : nat) (T : list (tokR * nat)) : list (tokR * nat) :=
  pushZerosR (3 * m + 1) ((W01, 0) :: peelW001 d T).

Lemma mrgR_peelW001_of_not_w001 d T : mergedR T -> NW T -> mergedR (peelW001 d T).
Proof.
  intros Hm Hn. destruct d; cbn [peelW001]; [exact Hm|].
  apply mergedR_cons_W001; assumption.
Qed.

Lemma ancR_peelW001_of_anc d T : anchoredR T -> anchoredR (peelW001 d T).
Proof.
  intro Ha. destruct d; cbn [peelW001]; [exact Ha|].
  apply ancR_nz; [discriminate|exact Ha].
Qed.

Lemma qbase d T : mergedR T -> anchoredR T -> NW T ->
  mergedR ((W01, 0) :: peelW001 d T) /\ anchoredR ((W01, 0) :: peelW001 d T) /\
  (W01, 0) :: peelW001 d T <> [].
Proof.
  intros Hm Ha Hn. split; [|split; [|discriminate]].
  - apply mergedR_cons_fixed; [discriminate|]. apply mrgR_peelW001_of_not_w001; assumption.
  - apply ancR_nz; [discriminate|]. apply ancR_peelW001_of_anc; assumption.
Qed.

Lemma qd_zero d T : NW T -> qd 0 d T = (W001, d) :: T.
Proof.
  intro Hn. unfold qd. cbn [Nat.mul Nat.add pushZerosR].
  change (pushZerosR 1 ((W01, 0) :: peelW001 d T)) with (pushW001 0 (peelW001 d T)).
  destruct d as [|d]; cbn [peelW001].
  - destruct T as [|[[| | | |] d2] r]; try reflexivity.
    exfalso. eapply Hn. reflexivity.
  - cbn. f_equal. f_equal. lia.
Qed.

Lemma qd_succ_head_z00 m d T :
  mergedR T -> anchoredR T -> NW T ->
  qd (S m) d T = (Z00, 0) :: pushZerosR (3 * m + 2) ((W01, 0) :: peelW001 d T).
Proof.
  intros Hm Ha Hn. destruct (qbase d T Hm Ha Hn) as (H1 & H2 & H3).
  unfold qd. replace (3 * S m + 1) with (S (S (3 * m + 2))) by lia.
  apply pushZerosR_two_add; assumption.
Qed.

Lemma qd_succ_succ_succ m d T :
  mergedR T -> anchoredR T -> NW T ->
  qd (S (S (S m))) d T = (Z00, 0) :: (Z00, 0) :: (Z00, 0) :: qd (S m) d T.
Proof.
  intros Hm Ha Hn. destruct (qbase d T Hm Ha Hn) as (H1 & H2 & H3).
  unfold qd. replace (3 * S (S (S m)) + 1) with (S (S (S (S (S (S (3 * S m + 1))))))) by lia.
  rewrite !pushZerosR_two_add by assumption. reflexivity.
Qed.

Lemma all2R_peelW001 d r : all2R (peelW001 d r) = all2R r.
Proof. destruct d; reflexivity. Qed.

Lemma all2R_zzzz a b c e Y :
  all2R ((Z00, a) :: (Z00, b) :: (Z00, c) :: (Z00, e) :: Y) = all2R ((Z00, e) :: Y).
Proof. reflexivity. Qed.

Lemma all2R_qd_eq m d T :
  mergedR T -> anchoredR T -> NW T -> all2R (qd m d T) = all2R T.
Proof.
  intros Hm Ha Hn.
  induction m as [m IH] using (well_founded_induction Wf_nat.lt_wf).
  destruct m as [|[|[|m]]].
  - rewrite qd_zero by exact Hn. reflexivity.
  - change (qd 1 d T) with ((Z00, 0) :: (Z00, 0) :: (W01, 0) :: peelW001 d T).
    cbn [all2R]. apply all2R_peelW001.
  - change (qd 2 d T) with ((Z00, 0) :: (Z00, 0) :: (Z00, 0) :: pushW001 0 (peelW001 d T)).
    change (pushW001 0 (peelW001 d T)) with (qd 0 d T).
    rewrite qd_zero by exact Hn. reflexivity.
  - rewrite qd_succ_succ_succ by assumption.
    rewrite qd_succ_head_z00 by assumption. rewrite all2R_zzzz.
    rewrite <- qd_succ_head_z00 by assumption.
    apply IH. lia.
Qed.

(** ** One-step unfoldings of [okEr] *)

Lemma okEr_Z00_eq n k c b d0 g gs ar :
  okEr (S n) k c b ((Z00, d0) :: g :: gs) ar =
  if all2R ((Z00, d0) :: g :: gs) && (dropAll2 k ((Z00, d0) :: g :: gs) <? c)
  then okAll2Core k c b ((Z00, d0) :: g :: gs)
  else if (c =? 1) || (c =? 3) then
    if ar then
      if fst (peelZeroR (g :: gs)) =? 0 then
        okClXs n c b (pushZerosR (3 * k + 2) ((W01, 0) :: snd (peelZeroR (g :: gs)))) false
      else if fst (peelZeroR (g :: gs)) =? 1 then
        okClXs n c b (pushZerosR (3 * k + 2) ((D011, 0) :: snd (peelZeroR (g :: gs)))) false
      else false
    else false
  else if (5 <=? c) && (2 * k + 3 <=? b) then
    if fst (peelZeroR (g :: gs)) =? 0 then
      okEr n 0 (c - 4) b (pushZerosR (3 * k + 1) ((W01, 0) :: snd (peelZeroR (g :: gs)))) ar
    else if fst (peelZeroR (g :: gs)) =? 1 then
      okEr n 0 (c - 4) b (pushZerosR (3 * k + 1) ((D011, 0) :: snd (peelZeroR (g :: gs)))) ar
    else false
  else false.
Proof. reflexivity. Qed.

Lemma OkEr_z00_drop k c b d0 g gs ar :
  all2R ((Z00, d0) :: g :: gs) = false -> 5 <= c -> 2 * k + 3 <= b ->
  (fst (peelZeroR (g :: gs)) = 0 ->
   (OkEr k c b ((Z00, d0) :: g :: gs) ar <->
    OkEr 0 (c - 4) b (pushZerosR (3 * k + 1) ((W01, 0) :: snd (peelZeroR (g :: gs)))) ar)) /\
  (fst (peelZeroR (g :: gs)) = 1 ->
   (OkEr k c b ((Z00, d0) :: g :: gs) ar <->
    OkEr 0 (c - 4) b (pushZerosR (3 * k + 1) ((D011, 0) :: snd (peelZeroR (g :: gs)))) ar)).
Proof.
  intros Hall Hc Hb.
  assert (E13 : (c =? 1) || (c =? 3) = false).
  { apply orb_false_iff. split; apply Nat.eqb_neq; lia. }
  assert (E5 : (5 <=? c) && (2 * k + 3 <=? b) = true).
  { apply andb_true_iff. split; apply Nat.leb_le; lia. }
  split; intro Hp; unfold OkEr; split; intros [n H].
  all: try (destruct n; [discriminate|]; rewrite okEr_Z00_eq, Hall, E13, E5, Hp in H;
            cbn [andb negb] in H; exists n; exact H).
  all: exists (S n); rewrite okEr_Z00_eq, Hall, E13, E5, Hp; exact H.
Qed.

Lemma OkEr_W001 k c b d rest ar :
  OkEr k c b ((W001, d) :: rest) ar <-> OkEr (k + d + 1) c b rest ar.
Proof.
  unfold OkEr. split; intros [n H].
  - destruct n; [discriminate|]. exists n. exact H.
  - exists (S n). exact H.
Qed.

Lemma pow2_pos k : 1 <= 2 ^ k.
Proof. induction k; cbn; lia. Qed.

Lemma pow2_add_1 M : 2 ^ (M + 1) = 2 * 2 ^ M.
Proof. rewrite Nat.add_1_r. reflexivity. Qed.

Lemma okEr_drain_qd k0 m d c b T ar :
  mergedR T -> anchoredR T -> all2R T = false -> NW T ->
  4 * 2 ^ k0 * (2 ^ m - 1) + 1 <= c -> c mod 2 = 1 -> 2 * (k0 + m) + 3 <= b ->
  (OkEr k0 c b (qd m d T) ar <->
   OkEr (k0 + m + d + 1) (c - 4 * 2 ^ k0 * (2 ^ m - 1)) b T ar).
Proof.
  remember (k0 + m) as s eqn:Es.
  revert k0 m d c b T Es.
  induction s as [s IHs] using (well_founded_induction Wf_nat.lt_wf).
  intros k0 m. revert k0.
  induction m as [m IHm] using (well_founded_induction Wf_nat.lt_wf).
  intros k0 d c b T Es Hm Ha Hall Hn Hc Hodd Hb. subst s.
  pose proof (pow2_pos k0) as HP.
  destruct m as [|m0].
  { rewrite qd_zero by exact Hn. rewrite OkEr_W001.
    replace (c - 4 * 2 ^ k0 * (2 ^ 0 - 1)) with c by (cbn; lia).
    replace (k0 + 0 + d + 1) with (k0 + d + 1) by lia. reflexivity. }
  destruct (qbase d T Hm Ha Hn) as (Hm0 & Ha0 & Hne0).
  pose proof (qd_succ_head_z00 m0 d T Hm Ha Hn) as Hhead.
  assert (Hpeel : peelZeroR (pushZerosR (3 * m0 + 2) ((W01, 0) :: peelW001 d T)) =
    (0, qd m0 d T)).
  { replace (3 * m0 + 2) with (S (3 * m0 + 1)) by lia.
    apply peelZeroR_pushZerosR_succ; assumption. }
  destruct (pushZerosR (3 * m0 + 2) ((W01, 0) :: peelW001 d T)) as [|g gs] eqn:Eg.
  { exfalso. eapply pushZerosR_ne_nil; [exact Hne0|exact Eg]. }
  assert (Hall1 : all2R ((Z00, 0) :: g :: gs) = false).
  { rewrite <- Hhead, all2R_qd_eq; assumption. }
  pose proof (pow2_pos m0) as HQ.
  replace (2 ^ S m0) with (2 * 2 ^ m0) in * by (cbn; lia).
  assert (HcP : 4 * 2 ^ k0 * (2 * 2 ^ m0 - 1) >= 4 * 2 ^ k0) by nia.
  rewrite Hhead.
  destruct (OkEr_z00_drop k0 c b 0 g gs ar Hall1 ltac:(lia) ltac:(lia)) as [Hd _].
  rewrite Hpeel in Hd. rewrite (Hd eq_refl). cbn [snd]. clear Hd.
  destruct m0 as [|m1].
  - (* m = 1 *)
    rewrite (qd_zero d T Hn).
    change (pushZerosR (3 * k0 + 1) ((W01, 0) :: (W001, d) :: T)) with (qd k0 (S d) T).
    rewrite (IHs k0 ltac:(lia) 0 k0 (S d) (c - 4) b T eq_refl Hm Ha Hall Hn);
      [| rewrite Nat.pow_0_r in *; lia | dlia | lia].
    rewrite Nat.pow_0_r in *.
    replace (c - 4 - 4 * 1 * (2 ^ k0 - 1)) with (c - 4 * 2 ^ k0 * (2 * 1 - 1)) by lia.
    replace (k0 + S d + 1) with (k0 + 1 + d + 1) by lia. reflexivity.
  - (* m = S (S m1) *)
    set (T' := qd (S m1) d T).
    assert (HmT' : mergedR T') by (apply mrgR_pushZerosR; exact Hm0).
    assert (HaT' : anchoredR T') by (apply ancR_pushZerosR; assumption).
    assert (HallT' : all2R T' = false) by (unfold T'; rewrite all2R_qd_eq; assumption).
    assert (HnT' : NW T').
    { unfold T', NW. rewrite qd_succ_head_z00 by assumption. intros d' r' E. discriminate. }
    change (pushZerosR (3 * k0 + 1) ((W01, 0) :: T')) with (qd k0 0 T').
    pose proof (pow2_pos m1) as HQ1.
    replace (2 ^ S m1) with (2 * 2 ^ m1) in * by (cbn; lia).
    rewrite (IHs k0 ltac:(lia) 0 k0 0 (c - 4) b T' eq_refl HmT' HaT' HallT' HnT');
      [| cbn; nia | dlia | lia].
    cbn [Nat.pow]. replace (c - 4 - 4 * 1 * (2 ^ k0 - 1)) with (c - 4 * 2 ^ k0) by lia.
    replace (k0 + 0 + 1) with (k0 + 1) by lia.
    unfold T'.
    rewrite (IHm (S m1) ltac:(lia) (k0 + 1) d (c - 4 * 2 ^ k0) b T ltac:(lia) Hm Ha Hall Hn);
      [| rewrite Nat.pow_add_r; cbn; replace (2 ^ S m1) with (2 * 2 ^ m1) by (cbn; lia); nia
       | dlia | lia].
    rewrite Nat.pow_add_r. cbn [Nat.pow]. replace (2 ^ S m1) with (2 * 2 ^ m1) by (cbn; lia).
    replace (k0 + 1 + S m1 + d + 1) with (k0 + S (S m1) + d + 1) by lia.
    replace (c - 4 * 2 ^ k0 - 4 * (2 ^ k0 * (2 * 1)) * (2 * 2 ^ m1 - 1))
      with (c - 4 * 2 ^ k0 * (2 * (2 * 2 ^ m1) - 1)) by nia.
    reflexivity.
Qed.

Lemma pushZerosR_zero X : pushZerosR 0 X = X.
Proof. reflexivity. Qed.

Lemma pushZerosR_3S k X :
  mergedR X -> anchoredR X -> X <> [] ->
  pushZerosR (3 * S k) X = (Z00, 0) :: pushZerosR (3 * k + 1) X.
Proof.
  intros. replace (3 * S k) with (S (S (3 * k + 1))) by lia.
  apply pushZerosR_two_add; assumption.
Qed.

Lemma okEr_drain_3k k m c b X ar :
  mergedR X -> anchoredR X -> X <> [] ->
  (forall n, all2R (pushZerosR (3 * n) X) = false) -> NW X ->
  4 * 2 ^ m * (2 ^ k - 1) + 1 <= c -> c mod 2 = 1 -> 2 * (m + k) + 3 <= b ->
  (OkEr m c b (pushZerosR (3 * k) X) ar <->
   OkEr (m + k) (c - 4 * 2 ^ m * (2 ^ k - 1)) b X ar).
Proof.
  intros Hm Ha Hne HallX Hn. revert m c b.
  induction k as [|k IH]; intros m c b Hc Hodd Hb.
  { rewrite pushZerosR_zero. replace (m + 0) with m by lia.
    replace (c - 4 * 2 ^ m * (2 ^ 0 - 1)) with c by (rewrite Nat.pow_0_r; lia). reflexivity. }
  pose proof (pow2_pos m) as HP. pose proof (pow2_pos k) as HQ.
  replace (2 ^ S k) with (2 * 2 ^ k) in * by (cbn; lia).
  assert (HcP : 4 * 2 ^ m * (2 * 2 ^ k - 1) >= 4 * 2 ^ m) by nia.
  rewrite pushZerosR_3S by assumption.
  assert (Hpeel : peelZeroR (pushZerosR (3 * k + 1) X) = (0, pushZerosR (3 * k) X)).
  { replace (3 * k + 1) with (S (3 * k)) by lia. apply peelZeroR_pushZerosR_succ; assumption. }
  assert (Hall1 := HallX (S k)). rewrite pushZerosR_3S in Hall1 by assumption.
  destruct (pushZerosR (3 * k + 1) X) as [|g gs] eqn:Eg.
  { exfalso. eapply pushZerosR_ne_nil; [exact Hne|exact Eg]. }
  destruct (OkEr_z00_drop m c b 0 g gs ar Hall1 ltac:(lia) ltac:(lia)) as [Hd _].
  rewrite Hpeel in Hd. rewrite (Hd eq_refl). cbn [snd]. clear Hd.
  change (pushZerosR (3 * m + 1) ((W01, 0) :: pushZerosR (3 * k) X))
    with (qd m 0 (pushZerosR (3 * k) X)).
  assert (HnT : NW (pushZerosR (3 * k) X)).
  { destruct k as [|k']; [exact Hn|].
    rewrite pushZerosR_3S by assumption. intros d' r' E. discriminate. }
  rewrite okEr_drain_qd; [| apply mrgR_pushZerosR; exact Hm | apply ancR_pushZerosR; assumption
    | apply HallX | exact HnT | rewrite Nat.pow_0_r; lia | dlia | lia].
  rewrite Nat.pow_0_r. replace (c - 4 - 4 * 1 * (2 ^ m - 1)) with (c - 4 * 2 ^ m) by lia.
  replace (0 + m + 0 + 1) with (m + 1) by lia.
  rewrite IH; [| rewrite Nat.pow_add_r; cbn; nia | dlia | lia].
  replace (m + 1 + k) with (m + S k) by lia.
  rewrite Nat.pow_add_r. cbn [Nat.pow].
  replace (c - 4 * 2 ^ m - 4 * (2 ^ m * (2 * 1)) * (2 ^ k - 1))
    with (c - 4 * 2 ^ m * (2 * 2 ^ k - 1)) by nia.
  reflexivity.
Qed.

(** ** [all2R] words that never reach W01 by pairs of zeros *)

Lemma all2R_3k_w01 Rs n :
  mergedR Rs -> anchoredR Rs -> all2R (pushZerosR (3 * n) ((W01, 0) :: Rs)) = false.
Proof.
  intros Hm Ha.
  assert (H0 : mergedR ((W01, 0) :: Rs) /\ anchoredR ((W01, 0) :: Rs) /\ (W01, 0) :: Rs <> []).
  { split; [apply mergedR_cons_fixed; [discriminate|exact Hm]|].
    split; [apply ancR_nz; [discriminate|exact Ha]|discriminate]. }
  destruct H0 as (Hm0 & Ha0 & Hne0).
  induction n as [n IH] using (well_founded_induction Wf_nat.lt_wf).
  destruct n as [|[|[|n]]].
  - reflexivity.
  - change (pushZerosR 3 ((W01, 0) :: Rs)) with ((Z00, 0) :: pushW001 0 Rs).
    destruct Rs as [|[[| | | |] d] r]; reflexivity.
  - reflexivity.
  - replace (3 * S (S (S n))) with (S (S (S (S (S (S (3 * S n))))))) by lia.
    rewrite !pushZerosR_two_add by assumption.
    rewrite pushZerosR_3S by assumption. rewrite all2R_zzzz.
    rewrite <- pushZerosR_3S by assumption. apply IH. lia.
Qed.

Lemma all2R_3k_d0011 Rs n :
  mergedR Rs -> anchoredR Rs -> all2R (pushZerosR (3 * n) ((D0011, 0) :: Rs)) = false.
Proof.
  intros Hm Ha.
  assert (H0 : mergedR ((D0011, 0) :: Rs) /\ anchoredR ((D0011, 0) :: Rs) /\
    (D0011, 0) :: Rs <> []).
  { split; [apply mergedR_cons_fixed; [discriminate|exact Hm]|].
    split; [apply ancR_nz; [discriminate|exact Ha]|discriminate]. }
  destruct H0 as (Hm0 & Ha0 & Hne0).
  induction n as [n IH] using (well_founded_induction Wf_nat.lt_wf).
  destruct n as [|[|[|n]]]; try reflexivity.
  replace (3 * S (S (S n))) with (S (S (S (S (S (S (3 * S n))))))) by lia.
  rewrite !pushZerosR_two_add by assumption.
  rewrite pushZerosR_3S by assumption. rewrite all2R_zzzz.
  rewrite <- pushZerosR_3S by assumption. apply IH. lia.
Qed.

Lemma all2R_3k_d011 n : all2R (pushZerosR (3 * n) [(D011, 0)]) = false.
Proof.
  assert (H0 : mergedR [(D011, 0)] /\ anchoredR [(D011, 0)] /\ [(D011, 0)] <> []).
  { cbn. intuition discriminate. }
  destruct H0 as (Hm0 & Ha0 & Hne0).
  induction n as [n IH] using (well_founded_induction Wf_nat.lt_wf).
  destruct n as [|[|[|n]]]; try reflexivity.
  replace (3 * S (S (S n))) with (S (S (S (S (S (S (3 * S n))))))) by lia.
  rewrite !pushZerosR_two_add by assumption.
  rewrite pushZerosR_3S by assumption. rewrite all2R_zzzz.
  rewrite <- pushZerosR_3S by assumption. apply IH. lia.
Qed.

Lemma all2R_3k_z00_w01 Rs n :
  mergedR Rs -> anchoredR Rs ->
  all2R (pushZerosR (3 * n) ((Z00, 0) :: (W01, 0) :: Rs)) = false.
Proof.
  intros Hm Ha.
  assert (H0 : mergedR ((Z00, 0) :: (W01, 0) :: Rs) /\
    anchoredR ((Z00, 0) :: (W01, 0) :: Rs) /\ (Z00, 0) :: (W01, 0) :: Rs <> []).
  { split; [apply mergedR_cons_fixed; [discriminate|]; apply mergedR_cons_fixed;
      [discriminate|exact Hm]|].
    split; [apply anchoredR_cons_ne; [discriminate|]; apply ancR_nz; [discriminate|exact Ha]
      |discriminate]. }
  destruct H0 as (Hm0 & Ha0 & Hne0).
  induction n as [n IH] using (well_founded_induction Wf_nat.lt_wf).
  destruct n as [|[|n]].
  - reflexivity.
  - change (pushZerosR 3 ((Z00, 0) :: (W01, 0) :: Rs))
      with ((Z00, 0) :: bumpZeroR ((Z00, 0) :: (W01, 0) :: Rs)).
    cbn [bumpZeroR]. destruct Rs as [|[[| | | |] d] r]; reflexivity.
  - replace (3 * S (S n)) with (S (S (S (S (S (S (3 * n))))))) by lia.
    rewrite !pushZerosR_two_add by assumption.
    destruct n as [|n'].
    + reflexivity.
    + rewrite pushZerosR_3S by assumption. rewrite all2R_zzzz.
      rewrite <- pushZerosR_3S by assumption. apply IH. lia.
Qed.

(** An induction principle along [all2R]. *)
Lemma all2R_ind' (P : list (tokR * nat) -> Prop) :
  P [] ->
  (forall d r, all2R r = true -> P r -> P ((W001, d) :: r)) ->
  (forall a b e r, all2R r = true -> P r -> P ((Z00, a) :: (Z00, b) :: (W01, e) :: r)) ->
  (forall a b e d r, all2R r = true -> P r ->
    P ((Z00, a) :: (Z00, b) :: (Z00, e) :: (W001, d) :: r)) ->
  (forall a b e d r, all2R ((Z00, d) :: r) = true -> P ((Z00, d) :: r) ->
    P ((Z00, a) :: (Z00, b) :: (Z00, e) :: (Z00, d) :: r)) ->
  forall R, all2R R = true -> P R.
Proof.
  intros H0 H1 H2 H3 H4 R.
  induction R as [R IH] using (well_founded_induction
    (Wf_nat.well_founded_ltof _ (@length (tokR * nat)))).
  unfold Wf_nat.ltof in IH. intro HR.
  destruct R as [|[[| | | |] d] r]; try (cbn in HR; discriminate); [exact H0| |].
  - apply H1; [exact HR|]. apply IH; [cbn; lia|exact HR].
  - destruct r as [|[[| | | |] d1] r]; try (cbn in HR; discriminate).
    destruct r as [|[[| | | |] d2] r]; try (cbn in HR; discriminate).
    + destruct r as [|[[| | | |] d3] r]; try (cbn in HR; discriminate).
      * apply H3; [exact HR|]. apply IH; [cbn; lia|exact HR].
      * apply H4; [exact HR|]. apply IH; [cbn; lia|exact HR].
    + apply H2; [exact HR|]. apply IH; [cbn; lia|exact HR].
Qed.

Lemma kA_W001 k d r : kAfterAll2 k ((W001, d) :: r) = kAfterAll2 (k + d + 1) r.
Proof. reflexivity. Qed.
Lemma kA_ZZW k a b e r :
  kAfterAll2 k ((Z00, a) :: (Z00, b) :: (W01, e) :: r) = kAfterAll2 (k + 2) r.
Proof. reflexivity. Qed.
Lemma kA_ZZZW k a b e d r :
  kAfterAll2 k ((Z00, a) :: (Z00, b) :: (Z00, e) :: (W001, d) :: r) = kAfterAll2 (k + d + 3) r.
Proof. reflexivity. Qed.
Lemma kA_ZZZZ k a b e d r :
  kAfterAll2 k ((Z00, a) :: (Z00, b) :: (Z00, e) :: (Z00, d) :: r) =
  kAfterAll2 (k + 2) ((Z00, d) :: r).
Proof. reflexivity. Qed.
Lemma dA_W001 k d r : dropAll2 k ((W001, d) :: r) = dropAll2 (k + d + 1) r.
Proof. reflexivity. Qed.
Lemma dA_ZZW k a b e r :
  dropAll2 k ((Z00, a) :: (Z00, b) :: (W01, e) :: r) = 4 * 2 ^ k + dropAll2 (k + 2) r.
Proof. reflexivity. Qed.
Lemma dA_ZZZW k a b e d r :
  dropAll2 k ((Z00, a) :: (Z00, b) :: (Z00, e) :: (W001, d) :: r) =
  12 * 2 ^ k + dropAll2 (k + d + 3) r.
Proof. reflexivity. Qed.
Lemma dA_ZZZZ k a b e d r :
  dropAll2 k ((Z00, a) :: (Z00, b) :: (Z00, e) :: (Z00, d) :: r) =
  12 * 2 ^ k + dropAll2 (k + 2) ((Z00, d) :: r).
Proof. reflexivity. Qed.

Lemma kAfterAll2_zero_shift R a : all2R R = true -> kAfterAll2 a R = a + kAfterAll2 0 R.
Proof.
  intro H. revert a. revert R H.
  refine (all2R_ind' (fun R => forall a, kAfterAll2 a R = a + kAfterAll2 0 R) _ _ _ _ _);
    intros; cbv beta in *.
  - cbn. lia.
  - rewrite !kA_W001, (H0 (a + d + 1)), (H0 (0 + d + 1)). lia.
  - rewrite !kA_ZZW, (H0 (a0 + 2)), (H0 (0 + 2)). lia.
  - rewrite !kA_ZZZW, (H0 (a0 + d + 3)), (H0 (0 + d + 3)). lia.
  - rewrite !kA_ZZZZ, (H0 (a0 + 2)), (H0 (0 + 2)). lia.
Qed.

Lemma kAfterAll2_shift R : all2R R = true ->
  forall a b, kAfterAll2 (a + b) R = a + kAfterAll2 b R.
Proof.
  intros H a b. rewrite (kAfterAll2_zero_shift R (a + b) H), (kAfterAll2_zero_shift R b H). lia.
Qed.

Lemma dropAll2_zero_shift R a : all2R R = true -> dropAll2 a R = 2 ^ a * dropAll2 0 R.
Proof.
  intro H. revert a. revert R H.
  refine (all2R_ind' (fun R => forall a, dropAll2 a R = 2 ^ a * dropAll2 0 R) _ _ _ _ _);
    intros; cbv beta in *.
  - cbn. lia.
  - rewrite !dA_W001, (H0 (a + d + 1)), (H0 (0 + d + 1)), !Nat.pow_add_r. cbn. nia.
  - rewrite !dA_ZZW, (H0 (a0 + 2)), (H0 (0 + 2)), !Nat.pow_add_r. cbn. nia.
  - rewrite !dA_ZZZW, (H0 (a0 + d + 3)), (H0 (0 + d + 3)), !Nat.pow_add_r. cbn. nia.
  - rewrite !dA_ZZZZ, (H0 (a0 + 2)), (H0 (0 + 2)), !Nat.pow_add_r. cbn. nia.
Qed.

Lemma dropAll2_shift R : all2R R = true ->
  forall a b, dropAll2 (a + b) R = 2 ^ a * dropAll2 b R.
Proof.
  intros H a b. rewrite (dropAll2_zero_shift R (a + b) H), (dropAll2_zero_shift R b H).
  rewrite Nat.pow_add_r. nia.
Qed.

Lemma two_le_tail {A} (R : list A) : 2 <= match R with [] => 2 | _ => 4 end.
Proof. destruct R; lia. Qed.

Lemma dropAll2_lt_bound R : all2R R = true ->
  dropAll2 0 R + (match R with [] => 2 | _ => 4 end) <= 2 * 2 ^ kAfterAll2 0 R.
Proof.
  revert R.
  refine (all2R_ind' (fun R => dropAll2 0 R + (match R with [] => 2 | _ => 4 end) <=
    2 * 2 ^ kAfterAll2 0 R) _ _ _ _ _); intros; cbv beta in *.
  - cbn. lia.
  - rewrite kA_W001, dA_W001, (dropAll2_zero_shift r (0 + d + 1) H), (kAfterAll2_zero_shift r (0 + d + 1) H),
      (Nat.pow_add_r 2 (0 + d + 1)).
    pose proof (pow2_pos d). replace (2 ^ (0 + d + 1)) with (2 * 2 ^ d) by (rewrite Nat.pow_add_r; cbn; lia).
    pose proof (two_le_tail r). cbv iota in *. nia.
  - rewrite kA_ZZW, dA_ZZW, (dropAll2_zero_shift r (0 + 2) H), (kAfterAll2_zero_shift r (0 + 2) H),
      (Nat.pow_add_r 2 (0 + 2)).
    pose proof (two_le_tail r). cbv iota in *. change (2 ^ 0) with 1. change (2 ^ (0 + 2)) with 4. nia.
  - rewrite kA_ZZZW, dA_ZZZW, (dropAll2_zero_shift r (0 + d + 3) H), (kAfterAll2_zero_shift r (0 + d + 3) H),
      (Nat.pow_add_r 2 (0 + d + 3)).
    pose proof (pow2_pos d). replace (2 ^ (0 + d + 3)) with (8 * 2 ^ d) by (rewrite Nat.pow_add_r; cbn; lia).
    pose proof (two_le_tail r). cbv iota in *. change (2 ^ 0) with 1. nia.
  - rewrite kA_ZZZZ, dA_ZZZZ, (dropAll2_zero_shift ((Z00, d) :: r) (0 + 2) H), (kAfterAll2_zero_shift ((Z00, d) :: r) (0 + 2) H),
      (Nat.pow_add_r 2 (0 + 2)).
    cbv iota in *. change (2 ^ (0 + 2)) with 4. change (2 ^ 0) with 1. nia.
Qed.

Lemma all2R_push3m1 m sub :
  mergedR sub -> anchoredR sub -> all2R sub = true ->
  all2R (pushZerosR (3 * m + 1) ((W01, 0) :: sub)) = true /\
  kAfterAll2 0 (pushZerosR (3 * m + 1) ((W01, 0) :: sub)) = m + 1 + kAfterAll2 0 sub /\
  dropAll2 0 (pushZerosR (3 * m + 1) ((W01, 0) :: sub)) =
    4 * (2 ^ m - 1) + 2 ^ (m + 1) * dropAll2 0 sub.
Proof.
  intros Hm Ha Hall.
  assert (Hm0 : mergedR ((W01, 0) :: sub)) by (apply mergedR_cons_fixed; [discriminate|exact Hm]).
  assert (Ha0 : anchoredR ((W01, 0) :: sub)) by (apply ancR_nz; [discriminate|exact Ha]).
  assert (Hne0 : (W01, 0) :: sub <> []) by discriminate.
  induction m as [m IH] using (well_founded_induction Wf_nat.lt_wf).
  destruct m as [|[|[|m]]].
  - change (pushZerosR (3 * 0 + 1) ((W01, 0) :: sub)) with (pushW001 0 sub).
    destruct sub as [|[[| | | |] d] r]; try (cbn in Hall; discriminate).
    + cbn. lia.
    + cbn [pushW001]. rewrite kA_W001, dA_W001, kA_W001, dA_W001.
      split; [exact Hall|].
      rewrite (kAfterAll2_zero_shift r (0 + (d + 0 + 1) + 1)),
        (kAfterAll2_zero_shift r (0 + d + 1)),
        (dropAll2_zero_shift r (0 + (d + 0 + 1) + 1)),
        (dropAll2_zero_shift r (0 + d + 1)) by exact Hall.
      split; [lia|]. rewrite !Nat.pow_add_r. cbn. lia.
    + cbn [pushW001]. rewrite kA_W001, dA_W001.
      split; [exact Hall|].
      rewrite (kAfterAll2_zero_shift _ (0 + 0 + 1)), (dropAll2_zero_shift _ (0 + 0 + 1))
        by exact Hall.
      cbn. lia.
  - change (pushZerosR (3 * 1 + 1) ((W01, 0) :: sub))
      with ((Z00, 0) :: (Z00, 0) :: (W01, 0) :: sub).
    rewrite kA_ZZW, dA_ZZW. split; [exact Hall|].
    rewrite (kAfterAll2_zero_shift _ (0 + 2)), (dropAll2_zero_shift _ (0 + 2)) by exact Hall.
    cbn. lia.
  - change (pushZerosR (3 * 2 + 1) ((W01, 0) :: sub))
      with ((Z00, 0) :: (Z00, 0) :: (Z00, 0) :: pushW001 0 sub).
    destruct sub as [|[[| | | |] d] r]; try (cbn in Hall; discriminate).
    + cbn. lia.
    + cbn [pushW001]. rewrite kA_ZZZW, dA_ZZZW, kA_W001, dA_W001.
      split; [exact Hall|].
      rewrite (kAfterAll2_zero_shift r (0 + (d + 0 + 1) + 3)),
        (kAfterAll2_zero_shift r (0 + d + 1)),
        (dropAll2_zero_shift r (0 + (d + 0 + 1) + 3)),
        (dropAll2_zero_shift r (0 + d + 1)) by exact Hall.
      split; [lia|]. rewrite !Nat.pow_add_r. cbn. lia.
    + cbn [pushW001]. rewrite kA_ZZZW, dA_ZZZW.
      split; [exact Hall|].
      rewrite (kAfterAll2_zero_shift _ (0 + 0 + 3)), (dropAll2_zero_shift _ (0 + 0 + 3))
        by exact Hall.
      cbn. lia.
  - replace (3 * S (S (S m)) + 1) with (S (S (S (S (S (S (3 * S m + 1))))))) by lia.
    rewrite !pushZerosR_two_add by assumption.
    destruct (IH (S m) ltac:(lia)) as (H1 & H2 & H3).
    replace (3 * S m + 1) with (S (S (3 * m + 2))) in * by lia.
    rewrite pushZerosR_two_add in * by assumption.
    rewrite kA_ZZZZ, dA_ZZZZ. split; [exact H1|].
    rewrite (kAfterAll2_zero_shift _ (0 + 2)), (dropAll2_zero_shift _ (0 + 2)) by exact H1.
    rewrite H2, H3. pose proof (pow2_pos m).
    replace (2 ^ S (S (S m))) with (8 * 2 ^ m) by (cbn; lia).
    replace (2 ^ (S m + 1)) with (4 * 2 ^ m) by (rewrite Nat.add_1_r; cbn; lia).
    replace (2 ^ (S (S (S m)) + 1)) with (16 * 2 ^ m) by (rewrite Nat.add_1_r; cbn; lia).
    replace (2 ^ S m) with (2 * 2 ^ m) by (cbn; lia).
    cbn [Nat.pow]. change (2 ^ (0 + 2)) with 4. split; [lia|nia].
Qed.

Lemma all2R_decomp R :
  mergedR R -> anchoredR R -> all2R R = true -> R <> [] ->
  exists m sub, mergedR sub /\ anchoredR sub /\ all2R sub = true /\
    rMeasure sub + 3 <= rMeasure R /\ R = pushZerosR (3 * m + 1) ((W01, 0) :: sub).
Proof.
  intros Hm Ha Hall. revert R Hall Hm Ha.
  refine (all2R_ind' (fun R => mergedR R -> anchoredR R -> R <> [] ->
    exists m sub, mergedR sub /\ anchoredR sub /\ all2R sub = true /\
    rMeasure sub + 3 <= rMeasure R /\ R = pushZerosR (3 * m + 1) ((W01, 0) :: sub))
    _ _ _ _ _); intros; cbv beta in *.
  - congruence.
  - exists 0, (peelW001 d r).
    split; [apply mrgR_peelW001; assumption|].
    split; [apply ancR_peelW001; assumption|].
    split; [rewrite all2R_peelW001; assumption|].
    split; [rewrite rMeasure_peelW001; cbn; lia|].
    change (pushZerosR (3 * 0 + 1) ((W01, 0) :: peelW001 d r)) with (pushW001 0 (peelW001 d r)).
    rewrite pushW001_zero_peelW001 by assumption. reflexivity.
  - assert (a = 0) by (eapply mergedR_head; [eassumption|discriminate]).
    assert (b = 0) by (eapply mergedR_head; [eapply mergedR_tail; eassumption|discriminate]).
    assert (e = 0) by (eapply mergedR_head; [do 2 eapply mergedR_tail; eassumption|discriminate]).
    subst a b e. exists 1, r.
    split; [do 3 eapply mergedR_tail; eassumption|].
    split; [do 3 eapply anchoredR_tail; eassumption|].
    split; [assumption|]. split; [cbn; lia|reflexivity].
  - assert (a = 0) by (eapply mergedR_head; [eassumption|discriminate]).
    assert (b = 0) by (eapply mergedR_head; [eapply mergedR_tail; eassumption|discriminate]).
    assert (e = 0) by (eapply mergedR_head; [do 2 eapply mergedR_tail; eassumption|discriminate]).
    subst a b e.
    assert (Hm3 : mergedR ((W001, d) :: r)) by (do 3 eapply mergedR_tail; eassumption).
    assert (Ha3 : anchoredR ((W001, d) :: r)) by (do 3 eapply anchoredR_tail; eassumption).
    exists 2, (peelW001 d r).
    split; [apply mrgR_peelW001; assumption|].
    split; [apply ancR_peelW001; assumption|].
    split; [rewrite all2R_peelW001; assumption|].
    split; [rewrite rMeasure_peelW001; cbn; lia|].
    change (pushZerosR (3 * 2 + 1) ((W01, 0) :: peelW001 d r))
      with ((Z00, 0) :: (Z00, 0) :: (Z00, 0) :: pushW001 0 (peelW001 d r)).
    rewrite pushW001_zero_peelW001 by assumption. reflexivity.
  - assert (a = 0) by (eapply mergedR_head; [eassumption|discriminate]).
    assert (b = 0) by (eapply mergedR_head; [eapply mergedR_tail; eassumption|discriminate]).
    assert (e = 0) by (eapply mergedR_head; [do 2 eapply mergedR_tail; eassumption|discriminate]).
    subst a b e.
    destruct H0 as (m & sub & Hms & Has & Halls & Hmeas & Heq);
      [do 3 eapply mergedR_tail; eassumption|do 3 eapply anchoredR_tail; eassumption
      |discriminate|].
    exists (S (S m)), sub.
    split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [cbn [rMeasure rWeight] in *; lia|].
    assert (Hm0 : mergedR ((W01, 0) :: sub)) by (apply mergedR_cons_fixed; [discriminate|assumption]).
    assert (Ha0 : anchoredR ((W01, 0) :: sub)) by (apply ancR_nz; [discriminate|assumption]).
    replace (3 * S (S m) + 1) with (S (S (S (S (S (S (3 * m + 1))))))) by lia.
    rewrite !pushZerosR_two_add by (assumption || discriminate).
    rewrite <- Heq. reflexivity.
Qed.

Lemma all2R_z00_peel_props d0 rest k :
  mergedR ((Z00, d0) :: rest) -> anchoredR ((Z00, d0) :: rest) ->
  all2R ((Z00, d0) :: rest) = true ->
  let Rs1 := snd (peelZeroR rest) in
  let R_after := pushZerosR (3 * k + 1) ((W01, 0) :: Rs1) in
  rest <> [] /\ fst (peelZeroR rest) = 0 /\ mergedR Rs1 /\ anchoredR Rs1 /\
  all2R Rs1 = true /\ 1 <= kAfterAll2 0 Rs1 /\ all2R R_after = true /\
  kAfterAll2 0 R_after = kAfterAll2 k ((Z00, d0) :: rest) /\
  dropAll2 0 R_after + 4 = dropAll2 k ((Z00, d0) :: rest).
Proof.
  intros Hm Ha Hall. cbv zeta.
  destruct (all2R_decomp _ Hm Ha Hall ltac:(discriminate))
    as (m & sub & Hms & Has & Halls & _ & Heq).
  assert (Hm0 : mergedR ((W01, 0) :: sub)) by (apply mergedR_cons_fixed; [discriminate|assumption]).
  assert (Ha0 : anchoredR ((W01, 0) :: sub)) by (apply ancR_nz; [discriminate|assumption]).
  assert (Hne0 : (W01, 0) :: sub <> []) by discriminate.
  destruct m as [|m'].
  { exfalso. change (pushZerosR (3 * 0 + 1) ((W01, 0) :: sub)) with (pushW001 0 sub) in Heq.
    destruct sub as [|[[| | | |] d] r]; discriminate. }
  pose proof (all2R_push3m1 (S m') sub Hms Has Halls) as (Hin1 & Hin2 & Hin3).
  rewrite <- Heq in Hin1, Hin2, Hin3.
  replace (3 * S m' + 1) with (S (S (3 * m' + 2))) in Heq by lia.
  rewrite pushZerosR_two_add in Heq by assumption.
  assert (d0 = 0) by congruence.
  assert (rest = pushZerosR (3 * m' + 2) ((W01, 0) :: sub)) by congruence.
  subst d0 rest. clear Heq.
  assert (Hp : peelZeroR (pushZerosR (3 * m' + 2) ((W01, 0) :: sub)) =
    (0, pushZerosR (3 * m' + 1) ((W01, 0) :: sub))).
  { replace (3 * m' + 2) with (S (3 * m' + 1)) by lia.
    apply peelZeroR_pushZerosR_succ; assumption. }
  rewrite Hp. cbn [fst snd].
  pose proof (all2R_push3m1 m' sub Hms Has Halls) as (H1 & H2 & H3).
  assert (HmR1 : mergedR (pushZerosR (3 * m' + 1) ((W01, 0) :: sub)))
    by (apply mrgR_pushZerosR; assumption).
  assert (HaR1 : anchoredR (pushZerosR (3 * m' + 1) ((W01, 0) :: sub)))
    by (apply ancR_pushZerosR; assumption).
  pose proof (all2R_push3m1 k _ HmR1 HaR1 H1) as (A1 & A2 & A3).
  split; [apply pushZerosR_ne_nil; assumption|].
  split; [reflexivity|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [lia|]. split; [assumption|].
  rewrite (kAfterAll2_zero_shift _ k Hin1), (dropAll2_zero_shift _ k Hin1).
  rewrite A2, A3, Hin2, Hin3, H2, H3.
  split; [lia|].
  pose proof (pow2_pos k). pose proof (pow2_pos m').
  rewrite !Nat.pow_add_r. replace (2 ^ S m') with (2 * 2 ^ m') by (cbn; lia).
  cbn [Nat.pow]. nia.
Qed.

Lemma okAll2Core_iff k c b R :
  okAll2Core k c b R = true <->
  (2 * kAfterAll2 k R + 3 <= b /\ dropAll2 k R < c) /\
  c + 4 * 2 ^ kAfterAll2 k R <= dropAll2 k R + 2 * 2 ^ ((b - 1) / 2).
Proof.
  unfold okAll2Core. rewrite !andb_true_iff, !Nat.leb_le, Nat.ltb_lt. tauto.
Qed.

Lemma okEr_all2R_shortcut k c b R ar :
  all2R R = true -> okAll2Core k c b R = true -> OkEr k c b R ar.
Proof.
  revert k. induction R as [|[[| | | |] d0] rest IH]; intros k Hall Hcore;
    try (cbn in Hall; discriminate).
  - exists 1. exact Hcore.
  - destruct (IH (k + d0 + 1) Hall Hcore) as [n Hn]. exists (S n). exact Hn.
  - destruct rest as [|g gs]; [cbn in Hall; discriminate|].
    exists 1. rewrite okEr_Z00_eq, Hall.
    apply okAll2Core_iff in Hcore as Hc'.
    replace (dropAll2 k ((Z00, d0) :: g :: gs) <? c) with true
      by (symmetry; apply Nat.ltb_lt; tauto).
    exact Hcore.
Qed.

(** ** Draining into [D0011] *)

Lemma OkEr_D0011 k c b d rest ar :
  OkEr k c b ((D0011, d) :: rest) ar <-> (1 <= c /\ 2 * k + 3 <= b /\ OkD0011 k c b rest ar).
Proof.
  unfold OkEr, OkD0011. split.
  - intros [n H]. destruct n; [discriminate|]. cbn [okEr] in H.
    apply andb_true_iff in H as [H H2]. apply andb_true_iff in H as [H0 H1].
    apply Nat.leb_le in H0, H1. eauto.
  - intros (H0 & H1 & n & H). exists (S n). cbn [okEr].
    apply Nat.leb_le in H0, H1. rewrite H0, H1. exact H.
Qed.

Lemma OkErEp_nil k j cs bs ar :
  OkErEp k j cs bs [] ar <->
  OkEr 0 (2 ^ (j + 1) * cs - 1) (bs + 2 * j + 2) (pushZerosR (3 * k + 2) [(W01, 0)]) ar.
Proof.
  unfold OkErEp, OkEr. split; intros [n H].
  - destruct n; [discriminate|]. exists n. exact H.
  - exists (S n). exact H.
Qed.

Lemma OkErEp_W001 k j cs bs d rest ar :
  OkErEp k j cs bs ((W001, d) :: rest) ar <-> OkErEp (k + d + 1) j cs bs rest ar.
Proof.
  unfold OkErEp. split; intros [n H].
  - destruct n; [discriminate|]. exists n. exact H.
  - exists (S n). exact H.
Qed.

Lemma OkErEp_Z00 k j cs bs d g gs ar :
  fst (peelZeroR (g :: gs)) = 0 ->
  (OkErEp k j cs bs ((Z00, d) :: g :: gs) ar <->
   OkEr 0 (2 ^ (j + 1) * cs - 1) (bs + 2 * j + 2)
     (pushZerosR (3 * k + 2) ((W01, 0) :: snd (peelZeroR (g :: gs)))) ar).
Proof.
  intro Hp. unfold OkErEp, OkEr. split; intros [n H].
  - destruct n; [discriminate|]. cbn [okErEp] in H. rewrite Hp in H. exists n. exact H.
  - exists (S n). cbn [okErEp]. rewrite Hp. exact H.
Qed.

Lemma pushZerosR_shift2 cnt X : pushZerosR (S (S cnt)) X = pushZerosR cnt ((Z00, 0) :: X).
Proof.
  unfold pushZerosR.
  pose proof (Nat.div_mod_eq cnt 2). pose proof (Nat.mod_upper_bound cnt 2).
  pose proof (Nat.div_mod_eq (S (S cnt)) 2). pose proof (Nat.mod_upper_bound (S (S cnt)) 2).
  replace (S (S cnt) mod 2) with (cnt mod 2) by lia.
  replace (S (S cnt) / 2) with (S (cnt / 2)) by lia.
  cbn [prependZ00]. destruct (cnt mod 2 =? 1); cbn [bumpZeroR];
    rewrite prependZ00_snoc; reflexivity.
Qed.

Lemma pushZerosR_d011 cnt sub :
  pushZerosR (S cnt) ((D011, 0) :: sub) = pushZerosR cnt ((D0011, 0) :: sub).
Proof.
  unfold pushZerosR.
  pose proof (Nat.div_mod_eq cnt 2). pose proof (Nat.mod_upper_bound cnt 2).
  pose proof (Nat.div_mod_eq (S cnt) 2). pose proof (Nat.mod_upper_bound (S cnt) 2).
  destruct (cnt mod 2 =? 1) eqn:E; [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E].
  - replace (S cnt mod 2 =? 1) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (S cnt / 2) with (S (cnt / 2)) by lia.
    cbn [bumpZeroR prependZ00]. rewrite prependZ00_snoc. reflexivity.
  - replace (S cnt mod 2 =? 1) with true by (symmetry; apply Nat.eqb_eq; lia).
    replace (S cnt / 2) with (cnt / 2) by lia. reflexivity.
Qed.

Lemma okEr_3k2_w01_to_d0011 k c M sub ar :
  mergedR sub -> anchoredR sub -> k + 1 <= M -> c mod 2 = 1 -> 8 * 2 ^ k <= c + 3 ->
  (OkEr 0 c (2 * M + 1) (pushZerosR (3 * k + 2) ((W01, 0) :: sub)) ar <->
   OkD0011 k (c + 4 - 8 * 2 ^ k) (2 * M + 1) sub ar).
Proof.
  intros Hm Ha HkM Hodd Hlo. pose proof (pow2_pos k) as HP.
  assert (Hm0 : mergedR ((W01, 0) :: sub)) by (apply mergedR_cons_fixed; [discriminate|assumption]).
  assert (Ha0 : anchoredR ((W01, 0) :: sub)) by (apply ancR_nz; [discriminate|assumption]).
  assert (Hmz : mergedR ((Z00, 0) :: (W01, 0) :: sub))
    by (apply mergedR_cons_fixed; [discriminate|assumption]).
  assert (Haz : anchoredR ((Z00, 0) :: (W01, 0) :: sub))
    by (apply anchoredR_cons_ne; [discriminate|assumption]).
  replace (3 * k + 2) with (S (S (3 * k))) by lia. rewrite pushZerosR_shift2.
  rewrite okEr_drain_3k; [| assumption | assumption | discriminate
    | intro n; apply all2R_3k_z00_w01; assumption | intros d' r' E; discriminate
    | rewrite Nat.pow_0_r; lia | assumption | lia].
  rewrite Nat.pow_0_r, Nat.add_0_l.
  destruct (OkEr_z00_drop k (c - 4 * 1 * (2 ^ k - 1)) (2 * M + 1) 0 (W01, 0) sub ar
    eq_refl ltac:(lia) ltac:(lia)) as [_ Hd].
  rewrite (Hd eq_refl). cbn [snd peelZeroR]. clear Hd.
  replace (3 * k + 1) with (S (3 * k)) by lia. rewrite pushZerosR_d011.
  assert (Hmd : mergedR ((D0011, 0) :: sub)) by (apply mergedR_cons_fixed; [discriminate|assumption]).
  assert (Had : anchoredR ((D0011, 0) :: sub)) by (apply ancR_nz; [discriminate|assumption]).
  rewrite okEr_drain_3k; [| assumption | assumption | discriminate
    | intro n; apply all2R_3k_d0011; assumption | intros d' r' E; discriminate
    | rewrite Nat.pow_0_r; lia | dlia | lia].
  rewrite Nat.pow_0_r, Nat.add_0_l, OkEr_D0011.
  replace (c - 4 * 1 * (2 ^ k - 1) - 4 - 4 * 1 * (2 ^ k - 1)) with (c + 4 - 8 * 2 ^ k) by lia.
  split; [tauto|]. intro H. split; [lia|]. split; [lia|exact H].
Qed.

Lemma pow2_succ_mul_even n x : (2 ^ (n + 1) * x) mod 2 = 0.
Proof.
  rewrite Nat.pow_add_r. replace (2 ^ n * 2 ^ 1 * x) with ((2 ^ n * x) * 2) by (cbn; lia).
  apply Nat.Div0.mod_mul.
Qed.

Lemma okErEp_drain_to_d0011 R_cur k_er j cs M ar :
  mergedR R_cur -> anchoredR R_cur -> all2R R_cur = true ->
  kAfterAll2 k_er R_cur <= M + j ->
  8 * 2 ^ kAfterAll2 k_er R_cur <= 2 ^ (j + 1) * cs + 2 ->
  exists k_end R_end,
    mergedR R_end /\ anchoredR R_end /\ all2R R_end = true /\
    rMeasure R_end <= rMeasure R_cur /\
    k_end + kAfterAll2 0 R_end <= kAfterAll2 k_er R_cur /\
    (OkErEp k_er j cs (2 * M + 1) R_cur ar <->
     OkD0011 k_end (2 ^ (j + 1) * cs + 3 - 8 * 2 ^ k_end) (2 * (M + j + 1) + 1) R_end ar).
Proof.
  revert k_er. induction R_cur as [|[[| | | |] d0] rest IH]; intros k_er Hm Ha Hall HkM H8;
    try (cbn in Hall; discriminate).
  - cbn [kAfterAll2] in HkM, H8. pose proof (pow2_pos k_er).
    exists k_er, []. split; [exact I|]. split; [exact I|]. split; [reflexivity|].
    split; [cbn; lia|]. split; [cbn; lia|].
    rewrite OkErEp_nil.
    replace (2 * M + 1 + 2 * j + 2) with (2 * (M + j + 1) + 1) by lia.
    rewrite okEr_3k2_w01_to_d0011; [| exact I | exact I | lia
      | pose proof (pow2_succ_mul_even j cs); dlia | lia].
    replace (2 ^ (j + 1) * cs - 1 + 4) with (2 ^ (j + 1) * cs + 3) by lia. reflexivity.
  - cbn [all2R] in Hall. rewrite kA_W001 in HkM, H8.
    destruct (IH (k_er + d0 + 1) (mergedR_tail _ _ Hm) (anchoredR_tail _ _ Ha) Hall HkM H8)
      as (k_end & R_end & H1 & H2 & H3 & H4 & H5 & H6).
    exists k_end, R_end. split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
    split; [cbn [rMeasure rWeight]; lia|]. split; [rewrite kA_W001; exact H5|].
    rewrite OkErEp_W001. exact H6.
  - destruct (all2R_z00_peel_props d0 rest k_er Hm Ha Hall)
      as (Hne & Hp0 & HmR & HaR & HallR & _ & _ & Hke & _).
    destruct (all2R_push3m1 k_er _ HmR HaR HallR) as (_ & Hke2 & _).
    rewrite <- Hke in HkM, H8. rewrite Hke2 in HkM, H8.
    pose proof (pow2_pos k_er). pose proof (rMeasure_peelZeroR_lt rest Hne).
    assert (2 ^ k_er <= 2 ^ (k_er + 1 + kAfterAll2 0 (snd (peelZeroR rest))))
      by (apply Nat.pow_le_mono_r; lia).
    destruct rest as [|g gs]; [congruence|].
    exists k_er, (snd (peelZeroR (g :: gs))).
    split; [exact HmR|]. split; [exact HaR|]. split; [exact HallR|].
    split; [change (rMeasure ((Z00, d0) :: g :: gs)) with (2 + rMeasure (g :: gs)); lia|].
    split; [rewrite <- Hke, Hke2; lia|].
    rewrite OkErEp_Z00 by exact Hp0.
    replace (2 * M + 1 + 2 * j + 2) with (2 * (M + j + 1) + 1) by lia.
    rewrite okEr_3k2_w01_to_d0011; [| exact HmR | exact HaR | lia
      | pose proof (pow2_succ_mul_even j cs); dlia | lia].
    replace (2 ^ (j + 1) * cs - 1 + 4) with (2 ^ (j + 1) * cs + 3) by lia. reflexivity.
Qed.

(** ** One-step unfoldings of the other checks *)

Lemma okBrNormal_nil_eq n c b ar :
  okBrNormal (S n) c b [] ar = (3 <=? c) && okAll2Core 0 (c - 2) b [].
Proof. reflexivity. Qed.

Lemma okBrNormal_cons_eq n c b g gs ar :
  okBrNormal (S n) c b (g :: gs) ar =
  (3 <=? c) &&
  (if fst (peelZeroR (g :: gs)) =? 0
   then okEr n 0 (c - 2) b (snd (peelZeroR (g :: gs))) ar
   else if fst (peelZeroR (g :: gs)) =? 1
   then okBrNormal n (2 * c - 3) (b + 2) (snd (peelZeroR (g :: gs))) ar
   else false).
Proof. reflexivity. Qed.

Lemma okBrEp_nil_eq n j c b ar :
  okBrEp (S n) j c b [] ar = okBrNormal n (2 ^ (j + 2) * c - 1) (b + 2 * j + 4) [] ar.
Proof. reflexivity. Qed.

Lemma okBrEp_cons_eq n j c b g gs ar :
  okBrEp (S n) j c b (g :: gs) ar =
  if fst (peelZeroR (g :: gs)) =? 0
  then okBrNormal n (2 ^ (j + 2) * c - 1) (b + 2 * j + 4) (snd (peelZeroR (g :: gs))) ar
  else if fst (peelZeroR (g :: gs)) =? 1
  then okEr n 0 (2 ^ (j + 2) * c - 1) (b + 2 * j + 4) (snd (peelZeroR (g :: gs))) ar
  else false.
Proof. reflexivity. Qed.

Lemma okD0011_eq n k c b R ar :
  okD0011 (S n) k c b R ar =
  if k mod 2 =? 0 then okBrEp n (3 * (k / 2) + 1) c b R ar
  else okBrNormal n (2 ^ (3 * (k / 2) + 4) * c + 1) (b + 3 * k + 5) R ar.
Proof. reflexivity. Qed.

Lemma okFr_nil_eq n k c b ar :
  okFr (S n) k c b [] ar = if c =? 0 then false else okD0011 n k c b [] ar.
Proof. reflexivity. Qed.

Lemma okFr_cons_eq n k c b g gs ar :
  okFr (S n) k c b (g :: gs) ar =
  if c =? 0 then false
  else if negb (fst (peelZeroR (g :: gs)) =? 0) then false
  else if fst (peelZeroR (snd (peelZeroR (g :: gs)))) =? 0
  then okD0011 n k c b (snd (peelZeroR (snd (peelZeroR (g :: gs))))) ar
  else if fst (peelZeroR (snd (peelZeroR (g :: gs)))) =? 1 then
    if k mod 2 =? 0
    then okErEp n 0 (3 * (k / 2) + 1) c b (snd (peelZeroR (snd (peelZeroR (g :: gs))))) ar
    else okEr n 0 (2 ^ (3 * (k / 2) + 4) * c + 1) (b + 3 * k + 5)
           (snd (peelZeroR (snd (peelZeroR (g :: gs))))) ar
  else false.
Proof. reflexivity. Qed.

Lemma okEr_W01_eq n k c b d rest ar :
  okEr (S n) k c b ((W01, d) :: rest) ar = (1 <=? c) && (2 * k + 3 <=? b) && okFr n k c b rest ar.
Proof. reflexivity. Qed.

(** Proof pattern for an [Ok*] equivalence that is one unfolding step. *)
Ltac ok_step_iff eq :=
  unfold OkBrNormal, OkBrEp, OkErEp, OkFr, OkD0011, OkEr, OkClXs;
  split;
  [ intros [n H]; destruct n as [|n]; [discriminate|]; rewrite eq in H;
    repeat match goal with
      | E : (_ =? _) = _ |- _ => rewrite E in H; clear E
      | E : (_ <=? _) = _ |- _ => rewrite E in H; clear E end;
    cbn [andb negb] in H; exists n; exact H
  | intros [n H]; exists (S n); rewrite eq;
    repeat match goal with
      | E : (_ =? _) = _ |- _ => rewrite E; clear E
      | E : (_ <=? _) = _ |- _ => rewrite E; clear E end;
    cbn [andb negb]; exact H ].

Lemma OkBrNormal_nil c b ar :
  3 <= c -> (OkBrNormal c b [] ar <-> okAll2Core 0 (c - 2) b [] = true).
Proof.
  intro Hc. apply Nat.leb_le in Hc. unfold OkBrNormal. split.
  - intros [n H]. destruct n; [discriminate|]. rewrite okBrNormal_nil_eq, Hc in H. exact H.
  - intro H. exists 1. rewrite okBrNormal_nil_eq, Hc. exact H.
Qed.

Lemma OkBrNormal_peel0 c b g gs ar :
  3 <= c -> fst (peelZeroR (g :: gs)) = 0 ->
  (OkBrNormal c b (g :: gs) ar <-> OkEr 0 (c - 2) b (snd (peelZeroR (g :: gs))) ar).
Proof.
  intros Hc Hp. apply Nat.leb_le in Hc.
  assert (Hp' : (fst (peelZeroR (g :: gs)) =? 0) = true) by (rewrite Hp; reflexivity).
  clear Hp. ok_step_iff okBrNormal_cons_eq.
Qed.

Lemma OkBrNormal_peel1 c b g gs ar :
  3 <= c -> fst (peelZeroR (g :: gs)) = 1 ->
  (OkBrNormal c b (g :: gs) ar <->
   OkBrNormal (2 * c - 3) (b + 2) (snd (peelZeroR (g :: gs))) ar).
Proof.
  intros Hc Hp. apply Nat.leb_le in Hc.
  assert (Hp0 : (fst (peelZeroR (g :: gs)) =? 0) = false) by (rewrite Hp; reflexivity).
  assert (Hp1 : (fst (peelZeroR (g :: gs)) =? 1) = true) by (rewrite Hp; reflexivity).
  clear Hp. ok_step_iff okBrNormal_cons_eq.
Qed.

Lemma OkBrEp_nil j c b ar :
  OkBrEp j c b [] ar <-> OkBrNormal (2 ^ (j + 2) * c - 1) (b + 2 * j + 4) [] ar.
Proof. ok_step_iff okBrEp_nil_eq. Qed.

Lemma OkBrEp_peel0 j c b g gs ar :
  fst (peelZeroR (g :: gs)) = 0 ->
  (OkBrEp j c b (g :: gs) ar <->
   OkBrNormal (2 ^ (j + 2) * c - 1) (b + 2 * j + 4) (snd (peelZeroR (g :: gs))) ar).
Proof.
  intro Hp.
  assert (Hp' : (fst (peelZeroR (g :: gs)) =? 0) = true) by (rewrite Hp; reflexivity).
  clear Hp. ok_step_iff okBrEp_cons_eq.
Qed.

Lemma OkBrEp_peel1 j c b g gs ar :
  fst (peelZeroR (g :: gs)) = 1 ->
  (OkBrEp j c b (g :: gs) ar <->
   OkEr 0 (2 ^ (j + 2) * c - 1) (b + 2 * j + 4) (snd (peelZeroR (g :: gs))) ar).
Proof.
  intro Hp.
  assert (Hp0 : (fst (peelZeroR (g :: gs)) =? 0) = false) by (rewrite Hp; reflexivity).
  assert (Hp1 : (fst (peelZeroR (g :: gs)) =? 1) = true) by (rewrite Hp; reflexivity).
  clear Hp. ok_step_iff okBrEp_cons_eq.
Qed.

Lemma OkD0011_even k c b R ar :
  k mod 2 = 0 -> (OkD0011 k c b R ar <-> OkBrEp (3 * (k / 2) + 1) c b R ar).
Proof.
  intro Hk. assert (Hk' : (k mod 2 =? 0) = true) by (rewrite Hk; reflexivity).
  clear Hk. ok_step_iff okD0011_eq.
Qed.

Lemma OkD0011_odd k c b R ar :
  k mod 2 = 1 ->
  (OkD0011 k c b R ar <-> OkBrNormal (2 ^ (3 * (k / 2) + 4) * c + 1) (b + 3 * k + 5) R ar).
Proof.
  intro Hk. assert (Hk' : (k mod 2 =? 0) = false) by (rewrite Hk; reflexivity).
  clear Hk. ok_step_iff okD0011_eq.
Qed.

Lemma OkFr_nil k c b ar : 1 <= c -> (OkFr k c b [] ar <-> OkD0011 k c b [] ar).
Proof.
  intro Hc. assert (Hc' : (c =? 0) = false) by (apply Nat.eqb_neq; lia).
  clear Hc. ok_step_iff okFr_nil_eq.
Qed.

Lemma OkFr_00 k c b g gs ar :
  1 <= c -> fst (peelZeroR (g :: gs)) = 0 -> fst (peelZeroR (snd (peelZeroR (g :: gs)))) = 0 ->
  (OkFr k c b (g :: gs) ar <->
   OkD0011 k c b (snd (peelZeroR (snd (peelZeroR (g :: gs))))) ar).
Proof.
  intros Hc H1 H2. assert (Hc' : (c =? 0) = false) by (apply Nat.eqb_neq; lia).
  assert (H1' : (fst (peelZeroR (g :: gs)) =? 0) = true) by (rewrite H1; reflexivity).
  assert (H2' : (fst (peelZeroR (snd (peelZeroR (g :: gs)))) =? 0) = true)
    by (rewrite H2; reflexivity).
  clear Hc H1 H2. ok_step_iff okFr_cons_eq.
Qed.

Lemma OkFr_01_even k c b g gs ar :
  1 <= c -> fst (peelZeroR (g :: gs)) = 0 -> fst (peelZeroR (snd (peelZeroR (g :: gs)))) = 1 ->
  k mod 2 = 0 ->
  (OkFr k c b (g :: gs) ar <->
   OkErEp 0 (3 * (k / 2) + 1) c b (snd (peelZeroR (snd (peelZeroR (g :: gs))))) ar).
Proof.
  intros Hc H1 H2 Hk. assert (Hc' : (c =? 0) = false) by (apply Nat.eqb_neq; lia).
  assert (H1' : (fst (peelZeroR (g :: gs)) =? 0) = true) by (rewrite H1; reflexivity).
  assert (H20 : (fst (peelZeroR (snd (peelZeroR (g :: gs)))) =? 0) = false)
    by (rewrite H2; reflexivity).
  assert (H21 : (fst (peelZeroR (snd (peelZeroR (g :: gs)))) =? 1) = true)
    by (rewrite H2; reflexivity).
  assert (Hk' : (k mod 2 =? 0) = true) by (rewrite Hk; reflexivity).
  clear Hc H1 H2 Hk. ok_step_iff okFr_cons_eq.
Qed.

Lemma OkFr_01_odd k c b g gs ar :
  1 <= c -> fst (peelZeroR (g :: gs)) = 0 -> fst (peelZeroR (snd (peelZeroR (g :: gs)))) = 1 ->
  k mod 2 = 1 ->
  (OkFr k c b (g :: gs) ar <->
   OkEr 0 (2 ^ (3 * (k / 2) + 4) * c + 1) (b + 3 * k + 5)
     (snd (peelZeroR (snd (peelZeroR (g :: gs))))) ar).
Proof.
  intros Hc H1 H2 Hk. assert (Hc' : (c =? 0) = false) by (apply Nat.eqb_neq; lia).
  assert (H1' : (fst (peelZeroR (g :: gs)) =? 0) = true) by (rewrite H1; reflexivity).
  assert (H20 : (fst (peelZeroR (snd (peelZeroR (g :: gs)))) =? 0) = false)
    by (rewrite H2; reflexivity).
  assert (H21 : (fst (peelZeroR (snd (peelZeroR (g :: gs)))) =? 1) = true)
    by (rewrite H2; reflexivity).
  assert (Hk' : (k mod 2 =? 0) = false) by (rewrite Hk; reflexivity).
  clear Hc H1 H2 Hk. ok_step_iff okFr_cons_eq.
Qed.

Lemma OkEr_W01 k c b d rest ar :
  1 <= c -> 2 * k + 3 <= b -> (OkEr k c b ((W01, d) :: rest) ar <-> OkFr k c b rest ar).
Proof.
  intros H1 H2. apply Nat.leb_le in H1, H2. ok_step_iff okEr_W01_eq.
Qed.

(** ** Growth closure ([all2R_grow_ok]) *)

Definition GA sub := forall c M ar,
  3 <= M -> kAfterAll2 0 sub + 2 <= M -> c mod 2 = 1 ->
  4 * 2 ^ kAfterAll2 0 sub <= c + 1 ->
  c + 4 * 2 ^ kAfterAll2 0 sub <= dropAll2 0 sub + 2 + 2 * 2 ^ M ->
  OkBrNormal c (2 * M + 1) sub ar.

Definition GB sub := forall k c M ar,
  3 <= M -> k + kAfterAll2 0 sub + 1 <= M -> c mod 2 = 1 -> 1 <= c ->
  2 ^ kAfterAll2 0 sub <= c + 5 ->
  c + 4 * 2 ^ (k + kAfterAll2 0 sub) <= 2 * 2 ^ M ->
  OkD0011 k c (2 * M + 1) sub ar.

Definition GC sub := forall m c M ar,
  3 <= M -> m + kAfterAll2 0 sub + 2 <= M -> c mod 2 = 1 ->
  4 * 2 ^ (m + kAfterAll2 0 sub) <= c + 1 ->
  c + 4 * 2 ^ (m + kAfterAll2 0 sub) <= 2 * 2 ^ M + 2 ->
  OkBrNormal c (2 * M + 1) (pushZerosR (3 * m) ((W01, 0) :: sub)) ar.

Lemma pow2_le a b : a <= b -> 2 ^ a <= 2 ^ b.
Proof. intro H. apply Nat.pow_le_mono_r; lia. Qed.

Lemma pow2_succ k : 2 ^ S k = 2 * 2 ^ k.
Proof. reflexivity. Qed.

Lemma grow_nil_A : GA [].
Proof.
  intros c M ar HM Hke Hodd Hlo Hhi. cbn [kAfterAll2 dropAll2 Nat.pow] in *.
  apply OkBrNormal_nil; [dlia|]. apply okAll2Core_iff. cbn [kAfterAll2 dropAll2 Nat.pow].
  replace ((2 * M + 1 - 1) / 2) with M by dlia. lia.
Qed.

Lemma grow_C_of_AB sub : mergedR sub -> anchoredR sub -> GA sub -> GB sub -> GC sub.
Proof.
  intros Hm Ha HA HB m c M ar HM Hke Hodd Hlo Hhi.
  set (ke := kAfterAll2 0 sub) in *.
  pose proof (pow2_pos ke) as HK.
  assert (Hm0 : mergedR ((W01, 0) :: sub)) by (apply mergedR_cons_fixed; [discriminate|assumption]).
  assert (Ha0 : anchoredR ((W01, 0) :: sub)) by (apply ancR_nz; [discriminate|assumption]).
  assert (Hne0 : (W01, 0) :: sub <> []) by discriminate.
  destruct m as [|m'].
  - rewrite pushZerosR_zero. cbn [Nat.add] in *.
    rewrite OkBrNormal_peel1 by (cbn; lia || reflexivity). cbn [snd peelZeroR].
    replace (2 * M + 1 + 2) with (2 * (M + 1) + 1) by lia.
    apply HA; fold ke; [lia | lia | dlia | lia |].
    rewrite pow2_add_1. lia.
  - pose proof (pow2_pos m') as HP.
    assert (HPK : 2 ^ (S m' + ke) = 2 * (2 ^ m' * 2 ^ ke)) by (rewrite Nat.pow_add_r; cbn; lia).
    assert (HPK0 : 2 ^ (m' + ke) = 2 ^ m' * 2 ^ ke) by apply Nat.pow_add_r.
    assert (HPK1 : 2 ^ m' <= 2 ^ m' * 2 ^ ke) by nia.
    assert (HPK2 : 2 ^ ke <= 2 ^ m' * 2 ^ ke) by nia.
    rewrite HPK in Hlo, Hhi.
    replace (3 * S m') with (S (3 * m' + 2)) by lia.
    assert (Hp : peelZeroR (pushZerosR (S (3 * m' + 2)) ((W01, 0) :: sub)) =
      (0, pushZerosR (3 * m' + 2) ((W01, 0) :: sub)))
      by (apply peelZeroR_pushZerosR_succ; assumption).
    destruct (pushZerosR (S (3 * m' + 2)) ((W01, 0) :: sub)) as [|g gs] eqn:Eg.
    { exfalso. eapply pushZerosR_ne_nil; [exact Hne0|exact Eg]. }
    rewrite OkBrNormal_peel0 by (rewrite ?Hp; cbn; lia). rewrite Hp. cbn [snd].
    rewrite okEr_3k2_w01_to_d0011 by (assumption || lia || dlia).
    apply HB; fold ke; [lia | lia | dlia | lia | | rewrite HPK0; lia].
    assert (2 ^ m' + 2 ^ ke <= 2 ^ m' * 2 ^ ke + 1) by nia. lia.
Qed.

Lemma odd_pred x : x mod 2 = 0 -> 1 <= x -> (x - 1) mod 2 = 1.
Proof. intros. dlia. Qed.

Lemma odd_succ x : x mod 2 = 0 -> (x + 1) mod 2 = 1.
Proof. intros. dlia. Qed.

Lemma pow2_mul_even n x : 1 <= n -> (2 ^ n * x) mod 2 = 0.
Proof.
  intro H. replace n with (n - 1 + 1) by lia. apply pow2_succ_mul_even.
Qed.

Lemma pow2_ge n m : m <= n -> 2 ^ m <= 2 ^ n.
Proof. apply pow2_le. Qed.

Lemma pow2_split a b : 2 ^ (a + b) = 2 ^ a * 2 ^ b.
Proof. apply Nat.pow_add_r. Qed.

Lemma two_pow_ke_le_8c ke c : 1 <= c -> 2 ^ ke <= c + 5 -> 2 * 2 ^ ke <= 8 * c.
Proof.
  intros H1 H2. destruct (Nat.le_gt_cases ke 2) as [Hk|Hk].
  - pose proof (pow2_le _ _ Hk). cbn in *. lia.
  - pose proof (pow2_le 3 ke ltac:(lia)). cbn in *. lia.
Qed.

Lemma grow_B_nil : GA [] -> GB [].
Proof.
  intros HA k c M ar HM Hke Hodd Hc1 Hkc Hhi. cbn [kAfterAll2] in *.
  rewrite Nat.add_0_r in *. pose proof (pow2_pos k) as Hk. pose proof (pow2_pos M) as HPM.
  assert (Hc4 : c + 4 <= 2 * 2 ^ M) by lia.
  assert (Hmod : k mod 2 = 0 \/ k mod 2 = 1) by dlia. destruct Hmod as [Hev|Hod].
  - rewrite OkD0011_even by exact Hev. rewrite OkBrEp_nil.
    set (q := k / 2).
    replace (2 * M + 1 + 2 * (3 * q + 1) + 4) with (2 * (M + 3 * q + 3) + 1) by lia.
    replace (3 * q + 1 + 2) with (3 * q + 3) by lia.
    pose proof (pow2_le 3 (3 * q + 3) ltac:(lia)) as HP8. cbn [Nat.pow] in HP8.
    pose proof (pow2_mul_even (3 * q + 3) c ltac:(lia)) as Hev2.
    assert (HPc : 2 ^ (3 * q + 3) <= 2 ^ (3 * q + 3) * c) by nia.
    assert (HPM' : 2 ^ (M + 3 * q + 3) = 2 ^ (3 * q + 3) * 2 ^ M)
      by (rewrite <- pow2_split; f_equal; lia).
    assert (Hmul : 2 ^ (3 * q + 3) * (c + 4) <= 2 ^ (3 * q + 3) * (2 * 2 ^ M))
      by (apply Nat.mul_le_mono_l; exact Hc4).
    apply HA; cbn [kAfterAll2 dropAll2 Nat.pow]; [lia|lia|apply odd_pred; [exact Hev2|lia]|lia|].
    rewrite HPM'. nia.
  - rewrite OkD0011_odd by exact Hod.
    set (q := k / 2).
    assert (Hkq : k = 2 * q + 1) by (subst q; dlia).
    replace (2 * M + 1 + 3 * k + 5) with (2 * (M + 3 * q + 4) + 1) by lia.
    pose proof (pow2_le 4 (3 * q + 4) ltac:(lia)) as HP16. cbn [Nat.pow] in HP16.
    pose proof (pow2_mul_even (3 * q + 4) c ltac:(lia)) as Hev2.
    assert (HPc : 2 ^ (3 * q + 4) <= 2 ^ (3 * q + 4) * c) by nia.
    assert (HPM' : 2 ^ (M + 3 * q + 4) = 2 ^ (3 * q + 4) * 2 ^ M)
      by (rewrite <- pow2_split; f_equal; lia).
    assert (Hmul : 2 ^ (3 * q + 4) * (c + 4) <= 2 ^ (3 * q + 4) * (2 * 2 ^ M))
      by (apply Nat.mul_le_mono_l; exact Hc4).
    apply HA; cbn [kAfterAll2 dropAll2 Nat.pow]; [lia|lia|apply odd_succ; exact Hev2|lia|].
    rewrite HPM'. nia.
Qed.

Lemma grow_B_cons m1 sub1 :
  mergedR sub1 -> anchoredR sub1 -> all2R sub1 = true ->
  GA (pushZerosR (3 * m1 + 1) ((W01, 0) :: sub1)) -> GC sub1 ->
  GB (pushZerosR (3 * m1 + 1) ((W01, 0) :: sub1)).
Proof.
  intros Hm1 Ha1 Hall1 HA HC1 k c M ar HM Hke Hodd Hc1 Hkc Hhi.
  destruct (all2R_push3m1 m1 sub1 Hm1 Ha1 Hall1) as [_ [Hke_eq _]].
  set (sub := pushZerosR (3 * m1 + 1) ((W01, 0) :: sub1)) in *.
  set (ke1 := kAfterAll2 0 sub1) in *.
  pose proof (two_pow_ke_le_8c _ _ Hc1 Hkc) as H8c.
  rewrite Hke_eq in Hke, Hkc, Hhi, H8c.
  pose proof (pow2_pos (m1 + ke1)) as HY.
  assert (HK : 2 ^ (m1 + 1 + ke1) = 2 * 2 ^ (m1 + ke1))
    by (replace (m1 + 1 + ke1) with (S (m1 + ke1)) by lia; reflexivity).
  pose proof (pow2_pos M) as HPM.
  assert (Hmod : k mod 2 = 0 \/ k mod 2 = 1) by dlia. destruct Hmod as [Hev|Hod].
  - rewrite OkD0011_even by exact Hev.
    assert (Hm0 : mergedR ((W01, 0) :: sub1)) by (apply mergedR_cons_fixed; [discriminate|assumption]).
    assert (Ha0 : anchoredR ((W01, 0) :: sub1)) by (apply ancR_nz; [discriminate|assumption]).
    assert (Hne0 : (W01, 0) :: sub1 <> []) by discriminate.
    assert (Hp : peelZeroR sub = (0, pushZerosR (3 * m1) ((W01, 0) :: sub1)))
      by (unfold sub; rewrite Nat.add_1_r; apply peelZeroR_pushZerosR_succ; assumption).
    destruct sub as [|g gs] eqn:Eg.
    { exfalso. eapply pushZerosR_ne_nil; [exact Hne0|exact Eg]. }
    rewrite OkBrEp_peel0 by (rewrite Hp; reflexivity). rewrite Hp. cbn [snd].
    set (q := k / 2).
    replace (2 * M + 1 + 2 * (3 * q + 1) + 4) with (2 * (M + 3 * q + 3) + 1) by lia.
    replace (3 * q + 1 + 2) with (3 * q + 3) by lia.
    pose proof (pow2_le 3 (3 * q + 3) ltac:(lia)) as HP8. cbn [Nat.pow] in HP8.
    pose proof (pow2_mul_even (3 * q + 3) c ltac:(lia)) as Hev2.
    assert (HPc : 8 * c <= 2 ^ (3 * q + 3) * c) by nia.
    assert (HPY : 2 ^ (m1 + ke1) <= 2 ^ (3 * q + 3) * 2 ^ (m1 + ke1)) by nia.
    assert (HPM' : 2 ^ (M + 3 * q + 3) = 2 ^ (3 * q + 3) * 2 ^ M)
      by (rewrite <- pow2_split; f_equal; lia).
    assert (Hkk : 2 ^ (m1 + 1 + ke1) <= 2 ^ (k + (m1 + 1 + ke1))) by (apply pow2_le; lia).
    assert (Hc8 : c + 8 * 2 ^ (m1 + ke1) <= 2 * 2 ^ M) by lia.
    assert (Hmul : 2 ^ (3 * q + 3) * (c + 8 * 2 ^ (m1 + ke1)) <= 2 ^ (3 * q + 3) * (2 * 2 ^ M))
      by (apply Nat.mul_le_mono_l; exact Hc8).
    apply HC1; fold ke1; [lia|lia|apply odd_pred; [exact Hev2|lia]|lia|].
    rewrite HPM'. nia.
  - rewrite OkD0011_odd by exact Hod.
    set (q := k / 2).
    assert (Hkq : k = 2 * q + 1) by (subst q; dlia).
    replace (2 * M + 1 + 3 * k + 5) with (2 * (M + 3 * q + 4) + 1) by lia.
    pose proof (pow2_le 4 (3 * q + 4) ltac:(lia)) as HP16. cbn [Nat.pow] in HP16.
    pose proof (pow2_mul_even (3 * q + 4) c ltac:(lia)) as Hev2.
    assert (HPc : 16 * c <= 2 ^ (3 * q + 4) * c) by nia.
    assert (HPK : 2 ^ (m1 + 1 + ke1) <= 2 ^ (3 * q + 4) * 2 ^ (m1 + 1 + ke1)) by nia.
    assert (HPM' : 2 ^ (M + 3 * q + 4) = 2 ^ (3 * q + 4) * 2 ^ M)
      by (rewrite <- pow2_split; f_equal; lia).
    assert (Hkk : 2 ^ (1 + (m1 + 1 + ke1)) <= 2 ^ (k + (m1 + 1 + ke1))) by (apply pow2_le; lia).
    change (2 ^ (1 + (m1 + 1 + ke1))) with (2 * 2 ^ (m1 + 1 + ke1)) in Hkk.
    assert (Hc8 : c + 8 * 2 ^ (m1 + 1 + ke1) <= 2 * 2 ^ M) by lia.
    assert (Hmul : 2 ^ (3 * q + 4) * (c + 8 * 2 ^ (m1 + 1 + ke1)) <= 2 ^ (3 * q + 4) * (2 * 2 ^ M))
      by (apply Nat.mul_le_mono_l; exact Hc8).
    apply HA; rewrite ?Hke_eq; [lia|lia|apply odd_succ; exact Hev2|lia|].
    rewrite HPM'. nia.
Qed.

Lemma odd_sub3 x y : x mod 2 = 0 -> 8 * y <= x + 2 -> (x + 3 - 8 * y) mod 2 = 1.
Proof. intros. dlia. Qed.

Lemma rMeasure_pushZerosR_lt a d X :
  mergedR X -> anchoredR X -> X <> [] ->
  rMeasure (pushZerosR a X) < rMeasure (pushZerosR (S a + d) X).
Proof.
  intros Hm Ha Hne. induction d as [|d IH].
  - rewrite Nat.add_0_r.
    pose proof (rMeasure_peelZeroR_lt (pushZerosR (S a) X) (pushZerosR_ne_nil _ _ Hne)) as H.
    rewrite (peelZeroR_pushZerosR_succ a X Hm Ha Hne) in H. exact H.
  - replace (S a + S d) with (S (S a + d)) by lia.
    pose proof (rMeasure_peelZeroR_lt (pushZerosR (S (S a + d)) X) (pushZerosR_ne_nil _ _ Hne)) as H.
    rewrite (peelZeroR_pushZerosR_succ _ X Hm Ha Hne) in H. cbn [snd] in H. lia.
Qed.

Definition IHG R0 := forall R, rMeasure R < rMeasure R0 ->
  mergedR R -> anchoredR R -> all2R R = true -> GA R /\ GB R.

Lemma drop_bound2 R : all2R R = true -> dropAll2 0 R + 2 <= 2 * 2 ^ kAfterAll2 0 R.
Proof. intro H. pose proof (dropAll2_lt_bound R H). destruct R; lia. Qed.

Lemma grow_Fr m2 sub2 m c M ar :
  mergedR sub2 -> anchoredR sub2 -> all2R sub2 = true ->
  IHG (pushZerosR (3 * m2 + 1) ((W01, 0) :: sub2)) ->
  3 <= M -> m + 1 + (m2 + 1 + kAfterAll2 0 sub2) + 2 <= M ->
  c mod 2 = 1 -> 4 * 2 ^ (m2 + 1 + kAfterAll2 0 sub2) <= c ->
  c + 4 * 2 ^ (m2 + 1 + kAfterAll2 0 sub2) + 8 <= 2 * 2 ^ M ->
  OkFr m c (2 * M + 1) (pushZerosR (3 * m2 + 1) ((W01, 0) :: sub2)) ar.
Proof.
  intros Hm2 Ha2 Hall2 IH HM Hke Hodd Hlo Hhi.
  set (ke2 := kAfterAll2 0 sub2) in *.
  assert (Hm0 : mergedR ((W01, 0) :: sub2)) by (apply mergedR_cons_fixed; [discriminate|assumption]).
  assert (Ha0 : anchoredR ((W01, 0) :: sub2)) by (apply ancR_nz; [discriminate|assumption]).
  assert (Hne0 : (W01, 0) :: sub2 <> []) by discriminate.
  set (X := (W01, 0) :: sub2) in *.
  assert (Hp1 : peelZeroR (pushZerosR (3 * m2 + 1) X) = (0, pushZerosR (3 * m2) X))
    by (rewrite Nat.add_1_r; apply peelZeroR_pushZerosR_succ; assumption).
  assert (HmX : rMeasure sub2 < rMeasure X) by (unfold X; cbn [rMeasure rWeight]; lia).
  pose proof (rMeasure_pushZerosR_lt 0 (3 * m2) X Hm0 Ha0 Hne0) as HmP.
  rewrite pushZerosR_zero in HmP. replace (S 0 + 3 * m2) with (3 * m2 + 1) in HmP by lia.
  pose proof (pow2_pos M) as HPM. pose proof (pow2_pos ke2) as HP2.
  assert (Hc1 : 1 <= c) by (pose proof (pow2_pos (m2 + 1 + ke2)); lia).
  pose proof (drop_bound2 sub2 Hall2) as Hdr2. fold ke2 in Hdr2.
  destruct (pushZerosR (3 * m2 + 1) X) as [|g gs] eqn:Eg.
  { exfalso. eapply pushZerosR_ne_nil; [exact Hne0|exact Eg]. }
  assert (Hmod : m mod 2 = 0 \/ m mod 2 = 1) by dlia.
  destruct m2 as [|m2'].
  - (* first two peels give 0 then 1 *)
    assert (Hp2 : peelZeroR (pushZerosR (3 * 0) X) = (1, sub2)) by reflexivity.
    replace (0 + 1 + ke2) with (S ke2) in * by lia.
    change (2 ^ S ke2) with (2 * 2 ^ ke2) in *.
    destruct Hmod as [Hev|Hod].
    + rewrite OkFr_01_even by (rewrite ?Hp1; cbn [snd]; rewrite ?Hp2; reflexivity || lia || assumption).
      rewrite Hp1. cbn [snd]. rewrite Hp2. cbn [snd].
      set (j := 3 * (m / 2) + 1).
      pose proof (pow2_le 2 (j + 1) ltac:(lia)) as HP4. cbn [Nat.pow] in HP4.
      assert (HPc : 4 * c <= 2 ^ (j + 1) * c) by nia.
      destruct (okErEp_drain_to_d0011 sub2 0 j c M ar Hm2 Ha2 Hall2) as
        (k_end & R_end & Hme & Hae & Halle & Hmeas & Hkk & Hiff); fold ke2; [lia|lia|].
      rewrite Hiff.
      destruct (IH R_end ltac:(lia) Hme Hae Halle) as [_ HB].
      set (ker := kAfterAll2 0 R_end) in *.
      pose proof (pow2_le (k_end + ker) ke2 Hkk) as Hk1.
      pose proof (pow2_le k_end ke2 ltac:(lia)) as Hk2.
      pose proof (pow2_le ker ke2 ltac:(lia)) as Hk3.
      pose proof (pow2_mul_even (j + 1) c ltac:(lia)) as Hev2.
      assert (HPM' : 2 ^ (M + j + 1) = 2 ^ (j + 1) * 2 ^ M)
        by (rewrite <- pow2_split; f_equal; lia).
      assert (Hmul : 2 ^ (j + 1) * (c + 8 * 2 ^ ke2 + 8) <= 2 ^ (j + 1) * (2 * 2 ^ M))
        by (apply Nat.mul_le_mono_l; lia).
      assert (HPY : 2 ^ ke2 <= 2 ^ (j + 1) * 2 ^ ke2) by nia.
      apply HB; fold ker.
      * lia.
      * lia.
      * apply odd_sub3; [exact Hev2|lia].
      * lia.
      * lia.
      * rewrite HPM'. nia.
    + rewrite OkFr_01_odd by (rewrite ?Hp1; cbn [snd]; rewrite ?Hp2; reflexivity || lia || assumption).
      rewrite Hp1. cbn [snd]. rewrite Hp2. cbn [snd].
      set (q := 3 * (m / 2) + 4).
      assert (Hmq : m = 2 * (m / 2) + 1) by dlia.
      replace (2 * M + 1 + 3 * m + 5) with (2 * (M + q) + 1) by (subst q; lia).
      pose proof (pow2_le 4 q ltac:(lia)) as HP16. cbn [Nat.pow] in HP16.
      assert (HPc : 16 * c <= 2 ^ q * c) by nia.
      assert (HPM' : 2 ^ (M + q) = 2 ^ q * 2 ^ M) by (rewrite Nat.add_comm; apply pow2_split).
      assert (Hmul : 2 ^ q * (c + 8 * 2 ^ ke2 + 8) <= 2 ^ q * (2 * 2 ^ M))
        by (apply Nat.mul_le_mono_l; lia).
      assert (HPY : 2 ^ ke2 <= 2 ^ q * 2 ^ ke2) by nia.
      apply okEr_all2R_shortcut; [exact Hall2|]. apply okAll2Core_iff. fold ke2.
      replace ((2 * (M + q) + 1 - 1) / 2) with (M + q) by dlia.
      split; [split|]; [lia|lia|]. rewrite HPM'. nia.
  - assert (Hp2 : peelZeroR (pushZerosR (3 * S m2') X) = (0, pushZerosR (3 * m2' + 2) X))
      by (replace (3 * S m2') with (S (3 * m2' + 2)) by lia;
          apply peelZeroR_pushZerosR_succ; assumption).
    assert (Hp3 : peelZeroR (pushZerosR (3 * m2' + 2) X) = (0, pushZerosR (3 * m2' + 1) X))
      by (replace (3 * m2' + 2) with (S (3 * m2' + 1)) by lia;
          apply peelZeroR_pushZerosR_succ; assumption).
    destruct (all2R_push3m1 m2' sub2 Hm2 Ha2 Hall2) as [Halls [Hkes _]].
    fold X in Halls, Hkes. fold ke2 in Hkes.
    set (Rs := pushZerosR (3 * m2' + 1) X) in *.
    assert (HmRs : rMeasure Rs < rMeasure (g :: gs)).
    { rewrite <- Eg. unfold Rs. replace (3 * S m2' + 1) with (S (3 * m2' + 1) + 2) by lia.
      apply rMeasure_pushZerosR_lt; assumption. }
    assert (HmRs' : mergedR Rs) by (apply mrgR_pushZerosR; assumption).
    assert (HaRs : anchoredR Rs) by (apply ancR_pushZerosR; assumption).
    destruct (IH Rs HmRs HmRs' HaRs Halls) as [HAs _].
    pose proof (drop_bound2 Rs Halls) as Hdrs. rewrite Hkes in Hdrs.
    replace (S m2' + 1 + ke2) with (S (m2' + 1 + ke2)) in * by lia.
    change (2 ^ S (m2' + 1 + ke2)) with (2 * 2 ^ (m2' + 1 + ke2)) in *.
    rewrite OkFr_00 by (rewrite ?Hp1; cbn [snd]; rewrite ?Hp2; reflexivity || lia).
    rewrite Hp1. cbn [snd]. rewrite Hp2. cbn [snd].
    destruct (pushZerosR (3 * m2' + 2) X) as [|g2 gs2] eqn:Eg2.
    { exfalso. eapply pushZerosR_ne_nil; [exact Hne0|exact Eg2]. }
    destruct Hmod as [Hev|Hod].
    + rewrite OkD0011_even by exact Hev.
      rewrite OkBrEp_peel0 by (rewrite Hp3; reflexivity). rewrite Hp3. cbn [snd].
      set (j := 3 * (m / 2) + 1).
      replace (2 * M + 1 + 2 * j + 4) with (2 * (M + (j + 2)) + 1) by lia.
      pose proof (pow2_le 3 (j + 2) ltac:(lia)) as HP8. cbn [Nat.pow] in HP8.
      assert (HPc : 8 * c <= 2 ^ (j + 2) * c) by nia.
      pose proof (pow2_mul_even (j + 2) c ltac:(lia)) as Hev2.
      assert (HPM' : 2 ^ (M + (j + 2)) = 2 ^ (j + 2) * 2 ^ M) by (rewrite Nat.add_comm; apply pow2_split).
      set (Ys := 2 ^ (m2' + 1 + ke2)) in *.
      assert (Hmul : 2 ^ (j + 2) * (c + 8 * Ys + 8) <= 2 ^ (j + 2) * (2 * 2 ^ M))
        by (apply Nat.mul_le_mono_l; lia).
      assert (HPY : Ys <= 2 ^ (j + 2) * Ys) by nia.
      apply HAs; rewrite ?Hkes; fold Ys.
      * lia.
      * lia.
      * apply odd_pred; [exact Hev2|lia].
      * lia.
      * rewrite HPM'. nia.
    + rewrite OkD0011_odd by exact Hod.
      set (q := 3 * (m / 2) + 4).
      assert (Hmq : m = 2 * (m / 2) + 1) by dlia.
      replace (2 * M + 1 + 3 * m + 5) with (2 * (M + q) + 1) by (subst q; lia).
      pose proof (pow2_le 4 q ltac:(lia)) as HP16. cbn [Nat.pow] in HP16.
      assert (HPc : 16 * c <= 2 ^ q * c) by nia.
      rewrite OkBrNormal_peel0 by (rewrite ?Hp3; reflexivity || lia). rewrite Hp3. cbn [snd].
      assert (HPM' : 2 ^ (M + q) = 2 ^ q * 2 ^ M) by (rewrite Nat.add_comm; apply pow2_split).
      set (Ys := 2 ^ (m2' + 1 + ke2)) in *.
      assert (Hmul : 2 ^ q * (c + 8 * Ys + 8) <= 2 ^ q * (2 * 2 ^ M))
        by (apply Nat.mul_le_mono_l; lia).
      assert (HPY : Ys <= 2 ^ q * Ys) by nia.
      apply okEr_all2R_shortcut; [exact Halls|]. apply okAll2Core_iff. rewrite ?Hkes. fold Ys.
      replace ((2 * (M + q) + 1 - 1) / 2) with (M + q) by dlia.
      split; [split|]; [lia|lia|]. rewrite HPM'. nia.
Qed.

Lemma grow_A_cons m sub1 :
  mergedR sub1 -> anchoredR sub1 -> all2R sub1 = true -> IHG sub1 ->
  GA (pushZerosR (3 * m + 1) ((W01, 0) :: sub1)).
Proof.
  intros Hm1 Ha1 Hall1 IH c M ar HM Hke Hodd Hlo Hhi.
  destruct (all2R_push3m1 m sub1 Hm1 Ha1 Hall1) as [_ [Hke_eq Hdr_eq]].
  rewrite Hke_eq in Hke, Hlo, Hhi. rewrite Hdr_eq in Hhi.
  set (ke1 := kAfterAll2 0 sub1) in *. set (dr1 := dropAll2 0 sub1) in *.
  pose proof (pow2_pos m) as HA. pose proof (pow2_pos ke1) as HB. pose proof (pow2_pos M) as HPM.
  assert (HK : 2 ^ (m + 1 + ke1) = 2 * (2 ^ m * 2 ^ ke1))
    by (rewrite !pow2_split; cbn [Nat.pow]; lia).
  rewrite pow2_add_1 in Hhi. rewrite HK in Hlo, Hhi.
  assert (HAB1 : 2 ^ m <= 2 ^ m * 2 ^ ke1) by nia.
  assert (HAB2 : 2 ^ ke1 <= 2 ^ m * 2 ^ ke1) by nia.
  assert (Hm0 : mergedR ((W01, 0) :: sub1)) by (apply mergedR_cons_fixed; [discriminate|assumption]).
  assert (Ha0 : anchoredR ((W01, 0) :: sub1)) by (apply ancR_nz; [discriminate|assumption]).
  assert (Hne0 : (W01, 0) :: sub1 <> []) by discriminate.
  set (X := (W01, 0) :: sub1) in *.
  assert (Hp : peelZeroR (pushZerosR (3 * m + 1) X) = (0, pushZerosR (3 * m) X))
    by (rewrite Nat.add_1_r; apply peelZeroR_pushZerosR_succ; assumption).
  destruct (pushZerosR (3 * m + 1) X) as [|g gs] eqn:Eg.
  { exfalso. eapply pushZerosR_ne_nil; [exact Hne0|exact Eg]. }
  rewrite OkBrNormal_peel0 by (rewrite ?Hp; reflexivity || lia). rewrite Hp. cbn [snd].
  rewrite okEr_drain_3k.
  2: exact Hm0. 2: exact Ha0. 2: exact Hne0.
  2: intro n; apply all2R_3k_w01; assumption.
  2: intros d' r' H; discriminate H.
  all: cbn [Nat.pow]; try lia; try dlia.
  replace (c - 2 - 4 * 1 * (2 ^ m - 1)) with (c + 2 - 4 * 2 ^ m) by lia.
  rewrite Nat.add_0_l. unfold X. rewrite OkEr_W01 by lia.
  assert (Hcase : sub1 = [] \/ sub1 <> []) by (destruct sub1; [left|right]; congruence).
  destruct Hcase as [Es|Hne1].
  - subst sub1. rewrite OkFr_nil by lia.
    assert (HGB : GB []) by (apply grow_B_nil, grow_nil_A).
    unfold ke1, dr1 in *. cbn [kAfterAll2 dropAll2 Nat.pow] in *.
    apply HGB; cbn [kAfterAll2]; rewrite ?Nat.add_0_r; cbn [Nat.pow]; [lia|lia|dlia|lia|lia|lia].
  - assert (Hdr1 : dr1 + 4 <= 2 * 2 ^ ke1)
      by (unfold dr1, ke1; pose proof (dropAll2_lt_bound sub1 Hall1); destruct sub1; [congruence|lia]).
    assert (Hmul : 2 ^ m * (dr1 + 4) <= 2 ^ m * (2 * 2 ^ ke1)) by (apply Nat.mul_le_mono_l; lia).
    destruct (all2R_decomp sub1 Hm1 Ha1 Hall1 Hne1) as (m2 & sub2 & Hm2 & Ha2 & Hall2 & _ & Hs1).
    destruct (all2R_push3m1 m2 sub2 Hm2 Ha2 Hall2) as [_ [Hke1_eq _]].
    rewrite <- Hs1 in Hke1_eq. fold ke1 in Hke1_eq.
    rewrite Hs1 in IH |- *.
    apply grow_Fr; try assumption; try rewrite <- Hke1_eq; [lia|dlia|lia|lia].
Qed.

Lemma grow_AB N : forall sub, rMeasure sub <= N ->
  mergedR sub -> anchoredR sub -> all2R sub = true -> GA sub /\ GB sub.
Proof.
  induction N as [|N IHN]; intros sub HN Hm Ha Hall.
  - destruct sub as [|[[| | | |] d] r]; cbn [rMeasure rWeight] in HN; try lia.
    split; [apply grow_nil_A | apply grow_B_nil, grow_nil_A].
  - assert (Hcase : sub = [] \/ sub <> []) by (destruct sub; [left|right]; congruence).
    destruct Hcase as [->|Hne].
    { split; [apply grow_nil_A | apply grow_B_nil, grow_nil_A]. }
    destruct (all2R_decomp sub Hm Ha Hall Hne) as (m & sub1 & Hm1 & Ha1 & Hall1 & Hmeas & ->).
    assert (IH : IHG sub1) by (intros R HR HmR HaR HallR; apply IHN; [lia|assumption..]).
    destruct (IHN sub1 ltac:(lia) Hm1 Ha1 Hall1) as [HA1 HB1].
    assert (HA : GA (pushZerosR (3 * m + 1) ((W01, 0) :: sub1))) by (apply grow_A_cons; assumption).
    split; [exact HA|].
    apply grow_B_cons; try assumption. apply grow_C_of_AB; assumption.
Qed.

(** [all2R_grow_ok]: the three closure facts, for any [ar] (Lean states them for [false]). *)
Lemma all2R_grow_ok sub :
  mergedR sub -> anchoredR sub -> all2R sub = true -> GA sub /\ GB sub /\ GC sub.
Proof.
  intros Hm Ha Hall. destruct (grow_AB (rMeasure sub) sub (le_n _) Hm Ha Hall) as [HA HB].
  repeat split; try assumption. apply grow_C_of_AB; assumption.
Qed.

(** ** Unfoldings for the hit / descent / bounce lemmas *)

Lemma okClXs_cons_eq n c b g gs ar :
  okClXs (S n) c b (g :: gs) ar =
  if negb (fst (peelZeroR (g :: gs)) =? 0) then false
  else if c =? 1 then okEr n 0 (2 ^ ((b - 3) / 2 + 1) - 1) b (g :: gs) ar
  else if c =? 3 then okBrNormal n (2 ^ ((b - 5) / 2 + 3) - 1) (b + 2) (snd (peelZeroR (g :: gs))) ar
  else if 5 <=? c then okEr n 0 (c - 4) b (snd (peelZeroR (g :: gs))) ar
  else false.
Proof. reflexivity. Qed.

Lemma OkClXs_c1 b g gs ar :
  fst (peelZeroR (g :: gs)) = 0 ->
  (OkClXs 1 b (g :: gs) ar <-> OkEr 0 (2 ^ ((b - 3) / 2 + 1) - 1) b (g :: gs) ar).
Proof.
  intro Hp. assert (Hp' : (fst (peelZeroR (g :: gs)) =? 0) = true) by (rewrite Hp; reflexivity).
  assert (E1 : (1 =? 1) = true) by reflexivity.
  clear Hp. ok_step_iff okClXs_cons_eq.
Qed.

Lemma OkClXs_c3 b g gs ar :
  fst (peelZeroR (g :: gs)) = 0 ->
  (OkClXs 3 b (g :: gs) ar <->
   OkBrNormal (2 ^ ((b - 5) / 2 + 3) - 1) (b + 2) (snd (peelZeroR (g :: gs))) ar).
Proof.
  intro Hp. assert (Hp' : (fst (peelZeroR (g :: gs)) =? 0) = true) by (rewrite Hp; reflexivity).
  assert (E1 : (3 =? 1) = false) by reflexivity. assert (E3 : (3 =? 3) = true) by reflexivity.
  clear Hp. ok_step_iff okClXs_cons_eq.
Qed.

Lemma OkClXs_c5 c b g gs ar :
  5 <= c -> fst (peelZeroR (g :: gs)) = 0 ->
  (OkClXs c b (g :: gs) ar <-> OkEr 0 (c - 4) b (snd (peelZeroR (g :: gs))) ar).
Proof.
  intros Hc Hp. assert (Hp' : (fst (peelZeroR (g :: gs)) =? 0) = true) by (rewrite Hp; reflexivity).
  assert (E1 : (c =? 1) = false) by (apply Nat.eqb_neq; lia).
  assert (E3 : (c =? 3) = false) by (apply Nat.eqb_neq; lia).
  assert (E5 : (5 <=? c) = true) by (apply Nat.leb_le; lia).
  clear Hp Hc. ok_step_iff okClXs_cons_eq.
Qed.

Lemma OkClXs_mono c b R : OkClXs c b R false -> OkClXs c b R true.
Proof. intros [n H]. exists n. apply okClXs_mono. exact H. Qed.

Lemma OkEr_D011 k c b d rest ar : OkEr k c b ((D011, d) :: rest) ar.
Proof. exists 1. reflexivity. Qed.

Lemma OkEr_z00_noshort k c b d0 g gs ar :
  all2R ((Z00, d0) :: g :: gs) && (dropAll2 k ((Z00, d0) :: g :: gs) <? c) = false ->
  ((c = 1 \/ c = 3) ->
   (fst (peelZeroR (g :: gs)) = 0 ->
    (OkEr k c b ((Z00, d0) :: g :: gs) true <->
     OkClXs c b (pushZerosR (3 * k + 2) ((W01, 0) :: snd (peelZeroR (g :: gs)))) false)) /\
   (fst (peelZeroR (g :: gs)) = 1 ->
    (OkEr k c b ((Z00, d0) :: g :: gs) true <->
     OkClXs c b (pushZerosR (3 * k + 2) ((D011, 0) :: snd (peelZeroR (g :: gs)))) false))) /\
  (5 <= c -> 2 * k + 3 <= b ->
   (fst (peelZeroR (g :: gs)) = 0 ->
    (OkEr k c b ((Z00, d0) :: g :: gs) ar <->
     OkEr 0 (c - 4) b (pushZerosR (3 * k + 1) ((W01, 0) :: snd (peelZeroR (g :: gs)))) ar)) /\
   (fst (peelZeroR (g :: gs)) = 1 ->
    (OkEr k c b ((Z00, d0) :: g :: gs) ar <->
     OkEr 0 (c - 4) b (pushZerosR (3 * k + 1) ((D011, 0) :: snd (peelZeroR (g :: gs)))) ar))).
Proof.
  intros Hall. split.
  - intro H13.
    assert (E13 : (c =? 1) || (c =? 3) = true).
    { apply orb_true_iff. destruct H13; [left|right]; apply Nat.eqb_eq; lia. }
    split; intro Hp; unfold OkEr, OkClXs; split; intros [n H].
    all: try (destruct n; [discriminate|]; rewrite okEr_Z00_eq, Hall, E13, Hp in H;
              cbn [andb negb] in H; exists n; exact H).
    all: exists (S n); rewrite okEr_Z00_eq, Hall, E13, Hp; exact H.
  - intros Hc Hb.
    assert (E13 : (c =? 1) || (c =? 3) = false).
    { apply orb_false_iff. split; apply Nat.eqb_neq; lia. }
    assert (E5 : (5 <=? c) && (2 * k + 3 <=? b) = true).
    { apply andb_true_iff. split; apply Nat.leb_le; lia. }
    split; intro Hp; unfold OkEr; split; intros [n H].
    all: try (destruct n; [discriminate|]; rewrite okEr_Z00_eq, Hall, E13, E5, Hp in H;
              cbn [andb negb] in H; exists n; exact H).
    all: exists (S n); rewrite okEr_Z00_eq, Hall, E13, E5, Hp; exact H.
Qed.

Lemma OkD0011_mono k c b R : OkD0011 k c b R false -> OkD0011 k c b R true.
Proof. intros [n H]. exists n. apply okD0011_mono. exact H. Qed.

Lemma OkBrNormal_mono c b R : OkBrNormal c b R false -> OkBrNormal c b R true.
Proof. intros [n H]. exists n. apply okBrNormal_mono. exact H. Qed.

Lemma pow2_even M : 1 <= M -> 2 ^ M mod 2 = 0.
Proof. intro H. pose proof (pow2_mul_even M 1 H) as E. rewrite Nat.mul_1_r in E. exact E. Qed.

(** [all2R_hit_ok] (for any [ar]; Lean states it for [false]). *)
Lemma all2R_hit_ok d0 rest k c M ar :
  mergedR ((Z00, d0) :: rest) -> anchoredR ((Z00, d0) :: rest) ->
  all2R ((Z00, d0) :: rest) = true -> 3 <= M ->
  kAfterAll2 k ((Z00, d0) :: rest) + 1 <= M -> (c = 1 \/ c = 3) ->
  OkClXs c (2 * M + 1) (pushZerosR (3 * k + 2) ((W01, 0) :: snd (peelZeroR rest))) ar.
Proof.
  intros Hm Ha Hall HM Hke H13.
  pose proof (all2R_z00_peel_props d0 rest k Hm Ha Hall) as P. cbv zeta in P.
  destruct P as (Hne & Hp0 & HmRs & HaRs & HallRs & Hke1 & Hallaf & Hkeaf & _).
  set (Rs1 := snd (peelZeroR rest)) in *.
  destruct (all2R_push3m1 k Rs1 HmRs HaRs HallRs) as [_ [Hsplit _]].
  rewrite <- Hkeaf, Hsplit in Hke.
  set (ke1 := kAfterAll2 0 Rs1) in *.
  assert (Hm0 : mergedR ((W01, 0) :: Rs1)) by (apply mergedR_cons_fixed; [discriminate|assumption]).
  assert (Ha0 : anchoredR ((W01, 0) :: Rs1)) by (apply ancR_nz; [discriminate|assumption]).
  assert (Hne0 : (W01, 0) :: Rs1 <> []) by discriminate.
  set (X := (W01, 0) :: Rs1) in *.
  assert (Hpcl : peelZeroR (pushZerosR (3 * k + 2) X) = (0, pushZerosR (3 * k + 1) X))
    by (replace (3 * k + 2) with (S (3 * k + 1)) by lia;
        apply peelZeroR_pushZerosR_succ; assumption).
  pose proof (pow2_pos k) as HA. pose proof (pow2_le 1 ke1 Hke1) as HB. cbn [Nat.pow] in HB.
  pose proof (pow2_le (2 + k + ke1) M ltac:(lia)) as HM4.
  rewrite !pow2_split in HM4. cbn [Nat.pow] in HM4.
  assert (HAB1 : 2 ^ k <= 2 ^ k * 2 ^ ke1) by nia.
  assert (HAB2 : 2 * 2 ^ k + 2 ^ ke1 <= 2 ^ k * 2 ^ ke1 + 2) by nia.
  pose proof (pow2_even M ltac:(lia)) as HevM.
  destruct (pushZerosR (3 * k + 2) X) as [|g gs] eqn:Eg.
  { exfalso. eapply pushZerosR_ne_nil; [exact Hne0|exact Eg]. }
  destruct H13 as [->| ->].
  - rewrite OkClXs_c1 by (rewrite Hpcl; reflexivity).
    replace ((2 * M + 1 - 3) / 2 + 1) with M by dlia.
    rewrite <- Eg. unfold X.
    rewrite okEr_3k2_w01_to_d0011 by (assumption || lia || (apply odd_pred; [exact HevM|lia])).
    destruct (all2R_grow_ok Rs1 HmRs HaRs HallRs) as (_ & HGB & _).
    pose proof (pow2_split k ke1) as Hkk.
    apply HGB; fold ke1; rewrite ?Hkk.
    + lia.
    + lia.
    + replace (2 ^ M - 1 + 4 - 8 * 2 ^ k) with (2 ^ M + 3 - 8 * 2 ^ k) by lia.
      apply odd_sub3; [exact HevM|lia].
    + lia.
    + lia.
    + lia.
  - rewrite OkClXs_c3 by (rewrite Hpcl; reflexivity). rewrite Hpcl. cbn [snd].
    replace ((2 * M + 1 - 5) / 2 + 3) with (M + 1) by dlia.
    replace (2 * M + 1 + 2) with (2 * (M + 1) + 1) by lia.
    destruct (all2R_grow_ok _ (mrgR_pushZerosR (3 * k + 1) _ Hm0)
      (ancR_pushZerosR (3 * k + 1) _ Hne0 Ha0) Hallaf) as (HGA & _ & _).
    unfold X in Hsplit. fold Rs1 in Hsplit.
    assert (Hke_af : kAfterAll2 0 (pushZerosR (3 * k + 1) X) = k + 1 + ke1) by exact Hsplit.
    assert (HK : 2 ^ (k + 1 + ke1) = 2 * (2 ^ k * 2 ^ ke1))
      by (rewrite !pow2_split; cbn [Nat.pow]; lia).
    pose proof (pow2_even (M + 1) ltac:(lia)) as HevM1.
    rewrite pow2_add_1 in *.
    apply HGA; rewrite ?Hke_af, ?HK, ?pow2_add_1.
    + lia.
    + lia.
    + apply odd_pred; [rewrite ?pow2_add_1; exact HevM1|rewrite ?pow2_add_1; lia].
    + lia.
    + lia.
Qed.

(** [all2R_descent_ok]. *)
Lemma all2R_descent_ok c : forall R k M,
  mergedR R -> anchoredR R -> all2R R = true -> 3 <= M ->
  kAfterAll2 k R + 1 <= M -> c mod 2 = 1 -> 1 <= c -> c <= dropAll2 k R ->
  OkEr k c (2 * M + 1) R true.
Proof.
  induction c as [c IHc] using (well_founded_induction Wf_nat.lt_wf).
  intro R. induction R as [|[t d0] rest IHR]; intros k M Hm Ha Hall HM Hke Hodd Hc1 Hcle.
  - cbn in Hcle. lia.
  - destruct t.
    + (* W001 *)
      rewrite OkEr_W001. cbn [all2R kAfterAll2 dropAll2] in Hall, Hke, Hcle.
      apply IHR; try assumption.
      * eapply mergedR_tail; exact Hm.
      * eapply anchoredR_tail; exact Ha.
    + (* Z00 *)
      pose proof (all2R_z00_peel_props d0 rest k Hm Ha Hall) as P. cbv zeta in P.
      destruct P as (Hne & Hp0 & HmRs & HaRs & HallRs & Hke1 & Hallaf & Hkeaf & Hdraf).
      destruct (all2R_push3m1 k _ HmRs HaRs HallRs) as [_ [Hsplit _]].
      destruct rest as [|g gs]; [congruence|].
      assert (Hguard : all2R ((Z00, d0) :: g :: gs) && (dropAll2 k ((Z00, d0) :: g :: gs) <? c) = false)
        by (rewrite Hall; cbn [andb]; apply Nat.ltb_ge; lia).
      destruct (OkEr_z00_noshort k c (2 * M + 1) d0 g gs true Hguard) as [Hhit Hdesc].
      assert (H13 : (c = 1 \/ c = 3) \/ 5 <= c) by dlia.
      destruct H13 as [H13|H5].
      * rewrite (proj1 (Hhit H13) Hp0). eapply all2R_hit_ok; eassumption.
      * rewrite (proj1 (Hdesc H5 ltac:(lia)) Hp0).
        assert (Hm0 : mergedR ((W01, 0) :: snd (peelZeroR (g :: gs))))
          by (apply mergedR_cons_fixed; [discriminate|assumption]).
        assert (Ha0 : anchoredR ((W01, 0) :: snd (peelZeroR (g :: gs))))
          by (apply ancR_nz; [discriminate|assumption]).
        apply IHc; [lia | apply mrgR_pushZerosR; assumption
          | apply ancR_pushZerosR; [discriminate|assumption] | assumption | assumption
          | lia | dlia | lia | lia].
    + (* W01 *) discriminate Hall.
    + (* D011 *) discriminate Hall.
    + (* D0011 *) discriminate Hall.
Qed.

Lemma empty_R_bounce k c b :
  b mod 2 = 1 -> 7 <= b -> c mod 2 = 1 -> 1 <= c ->
  okAll2Core k c b [] = true ->
  exists n', okClXs n' c b (pushZerosR (3 * k + 2) [(W01, 0)]) true = true.
Proof.
  intros Hbo Hb7 Hco Hc1 Hok. fold (OkClXs c b (pushZerosR (3 * k + 2) [(W01, 0)]) true).
  set (M := (b - 1) / 2).
  assert (Hb : b = 2 * M + 1) by (subst M; dlia).
  assert (HM : 3 <= M) by lia.
  apply okAll2Core_iff in Hok. cbn [kAfterAll2 dropAll2] in Hok.
  fold M in Hok. destruct Hok as [[Hkb _] Hhi].
  pose proof (pow2_pos k) as HA. pose proof (pow2_pos M) as HPM.
  assert (Hk2 : k + 2 <= M).
  { destruct (Nat.le_gt_cases M (k + 1)) as [HMk|]; [|lia].
    pose proof (pow2_le M (k + 1) HMk) as H. rewrite pow2_add_1 in H. lia. }
  pose proof (pow2_le (2 + k) M ltac:(lia)) as HM4. rewrite pow2_split in HM4. cbn [Nat.pow] in HM4.
  pose proof (pow2_even M ltac:(lia)) as HevM.
  assert (HX : mergedR [(W01, 0)] /\ anchoredR [(W01, 0)] /\ [(W01, 0)] <> [])
    by (cbn; intuition discriminate).
  destruct HX as (Hm0 & Ha0 & Hne0).
  set (X := [(W01, 0)]) in *.
  assert (Hpcl : peelZeroR (pushZerosR (3 * k + 2) X) = (0, pushZerosR (3 * k + 1) X))
    by (replace (3 * k + 2) with (S (3 * k + 1)) by lia;
        apply peelZeroR_pushZerosR_succ; assumption).
  destruct (all2R_push3m1 k [] I I eq_refl) as (HallRp & HkeRp & HdrRp).
  fold X in HallRp, HkeRp, HdrRp. cbn [kAfterAll2 dropAll2] in HkeRp, HdrRp.
  rewrite Nat.add_0_r, Nat.mul_0_r, Nat.add_0_r in *.
  set (Rp := pushZerosR (3 * k + 1) X) in *.
  assert (HmRp : mergedR Rp) by (apply mrgR_pushZerosR; assumption).
  assert (HaRp : anchoredR Rp) by (apply ancR_pushZerosR; assumption).
  rewrite Hb.
  destruct (pushZerosR (3 * k + 2) X) as [|g gs] eqn:Eg.
  { exfalso. eapply pushZerosR_ne_nil; [exact Hne0|exact Eg]. }
  assert (H135 : c = 1 \/ c = 3 \/ 5 <= c) by dlia.
  destruct H135 as [->|[->|H5]].
  - rewrite OkClXs_c1 by (rewrite Hpcl; reflexivity).
    replace ((2 * M + 1 - 3) / 2 + 1) with M by dlia.
    rewrite <- Eg.
    destruct (Nat.eq_dec M (k + 2)) as [HMk|HMk].
    + (* boundary M = k + 2 *)
      assert (H2M : 2 ^ M = 4 * 2 ^ k)
        by (rewrite HMk, Nat.add_comm, pow2_split; reflexivity).
      assert (HZ : mergedR ((Z00, 0) :: X) /\ anchoredR ((Z00, 0) :: X))
        by (cbn; intuition discriminate).
      destruct HZ as [HmZ HaZ].
      replace (3 * k + 2) with (S (S (3 * k))) by lia. rewrite pushZerosR_shift2.
      rewrite okEr_drain_3k; [| exact HmZ | exact HaZ | discriminate
        | intro n; apply all2R_3k_z00_w01; exact I | intros d' r' E; discriminate
        | rewrite Nat.pow_0_r; lia | apply odd_pred; [exact HevM|lia] | lia].
      rewrite Nat.pow_0_r, Nat.add_0_l.
      replace (2 ^ M - 1 - 4 * 1 * (2 ^ k - 1)) with 3 by lia.
      unfold X. destruct (OkEr_z00_noshort k 3 (2 * M + 1) 0 (W01, 0) [] true eq_refl) as [Hhit _].
      rewrite (proj2 (Hhit ltac:(right; reflexivity)) eq_refl). cbn [snd peelZeroR].
      assert (HD : mergedR [(D011, 0)] /\ anchoredR [(D011, 0)] /\ [(D011, 0)] <> [])
        by (cbn; intuition discriminate).
      destruct HD as (HmD & HaD & HneD).
      assert (Hpd1 : peelZeroR (pushZerosR (3 * k + 2) [(D011, 0)]) =
                     (0, pushZerosR (3 * k + 1) [(D011, 0)]))
        by (replace (3 * k + 2) with (S (3 * k + 1)) by lia;
            apply peelZeroR_pushZerosR_succ; assumption).
      assert (Hpd2 : peelZeroR (pushZerosR (3 * k + 1) [(D011, 0)]) =
                     (0, pushZerosR (3 * k) [(D011, 0)]))
        by (rewrite Nat.add_1_r; apply peelZeroR_pushZerosR_succ; assumption).
      destruct (pushZerosR (3 * k + 2) [(D011, 0)]) as [|g1 gs1] eqn:Eg1.
      { exfalso. eapply pushZerosR_ne_nil; [exact HneD|exact Eg1]. }
      rewrite OkClXs_c3 by (rewrite Hpd1; reflexivity). rewrite Hpd1. cbn [snd].
      replace ((2 * M + 1 - 5) / 2 + 3) with (M + 1) by dlia.
      rewrite pow2_add_1.
      destruct (pushZerosR (3 * k + 1) [(D011, 0)]) as [|g2 gs2] eqn:Eg2.
      { exfalso. eapply pushZerosR_ne_nil; [exact HneD|exact Eg2]. }
      rewrite OkBrNormal_peel0 by (rewrite ?Hpd2; reflexivity || lia). rewrite Hpd2. cbn [snd].
      rewrite okEr_drain_3k; [| exact HmD | exact HaD | exact HneD
        | intro n; apply all2R_3k_d011 | intros d' r' E; discriminate
        | rewrite Nat.pow_0_r; lia | dlia | lia].
      apply OkEr_D011.
    + pose proof (pow2_le (3 + k) M ltac:(lia)) as HM8. rewrite pow2_split in HM8.
      cbn [Nat.pow] in HM8.
      unfold X. rewrite okEr_3k2_w01_to_d0011 by (exact I || lia || (apply odd_pred; [exact HevM|lia])).
      apply OkD0011_mono.
      apply (grow_B_nil grow_nil_A); cbn [kAfterAll2]; rewrite ?Nat.add_0_r; cbn [Nat.pow].
      * lia.
      * lia.
      * replace (2 ^ M - 1 + 4 - 8 * 2 ^ k) with (2 ^ M + 3 - 8 * 2 ^ k) by lia.
        apply odd_sub3; [exact HevM|lia].
      * lia.
      * lia.
      * lia.
  - rewrite OkClXs_c3 by (rewrite Hpcl; reflexivity). rewrite Hpcl. cbn [snd]. fold Rp.
    replace ((2 * M + 1 - 5) / 2 + 3) with (M + 1) by dlia.
    replace (2 * M + 1 + 2) with (2 * (M + 1) + 1) by lia.
    apply OkBrNormal_mono.
    destruct (all2R_grow_ok Rp HmRp HaRp HallRp) as (HGA & _ & _).
    pose proof (pow2_even (M + 1) ltac:(lia)) as HevM1.
    apply HGA; rewrite ?HkeRp, ?HdrRp, ?pow2_add_1.
    + lia.
    + lia.
    + apply odd_pred; [rewrite ?pow2_add_1 in HevM1; exact HevM1|lia].
    + lia.
    + lia.
  - rewrite OkClXs_c5 by (rewrite ?Hpcl; reflexivity || lia). rewrite Hpcl. cbn [snd]. fold Rp.
    destruct (Nat.lt_ge_cases (dropAll2 0 Rp) (c - 4)) as [Hlt|Hge].
    + apply okEr_all2R_shortcut; [exact HallRp|]. apply okAll2Core_iff.
      rewrite HkeRp, HdrRp in *. rewrite pow2_add_1.
      replace ((2 * M + 1 - 1) / 2) with M by dlia. lia.
    + apply all2R_descent_ok; try assumption; rewrite ?HkeRp; [lia|dlia|lia].
Qed.

Lemma z00_step_ok n k c b d0 rest :
  mergedR ((Z00, d0) :: rest) -> anchoredR ((Z00, d0) :: rest) ->
  b mod 2 = 1 -> 7 <= b -> c mod 2 = 1 -> 1 <= c ->
  okEr n k c b ((Z00, d0) :: rest) true = true ->
  rest <> [] /\
  ((fst (peelZeroR rest) = 0 /\
    exists n', okClXs n' c b (pushZerosR (3 * k + 2) ((W01, 0) :: snd (peelZeroR rest))) true = true) \/
   (fst (peelZeroR rest) = 1 /\
    exists n', okClXs n' c b (pushZerosR (3 * k + 2) ((D011, 0) :: snd (peelZeroR rest))) true = true)).
Proof.
  intros Hm Ha Hbo Hb7 Hco Hc1 Hok.
  destruct n as [|n]; [discriminate|].
  destruct rest as [|g gs]; [discriminate|].
  split; [discriminate|].
  set (M := (b - 1) / 2).
  assert (Hb : b = 2 * M + 1) by (subst M; dlia).
  assert (HM : 3 <= M) by lia.
  pose proof (mrgR_peelZeroR _ (mergedR_tail _ _ Hm)) as HmRs.
  pose proof (ancR_peelZeroR _ (anchoredR_tail _ _ Ha)) as HaRs.
  set (Rs1 := snd (peelZeroR (g :: gs))) in *.
  (* the CL-list after a peel of 0 or 1 *)
  assert (Hcl : forall t, t = W01 \/ t = D011 -> 5 <= c ->
    OkEr 0 (c - 4) b (pushZerosR (3 * k + 1) ((t, 0) :: Rs1)) true ->
    OkClXs c b (pushZerosR (3 * k + 2) ((t, 0) :: Rs1)) true).
  { intros t Ht H5 H.
    assert (Hm0 : mergedR ((t, 0) :: Rs1))
      by (apply mergedR_cons_fixed; [destruct Ht as [-> | ->]; discriminate|assumption]).
    assert (Ha0 : anchoredR ((t, 0) :: Rs1))
      by (apply ancR_nz; [destruct Ht as [-> | ->]; discriminate|assumption]).
    assert (Hne0 : (t, 0) :: Rs1 <> []) by discriminate.
    assert (Hpcl : peelZeroR (pushZerosR (3 * k + 2) ((t, 0) :: Rs1)) =
                   (0, pushZerosR (3 * k + 1) ((t, 0) :: Rs1)))
      by (replace (3 * k + 2) with (S (3 * k + 1)) by lia;
          apply peelZeroR_pushZerosR_succ; assumption).
    destruct (pushZerosR (3 * k + 2) ((t, 0) :: Rs1)) as [|g1 gs1] eqn:Eg.
    { exfalso. eapply pushZerosR_ne_nil; [exact Hne0|exact Eg]. }
    rewrite OkClXs_c5 by (rewrite ?Hpcl; reflexivity || lia). rewrite Hpcl. exact H. }
  rewrite okEr_Z00_eq in Hok.
  destruct (all2R ((Z00, d0) :: g :: gs) && (dropAll2 k ((Z00, d0) :: g :: gs) <? c)) eqn:Hg.
  - (* shortcut branch *)
    apply andb_true_iff in Hg. destruct Hg as [Hall Hlt]. apply Nat.ltb_lt in Hlt.
    apply okAll2Core_iff in Hok. destruct Hok as [[Hkb _] Hhi]. fold M in Hhi.
    pose proof (all2R_z00_peel_props d0 (g :: gs) k Hm Ha Hall) as P. cbv zeta in P.
    destruct P as (_ & Hp0 & _ & _ & _ & _ & Hallaf & Hkeaf & Hdraf).
    fold Rs1 in Hallaf, Hkeaf, Hdraf.
    left. split; [exact Hp0|]. fold (OkClXs c b (pushZerosR (3 * k + 2) ((W01, 0) :: Rs1)) true).
    assert (H135 : (c = 1 \/ c = 3) \/ 5 <= c) by dlia.
    destruct H135 as [H13|H5].
    + rewrite Hb. eapply all2R_hit_ok; try eassumption. lia.
    + apply Hcl; [left; reflexivity|exact H5|].
      apply okEr_all2R_shortcut; [exact Hallaf|]. apply okAll2Core_iff.
      rewrite Hkeaf. fold M. lia.
  - destruct ((c =? 1) || (c =? 3)) eqn:H13.
    + destruct (fst (peelZeroR (g :: gs)) =? 0) eqn:E0.
      * left. split; [apply Nat.eqb_eq; exact E0|]. exists n. apply okClXs_mono. exact Hok.
      * destruct (fst (peelZeroR (g :: gs)) =? 1) eqn:E1; [|discriminate].
        right. split; [apply Nat.eqb_eq; exact E1|]. exists n. apply okClXs_mono. exact Hok.
    + destruct ((5 <=? c) && (2 * k + 3 <=? b)) eqn:H5; [|discriminate].
      apply andb_true_iff in H5. destruct H5 as [H5 _]. apply Nat.leb_le in H5.
      destruct (fst (peelZeroR (g :: gs)) =? 0) eqn:E0.
      * left. split; [apply Nat.eqb_eq; exact E0|].
        fold (OkClXs c b (pushZerosR (3 * k + 2) ((W01, 0) :: Rs1)) true).
        apply Hcl; [left; reflexivity|exact H5|]. exists n. exact Hok.
      * destruct (fst (peelZeroR (g :: gs)) =? 1) eqn:E1; [|discriminate].
        right. split; [apply Nat.eqb_eq; exact E1|].
        fold (OkClXs c b (pushZerosR (3 * k + 2) ((D011, 0) :: Rs1)) true).
        apply Hcl; [right; reflexivity|exact H5|]. exists n. exact Hok.
Qed.

End F03R.
