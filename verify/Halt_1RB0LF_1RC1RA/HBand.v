(** Finishing a node into a lemma, the table of lemmas and the recursion over nodes. *)
From Coq Require Import ZArith Lia Uint63 List Bool PArray.
Import ListNotations.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Map Walk.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Ints HLines HCore HAbs Envelope.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Runner.
Local Open Scope Z_scope.
Local Notation phi := Uint63.to_Z.
Local Notation "x &&& y" := (if x then y else false) (at level 40, left associativity).
Local Notation "x ||| y" := (if x then true else y) (at level 50, left associativity).

(** ** Finishing: the region of a lemma, moved to reference W1, with lines that do not matter dropped *)

(** The checks that make the choice of kept lines irrelevant for soundness. *)

(** ** Soundness of finishing *)
Lemma dom_lo_sound r W1 W2 k x b S g :
  line_ok k -> line_ok x -> phi W1 <= phi r <= phi W2 -> phi W2 - phi W1 <= 4294967296 -> 1 <= g ->
  phi W1 * g <= PP * S -> PP * S <= phi W2 * g ->
  dom_lo_b r W1 W2 k x = true -> lo_l (phi W1) k b S g -> lo_l (phi r) x b S g.
Proof.
  intros [Lkt Lkv] [Lxt Lxv] Hr Hw Hg S1 S2 D Hl. unfold dom_lo_b in D. cbv zeta in D.
  destruct (fl_val (lt x) r W1 Lxt ltac:(lia) ltac:(lia)) as (F1a & F1b).
  destruct (fl_val (lt x) W2 r Lxt ltac:(lia) ltac:(lia)) as (F2a & F2b).
  destruct (fl_val (lt k) W2 W1 Lkt ltac:(lia) ltac:(lia)) as (F3a & F3b).
  apply andb_prop in D. destruct D as [D1 D2]. apply leb_true in D1, D2.
  set (f1 := ((lt x * (r - W1)) >> 30)%uint63) in *.
  set (f2 := ((lt x * (W2 - r)) >> 30)%uint63) in *.
  set (fk := ((lt k * (W2 - W1)) >> 30)%uint63) in *.
  clearbody f1 f2 fk.
  assert (A1 : phi (lv k + f1)%uint63 = phi (lv k) + phi f1) by pv.
  assert (A2 : phi (lv x + f2 + 1)%uint63 = phi (lv x) + phi f2 + 1) by pv.
  assert (A3 : phi (lv k + fk)%uint63 = phi (lv k) + phi fk) by pv.
  rewrite A1 in D1. rewrite A2, A3 in D2.
  pose proof (phi_bd63 (lt x)). pose proof (phi_bd63 (lt k)).
  unfold lo_l in *.
  apply (dom_lo (phi (lt k)) (phi (lv k) - VO) (phi W1) (phi W2) (phi (lt x)) (phi (lv x) - VO) (phi r) (phi f1) (phi f2) (phi fk) b S g); try lia.
  exact Hl.
Qed.

Lemma dom_hi_sound r W1 W2 k x b S g :
  line_ok k -> line_ok x -> phi W1 <= phi r <= phi W2 -> phi W2 - phi W1 <= 4294967296 -> 1 <= g ->
  phi W1 * g <= PP * S -> PP * S <= phi W2 * g ->
  dom_hi_b r W1 W2 k x = true -> hi_l (phi W1) k b S g -> hi_l (phi r) x b S g.
Proof.
  intros [Lkt Lkv] [Lxt Lxv] Hr Hw Hg S1 S2 D Hl. unfold dom_hi_b in D. cbv zeta in D.
  destruct (fl_val (lt x) r W1 Lxt ltac:(lia) ltac:(lia)) as (F1a & F1b).
  destruct (fl_val (lt x) W2 r Lxt ltac:(lia) ltac:(lia)) as (F2a & F2b).
  destruct (fl_val (lt k) W2 W1 Lkt ltac:(lia) ltac:(lia)) as (F3a & F3b).
  apply andb_prop in D. destruct D as [D1 D2]. apply leb_true in D1, D2.
  set (f1 := ((lt x * (r - W1)) >> 30)%uint63) in *.
  set (f2 := ((lt x * (W2 - r)) >> 30)%uint63) in *.
  set (fk := ((lt k * (W2 - W1)) >> 30)%uint63) in *.
  clearbody f1 f2 fk.
  assert (A1 : phi (lv k + f1 + 1)%uint63 = phi (lv k) + phi f1 + 1) by pv.
  assert (A2 : phi (lv k + fk + 1)%uint63 = phi (lv k) + phi fk + 1) by pv.
  assert (A3 : phi (lv x + f2)%uint63 = phi (lv x) + phi f2) by pv.
  rewrite A1 in D1. rewrite A2, A3 in D2.
  pose proof (phi_bd63 (lt x)). pose proof (phi_bd63 (lt k)).
  unfold hi_l in *.
  apply (dom_hi (phi (lt k)) (phi (lv k) - VO) (phi W1) (phi W2) (phi (lt x)) (phi (lv x) - VO) (phi r) (phi f1) (phi f2) (phi fk) b S g); try lia.
  exact Hl.
Qed.

Lemma line_okb_spec x : line_okb x = true -> line_ok x.
Proof.
  unfold line_okb, line_ok. intros H. apply andb_prop in H. destruct H as [H1 H2].
  apply leb_true in H1. apply ltb_true in H2. split; [exact H1|exact H2].
Qed.

Lemma finish_try_sound f b W W1 W2 e :
  ent_ok b -> phi W <= 1152921504606846976 -> phi (eW1 b) <= phi W1 -> phi W2 <= phi (eW2 b) -> phi W1 <= phi W <= phi W2 ->
  phi W - 1073741824 <= phi W1 -> phi W2 <= phi W + 1073741824 -> W = eW b ->
  finish_try f b W W1 W2 = Some e -> ent_ok e.
Proof.
  revert W1 W2. induction f as [|f IH]; intros W1 W2 Hb HW H1 H2 H3 H4 H5 HE H; [discriminate|].
  cbn [finish_try] in H. cbv zeta in H.
  destruct ((Nat.leb (List.length (lo_keep (eW b) W1 W2 (elo b) [])) KF) &&& (Nat.leb (List.length (hi_keep (eW b) W1 W2 (ehi b) [])) KF)) eqn:C.
  2:{ pose proof (phi_bd63 W1). pose proof (phi_bd63 W2). pose proof (phi_bd63 (eW2 b)). assert (Ma : phi (W - W1)%uint63 = phi W - phi W1) by pv.
      assert (Mb : phi (W2 - W)%uint63 = phi W2 - phi W) by pv.
      assert (Mc : phi ((W - W1) >> 1)%uint63 = (phi W - phi W1) / 2) by (rewrite lsr_spec, Ma; reflexivity).
      assert (Md : phi ((W2 - W) >> 1)%uint63 = (phi W2 - phi W) / 2) by (rewrite lsr_spec, Mb; reflexivity).
      assert (Bc : 0 <= (phi W - phi W1) / 2 <= phi W - phi W1) by (clear -H3; Z.div_mod_to_equations; lia).
      assert (Bd : 0 <= (phi W2 - phi W) / 2 <= phi W2 - phi W) by (clear -H3; Z.div_mod_to_equations; lia).
      assert (Me : phi (W - ((W - W1) >> 1))%uint63 = phi W - (phi W - phi W1) / 2) by (rewrite <- Mc; pv).
      assert (Mf : phi (W + ((W2 - W) >> 1))%uint63 = phi W + (phi W2 - phi W) / 2) by (rewrite <- Md; pv).
      apply (IH (W - ((W - W1) >> 1))%uint63 (W + ((W2 - W) >> 1))%uint63 Hb HW); try exact H; try exact HE; lia. }
  destruct (forallb safe_line (elo b) &&& forallb safe_line (ehi b)) eqn:G; [|discriminate].
  injection H as <-.
  apply andb_prop in G as [GL GU].
  destruct (finish_checks (eW b) W1 W2 (elo b) (ehi b) ltac:(subst W; lia) ltac:(subst W; lia)
    (proj1 (proj1 Hb)) (proj1 (proj2 (proj1 Hb))) GL GU) as [[G1 G3] [G2 G4]].
  set (lo := finL (lo_keep (eW b) W1 W2 (elo b) [])) in *.
  set (hi := finL (hi_keep (eW b) W1 W2 (ehi b) [])) in *.
  clearbody lo hi.
  rewrite forallb_forall in G1, G2, G3, G4.
  destruct Hb as [Bd Sem]. destruct Bd as (BL & BU & BW & BW1 & BW2 & BY & BY4 & BL2 & Bc & BD & BG & BWa & BWb).
  subst W.
  split.
  - unfold ent_bd; cbn [elo ehi eW eW1 eW2 eY elast edlast eGm ec]. repeat split; try lia; try assumption.
    + apply Forall_forall. intros x Hx. apply line_okb_spec. apply G1. exact Hx.
    + apply Forall_forall. intros x Hx. apply line_okb_spec. apply G2. exact Hx.
  - intros B a b0 g HS Ha Hb Hg HG Hreg HPre HDet. cbn [ec era erb ez ed2 eW eW1 eW2 elo ehi eY elast edet edlast edres eGm] in *.
    unfold reg in Hreg. cbn [eW eW1 eW2 elo ehi] in Hreg. destruct Hreg as (RL & RU & R1 & R2). rewrite Forall_forall in RL, RU.
    assert (B0 : 0 <= phi (eW1 b)) by (pose proof (phi_bd63 (eW1 b)); lia).
    apply (Sem B a b0 g); try assumption.
    unfold reg. repeat split.
    + apply Forall_forall. intros x Hx. pose proof (G3 x Hx) as Ex. apply existsb_exists in Ex. destruct Ex as (k & Hk & Dk).
      apply (dom_lo_sound (eW b) W1 W2 k x b0 (a + b0) g); try assumption; try lia.
      * apply line_okb_spec. apply G1. exact Hk.
      * eapply In_Forall; [exact BL|exact Hx].
      * apply RL. exact Hk.
    + apply Forall_forall. intros x Hx. pose proof (G4 x Hx) as Ex. apply existsb_exists in Ex. destruct Ex as (k & Hk & Dk).
      apply (dom_hi_sound (eW b) W1 W2 k x b0 (a + b0) g); try assumption; try lia.
      * apply line_okb_spec. apply G2. exact Hk.
      * eapply In_Forall; [exact BU|exact Hx].
      * apply RU. exact Hk.
    + eapply Z.le_trans; [|exact R1]. apply Z.mul_le_mono_nonneg_r; lia.
    + eapply Z.le_trans; [exact R2|]. apply Z.mul_le_mono_nonneg_r; lia.
Qed.

(** ** The table *)

(** A new array each time: a global one would keep every old version of the table alive through the persistent array's history. *)

Fixpoint tr_ok (t : Tr) : Prop :=
  match t with TL => True | TN _ _ _ e l r => ent_ok e /\ tr_ok l /\ tr_ok r end.
Lemma look_sound t v x beta W e : tr_ok t -> look t v x beta W = Some e -> ent_ok e.
Proof.
  induction t as [|k klo khi e' l IHl r IHr]; intros Ht H; cbn in H; [discriminate|].
  destruct Ht as (He & Hl & Hr).
  destruct (beta <? klo)%uint63; [apply IHl; assumption|].
  destruct (khi <? beta)%uint63; [apply IHr; assumption|].
  destruct (keyok v x e' &&& in_region e' beta W); [injection H as <-; exact He|].
  destruct (beta <? k)%uint63; [apply IHl; assumption|apply IHr; assumption].
Qed.
Lemma ins_ok t k klo khi e : tr_ok t -> ent_ok e -> tr_ok (ins t k klo khi e).
Proof.
  induction t as [|k' a b e' l IHl r IHr]; intros Ht He; cbn.
  - exact (conj He (conj I I)).
  - destruct Ht as (H1 & H2 & H3). destruct (k <? k')%uint63; cbn.
    + exact (conj H1 (conj (IHl H2 He) H3)).
    + exact (conj H1 (conj H2 (IHr H3 He))).
Qed.
Definition mem_ok (m : Mem) : Prop := forall i, tr_ok (PArray.get (mt m) i).
Lemma mem0_ok u : mem_ok (mem0 u).
Proof. intros i. unfold mem0. cbn [mt]. rewrite PArray.get_make. exact I. Qed.
Lemma mem_set_ok t s k klo khi e : (forall i, tr_ok (PArray.get t i)) -> ent_ok e ->
  forall i, tr_ok (PArray.get (PArray.set t s (ins (PArray.get t s) k klo khi e)) i).
Proof.
  intros Ht He i. destruct (s =? i)%uint63 eqn:Es.
  - apply Uint63.eqb_spec in Es. subst i. destruct (s <? PArray.length t)%uint63 eqn:L.
    + rewrite PArray.get_set_same by exact L. apply ins_ok; [apply Ht|exact He].
    + assert (Hd : PArray.get (PArray.set t s (ins (PArray.get t s) k klo khi e)) s = PArray.get t s).
      { rewrite PArray.get_out_of_bounds by (rewrite PArray.length_set; exact L).
        rewrite PArray.default_set. rewrite PArray.get_out_of_bounds by exact L. reflexivity. }
      rewrite Hd. apply Ht.
  - apply Uint63.eqb_false_spec in Es. rewrite PArray.get_set_other by exact Es. apply Ht.
Qed.

(** ** The recursion *)

Lemma bld0_ok v x W : phi (xc x) < 1099511627776 -> phi W <= 1152921504606846976 -> ent_ok (bld0 v x W).
Proof.
  intros Hc HW. split.
  - unfold ent_bd, bld0; cbn [elo ehi eW eW1 eW2 eY elast edlast eGm ec]. pose proof (phi_bd63 W).
    assert (E1 : phi (W + 2147483648)%uint63 = phi W + 2147483648) by pv. rewrite E1.
    assert (E2 : phi W - 2147483648 <= phi (if (2147483648 <=? W)%uint63 then (W - 2147483648)%uint63 else 0%uint63) <= 1152921504606846976).
    { destruct (2147483648 <=? W)%uint63 eqn:C.
      - apply leb_true in C. change (phi 2147483648%uint63) with 2147483648 in C. assert (F : phi (W - 2147483648)%uint63 = phi W - 2147483648) by pv. rewrite F. lia.
      - apply leb_false in C. change (phi 2147483648%uint63) with 2147483648 in C. change (phi 0%uint63) with 0. lia. }
    repeat split; try (constructor; fail); try lia; try reflexivity; try (vm_compute; reflexivity).
    all: try (vm_compute; intro X0; discriminate X0).
  - intros B a b g _ _ _ _ _ _ _ _. cbn [eY]. change (phi 0%uint63) with 0. rewrite Z.add_0_r. apply Rch_refl.
Qed.

Lemma finish_sound b beta W e : ent_ok b -> finish b beta W = Some e -> ent_ok e.
Proof.
  intros Hb H. unfold finish, finish_w in H. cbv zeta in H.
  set (W1 := max_ (eW1 b) (if (1073741824 <=? W)%uint63 then (W - 1073741824)%uint63 else 0%uint63)) in *.
  set (W2 := min_ (eW2 b) (W + 1073741824)%uint63) in *.
  destruct ((W1 <=? W)%uint63 &&& (W <=? W2)%uint63 &&& (W =? eW b)%uint63 &&& (W <=? 1152921504606846976)%uint63) eqn:C; [|discriminate].
  apply andb_prop in C. destruct C as [C C4]. apply andb_prop in C. destruct C as [C C3]. apply andb_prop in C. destruct C as [C1 C2].
  apply leb_true in C1, C2, C4. apply Uint63.eqb_spec in C3. change (phi 1152921504606846976%uint63) with 1152921504606846976 in C4.
  destruct (finish_try 4 b W W1 W2) as [e'|] eqn:F; [|discriminate].
  assert (He' : ent_ok e').
  { apply (finish_try_sound 4 b W W1 W2 e' Hb C4); try exact F; try exact C3; try lia.
    - unfold W1. rewrite phi_max. lia.
    - unfold W2. rewrite phi_min. lia.
    - unfold W1. rewrite phi_max. destruct (1073741824 <=? W)%uint63 eqn:D.
      + apply leb_true in D. change (phi 1073741824%uint63) with 1073741824 in D. assert (X : phi (W - 1073741824)%uint63 = phi W - 1073741824) by pv. lia.
      + apply leb_false in D. change (phi 1073741824%uint63) with 1073741824 in D. change (phi 0%uint63) with 0. lia.
    - unfold W2. rewrite phi_min. assert (X : phi (W + 1073741824)%uint63 = phi W + 1073741824) by pv. lia. }
  destruct (in_region e' beta W); [|discriminate]. injection H as <-. exact He'.
Qed.

(** ** Soundness of the recursion *)
Definition res_ok (r : Mem * option Ent) : Prop := mem_ok (fst r) /\ forall e, snd r = Some e -> ent_ok e.

Lemma sec_go_sound rec v x11 x00 beta W w4 w2 w34 : phi (vz v) = 6 \/ phi (vz v) = 22 ->
  (forall m x' b' W', mem_ok m -> res_ok (rec m x' b' W')) ->
  forall g m b, mem_ok m -> ent_ok b -> res_ok (sec_go rec v x11 x00 beta W w4 w2 w34 g m b).
Proof.
  intros Hz Hrec. induction g as [|g IH]; intros m b Hm Hb.
  { split; [exact Hm|intros e H; discriminate]. }
  cbn [sec_go]. cbv zeta.
  assert (St : forall dl, res_ok match stop_rounds b v dl beta with
      | Some b2 => sec_go rec v x11 x00 beta W w4 w2 w34 g m b2
      | None => (m, None) end).
  { intros dl. destruct (stop_rounds b v dl beta) as [b2|] eqn:S.
    - apply IH; [exact Hm|]. exact (proj1 (stop_sound b v dl beta b2 Hb Hz S)).
    - split; [exact Hm|intros e H; discriminate]. }
  assert (Ch : forall X Y Z dl, res_ok (let '(m1, och) := rec m X Y Z in
      match och with
      | None => (m1, None)
      | Some ch =>
        match absorb b ch dl with
        | Some b2 => sec_go rec v x11 x00 beta W w4 w2 w34 g m1 b2
        | None => (m1, None)
        end
      end)).
  { intros X Y Z dl. destruct (Hrec m X Y Z Hm) as [H1 H2]. destruct (rec m X Y Z) as [m1 och]. cbn [fst snd] in H1, H2.
    destruct och as [ch|].
    - destruct (absorb b ch dl) as [b2|] eqn:A.
      + apply IH; [exact H1|]. exact (proj1 (absorb_sound b ch dl b2 Hb (H2 ch eq_refl) A)).
      + split; [exact H1|intros e H; discriminate].
    - split; [exact H1|intros e H; discriminate]. }
  assert (N1 : res_ok (m, None)) by (split; [exact Hm|intros e H; discriminate]).
  assert (N2 : res_ok (m, Some b)) by (split; [exact Hm|intros e H; injection H as <-; exact Hb]).
  repeat (match goal with |- res_ok (if ?c then _ else _) => destruct c end); try assumption; try apply St; try apply Ch.
Qed.

Theorem bn_sound f : forall m v x beta W, phi (vz v) = 6 \/ phi (vz v) = 22 -> mem_ok m -> res_ok (bn f m v x beta W).
Proof.
  induction f as [|f IH]; intros m v x beta W Hz Hm.
  { split; [exact Hm|intros e H; discriminate]. }
  cbn [bn].
  destruct ((beta <? 32)%uint63 ||| (W <? 8192)%uint63 ||| (1152921504606846976 <? W)%uint63 ||| (1099511627776 <=? xc x)%uint63) eqn:C.
  { split; [exact Hm|intros e H; discriminate]. }
  repeat (apply orb_false_iff in C; destruct C as [C ?]). rename H into C4. rename H0 into C3. rename H1 into C2.
  apply ltb_false in C3. apply leb_false in C4. change (phi 1152921504606846976%uint63) with 1152921504606846976 in C3. change (phi 1099511627776%uint63) with 1099511627776 in C4.
  cbv zeta.
  set (s := if (WMIN <=? W)%uint63 then slot v x W else 0%uint63).
  destruct (if (WMIN <=? W)%uint63 then look (PArray.get (mt m) s) v x beta W else None) as [e|] eqn:L.
  { split; [exact Hm|]. intros e' H. cbn in H. injection H as <-. destruct (WMIN <=? W)%uint63; [|discriminate]. eapply look_sound; [apply Hm|exact L]. }
  assert (HS : res_ok (sec_loop (fun m' x' b' W' => bn f m' v x' b' W') v x beta W Lfuel m (bld0 v x W))).
  { unfold sec_loop. cbv zeta. apply sec_go_sound; [exact Hz|intros m' x' b' W' Hm'; apply IH; assumption|exact Hm|apply bld0_ok; assumption]. }
  destruct (sec_loop (fun m' x' b' W' => bn f m' v x' b' W') v x beta W Lfuel m (bld0 v x W)) as [m1 ob].
  destruct HS as [H1 H2]. cbn [fst snd] in H1, H2.
  destruct ob as [b|]; [|split; [exact H1|intros e H; discriminate]].
  destruct (finish b beta W) as [e|] eqn:F; [|split; [exact H1|intros e H; discriminate]].
  assert (He : ent_ok e) by exact (finish_sound b beta W e (H2 b eq_refl) F).
  destruct (WMIN <=? W)%uint63.
  - set (m2 := if (LIMIT <=? mn m1)%uint63 then mem0 0%uint63 else m1).
    assert (Hm2 : mem_ok m2) by (unfold m2; destruct (LIMIT <=? mn m1)%uint63; [apply mem0_ok|exact H1]).
    split.
    + intros i. cbn [fst mt]. apply mem_set_ok; [exact Hm2|exact He].
    + intros e' H. cbn [snd] in H. injection H as <-. exact He.
  - split; [exact H1|]. intros e' H. cbn [snd] in H. injection H as <-. exact He.
Qed.
