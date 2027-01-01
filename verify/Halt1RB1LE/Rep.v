(** Rows and words of letters as trees: joining, cutting, unpacking. *)
From Coq Require Import NArith ZArith Uint63 PArray List Bool Lia. Import ListNotations.
From Halt1RB1LE Require Import El RowPoly RowTree RowTreeOk RowRead RowOk Prog.
Open Scope N_scope.
Ltac hyp H := match type of H with (match ?a with Some _ => _ | None => None end = Some _) => let e := fresh "e" in destruct a eqn:e; [|discriminate H]
  | ((if ?a then _ else None) = Some _) => let e := fresh "e" in destruct a eqn:e; [|discriminate H] end.
Lemma leb_t x y : (x <=? y)%uint63 = true -> nn x <= nn y. Proof. destruct (leb_nn x y). auto. discriminate. Qed.
Lemma ltb_t x y : (x <? y)%uint63 = true -> nn x < nn y. Proof. destruct (ltb_nn x y). auto. discriminate. Qed.
Lemma eqb_t x y : (x =? y)%uint63 = true -> nn x = nn y. Proof. destruct (eqb_nn x y). auto. discriminate. Qed.
Lemma big_v : nn big = 2 ^ 43. Proof. reflexivity. Qed.

(** [r] has size [n] and value [v]. *)
Definition V (r : row) (n v : N) := nn (rn r) = n /\ val (rd r) (rP r) = v /\ wf (rd r) (rP r) /\ v < 2 ^ n /\ sz (rd r) <= 2 ^ 45.
Definition Full (r : row) := nn (rn r) <= sz (rd r).
Lemma Rep_V xs r : Rep xs r <-> V r (size xs) (pol xs).
Proof. unfold Rep, V. split. intros (a & b & c & d). repeat split; auto. apply pol_lt. intros (a & b & c & d & e). auto. Qed.
Lemma refit_ok D d t : wf d t -> val d t < 2 ^ sz D -> wf D (refit D d t) /\ val D (refit D d t) = val d t.
Proof.
  intros w h. unfold refit. destruct (Nat.leb_spec d D).
  - assert (k := up_ok d t w (D - d)). replace (D - d + d)%nat with D in k by lia. exact k.
  - assert (k := down_ok D (d - D) t). replace (d - D + D)%nat with d in k by lia. auto.
Qed.
Lemma dp_ok n : nn n <= 2 ^ 44 -> nn n <= sz (dp n) /\ sz (dp n) <= 2 ^ 45. Proof. apply dep32. Qed.
Lemma norw_ok n D t : wf D t -> val D t < 2 ^ nn n -> nn n <= 2 ^ 44 -> V (norw n D t) (nn n) (val D t) /\ Full (norw n D t).
Proof.
  intros w h hn. destruct (dp_ok n hn) as [a b]. destruct (refit_ok (dp n) D t w) as [c d]. eapply lt_le. exact h. exact a.
  unfold norw, V, Full. cbn [rn rd rP]. repeat split; auto.
Qed.
Lemma V0 r v : V r 0 v -> v = 0. Proof. intros (_ & _ & _ & h & _). change (2 ^ 0) with 1 in h. lia. Qed.
Lemma cat_ok a b c n m v w : cat a b = Some c -> V a n v -> V b m w -> V c (n + m) (v << m ^^ w) /\ (Full a -> Full b -> Full c).
Proof.
  intros h ha hb. unfold cat in h. destruct (eqb_nn (rn a) 0) as [e|e].
  { injection h as <-. destruct ha as (<- & ha). rewrite e in *. change (nn 0) with 0 in *. assert (v = 0) as ->. { apply (V0 a). split. exact e. exact ha. } rewrite N.shiftl_0_l, N.lxor_0_l. auto. }
  destruct (eqb_nn (rn b) 0) as [e'|e'].
  { injection h as <-. destruct hb as (<- & hb). rewrite e' in *. change (nn 0) with 0 in *. assert (w = 0) as ->. { apply (V0 b). split. exact e'. exact hb. } rewrite N.shiftl_0_r, N.lxor_0_r, N.add_0_r. auto. }
  hyp h. hyp h. apply leb_t in e0, e1. rewrite big_v in *. cbv zeta in h. injection h as <-.
  destruct ha as (<- & hv & wa & la & sa), hb as (<- & hw & wb & lb & sb). subst v w.
  assert (p : 2 ^ 44 = 2 * 2 ^ 43) by reflexivity. assert (p2 : 2 ^ 44 < 2 ^ 63) by reflexivity.
  assert (s : nn (rn a + rn b)%uint63 = nn (rn a) + nn (rn b)) by (apply nn_add; lia).
  destruct (dp_ok (rn a + rn b)%uint63) as [d1 d2]; [lia|]. set (D := dp (rn a + rn b)%uint63) in *.
  destruct (refit_ok D (rd a) (rP a) wa) as [a1 a2]. eapply lt_le. exact la. lia.
  destruct (refit_ok D (rd b) (rP b) wb) as [b1 b2]. eapply lt_le. exact lb. lia.
  destruct (fnl D (32 << inat D)%uint63 _ (rn b) _ (size32 D d2) a1 b1) as [f1 f2]. lia.
  assert (l : val (rd a) (rP a) << nn (rn b) < 2 ^ (nn (rn a) + nn (rn b))) by (eapply shl_lt; [exact la|lia]).
  assert (e2 : val D (fn D (32 << inat D)%uint63 (refit D (rd a) (rP a)) Em (rn b) (refit D (rd b) (rP b))) = val (rd a) (rP a) << nn (rn b) ^^ val (rd b) (rP b)).
  { rewrite f2, a2, b2. rewrite low_id. reflexivity. eapply lt_le. exact l. lia. }
  split.
  - unfold V. cbn [rn rd rP]. rewrite s, e2. repeat split; auto. apply xor_lt. exact l. eapply lt_le. exact lb. lia.
  - intros _ _. unfold Full. cbn [rn rd]. exact d1.
Qed.

Lemma low_all v n : low v n = v mod 2 ^ n. Proof. reflexivity. Qed.
Lemma low_a a b s h : s <= h -> low a s = low (a ^^ (b << h)) s.
Proof. intros. apply N.bits_inj. intros j. rewrite !tb_low, N.lxor_spec, tb_shl. destruct (N.ltb_spec j s), (N.leb_spec h j); try lia; cbn; rewrite ?xorb_false_r; reflexivity. Qed.
Lemma low_b a b s h : a < 2 ^ h -> h <= s -> low (a ^^ (b << h)) s = a ^^ (low b (s - h) << h).
Proof.
  intros ha hs. apply N.bits_inj. intros j. rewrite tb_low, !N.lxor_spec, !tb_shl, tb_low. destruct (N.leb_spec h j).
  - rewrite (pow_tb _ _ j ha) by lia. destruct (N.ltb_spec j s), (N.ltb_spec (j - h) (s - h)); try lia; reflexivity.
  - destruct (N.ltb_spec j s); [reflexivity|lia].
Qed.
Lemma lowb_ok d : forall z t s, nn z = sz d -> wf d t -> wf d (lowb d z t s) /\ val d (lowb d z t s) = low (val d t) (nn s).
Proof.
  induction d; intros z t s hz w.
  - assert (e : val 0 (lowb 0 z t s) = low (val 0 t) (nn s) /\ wf 0 (lowb 0 z t s)).
    { destruct t; [split; [cbn [lowb]; rewrite val_O; unfold low; symmetry; apply N.Div0.mod_0_l|apply wf_O]| |]; cbn [lowb]; (destruct (leb_nn 32 s) as [h|h]; change (nn 32) with 32 in h;
        [split; [cbn [val]; symmetry; apply low_id; eapply lt_le; [exact w|exact h]|exact w]
        |cbn [val wf lf]; rewrite nn_mask by lia; split; [reflexivity|eapply lt_le; [apply low_lt|lia]]]). }
    destruct e. auto.
  - assert (hh := half_ok z d hz). destruct w as [w0 w1]. assert (l0 := val_lt d (lo t) w0).
    assert (g : wf (S d) (lowb (S d) z t s) /\ val (S d) (lowb (S d) z t s) = low (val d (lo t) ^^ (val d (hi t) << sz d)) (nn s)).
    { assert (r : lowb (S d) z t s = Em /\ t = Em \/ lowb (S d) z t s = (if (s <=? z >> 1)%uint63 then nd (lowb d (z >> 1) (lo t) s) Em else nd (lo t) (lowb d (z >> 1) (hi t) (s - (z >> 1))))).
      { destruct t; auto. }
      destruct r as [[-> ->]| ->]. split. apply wf_O. rewrite val_O. cbn [lo hi]. rewrite val_O. unfold low. rewrite N.shiftl_0_l. symmetry. apply N.Div0.mod_0_l.
      destruct (leb_nn s (z >> 1)%uint63) as [h|h]; rewrite hh in h.
      - destruct (IHd _ (lo t) s hh w0) as [a b]. split. apply wf_nd. exact a. apply wf_O. rewrite val_nd, val_O, b, N.shiftl_0_l, N.lxor_0_r. apply low_a. exact h.
      - destruct (IHd _ (hi t) (s - (z >> 1))%uint63 hh w1) as [a b]. split. apply wf_nd; assumption. rewrite val_nd, b, nn_sub by lia. rewrite hh. symmetry. apply low_b. exact l0. lia. }
    exact g.
Qed.
Lemma odd0_ok d : forall t, odd0 d t = true -> N.testbit (val d t) 0 = true.
Proof.
  induction d; intros t h; cbn [odd0 val] in *.
  - apply eqb_t in h. change (nn 1) with 1 in h. rewrite nn_land in h. change (nn 1) with (N.ones 1) in h. rewrite N.land_ones in h. apply N.b2n_inj. rewrite N.bit0_mod. exact h.
  - rewrite N.lxor_spec, tb_shl. rewrite (IHd _ h). assert (q := sz_pos d). destruct (N.leb_spec (sz d) 0). lia. reflexivity.
Qed.
Lemma zer_ok d : forall t, zer t = true -> val d t = 0.
Proof.
  intros t. revert d. induction t as [|x|a IHa b IHb]; intros d h; cbn [zer] in h. apply val_O.
  - assert (x = 0%uint63) as -> by (apply nn_inj, eqb_t, h). destruct d. reflexivity. cbn [val lo hi]. rewrite val_O, N.shiftl_0_l. reflexivity.
  - destruct (zer a) eqn:e; [|discriminate]. destruct d. reflexivity. cbn [val lo hi]. rewrite IHa, IHb by auto. apply N.shiftl_0_l.
Qed.
Lemma isone_ok d : forall t, isone d t = true -> val d t = 1.
Proof.
  induction d; intros t h; cbn [isone val] in *. exact (eqb_t _ _ h). destruct (zer (hi t)) eqn:e; [|discriminate]. rewrite (zer_ok d _ e), (IHd _ h), N.shiftl_0_l. reflexivity.
Qed.
Lemma lowr_ok D t s : wf D t -> sz D <= 2 ^ 45 -> nn s <= 2 ^ 44 -> V (lowr D t s) (nn s) (low (val D t) (nn s)) /\ Full (lowr D t s).
Proof. intros w h hs. unfold lowr. destruct (lowb_ok D (32 << inat D)%uint63 t s (size32 D h) w) as [a b]. rewrite <- b. apply norw_ok; auto. rewrite b. apply low_lt. Qed.
Lemma shrr_ok n D t s : wf D t -> sz D <= 2 ^ 45 -> val D t < 2 ^ nn n -> nn n <= 2 ^ 44 -> nn s <= nn n -> nn s <= sz D ->
  V (shrr n D t s) (nn n - nn s) (val D t >> nn s) /\ Full (shrr n D t s).
Proof.
  intros w h l hn h1 h2. unfold shrr. assert (e : nn (32 << inat D)%uint63 = sz D) by (apply size32; exact h).
  assert (e2 : nn ((32 << inat D) - s)%uint63 = sz D - nn s) by (rewrite nn_sub; rewrite e; auto; lia).
  destruct (fnr D _ t ((32 << inat D) - s)%uint63 Em e w (wf_O D)) as [a b]. rewrite e2. lia. rewrite e2, val_O, N.lxor_0_r in b. replace (sz D - (sz D - nn s)) with (nn s) in b by lia.
  rewrite <- b. rewrite <- (nn_sub n s) by exact h1. apply norw_ok. exact a. rewrite b, nn_sub by exact h1. eapply shr_lt. exact l. lia. rewrite nn_sub; lia.
Qed.

Lemma sub_n n s : nn s < nn n -> nn (n - 1 - s)%uint63 = nn n - 1 - nn s.
Proof. intros h. rewrite !nn_sub; change (nn 1) with 1; try lia. rewrite nn_sub; change (nn 1) with 1; lia. Qed.
Lemma low_mult_pow a s : s <= a -> low (2 ^ a) s = 0.
Proof. intros. apply N.bits_inj. intros j. rewrite tb_low, N.pow2_bits_eqb, N.bits_0. destruct (N.ltb_spec j s), (N.eqb_spec a j); lia || reflexivity. Qed.
(** Cutting a list of counters where a bit of its polynomial is set. *)
Lemma pol_cut xs : forall s, N.testbit (pol xs) s = true -> exists a b, xs = a ++ b /\ size b = s /\ pol a = pol xs >> s /\ pol b = low (pol xs) s /\ size a = size xs - s.
Proof.
  induction xs as [|x xs IH]; intros s h. rewrite N.bits_0 in h. discriminate.
  assert (l := pol_lt xs). cbn [pol] in h. destruct (N.eqb_spec s (size xs)) as [->|n].
  - exists [x], xs. split. reflexivity. split. reflexivity. cbn [pol size]. change (2 ^ 0) with 1. rewrite N.lxor_0_r. repeat split.
    + rewrite shr_xor. apply N.bits_inj. intros j. rewrite N.lxor_spec, !tb_shr, (pow_tb _ _ _ l) by lia. rewrite N.pow2_bits_eqb, xorb_false_r. change 1 with (2 ^ 0) at 1. rewrite N.pow2_bits_eqb. destruct (N.eqb_spec 0 j), (N.eqb_spec (size xs) (j + size xs)); lia || reflexivity.
    + apply N.bits_inj. intros j. rewrite tb_low, N.lxor_spec, N.pow2_bits_eqb. destruct (N.ltb_spec j (size xs)), (N.eqb_spec (size xs) j); try lia; cbn [andb]. rewrite xorb_false_l. reflexivity. apply (pow_tb _ _ _ l). lia.
      apply (pow_tb _ _ _ l). lia.
    + lia.
  - rewrite N.lxor_spec, N.pow2_bits_eqb in h. destruct (N.eqb_spec (size xs) s) as [e|_]. congruence. rewrite xorb_false_l in h.
    assert (hs : s < size xs). { destruct (N.lt_ge_cases s (size xs)); auto. rewrite (pow_tb _ _ _ l H) in h. discriminate. }
    destruct (IH s h) as (a & b & -> & e1 & e2 & e3 & e4). exists (x :: a), b. split. reflexivity. split. exact e1.
    assert (q := size_app a b). cbn [pol size]. repeat split.
    + rewrite e2, shr_xor. f_equal. replace (size (a ++ b)) with (size a + s) by lia. rewrite <- pow_shl. apply N.bits_inj. intros j. rewrite tb_shr, tb_shl. destruct (N.leb_spec s (j + s)); [|lia]. replace (j + s - s) with j by lia. reflexivity.
    + rewrite e3, low_xor. rewrite (low_mult_pow (size (a ++ b)) s) by lia. rewrite N.lxor_0_l. reflexivity.
    + lia.
Qed.

(** ** Rows stand for counters *)
From Halt1RB1LE Require Import Mach Words Rows.
Definition RC (r : row) (c : list el) := exists xs, Rep xs r /\ c = cs xs.
Lemma RC_0 r c : RC r c -> nn (rn r) = 0 -> c = [].
Proof. intros (xs & (h & _) & ->) e. rewrite e in h. destruct xs. reflexivity. cbn [size] in h. lia. Qed.
Lemma RC_r0 : RC r0 []. Proof. exists []. split; [|reflexivity]. repeat split. discriminate. Qed.
Lemma eq0 r c : RC r c -> (rn r =? 0)%uint63 = true -> c = []. Proof. intros h e. apply (RC_0 r c h). exact (eqb_t _ _ e). Qed.
Lemma pol_app a b : pol (a ++ b) = pol a << size b ^^ pol b.
Proof. induction a as [|x a IH]; cbn [List.app pol]. rewrite N.shiftl_0_l, N.lxor_0_l. reflexivity. rewrite IH, size_app, shl_xor, pow_shl, N.lxor_assoc. reflexivity. Qed.
Lemma cat_rc a b c x y : cat a b = Some c -> RC a x -> RC b y -> RC c (x ++ y).
Proof.
  intros h (xs & hx & ->) (ys & hy & ->). apply Rep_V in hx, hy. destruct (cat_ok a b c _ _ _ _ h hx hy) as [k _]. exists (xs ++ ys). split; [|symmetry; apply cs_app].
  apply Rep_V. rewrite size_app, pol_app. exact k.
Qed.
Lemma split_rc n D P s : wf D P -> sz D <= 2 ^ 45 -> nn n <= 2 ^ 44 -> nn s < nn n -> nn s <= sz D -> forall xs, size xs = nn n -> pol xs = val D P -> N.testbit (pol xs) (nn s) = true ->
  exists a b, xs = a ++ b /\ Rep a (shrr n D P s) /\ Rep b (lowr D P s) /\ size b = nn s.
Proof.
  intros w h hn h1 h2 xs e1 e2 hb. destruct (pol_cut xs _ hb) as (a & b & e & s1 & p1 & p2 & s2). exists a, b. split. exact e.
  assert (l := pol_lt xs). rewrite e1, e2 in l. destruct (shrr_ok n D P s w h l hn) as [q1 _]; [lia|exact h2|]. destruct (lowr_ok D P s w h) as [q2 _]; [lia|].
  split; [|split]; [apply Rep_V; rewrite s2, p1, e1, e2; exact q1|apply Rep_V; rewrite s1, p2, e2; exact q2|exact s1].
Qed.
Lemma cut_rc g want c : RC g c -> let '(a, b) := cut g want in exists x y, RC a x /\ RC b y /\ c = x ++ y.
Proof.
  intros h. assert (N : exists x y, RC g x /\ RC r0 y /\ c = x ++ y). { exists c, []. split. exact h. split. apply RC_r0. symmetry. apply app_nil_r. }
  destruct g as [n D P]. unfold cut. destruct (n <=? want + 64)%uint63. exact N. cbv zeta. set (s := tl2 _ _ _). destruct (s <? n)%uint63 eqn:h1; [|exact N].
  destruct (n <=? big)%uint63 eqn:h2; [|exact N]. destruct (s <=? 32 << inat D)%uint63 eqn:h3; [|exact N]. destruct (odd0 _ _) eqn:h4; [|exact N]. clear N.
  destruct h as (xs & (e1 & e2 & e3 & e4) & ->). cbn [rn rd rP] in *. apply ltb_t in h1. apply leb_t in h2, h3. rewrite size32 in h3 by exact e4. rewrite big_v in h2.
  assert (p : 2 ^ 44 = 2 * 2 ^ 43) by reflexivity. assert (l := pol_lt xs). rewrite e1, e2 in l.
  assert (hb : N.testbit (pol xs) (nn s) = true). { apply odd0_ok in h4. destruct (shrr_ok n D P s e3 e4 l) as [(_ & q & _) _]; try lia. rewrite q, tb_shr in h4. rewrite e2. exact h4. }
  destruct (split_rc n D P s e3 e4 ltac:(lia) h1 h3 xs e1 e2 hb) as (a & b & -> & k1 & k2 & _). exists (cs a), (cs b). split. exists a. auto. split. exists b. auto. apply cs_app.
Qed.
Lemma pol_one a : pol a = 1 -> size a <> 0 -> exists k, a = [k].
Proof.
  destruct a as [|x a]; intros h hs. easy. exists x. f_equal. cbn [pol] in h. assert (l := pol_lt a). destruct a as [|y a]. reflexivity. exfalso.
  assert (e : N.testbit (2 ^ size (y :: a) ^^ pol (y :: a)) (size (y :: a)) = true). { rewrite N.lxor_spec, N.pow2_bits_true, (pow_tb _ _ _ l) by lia. reflexivity. }
  rewrite h in e. change 1 with (2 ^ 0) in e. rewrite N.pow2_bits_eqb in e. cbn [size] in e. destruct (N.eqb_spec 0 (N.of_nat y + 1 + size a)). lia. discriminate.
Qed.
Definition ctrI (k : int) := ctr (iN k).
Lemma iN_nn k : iN k = nn k. Proof. reflexivity. Qed.
Lemma ctr_cs k : [ctrI k] = cs [N.to_nat (nn k)]. Proof. unfold cs, ctrI. cbn [map]. rewrite N2Nat.id. reflexivity. Qed.
Lemma pop_rc g k r c : pop g = Some (k, r) -> RC g c -> exists c', RC r c' /\ c = ctrI k :: c'.
Proof.
  intros h (xs & (e1 & e2 & e3 & e4) & ->). destruct g as [n D P]. unfold pop in h. cbv zeta in h. hyp h. hyp h. hyp h. hyp h. injection h as <- <-. cbn [rn rd rP] in *.
  set (s := tl2 _ _ _) in *. apply leb_t in e, e5. apply ltb_t in e0. rewrite size32 in e5 by exact e4. rewrite big_v in e. apply isone_ok in e6.
  assert (p : 2 ^ 44 = 2 * 2 ^ 43) by reflexivity. assert (l := pol_lt xs). rewrite e1, e2 in l.
  destruct (shrr_ok n D P s e3 e4 l) as [(_ & q & _) _]; try lia. rewrite e6 in q.
  assert (hb : N.testbit (pol xs) (nn s) = true). { rewrite e2. replace (nn s) with (0 + nn s) by lia. rewrite <- tb_shr, <- q. reflexivity. }
  destruct (split_rc n D P s e3 e4 ltac:(lia) e0 e5 xs e1 e2 hb) as (a & b & -> & k1 & k2 & k3). rewrite size_app in e1.
  destruct (pol_one a) as [j ->]. destruct k1 as (_ & -> & _). exact e6. lia. exists (cs b). split. exists b. auto. rewrite cs_app. change (ctrI ?a :: ?b) with ([ctrI a] ++ b). rewrite ctr_cs, sub_n by exact e0.
  cbn [size] in e1. do 3 f_equal. lia.
Qed.
