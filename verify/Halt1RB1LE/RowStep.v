(** At most 32 letters: machine integers and the table. *)
From Coq Require Import Arith ZArith NArith List Bool Lia Uint63 PArray.
From Halt1RB1LE Require Import RowPoly RowTree RowTreeOk.
Import ListNotations.
Open Scope N_scope.

Definition SpR (m c Q v inp : N) (r : RI) : Prop := let '(ri o A B E Z) := r in Sp m c Q v inp (nn o) (nn A) (nn B) (nn E) (nn Z).
Definition SpI (k : N) (f : int -> int -> int -> int -> RI) : Prop := forall c Q v inp,
  nn c <= 2 ^ k -> nn Q < 2 ^ 2 ^ k -> nn inp < 2 ^ nn c -> SpR (2 ^ k) (nn c) (nn Q) (nn v) (nn inp) (f c Q v inp).

Lemma low_fold t h : low (t ^^ (t >> (2 * h))) h = low (fold t (2 * h)) h.
Proof. unfold fold. bits. Qed.

(** Sizes only count modulo a power of two; machine words wrap at [2^63]. *)
Lemma wrap v E Z k : k <= 63 -> (nn (v + E - Z)%uint63 + nn Z) mod 2 ^ k = (nn v + nn E) mod 2 ^ k.
Proof.
  intro h. assert (e : ((nn (v + E - Z)%uint63 + nn Z) mod 2 ^ 63) = (nn v + nn E) mod 2 ^ 63).
  { apply N2Z.inj. rewrite !N2Z.inj_mod, !N2Z.inj_add, !nn_Z, sub_spec, add_spec. change (Z.of_N (2 ^ 63)) with wB.
    rewrite Zplus_mod_idemp_l, Z.sub_add. apply Z.mod_mod. discriminate. }
  assert (g : forall a, (a mod 2 ^ 63) mod 2 ^ k = a mod 2 ^ k).
  { intro a. change (low (low a 63) k = low a k). apply low_low. exact h. }
  rewrite <- (g (_ + _)), e, g. reflexivity.
Qed.

Lemma one_int c Q v inp : nn c <= 1 -> nn Q < 2 -> nn inp < 2 ^ nn c -> SpR 1 (nn c) (nn Q) v (nn inp) (RowTree.one c Q inp).
Proof.
  intros hc hQ hi. unfold RowTree.one. destruct (eqb_nn c 0) as [e|e]; change (nn 0) with 0 in e.
  { rewrite e. apply Sp_nil. }
  replace (nn c) with 1 by lia. replace (nn c) with 1 in hi by lia.
  assert (l : nn (inp land 1)%uint63 = nn inp mod 2) by exact (nn_mod inp 2 1 eq_refl).
  assert (hh : nn inp mod 2 < 2) by (apply N.mod_lt; discriminate).
  assert (ho : nn inp mod 2 ^^ nn Q < 2) by (apply (xor_lt _ _ 1); assumption).
  assert (s := one_ok (nn Q) v (nn inp) hQ). cbn zeta in s. unfold SpR.
  rewrite !nn_sub; rewrite ?nn_xor, l; change (nn 1) with 1; try lia. exact s.
Qed.

Lemma step_ok k (h : int) f : nn h = 2 ^ k -> k <= 4 -> SpI k f -> SpI (k + 1) (step h f).
Proof.
  intros hh k4 hf c Q v inp hc hQ hi. assert (hp := pow_pos k). assert (h16 : 2 ^ k <= 2 ^ 4) by (apply N.pow_le_mono_r; lia).
  change (2 ^ 4) with 16 in h16. rewrite N.add_1_r, N.pow_succ_r' in *.
  unfold step. set (M := ((1 << h) - 1)%uint63).
  assert (hM : forall x, nn (x land M)%uint63 = low (nn x) (2 ^ k)) by (intro; rewrite <- hh; apply nn_mask; lia).
  assert (eq : nn ((Q land M) lxor (Q >> h))%uint63 = fold (nn Q) (2 ^ k)) by (rewrite nn_xor, hM, nn_shr, hh; reflexivity).
  assert (hq := fold_lt _ _ hQ).
  destruct (leb_nn c h) as [l|l]; rewrite hh in l.
  { specialize (hf c ((Q land M) lxor (Q >> h))%uint63 v inp l). rewrite eq in hf. specialize (hf hq hi).
    destruct f. apply Sp_weak; assumption. }
  assert (s1 := hf h ((Q land M) lxor (Q >> h))%uint63 v (inp land M)%uint63). rewrite eq, hM, hh in s1.
  specialize (s1 (N.le_refl _) hq (low_lt _ _)). destruct (f h) as [o1 A1 B1 E1 Z1]. cbn [SpR] in s1.
  set (v1 := (v + E1 - Z1)%uint63).
  assert (h2 : nn (2 * h)%uint63 = 2 * 2 ^ k) by (rewrite nn_mul, hh; [reflexivity|change (nn 2) with 2; lia]).
  assert (ew : nn (v1 land (2 * h - 1))%uint63 = nn v1 mod (2 * 2 ^ k)).
  { rewrite <- N.pow_succ_r'. apply nn_mod. rewrite h2, N.pow_succ_r'. reflexivity. }
  assert (wl : nn v1 mod (2 * 2 ^ k) < 2 * 2 ^ k) by (apply N.mod_lt; lia).
  set (t := ((Q << E1) lxor A1 lxor (B1 << (v1 land (2 * h - 1))))%uint63).
  assert (l1 := s_A _ _ _ _ _ _ _ _ _ _ s1). assert (l2 := s_B _ _ _ _ _ _ _ _ _ _ s1).
  assert (l3 := s_E _ _ _ _ _ _ _ _ _ _ s1). assert (l4 := s_Z _ _ _ _ _ _ _ _ _ _ s1). assert (l5 := s_out _ _ _ _ _ _ _ _ _ _ s1).
  assert (et : nn t = (nn Q << nn E1) ^^ nn A1 ^^ (nn B1 << (nn v1 mod (2 * 2 ^ k)))).
  { unfold t. rewrite !nn_xor, (nn_shl' Q _ (2 * 2 ^ k)), (nn_shl' B1 _ (2 ^ k)), ew by (rewrite ?ew; (assumption || lia)). reflexivity. }
  assert (ht : nn t < 2 ^ (2 * (2 * 2 ^ k))).
  { rewrite et. apply xor_lt; [apply xor_lt|]; [eapply shl_lt|eapply lt_le|eapply shl_lt]; eauto; lia. }
  assert (eN : nn ((t lxor (t >> (2 * h))) land M)%uint63 = low (fold (nn t) (2 * 2 ^ k)) (2 ^ k)).
  { rewrite hM, nn_xor, nn_shr, h2. apply low_fold. }
  assert (ec : nn (c - h)%uint63 = nn c - 2 ^ k) by (rewrite nn_sub, hh; lia).
  assert (ei : nn (inp >> h)%uint63 = nn inp >> (2 ^ k)) by (rewrite nn_shr, hh; reflexivity).
  assert (s2 := hf (c - h)%uint63 ((t lxor (t >> (2 * h))) land M)%uint63 v1 (inp >> h)%uint63). rewrite eN, ec, ei in s2.
  specialize (s2 ltac:(lia) (low_lt _ _) ltac:(eapply shr_lt; [exact hi|lia])).
  destruct (f (c - h)%uint63) as [o2 A2 B2 E2 Z2]. cbn [SpR] in *.
  assert (m1 := s_A _ _ _ _ _ _ _ _ _ _ s2). assert (m2 := s_B _ _ _ _ _ _ _ _ _ _ s2).
  assert (m3 := s_E _ _ _ _ _ _ _ _ _ _ s2). assert (m4 := s_Z _ _ _ _ _ _ _ _ _ _ s2). assert (m5 := s_out _ _ _ _ _ _ _ _ _ _ s2).
  assert (p63 : 32 < 2 ^ 63) by reflexivity.
  rewrite !nn_add, !nn_xor by lia.
  rewrite (nn_shl' o2 h (nn c - 2 ^ k)), (nn_shl' A1 _ (2 ^ k)), (nn_shl' A2 _ (nn c - 2 ^ k)), (nn_shl' B1 _ (2 ^ k)), (nn_shl' B2 _ (nn c - 2 ^ k)), !hh
    by (rewrite ?hh; (assumption || lia)).
  eapply Sp_comb with (v1 := nn v1) (N0 := fold (nn t) (2 * 2 ^ k)); try eassumption. lia.
  - rewrite <- N.pow_succ_r'. apply wrap. lia.
  - apply fold_lt. exact ht.
  - eapply Cg_trans; [|apply Cg_fold]. rewrite et. apply Cg_xor. apply Cg_refl. apply Cg_mod. lia.
Qed.

Lemma s8_ok : SpI 3 s8.
Proof.
  apply (step_ok 2); [reflexivity|lia|]. apply (step_ok 1); [reflexivity|lia|]. apply (step_ok 0); [reflexivity|lia|].
  intros c Q v inp. change (2 ^ 0) with 1. change (2 ^ 1) with 2. apply one_int.
Qed.

(** ** The table *)
Lemma land255 x : nn (x land 255)%uint63 = nn x mod 256. Proof. exact (nn_mod x 256 8 eq_refl). Qed.
Lemma land15 x : nn (x land 15)%uint63 = nn x mod 16. Proof. exact (nn_mod x 16 4 eq_refl). Qed.

Lemma div_eq a b q r : r < b -> a = b * q + r -> a / b = q. Proof. intros. symmetry. eapply N.div_unique; eauto. Qed.
Lemma mod_eq a b q r : r < b -> a = b * q + r -> a mod b = r. Proof. intros. symmetry. eapply N.mod_unique; eauto. Qed.

Lemma pack_ok o A B E Z : nn o < 256 -> nn A < 256 -> nn B < 256 -> nn E < 16 -> nn Z < 16 -> unpack (pack (ri o A B E Z)) = ri o A B E Z.
Proof.
  intros. assert (p63 : 2 ^ 40 < 2 ^ 63) by reflexivity. change (2 ^ 40) with 1099511627776 in p63.
  assert (e : nn (pack (ri o A B E Z)) = nn o + nn A * 256 + nn B * 65536 + nn E * 16777216 + nn Z * 268435456).
  { unfold pack.
    assert (a1 : nn (A * 256)%uint63 = nn A * 256) by (apply nn_mul; change (nn 256) with 256; lia).
    assert (a2 : nn (B * 65536)%uint63 = nn B * 65536) by (apply nn_mul; change (nn 65536) with 65536; lia).
    assert (a3 : nn (E * 16777216)%uint63 = nn E * 16777216) by (apply nn_mul; change (nn 16777216) with 16777216; lia).
    assert (a4 : nn (Z * 268435456)%uint63 = nn Z * 268435456) by (apply nn_mul; change (nn 268435456) with 268435456; lia).
    assert (b1 : nn (o + A * 256)%uint63 = nn o + nn A * 256) by (rewrite nn_add; rewrite a1; lia).
    assert (b2 : nn (o + A * 256 + B * 65536)%uint63 = nn o + nn A * 256 + nn B * 65536) by (rewrite nn_add; rewrite b1, a2; lia).
    assert (b3 : nn (o + A * 256 + B * 65536 + E * 16777216)%uint63 = nn o + nn A * 256 + nn B * 65536 + nn E * 16777216)
      by (rewrite nn_add; rewrite b2, a3; lia).
    rewrite nn_add; rewrite b3, a4; lia. }
  unfold unpack. f_equal; apply nn_inj; rewrite ?land255, ?land15, ?nn_shr, ?N.shiftr_div_pow2, e;
    change (2 ^ nn 8) with 256; change (2 ^ nn 16) with 65536; change (2 ^ nn 24) with 16777216; change (2 ^ nn 28) with 268435456.
  - apply (mod_eq _ _ (nn A + nn B * 256 + nn E * 65536 + nn Z * 1048576)); lia.
  - rewrite (div_eq _ _ (nn A + nn B * 256 + nn E * 65536 + nn Z * 1048576) (nn o)) by lia. apply (mod_eq _ _ (nn B + nn E * 256 + nn Z * 4096)); lia.
  - rewrite (div_eq _ _ (nn B + nn E * 256 + nn Z * 4096) (nn o + nn A * 256)) by lia. apply (mod_eq _ _ (nn E + nn Z * 16)); lia.
  - rewrite (div_eq _ _ (nn E + nn Z * 16) (nn o + nn A * 256 + nn B * 65536)) by lia. apply (mod_eq _ _ (nn Z)); lia.
  - apply (div_eq _ _ _ (nn o + nn A * 256 + nn B * 65536 + nn E * 16777216)); lia.
Qed.

Lemma lg2_ok f : forall x k, nn x < 2 ^ (k + 1) -> 2 ^ k <= nn x -> k < N.of_nat f -> k <= 40 -> nn (lg2 f x) = k.
Proof.
  induction f; intros x k h1 h2 h3 h4. lia. cbn [lg2]. destruct (leb_nn x 1) as [l|l]; change (nn 1) with 1 in l.
  - destruct (N.eq_dec k 0) as [->|n]. reflexivity. assert (2 ^ 1 <= 2 ^ k) by (apply N.pow_le_mono_r; lia). change (2 ^ 1) with 2 in H. lia.
  - destruct (N.eq_dec k 0) as [->|n]. change (2 ^ (0 + 1)) with 2 in h1. lia.
    assert (e : nn (lg2 f (x >> 1)) = k - 1).
    { apply IHf; try lia; rewrite nn_shr, N.shiftr_div_pow2; change (2 ^ nn 1) with 2.
      - apply N.Div0.div_lt_upper_bound. rewrite <- N.pow_succ_r'. replace (N.succ (k - 1 + 1)) with (k + 1) by lia. exact h1.
      - apply N.div_le_lower_bound. discriminate. rewrite <- N.pow_succ_r'. replace (N.succ (k - 1)) with k by lia. exact h2. }
    assert (2 ^ 6 < 2 ^ 63) by reflexivity. change (2 ^ 6) with 64 in H.
    rewrite nn_add; rewrite e; change (nn 1) with 1; lia.
Qed.

Lemma fill_ok d : forall (i : int) a, nn i * 2 ^ N.of_nat d + 2 ^ N.of_nat d <= 1048576 -> length a = 1048576%uint63 ->
  length (fill d i a) = 1048576%uint63 /\ forall j, nn j < 1048576 ->
    (fill d i a).[j] = if (nn i * 2 ^ N.of_nat d <=? nn j) && (nn j <? nn i * 2 ^ N.of_nat d + 2 ^ N.of_nat d) then entry j else a.[j].
Proof.
  induction d; intros i a hi hl.
  - cbn [fill]. change (2 ^ N.of_nat 0) with 1 in *. rewrite N.mul_1_r in *. split. rewrite length_set. exact hl.
    intros j hj. destruct (N.eq_dec (nn i) (nn j)) as [e|e].
    + rewrite <- (nn_inj _ _ e). rewrite get_set_same.
      * destruct (N.leb_spec (nn i) (nn i)), (N.ltb_spec (nn i) (nn i + 1)); try lia. reflexivity.
      * rewrite hl. destruct (ltb_nn i 1048576) as [l|l]. reflexivity. change (nn 1048576) with 1048576 in l. lia.
    + rewrite get_set_other by (intros ->; auto). destruct (N.leb_spec (nn i) (nn j)), (N.ltb_spec (nn j) (nn i + 1)); try lia; reflexivity.
  - cbn [fill]. rewrite Nat2N.inj_succ, N.pow_succ_r' in *. set (p := 2 ^ N.of_nat d) in *. assert (0 < p) by apply pow_pos.
    assert (p63 : 2 ^ 40 < 2 ^ 63) by reflexivity. change (2 ^ 40) with 1099511627776 in p63.
    assert (e1 : nn (2 * i)%uint63 = 2 * nn i) by (apply nn_mul; change (nn 2) with 2; nia).
    assert (e2 : nn (2 * i + 1)%uint63 = 2 * nn i + 1) by (rewrite nn_add; rewrite e1; change (nn 1) with 1; nia).
    destruct (IHd (2 * i)%uint63 a) as [l1 g1]; [rewrite e1; nia|exact hl|].
    destruct (IHd (2 * i + 1)%uint63 _ ltac:(rewrite e2; nia) l1) as [l2 g2]. split. exact l2.
    intros j hj. rewrite g2, g1, e1, e2 by exact hj.
    destruct (N.leb_spec ((2 * nn i + 1) * p) (nn j)), (N.ltb_spec (nn j) ((2 * nn i + 1) * p + p)), (N.leb_spec (2 * nn i * p) (nn j)),
      (N.ltb_spec (nn j) (2 * nn i * p + p)), (N.leb_spec (nn i * (2 * p)) (nn j)), (N.ltb_spec (nn j) (nn i * (2 * p) + 2 * p));
      cbn [andb]; try reflexivity; nia.
Qed.

Lemma tab_get j : nn j < 1048576 -> tab.[j] = entry j.
Proof.
  intro h. unfold tab. destruct (fill_ok 20 0%uint63 (make 1048576 0%uint63)) as [_ g].
  - discriminate.
  - rewrite length_make. reflexivity.
  - rewrite g by exact h. change (nn 0) with 0. change (2 ^ N.of_nat 20) with 1048576.
    destruct (N.leb_spec (0 * 1048576) (nn j)), (N.ltb_spec (nn j) (0 * 1048576 + 1048576)); try lia; reflexivity.
Qed.

Lemma u8_ok : SpI 3 (u8 tab).
Proof.
  intros c Q v inp hc hQ hi. change (2 ^ 3) with 8 in *. change (2 ^ 8) with 256 in hQ.
  assert (hp : 2 ^ nn c <= 2 ^ 8) by (apply N.pow_le_mono_r; lia). change (2 ^ 8) with 256 in hp.
  assert (p63 : 2 ^ 40 < 2 ^ 63) by reflexivity. change (2 ^ 40) with 1099511627776 in p63.
  assert (hv : nn (v land 7)%uint63 = nn v mod 8) by exact (nn_mod v 8 3 eq_refl).
  assert (vl : nn v mod 8 < 8) by (apply N.mod_lt; discriminate).
  assert (a1 : nn (Q << 12)%uint63 = nn Q * 4096) by (rewrite (nn_shl' _ _ 8), N.shiftl_mul_pow2; [reflexivity|exact hQ|discriminate]).
  assert (a2 : nn ((v land 7) << 9)%uint63 = nn v mod 8 * 512).
  { rewrite (nn_shl' _ _ 3), N.shiftl_mul_pow2, hv; [reflexivity|rewrite hv; exact vl|discriminate]. }
  assert (a3 : nn (1 << c)%uint63 = 2 ^ nn c) by (rewrite (nn_shl' _ _ 1); [apply one_shl|reflexivity|lia]).
  unfold u8. set (i := ((Q << 12) + ((v land 7) << 9) + (1 << c) + inp)%uint63).
  assert (ei : nn i = nn Q * 4096 + nn v mod 8 * 512 + 2 ^ nn c + nn inp).
  { assert (b1 : nn ((Q << 12) + ((v land 7) << 9))%uint63 = nn Q * 4096 + nn v mod 8 * 512) by (rewrite nn_add; rewrite a1, a2; lia).
    assert (b2 : nn ((Q << 12) + ((v land 7) << 9) + (1 << c))%uint63 = nn Q * 4096 + nn v mod 8 * 512 + 2 ^ nn c) by (rewrite nn_add; rewrite b1, a3; lia).
    unfold i. rewrite nn_add; rewrite b2; lia. }
  rewrite tab_get by lia. unfold entry.
  assert (r : nn (i land 511)%uint63 = 2 ^ nn c + nn inp).
  { rewrite (nn_mod i 512 9 eq_refl : nn (i land 511)%uint63 = nn i mod 2 ^ 9), ei. apply (mod_eq _ _ (nn Q * 8 + nn v mod 8)); change (2 ^ 9) with 512; lia. }
  assert (ec : lg2 9 (i land 511) = c).
  { apply nn_inj, lg2_ok; rewrite ?r, ?N.pow_add_r; change (2 ^ 1) with 2; lia. }
  assert (eQ : (i >> 12)%uint63 = Q).
  { apply nn_inj. rewrite nn_shr, N.shiftr_div_pow2, ei. change (2 ^ nn 12) with 4096. apply (div_eq _ _ _ (nn v mod 8 * 512 + 2 ^ nn c + nn inp)); lia. }
  assert (ev : nn ((i >> 9) land 7)%uint63 = nn v mod 8).
  { rewrite (nn_mod (i >> 9)%uint63 8 3 eq_refl : nn ((i >> 9) land 7)%uint63 = nn (i >> 9)%uint63 mod 2 ^ 3), nn_shr, N.shiftr_div_pow2, ei. change (2 ^ nn 9) with 512. change (2 ^ 3) with 8.
    rewrite (div_eq _ _ (nn Q * 8 + nn v mod 8) (2 ^ nn c + nn inp)) by lia. apply (mod_eq _ _ (nn Q)); lia. }
  assert (ex : (i land 511 - (1 << c))%uint63 = inp) by (apply nn_inj; rewrite nn_sub; rewrite r, a3; lia).
  cbn zeta. rewrite ec, eQ, ex.
  assert (s := s8_ok c Q ((i >> 9) land 7)%uint63 inp hc hQ hi). change (2 ^ 3) with 8 in s. destruct s8 as [o A B E Z]. cbn [SpR] in s.
  assert (b1 := s_out _ _ _ _ _ _ _ _ _ _ s). assert (b2 := s_A _ _ _ _ _ _ _ _ _ _ s). assert (b3 := s_B _ _ _ _ _ _ _ _ _ _ s).
  assert (b4 := s_E _ _ _ _ _ _ _ _ _ _ s). assert (b5 := s_Z _ _ _ _ _ _ _ _ _ _ s).
  rewrite pack_ok by lia. cbn [SpR].
  destruct s. split; auto. intros xs cg sz. apply s_run; [exact cg|]. rewrite ev, N.Div0.mod_mod. exact sz.
Qed.

Lemma u32_ok : SpI 5 (u32 tab).
Proof. apply (step_ok 4); [reflexivity|lia|]. apply (step_ok 3); [reflexivity|lia|]. exact u8_ok. Qed.
