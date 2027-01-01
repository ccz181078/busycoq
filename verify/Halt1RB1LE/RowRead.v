(** [read] reads letters as [RowPoly.rows] does. *)
From Coq Require Import Arith ZArith NArith List Bool Lia Uint63 PArray.
From Halt1RB1LE Require Import RowPoly RowTree RowTreeOk RowStep.
Import ListNotations.
Open Scope N_scope.
#[local] Hint Resolve wf_O wf_nd : wf.

(** ** [32 * 2^d] letters *)
Definition SpT (d : nat) (c Q v inp : N) (r : RT) : Prop := let '(rt o A B E Z) := r in
  wf d o /\ wf d A /\ wf d B /\ Sp (sz d) c Q v inp (val d o) (val d A) (val d B) (nn E) (nn Z).

Lemma fold_pair a b h : a < 2 ^ h -> fold (a ^^ (b << h)) h = a ^^ b.
Proof. intro. unfold fold. bt. Qed.
Lemma turn_pair a b h s : s <= h -> a < 2 ^ h -> b < 2 ^ h ->
  low (fold ((a ^^ (b << h)) << s) (2 * h)) h = low (a << s) h ^^ (b >> (h - s)).
Proof. intros. unfold fold. bt. Qed.
Lemma turn_one a h s : s < 2 * h -> a < 2 ^ h ->
  low (fold (a << s) (2 * h)) h = if s <=? h then low (a << s) h else a >> (2 * h - s).
Proof. intros. unfold fold. destruct (N.leb_spec s h); bt. Qed.
Lemma two_part a s h : s <= h -> a < 2 ^ h -> low (a << s) h ^^ ((a >> (h - s)) << h) = a << s.
Proof. intros. bt. Qed.

Lemma comb3 a b s h : s <= h -> a < 2 ^ h ->
  low (a << s) h ^^ b ^^ (((a >> (h - s)) ^^ b) << h) = (a << s) ^^ b ^^ (b << h).
Proof.
  intros. rewrite shl_xor. transitivity ((low (a << s) h ^^ ((a >> (h - s)) << h)) ^^ (b ^^ (b << h))). xx. rewrite two_part by assumption. xx.
Qed.

Lemma fnl d z a s x : nn z = sz d -> wf d a -> wf d x -> nn s <= sz d ->
  wf d (fn d z a Em s x) /\ val d (fn d z a Em s x) = low (val d a << nn s) (sz d) ^^ val d x.
Proof. intros. destruct (fn_ok d z a Em s x) as [p q]; auto with wf. split. exact p. rewrite q, val_O, N.shiftr_0_l. xx. Qed.
Lemma fnr d z b s x : nn z = sz d -> wf d b -> wf d x -> nn s <= sz d ->
  wf d (fn d z Em b s x) /\ val d (fn d z Em b s x) = (val d b >> (sz d - nn s)) ^^ val d x.
Proof. intros. destruct (fn_ok d z Em b s x) as [p q]; auto with wf. split. exact p. rewrite q, val_O, N.shiftl_0_l. unfold low. rewrite N.Div0.mod_0_l. xx. Qed.

Lemma big_ok d : forall z c Q v inp, nn z = sz d -> sz d <= 2 ^ 60 -> nn c <= sz d -> wf d Q -> wf d inp -> val d inp < 2 ^ nn c ->
  SpT d (nn c) (val d Q) (nn v) (val d inp) (big tab d z c Q v inp).
Proof.
  induction d; intros z c Q v inp hz h60 hc wQ wi hin.
  - cbn [big]. assert (s := u32_ok c (lf Q) v (lf inp) hc wQ hin). destruct u32 as [o A B E Z]. cbn [SpT SpR wf val lf] in *.
    change (2 ^ 5) with (sz 0) in s.
    split; [|split; [|split]]; [eapply lt_le; [eapply s_out; exact s|exact hc]|eapply lt_le; [eapply s_A; exact s|exact hc]|
      eapply lt_le; [eapply s_B; exact s|exact hc]|exact s].
  - cbn [big]. set (h := (z >> 1)%uint63). assert (hh : nn h = sz d) by (apply half_ok; exact hz).
    rewrite sz_S in *. assert (h32 := sz_32 d). assert (p63 : 2 ^ 63 = 8 * 2 ^ 60) by reflexivity.
    destruct wQ as [q0 q1], wi as [i0 i1].
    assert (lq0 := val_lt _ _ q0). assert (lq1 := val_lt _ _ q1). assert (li0 := val_lt _ _ i0). assert (li1 := val_lt _ _ i1).
    destruct (tx_ok _ _ _ q0 q1) as [wq eq]. set (q := tx d (lo Q) (hi Q)) in *.
    assert (fq : fold (val (S d) Q) (sz d) = val d q) by (rewrite eq; apply fold_pair; exact lq0).
    assert (ilo : low (val (S d) inp) (sz d) = val d (lo inp)) by (cbn [val]; bt).
    assert (ihi : val (S d) inp >> sz d = val d (hi inp)) by (cbn [val]; bt).
    destruct (leb_nn c h) as [l|l]; rewrite hh in l.
    { assert (z1 : val d (hi inp) = 0).
      { rewrite <- ihi. assert (u : val (S d) inp >> sz d < 2 ^ 0) by (eapply shr_lt; [exact hin|lia]). change (2 ^ 0) with 1 in u. lia. }
      assert (e : val (S d) inp = val d (lo inp)) by (cbn [val]; rewrite z1, N.shiftl_0_l; xx).
      rewrite e in *. specialize (IHd h c q v (lo inp) hh ltac:(lia) l wq i0 hin). destruct big as [o A B E Z].
      destruct IHd as [w1 [w2 [w3 s]]]. split; [auto with wf|]. split; [auto with wf|]. split; [auto with wf|].
      rewrite sz_S, !val_nd, !val_O, N.shiftl_0_l, !N.lxor_0_r. apply Sp_weak. apply sz_pos. rewrite fq. exact s. }
    assert (s1 := IHd h h q v (lo inp) hh ltac:(lia) ltac:(lia) wq i0 ltac:(rewrite hh; exact li0)).
    destruct (big tab d h h q v (lo inp)) as [o1 A1 B1 E1 Z1]. rewrite hh in s1. destruct s1 as [w1 [w2 [w3 s1]]].
    assert (l1 := s_A _ _ _ _ _ _ _ _ _ _ s1). assert (l2 := s_B _ _ _ _ _ _ _ _ _ _ s1).
    assert (l3 := s_E _ _ _ _ _ _ _ _ _ _ s1). assert (l4 := s_Z _ _ _ _ _ _ _ _ _ _ s1).
    cbn zeta. set (v1 := (v + E1 - Z1)%uint63).
    assert (ez : 2 * sz d = 2 ^ (6 + N.of_nat d)) by (unfold sz; rewrite <- N.pow_succ_r'; f_equal; lia).
    assert (d63 : 6 + N.of_nat d <= 63) by (apply (N.pow_le_mono_r_iff 2); [lia|]; rewrite <- ez; lia).
    assert (ew : nn (v1 land (z - 1))%uint63 = nn v1 mod (2 * sz d)) by (rewrite ez; apply nn_mod; rewrite <- ez; exact hz).
    set (w := (v1 land (z - 1))%uint63) in *.
    assert (wl : nn w < 2 * sz d) by (rewrite ew; apply N.mod_lt; lia).
    destruct (fn_ok d h (lo Q) (hi Q) E1 A1 hh q0 q1 w2 l3) as [n1 n2]. set (N1 := fn d h (lo Q) (hi Q) E1 A1) in *.
    set (N2 := if (w <=? h)%uint63 then _ else _).
    set (N0 := fold (val (S d) Q << nn E1) (2 * sz d) ^^ val d A1 ^^ fold (val d B1 << nn w) (2 * sz d)).
    assert (hN : wf d N2 /\ val d N2 = low N0 (sz d)).
    { unfold N0. rewrite !low_xor, (low_id (val d A1)) by exact l1. cbn [val]. rewrite turn_pair, turn_one by assumption.
      unfold N2. destruct (leb_nn w h) as [g|g]; rewrite hh in g.
      - destruct (fnl d h B1 w N1) as [p1 p2]; auto. split. exact p1. rewrite p2, n2. destruct (N.leb_spec (nn w) (sz d)); [xx|lia].
      - assert (e : nn (w - h)%uint63 = nn w - sz d) by (rewrite nn_sub, hh; lia).
        destruct (fnr d h B1 (w - h)%uint63 N1) as [p1 p2]; auto; [lia|]. split. exact p1.
        rewrite p2, n2, e. destruct (N.leb_spec (nn w) (sz d)); [lia|]. replace (sz d - (nn w - sz d)) with (2 * sz d - nn w) by lia. xx. }
    destruct hN as [wN eN]. clearbody N2.
    assert (ec : nn (c - h)%uint63 = nn c - sz d) by (rewrite nn_sub, hh; lia).
    assert (s2 := IHd h (c - h)%uint63 N2 v1 (hi inp) hh ltac:(lia) ltac:(lia) wN i1
      ltac:(rewrite <- ihi, ec; eapply shr_lt; [exact hin|lia])).
    destruct (big tab d h (c - h)%uint63 N2 v1 (hi inp)) as [o2 A2 B2 E2 Z2]. rewrite ec, eN in s2. destruct s2 as [w4 [w5 [w6 s2]]].
    assert (m3 := s_E _ _ _ _ _ _ _ _ _ _ s2). assert (m4 := s_Z _ _ _ _ _ _ _ _ _ _ s2).
    assert (e2 : nn E2 <= sz d) by lia. assert (z2 : nn Z2 <= sz d) by lia.
    destruct (fnl d h A1 E2 A2 hh w2 w5 e2) as [a1 a2]. destruct (fnr d h A1 E2 A2 hh w2 w5 e2) as [a3 a4].
    destruct (fnl d h B1 Z2 B2 hh w3 w6 z2) as [b1 b2]. destruct (fnr d h B1 Z2 B2 hh w3 w6 z2) as [b3 b4].
    split; [auto with wf|]. split; [auto with wf|]. split; [auto with wf|].
    rewrite sz_S, !val_nd, a2, a4, b2, b4, !nn_add by lia.
    rewrite !comb3 by assumption.
    apply Sp_comb with (k := 5 + N.of_nat d) (v1 := nn v1) (N0 := N0); change (2 ^ (5 + N.of_nat d)) with (sz d).
    + lia.
    + rewrite fq, ilo. exact s1.
    + rewrite ez. apply wrap. exact d63.
    + apply xor_lt; [apply xor_lt|]; [apply fold_lt; eapply shl_lt; [apply (val_lt (S d)); split; assumption|rewrite sz_S; lia]
        |eapply lt_le; [exact l1|lia]|apply fold_lt; eapply shl_lt; [exact l2|lia]].
    + apply Cg_xor; [apply Cg_xor; [apply Cg_fold|apply Cg_refl]|]. eapply Cg_trans; [|apply Cg_fold]. rewrite ew. apply Cg_mod. lia.
    + rewrite ihi. exact s2.
Qed.

(** ** Division *)
Lemma dv_ok j k : forall t u, wf (k + j) t -> wf j u -> let '(q, u') := dv j k t u in wf (k + j) q /\ wf j u' /\
  val (k + j) t ^^ (val j u << sz (k + j)) = val (k + j) q ^^ (val (k + j) q << sz j) ^^ val j u'.
Proof.
  induction k; intros t u ht hu.
  - assert (q : let '(q, u') := (u, tx j t u) in wf (0 + j) q /\ wf j u' /\
      val (0 + j) t ^^ (val j u << sz (0 + j)) = val (0 + j) q ^^ (val (0 + j) q << sz j) ^^ val j u').
    { cbn [Nat.add] in *. destruct (tx_ok _ _ _ ht hu) as [p1 p2]. split. exact hu. split. exact p1. rewrite p2. xx. }
    destruct t, u; try exact q. cbn [dv]. split; [apply wf_O|]. split; [apply wf_O|]. rewrite !val_O, !N.shiftl_0_l. reflexivity.
  - cbn [Nat.add] in *. destruct ht as [t0 t1].
    assert (h1 := IHk _ _ t1 hu). assert (h0 := fun u hu => IHk (lo t) u t0 hu). clear IHk.
    assert (q : let '(q, u') := (let '(b, u) := dv j k (hi t) u in let '(a, u) := dv j k (lo t) u in (nd a b, u)) in
      wf (S (k + j)) q /\ wf j u' /\ val (S (k + j)) t ^^ (val j u << sz (S (k + j))) = val (S (k + j)) q ^^ (val (S (k + j)) q << sz j) ^^ val j u').
    { destruct dv as [b u1]. destruct h1 as [b1 [b2 b3]]. specialize (h0 u1 b2). destruct dv as [a u2]. destruct h0 as [a1 [a2 a3]].
      split. apply wf_nd; assumption. split. exact a2. rewrite val_nd. cbn [val]. rewrite sz_S.
      transitivity (val (k + j) (lo t) ^^ ((val (k + j) (hi t) ^^ (val j u << sz (k + j))) << sz (k + j))).
      { rewrite shl_xor, shl_shl. replace (sz (k + j) + sz (k + j)) with (2 * sz (k + j)) by lia. xx. }
      rewrite b3. transitivity ((val (k + j) (lo t) ^^ (val j u1 << sz (k + j))) ^^ ((val (k + j) b ^^ (val (k + j) b << sz j)) << sz (k + j))).
      { rewrite !shl_xor. xx. }
      rewrite a3, !shl_xor, !shl_shl, (N.add_comm (sz j)). xx. }
    destruct t, u; try exact q. cbn [dv]. split; [apply (wf_O (S (k + j)))|]. split; [apply wf_O|]. rewrite !val_O, !N.shiftl_0_l. reflexivity.
Qed.

(** The quotient by [1 + x^m] is what the equation says. *)
Lemma quot m X q u : 0 < m -> u < 2 ^ m -> X ^^ (X << m) = q ^^ (q << m) ^^ u -> q = X.
Proof.
  intros h0 hu e. symmetry. apply N.lxor_eq. assert (X ^^ q < 2 ^ 0).
  { apply (half_lt _ m). exact h0. rewrite N.add_0_r, shl_xor.
    replace (X ^^ q ^^ ((X << m) ^^ (q << m))) with u. exact hu.
    transitivity ((q ^^ (q << m) ^^ u) ^^ (q ^^ (q << m))). xx. rewrite <- e. xx. }
  change (2 ^ 0) with 1 in H. lia.
Qed.

Definition R (a y : N) := y ^^ (y >> a).
Lemma R_comm a b y : R a (R b y) = R b (R a y).
Proof. unfold R. rewrite !shr_xor, !shr_shr, (N.add_comm b). xx. Qed.
Lemma R_sq a y : R a (R a y) = R (2 * a) y.
Proof. unfold R. rewrite !shr_xor, !shr_shr. replace (2 * a) with (a + a) by lia. xx. Qed.
Lemma und_ok m y : 1 <= nn m <= 16 -> nn y < 2 ^ 32 -> nn (und m y) < 2 ^ 32 /\ nn (und m y) ^^ (nn (und m y) >> nn m) = nn y.
Proof.
  intros hm hy. assert (p : 1000 < 2 ^ 63) by reflexivity.
  assert (e : nn (und m y) = R (16 * nn m) (R (8 * nn m) (R (4 * nn m) (R (2 * nn m) (R (nn m) (nn y)))))).
  { assert (Rs : forall y s, nn (y lxor (y >> s))%uint63 = R (nn s) (nn y)) by (intros; unfold R; rewrite nn_xor, nn_shr; reflexivity).
    unfold und. cbn zeta. rewrite !Rs, !nn_mul by (change (nn 2) with 2; change (nn 4) with 4; change (nn 8) with 8; change (nn 16) with 16; lia).
    reflexivity. }
  assert (lt : forall a z, z < 2 ^ 32 -> R a z < 2 ^ 32) by (intros; apply xor_lt; [assumption|eapply shr_lt; [eassumption|lia]]).
  split. rewrite e. auto 10.
  change (R (nn m) (nn (und m y)) = nn y). rewrite e.
  rewrite (R_comm (nn m) (16 * nn m)), (R_comm (nn m) (8 * nn m)), (R_comm (nn m) (4 * nn m)), (R_comm (nn m) (2 * nn m)), R_sq.
  rewrite R_sq. replace (2 * (2 * nn m)) with (4 * nn m) by lia. rewrite R_sq. replace (2 * (4 * nn m)) with (8 * nn m) by lia.
  rewrite R_sq. replace (2 * (8 * nn m)) with (16 * nn m) by lia. rewrite R_sq. unfold R.
  replace (nn y >> (2 * (16 * nn m))) with 0. apply N.lxor_0_r.
  assert (nn y >> (2 * (16 * nn m)) < 2 ^ 0) by (eapply shr_lt; [exact hy|lia]). change (2 ^ 0) with 1 in H. lia.
Qed.

Lemma ds_leaf m x u : 1 <= m <= 16 -> x < 2 ^ 32 -> u < 2 ^ 32 -> forall y, y < 2 ^ 32 -> y ^^ (y >> m) = (x >> m) ^^ low (u << (32 - m)) 32 ->
  x ^^ (low u m << 32) = y ^^ (y << m) ^^ low (x ^^ y) m.
Proof.
  intros hm hx hu y hy e. apply N.bits_inj. intro j.
  assert (g := f_equal (fun z => N.testbit z (j - m)) e). cbn beta in g. revert g.
  repeat first [rewrite N.lxor_spec | rewrite tb_low | rewrite tb_shl | rewrite tb_shr].
  destruct (N.leb_spec m j), (N.ltb_spec j m), (N.leb_spec 32 j), (N.ltb_spec (j - 32) m), (N.ltb_spec (j - m) 32), (N.leb_spec (32 - m) (j - m)); try lia;
    cbn [andb]; rewrite ?xorb_false_l, ?xorb_false_r;
    repeat match goal with h : ?A < 2 ^ ?k |- context [N.testbit ?A ?i] => rewrite (pow_tb A k i h) by lia end;
    try (replace (j - m + m) with j by lia); try (replace (j - m - (32 - m)) with (j - 32) by lia); rewrite ?xorb_false_l, ?xorb_false_r;
    repeat match goal with |- context [N.testbit ?a ?b] => generalize (N.testbit a b); intro end;
    repeat match goal with b : bool |- _ => destruct b end; cbn; congruence.
Qed.

Lemma ds_ok m d : 1 <= nn m <= 16 -> forall t u, wf d t -> nn u < 2 ^ 32 -> let '(q, u') := ds m d t u in wf d q /\ nn u' < 2 ^ 32 /\
  val d t ^^ (low (nn u) (nn m) << sz d) = val d q ^^ (val d q << nn m) ^^ low (nn u') (nn m).
Proof.
  intro hm. assert (Z0 : forall d, wf d Em /\ nn 0 < 2 ^ 32 /\
    val d Em ^^ (low (nn 0) (nn m) << sz d) = val d Em ^^ (val d Em << nn m) ^^ low (nn 0) (nn m)).
  { intro. split; [apply wf_O|]. split; [reflexivity|]. rewrite val_O. change (nn 0) with 0. rewrite low_id by apply pow_pos. rewrite !N.shiftl_0_l. reflexivity. }
  assert (LF : forall t u, wf 0 t -> nn u < 2 ^ 32 ->
    let y := und m ((lf t >> m) lxor ((u << (32 - m)) land mask))%uint63 in
    wf 0 (Lf y) /\ nn (lf t lxor y)%uint63 < 2 ^ 32 /\
    val 0 t ^^ (low (nn u) (nn m) << sz 0) = val 0 (Lf y) ^^ (val 0 (Lf y) << nn m) ^^ low (nn (lf t lxor y)%uint63) (nn m)).
  { intros t u ht hu y. cbn [wf val lf] in *. change (sz 0) with 32.
    set (w := ((lf t >> m) lxor ((u << (32 - m)) land mask))%uint63) in *.
    assert (ew : nn w = (nn (lf t) >> nn m) ^^ low (nn u << (32 - nn m)) 32).
    { unfold w. rewrite nn_xor, nn_shr, nn_land. change (nn mask) with (2 ^ 32 - 1). rewrite land_ones, nn_shl, low_low, nn_sub by (change (nn 32) with 32; lia). reflexivity. }
    destruct (und_ok m w hm) as [y1 y2]. rewrite ew. apply xor_lt; [eapply shr_lt; [exact ht|lia]|apply low_lt].
    fold y in y1, y2. rewrite nn_xor. split. exact y1. split. apply xor_lt; assumption. apply ds_leaf; try assumption. rewrite y2. exact ew. }
  induction d; intros t u ht hu.
  - specialize (LF t u ht hu). destruct t; cbn [ds]; try exact LF. destruct (eqb_nn u 0) as [e|e].
    + rewrite e. apply Z0.
    + cbn [lf] in LF. replace ((0 >> m) lxor ((u << (32 - m)) land mask))%uint63 with ((u << (32 - m)) land mask)%uint63 in LF.
      2: { apply nn_inj. rewrite nn_xor, nn_shr. change (nn 0) with 0. rewrite N.shiftr_0_l, N.lxor_0_l. reflexivity. }
      set (y := und m ((u << (32 - m)) land mask)%uint63) in *. cbn zeta in LF. replace (0 lxor y)%uint63 with y in LF. exact LF.
      apply nn_inj. rewrite nn_xor. reflexivity.
  - assert (q : let '(q, u') := (let '(b, u) := ds m d (hi t) u in let '(a, u) := ds m d (lo t) u in (nd a b, u)) in
      wf (S d) q /\ nn u' < 2 ^ 32 /\ val (S d) t ^^ (low (nn u) (nn m) << sz (S d)) = val (S d) q ^^ (val (S d) q << nn m) ^^ low (nn u') (nn m)).
    { destruct ht as [t0 t1]. assert (h1 := IHd _ _ t1 hu). destruct ds as [b u1]. destruct h1 as [b1 [b2 b3]].
      assert (h0 := IHd _ _ t0 b2). destruct ds as [a u2]. destruct h0 as [a1 [a2 a3]].
      split. apply wf_nd; assumption. split. exact a2. rewrite val_nd. cbn [val]. rewrite sz_S.
      transitivity (val d (lo t) ^^ ((val d (hi t) ^^ (low (nn u) (nn m) << sz d)) << sz d)).
      { rewrite shl_xor, shl_shl. replace (sz d + sz d) with (2 * sz d) by lia. xx. }
      rewrite b3. transitivity ((val d (lo t) ^^ (low (nn u1) (nn m) << sz d)) ^^ ((val d b ^^ (val d b << nn m)) << sz d)).
      { rewrite !shl_xor. xx. }
      rewrite a3, !shl_xor, !shl_shl, (N.add_comm (nn m)). xx. }
    destruct t; try exact q. cbn [ds]. destruct (eqb_nn u 0) as [e|e]; [|exact q]. rewrite e. apply Z0.
Qed.

Lemma bit_ok c i : bit c i = N.testbit (nn c) (nn i).
Proof.
  unfold bit. assert (e : nn ((c >> i) land 1)%uint63 = N.b2n (N.testbit (nn c) (nn i))).
  { rewrite (nn_mod (c >> i)%uint63 2 1 eq_refl : nn ((c >> i) land 1)%uint63 = nn (c >> i)%uint63 mod 2 ^ 1), nn_shr. change (2 ^ 1) with 2.
    rewrite <- N.bit0_mod, tb_shr. reflexivity. }
  destruct (eqb_nn ((c >> i) land 1) 1) as [h|h]; rewrite e in h; destruct N.testbit; try reflexivity; [discriminate|exfalso; apply h; reflexivity].
Qed.
Lemma mod_bit c i : c mod 2 ^ (i + 1) = N.b2n (N.testbit c i) * 2 ^ i + c mod 2 ^ i.
Proof.
  assert (0 < 2 ^ i) by apply pow_pos. assert (r := N.mod_lt c (2 ^ i) ltac:(lia)). assert (b : N.b2n (N.testbit c i) < 2) by (destruct N.testbit; reflexivity).
  symmetry. rewrite N.pow_add_r. change (2 ^ 1) with 2. apply (N.mod_unique _ _ (c / 2 ^ i / 2)). nia.
  rewrite N.testbit_spec' in *. rewrite (N.div_mod' c (2 ^ i)) at 1. rewrite (N.div_mod' (c / 2 ^ i) 2) at 1. nia.
Qed.

Lemma dvs_ok X c d : forall k (i : int) t, wf (k + d) t -> nn i = 5 + N.of_nat d -> val (k + d) t = D (nn c mod 2 ^ (6 + N.of_nat d)) X ->
  wf (k + d) (dvs d k i c t) /\ val (k + d) (dvs d k i c t) = D (nn c mod 2 ^ 5) X.
Proof.
  assert (st : forall d k (i : int) t, wf (k + d) t -> nn i = 5 + N.of_nat d -> val (k + d) t = D (nn c mod 2 ^ (6 + N.of_nat d)) X ->
    let t' := if bit c i then fst (dv d k t Em) else t in wf (k + d) t' /\ val (k + d) t' = D (nn c mod 2 ^ (5 + N.of_nat d)) X).
  { intros d0 k i t w hj e. rewrite bit_ok, hj. replace (6 + N.of_nat d0) with (5 + N.of_nat d0 + 1) in e by lia. rewrite mod_bit in e.
    destruct N.testbit; cbn [N.b2n] in e.
    - rewrite N.mul_1_l, D_add, D_pow in e. change (2 ^ (5 + N.of_nat d0)) with (sz d0) in *. assert (h := dv_ok d0 k t Em w (wf_O _)). destruct dv as [q u].
      destruct h as [h1 [h2 h3]]. cbn [fst]. split. exact h1. rewrite val_O, N.shiftl_0_l, N.lxor_0_r, e in h3.
      eapply quot; [apply sz_pos|apply val_lt; exact h2|exact h3].
    - rewrite N.mul_0_l, N.add_0_l in e. split; assumption. }
  induction d; intros k i t w hj e; cbn [dvs].
  - apply (st 0%nat); assumption.
  - destruct (st (S d) k i t w hj e) as [h1 h2]. cbn zeta in h1, h2. set (t' := if bit c i then _ else _) in *. clearbody t'.
    rewrite Nat.add_succ_r in *. apply (IHd (S k)). exact h1. rewrite nn_sub; rewrite hj; change (nn 1) with 1; lia.
    cbn [Nat.add]. rewrite h2. f_equal. f_equal. f_equal. lia.
Qed.

Lemma dss_ok X d f : forall m e c t, nn m = 2 ^ e -> e + N.of_nat f <= 5 -> wf d t -> val d t = D (2 ^ e * (nn c mod 2 ^ N.of_nat f)) X ->
  wf d (dss f m d c t) /\ val d (dss f m d c t) = X.
Proof.
  induction f; intros m e c t hm hf w h; cbn [dss].
  - split. exact w. rewrite h. change (2 ^ N.of_nat 0) with 1. rewrite N.mod_1_r, N.mul_0_r. reflexivity.
  - assert (hp := pow_pos e). assert (2 ^ e <= 2 ^ 4) by (apply N.pow_le_mono_r; lia). change (2 ^ 4) with 16 in H.
    assert (hs : nn (c >> 1)%uint63 = nn c / 2) by (rewrite nn_shr, N.shiftr_div_pow2; reflexivity).
    assert (b := bit_ok c 0). unfold bit in b. replace (c >> 0)%uint63 with c in b by (apply nn_inj; rewrite nn_shr; symmetry; apply N.shiftr_0_r).
    change (nn 0) with 0 in b. rewrite b.
    assert (em : nn c mod 2 ^ N.of_nat (S f) = N.b2n (N.testbit (nn c) 0) + 2 * ((nn c / 2) mod 2 ^ N.of_nat f)).
    { rewrite Nat2N.inj_succ, N.pow_succ_r'. rewrite N.Div0.mod_mul_r, N.bit0_mod. reflexivity. }
    rewrite em, N.mul_add_distr_l, D_add, N.mul_assoc, (N.mul_comm (2 ^ e) 2) in h.
    apply (IHf _ (e + 1)); [rewrite nn_mul, hm; change (nn 2) with 2; [rewrite N.pow_add_r; apply N.mul_comm|]; assert (1000 < 2 ^ 63) by reflexivity; lia|lia|..];
      rewrite ?hs, ?N.pow_add_r; change (2 ^ 1) with 2; rewrite ?(N.mul_comm (2 ^ e) 2); destruct N.testbit; cbn [N.b2n] in h;
      rewrite ?N.mul_1_r, ?N.mul_0_r, ?D0 in h; try assumption;
      assert (g := ds_ok m d ltac:(rewrite hm; lia) t 0%uint63 w ltac:(reflexivity)); destruct ds as [q u]; destruct g as [g1 [g2 g3]]; cbn [fst]; try assumption.
    change (nn 0) with 0 in g3. rewrite (low_id 0), N.shiftl_0_l, N.lxor_0_r, h, D_pow, hm in g3 by apply pow_pos.
    eapply quot; [|apply low_lt|exact g3]. exact hp.
Qed.
