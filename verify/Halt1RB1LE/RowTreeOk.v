(** The tree program does what [RowPoly] says. *)
From Coq Require Import Arith ZArith NArith List Bool Lia Uint63 PArray.
From Halt1RB1LE Require Import RowPoly RowTree.
Import ListNotations.
Open Scope N_scope.

Definition nn (x : int) : N := Z.to_N (to_Z x).
Lemma nn_Z x : Z.of_N (nn x) = to_Z x. Proof. apply Z2N.id. apply to_Z_bounded. Qed.
Lemma nn_lt x : nn x < 2 ^ 63.
Proof. apply N2Z.inj_lt. rewrite nn_Z. apply (to_Z_bounded x). Qed.
Lemma nn_inj x y : nn x = nn y -> x = y.
Proof. intro h. apply to_Z_inj. rewrite <- !nn_Z, h. reflexivity. Qed.

Lemma ZN_xor a b : Z.of_N (a ^^ b) = Z.lxor (Z.of_N a) (Z.of_N b). Proof. destruct a, b; reflexivity. Qed.
Lemma ZN_land a b : Z.of_N (N.land a b) = Z.land (Z.of_N a) (Z.of_N b). Proof. destruct a, b; reflexivity. Qed.
Lemma nn_xor x y : nn (x lxor y) = nn x ^^ nn y.
Proof. apply N2Z.inj. rewrite nn_Z, ZN_xor, !nn_Z. apply lxor_spec'. Qed.
Lemma nn_land x y : nn (x land y) = N.land (nn x) (nn y).
Proof. apply N2Z.inj. rewrite nn_Z, ZN_land, !nn_Z. apply land_spec'. Qed.
Lemma nn_shr x s : nn (x >> s)%uint63 = nn x >> nn s.
Proof. apply N2Z.inj. rewrite N.shiftr_div_pow2, nn_Z, N2Z.inj_div, N2Z.inj_pow, !nn_Z. apply lsr_spec. Qed.
Lemma nn_shl x s : nn (x << s)%uint63 = low (nn x << nn s) 63.
Proof.
  unfold low. apply N2Z.inj. rewrite N.shiftl_mul_pow2, nn_Z, N2Z.inj_mod, N2Z.inj_mul, !N2Z.inj_pow, !nn_Z. apply lsl_spec.
Qed.
Lemma nn_shl' x s k : nn x < 2 ^ k -> k + nn s <= 63 -> nn (x << s)%uint63 = nn x << nn s.
Proof. intros h g. rewrite nn_shl. apply low_id. eapply shl_lt; eauto. Qed.
Lemma nn_add x y : nn x + nn y < 2 ^ 63 -> nn (x + y)%uint63 = nn x + nn y.
Proof.
  intro h. apply N2Z.inj. rewrite nn_Z, N2Z.inj_add, !nn_Z, add_spec. apply Z.mod_small.
  apply N2Z.inj_lt in h. rewrite N2Z.inj_add, !nn_Z in h. pose proof (to_Z_bounded x). pose proof (to_Z_bounded y). split. lia. exact h.
Qed.
Lemma nn_sub x y : nn y <= nn x -> nn (x - y)%uint63 = nn x - nn y.
Proof.
  intro h. apply N2Z.inj. rewrite nn_Z, N2Z.inj_sub, !nn_Z, sub_spec by exact h. apply Z.mod_small.
  apply N2Z.inj_le in h. rewrite !nn_Z in h. pose proof (to_Z_bounded x). pose proof (to_Z_bounded y). lia.
Qed.
Lemma nn_mul x y : nn x * nn y < 2 ^ 63 -> nn (x * y)%uint63 = nn x * nn y.
Proof.
  intro h. apply N2Z.inj. rewrite nn_Z, N2Z.inj_mul, !nn_Z, mul_spec. apply Z.mod_small.
  apply N2Z.inj_lt in h. rewrite N2Z.inj_mul, !nn_Z in h. pose proof (to_Z_bounded x). pose proof (to_Z_bounded y). split. nia. exact h.
Qed.
Lemma leb_nn x y : reflect (nn x <= nn y) (x <=? y)%uint63.
Proof.
  apply iff_reflect. rewrite Uint63.leb_spec, <- !nn_Z. lia.
Qed.
Lemma ltb_nn x y : reflect (nn x < nn y) (x <? y)%uint63.
Proof.
  apply iff_reflect. rewrite Uint63.ltb_spec, <- !nn_Z. lia.
Qed.
Lemma eqb_nn x y : reflect (nn x = nn y) (x =? y)%uint63.
Proof.
  apply iff_reflect. rewrite Uint63.eqb_spec. split. apply nn_inj. intros ->. reflexivity.
Qed.
Lemma land_ones x m : N.land x (2 ^ m - 1) = low x m.
Proof. rewrite N.sub_1_r, <- N.ones_equiv. apply N.land_ones. Qed.
Lemma nn_mask x h : nn h < 63 -> nn (x land ((1 << h) - 1))%uint63 = low (nn x) (nn h).
Proof.
  intro hh. assert (0 < 2 ^ nn h) by apply pow_pos.
  assert (e : nn (1 << h)%uint63 = 2 ^ nn h). { rewrite (nn_shl' _ _ 1); [apply one_shl|reflexivity|lia]. }
  rewrite nn_land, nn_sub by (rewrite e; change (nn 1) with 1; lia). rewrite e. apply land_ones.
Qed.
Lemma nn_mod x (m : int) k : nn m = 2 ^ k -> nn (x land (m - 1))%uint63 = nn x mod 2 ^ k.
Proof.
  intro e. assert (0 < 2 ^ k) by apply pow_pos. rewrite nn_land, nn_sub by (rewrite e; change (nn 1) with 1; lia). rewrite e. apply land_ones.
Qed.

(** ** Trees *)
Definition sz (d : nat) : N := 2 ^ (5 + N.of_nat d).
Lemma sz_S d : sz (S d) = 2 * sz d.
Proof. unfold sz. rewrite <- N.pow_succ_r'. f_equal. lia. Qed.
Lemma sz_pos d : 0 < sz d. Proof. apply pow_pos. Qed.
Lemma sz_32 d : 32 <= sz d. Proof. change 32 with (2 ^ 5). apply N.pow_le_mono_r; lia. Qed.
Lemma sz_mono a b : (a <= b)%nat -> sz a <= sz b. Proof. intro. apply N.pow_le_mono_r; lia. Qed.

Fixpoint val (d : nat) (t : T) : N := match d with O => nn (lf t) | S d => val d (lo t) ^^ (val d (hi t) << sz d) end.
Fixpoint wf (d : nat) (t : T) : Prop := match d with O => nn (lf t) < 2 ^ 32 | S d => wf d (lo t) /\ wf d (hi t) end.

Lemma val_O d : val d Em = 0. Proof. induction d; cbn [val lo hi]. reflexivity. rewrite IHd, N.shiftl_0_l. reflexivity. Qed.
Lemma wf_O d : wf d Em. Proof. induction d; cbn [wf lo hi]. reflexivity. split; assumption. Qed.
Lemma val_lt d : forall t, wf d t -> val d t < 2 ^ sz d.
Proof.
  induction d; intros t h. exact h. destruct h as [h1 h2]. rewrite sz_S. cbn [val].
  apply xor_lt; [eapply lt_le|eapply shl_lt]; eauto; lia.
Qed.
Lemma lo_nd a b : lo (nd a b) = a. Proof. destruct a, b; reflexivity. Qed.
Lemma hi_nd a b : hi (nd a b) = b. Proof. destruct a, b; reflexivity. Qed.
Lemma val_nd d a b : val (S d) (nd a b) = val d a ^^ (val d b << sz d). Proof. cbn [val]. rewrite lo_nd, hi_nd. reflexivity. Qed.
Lemma wf_nd d a b : wf d a -> wf d b -> wf (S d) (nd a b). Proof. cbn [wf]. rewrite lo_nd, hi_nd. auto. Qed.
#[local] Hint Resolve wf_O wf_nd : wf.

Lemma tx_ok d : forall a b, wf d a -> wf d b -> wf d (tx d a b) /\ val d (tx d a b) = val d a ^^ val d b.
Proof.
  induction d; intros a b ha hb.
  - assert (q : wf 0 (Lf (lf a lxor lf b)%uint63) /\ val 0 (Lf (lf a lxor lf b)%uint63) = val 0 a ^^ val 0 b).
    { cbn [wf val lf]. rewrite nn_xor. split. apply xor_lt; assumption. reflexivity. }
    destruct a, b; try exact q; cbn [tx]; rewrite ?val_O, ?N.lxor_0_l, ?N.lxor_0_r; auto.
  - assert (q : wf (S d) (Nd (tx d (lo a) (lo b)) (tx d (hi a) (hi b))) /\
      val (S d) (Nd (tx d (lo a) (lo b)) (tx d (hi a) (hi b))) = val (S d) a ^^ val (S d) b).
    { destruct ha as [a1 a2], hb as [b1 b2]. destruct (IHd _ _ a1 b1) as [p1 p2]. destruct (IHd _ _ a2 b2) as [q1 q2].
      cbn [wf val lo hi]. split. split; assumption. rewrite p2, q2, shl_xor. xx. }
    destruct a, b; try exact q; cbn [tx]; rewrite ?val_O, ?N.lxor_0_l, ?N.lxor_0_r; auto.
Qed.

(** Bits of numbers that are bounded: atoms with the same index, or zero. *)
Ltac bt := apply N.bits_inj; let j := fresh "j" in intro j; rewrite ?N.lxor_spec;
  repeat first [rewrite N.lxor_spec | rewrite tb_low | rewrite tb_shl | rewrite tb_shr];
  repeat match goal with
  | |- context [?a <=? ?b] => destruct (N.leb_spec a b); try lia
  | |- context [?a <? ?b] => destruct (N.ltb_spec a b); try lia end;
  cbn [andb]; rewrite ?xorb_false_l, ?xorb_false_r;
  repeat match goal with h : ?A < 2 ^ ?k |- context [N.testbit ?A ?i] => rewrite (pow_tb A k i h) by lia end;
  rewrite ?xorb_false_l, ?xorb_false_r; try reflexivity;
  repeat match goal with |- context [N.testbit ?A ?i] =>
    match goal with |- context [N.testbit A ?l] => tryif constr_eq i l then fail else replace i with l by lia end end;
  repeat match goal with |- context [N.testbit ?a ?b] => generalize (N.testbit a b); intro end;
  repeat match goal with b : bool |- _ => destruct b end; try reflexivity.

Lemma fn_lo h s A0 A1 B0 B1 X0 X1 : s <= h -> A0 < 2 ^ h -> A1 < 2 ^ h -> B0 < 2 ^ h -> B1 < 2 ^ h ->
  low ((A0 ^^ (A1 << h)) << s) (2 * h) ^^ ((B0 ^^ (B1 << h)) >> (2 * h - s)) ^^ (X0 ^^ (X1 << h)) =
  (low (A0 << s) h ^^ (B1 >> (h - s)) ^^ X0) ^^ ((low (A1 << s) h ^^ (A0 >> (h - s)) ^^ X1) << h).
Proof. intros. bt. Qed.
Lemma fn_hi h s A0 A1 B0 B1 X0 X1 : h < s -> s <= 2 * h -> A0 < 2 ^ h -> A1 < 2 ^ h -> B0 < 2 ^ h -> B1 < 2 ^ h ->
  low ((A0 ^^ (A1 << h)) << s) (2 * h) ^^ ((B0 ^^ (B1 << h)) >> (2 * h - s)) ^^ (X0 ^^ (X1 << h)) =
  (low (B1 << (s - h)) h ^^ (B0 >> (h - (s - h))) ^^ X0) ^^ ((low (A0 << (s - h)) h ^^ (B1 >> (h - (s - h))) ^^ X1) << h).
Proof. intros. bt. Qed.

Lemma half_ok (s : int) d : nn s = sz (S d) -> nn (s >> 1)%uint63 = sz d.
Proof. intro h. rewrite nn_shr, h, sz_S, N.shiftr_div_pow2. change (2 ^ nn 1) with 2. rewrite N.mul_comm. apply N.div_mul. discriminate. Qed.

Lemma low_low x a b : a <= b -> low (low x b) a = low x a. Proof. intro. bits. Qed.

Lemma fn_ok d : forall z a b s x, nn z = sz d -> wf d a -> wf d b -> wf d x -> nn s <= sz d ->
  wf d (fn d z a b s x) /\ val d (fn d z a b s x) = low (val d a << nn s) (sz d) ^^ (val d b >> (sz d - nn s)) ^^ val d x.
Proof.
  induction d; intros z a b s x hz ha hb hx hs.
  - set (r := Lf (((lf a << s) land mask) lxor (lf b >> (32 - s)) lxor lf x)%uint63).
    assert (q : wf 0 r /\ val 0 r = low (val 0 a << nn s) (sz 0) ^^ (val 0 b >> (sz 0 - nn s)) ^^ val 0 x).
    { cbn [wf val] in *. unfold r. cbn [lf]. change (sz 0) with 32 in *.
      assert (e : nn (((lf a << s) land mask) lxor (lf b >> (32 - s)) lxor lf x)%uint63 =
        low (nn (lf a) << nn s) 32 ^^ (nn (lf b) >> (32 - nn s)) ^^ nn (lf x)).
      { rewrite !nn_xor, nn_shr, nn_sub by exact hs. change (nn 32) with 32. f_equal. f_equal.
        rewrite nn_land. change (nn mask) with (2 ^ 32 - 1). rewrite land_ones, nn_shl. apply low_low. lia. }
      split; [|exact e]. rewrite e. apply xor_lt; [apply xor_lt|exact hx]. apply low_lt. eapply shr_lt. exact hb. lia. }
    destruct a, b; try exact q. cbn [fn]. split. exact hx. rewrite !val_O, N.shiftl_0_l, N.shiftr_0_l. bits.
  - cbn [fn]. set (h := (z >> 1)%uint63). assert (hh : nn h = sz d) by (apply half_ok; exact hz).
    set (r := if (s <=? h)%uint63 then _ else _).
    assert (q : wf (S d) r /\ val (S d) r = low (val (S d) a << nn s) (sz (S d)) ^^ (val (S d) b >> (sz (S d) - nn s)) ^^ val (S d) x).
    { destruct ha as [a0 a1], hb as [b0 b1], hx as [x0 x1]. rewrite sz_S in *. 
      assert (la0 := val_lt _ _ a0). assert (la1 := val_lt _ _ a1). assert (lb0 := val_lt _ _ b0). assert (lb1 := val_lt _ _ b1).
      unfold r. destruct (leb_nn s h) as [l|l]; rewrite hh in l.
      - destruct (IHd h (lo a) (hi b) s (lo x)) as [p1 p2]; auto. destruct (IHd h (hi a) (lo a) s (hi x)) as [q1 q2]; auto.
        split. apply wf_nd; assumption. rewrite val_nd, p2, q2. cbn [val]. symmetry. apply fn_lo; assumption.
      - assert (e : nn (s - h)%uint63 = nn s - sz d) by (rewrite nn_sub, hh; lia).
        destruct (IHd h (hi b) (lo b) (s - h)%uint63 (lo x)) as [p1 p2]; auto; [lia|].
        destruct (IHd h (lo a) (hi b) (s - h)%uint63 (hi x)) as [q1 q2]; auto; [lia|].
        split. apply wf_nd; assumption. rewrite val_nd, p2, q2, e. cbn [val]. symmetry. apply fn_hi; (assumption || lia). }
    clearbody r. destruct a, b; try exact q. split. exact hx. rewrite !val_O, N.shiftl_0_l, N.shiftr_0_l. bits.
Qed.
