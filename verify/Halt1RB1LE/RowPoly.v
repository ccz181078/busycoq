(** A row of counters is a polynomial over F2, and a block of letters acts on it by shifts and xors. *)
From Coq Require Import Arith NArith List Bool Lia.
Import ListNotations.
Open Scope N_scope.

(** ** The law for one letter *)
(** The letters are [G = true] and [Z = false].  A counter that has read [a] letters [G] since its last reset reads [G] as [Z] and becomes
    [a + 1]; it reads [Z] as [G] and is replaced by [a] fresh counters. *)
Definition one (l : bool) (a : nat) : bool * list nat := if l then (false, [S a]) else (true, repeat O a).
Fixpoint row (l : bool) (r : list nat) : bool * list nat :=
  match r with [] => (l, []) | a :: r => let '(o, q) := row (fst (one l a)) r in (o, snd (one l a) ++ q) end.
Fixpoint rows (t : list bool) (r : list nat) : list bool * list nat :=
  match t with [] => ([], r) | l :: t => let '(o, r) := row l r in let '(p, r) := rows t r in (o :: p, r) end.
Fixpoint size (r : list nat) : N := match r with [] => 0 | a :: r => N.of_nat a + 1 + size r end.
Fixpoint odd (r : list nat) : bool := match r with [] => false | _ :: r => negb (odd r) end.

Notation "a ^^ b" := (N.lxor a b) (at level 50, left associativity) : N_scope.
Notation "a << b" := (N.shiftl a b) (at level 30, no associativity) : N_scope.
Notation "a >> b" := (N.shiftr a b) (at level 30, no associativity) : N_scope.

(** The polynomial: [x^k] for every counter, [k] the size of the counters behind it. *)
Fixpoint pol (r : list nat) : N := match r with [] => 0 | _ :: r => 2 ^ size r ^^ pol r end.

Ltac xx := apply N.bits_inj; intro; rewrite ?N.lxor_spec, ?N.bits_0;
  repeat match goal with |- context [N.testbit ?a ?b] => generalize (N.testbit a b); intro end;
  repeat match goal with b : bool |- _ => destruct b end; reflexivity.

Lemma shl_xor a b s : (a ^^ b) << s = (a << s) ^^ (b << s). Proof. apply N.shiftl_lxor. Qed.
Lemma shr_xor a b s : (a ^^ b) >> s = (a >> s) ^^ (b >> s). Proof. apply N.shiftr_lxor. Qed.
Lemma shl_shl a s t : (a << s) << t = a << (s + t). Proof. apply N.shiftl_shiftl. Qed.
Lemma shr_shr a s t : (a >> s) >> t = a >> (s + t). Proof. apply N.shiftr_shiftr. Qed.

Lemma tb_shl a s j : N.testbit (a << s) j = (s <=? j) && N.testbit a (j - s).
Proof.
  destruct (N.leb_spec s j); cbn [andb].
  - apply N.shiftl_spec_high'. assumption.
  - apply N.shiftl_spec_low. assumption.
Qed.
Lemma tb_shr a s j : N.testbit (a >> s) j = N.testbit a (j + s). Proof. apply N.shiftr_spec'. Qed.
Lemma lt_pow a k : (forall j, k <= j -> N.testbit a j = false) -> a < 2 ^ k.
Proof.
  intro h. destruct (N.eq_dec a 0) as [->|n]. { apply N.neq_0_lt_0, N.pow_nonzero. discriminate. }
  apply N.log2_lt_pow2. lia. destruct (N.lt_ge_cases (N.log2 a) k) as [|g]; [assumption|].
  specialize (h _ g). rewrite N.bit_log2 in h by assumption. discriminate.
Qed.
Lemma pow_tb a k j : a < 2 ^ k -> k <= j -> N.testbit a j = false.
Proof.
  intros h l. destruct (N.eq_dec a 0) as [->|n]. apply N.bits_0.
  apply N.bits_above_log2. apply N.log2_lt_pow2 in h; lia.
Qed.

(** Multiplication by [(1 + x)^c]. *)
Definition D (c P : N) : N := N.iter c (fun P => P ^^ (P << 1)) P.
Lemma D0 P : D 0 P = P. Proof. reflexivity. Qed.
Lemma D_add a b P : D (a + b) P = D a (D b P). Proof. apply N.iter_add. Qed.
Lemma D1 P : D 1 P = P ^^ (P << 1). Proof. reflexivity. Qed.
Lemma D_S c P : D (N.succ c) P = D c P ^^ (D c P << 1). Proof. apply N.iter_succ. Qed.
Lemma D_xor c a b : D c (a ^^ b) = D c a ^^ D c b.
Proof. induction c using N.peano_ind. reflexivity. rewrite !D_S, IHc, shl_xor. xx. Qed.
Lemma D_shl c a s : D c (a << s) = D c a << s.
Proof. induction c using N.peano_ind. reflexivity. rewrite !D_S, IHc, shl_xor, !shl_shl, (N.add_comm s). reflexivity. Qed.
Lemma D_pow k P : D (2 ^ k) P = P ^^ (P << (2 ^ k)).
Proof.
  revert P. induction k using N.peano_ind; intro P. reflexivity.
  rewrite N.pow_succ_r'; replace (2 * 2 ^ k) with (2 ^ k + 2 ^ k) by lia; rewrite D_add, !IHk, shl_xor, shl_shl. xx.
Qed.

Lemma size_app a b : size (a ++ b) = size a + size b.
Proof. induction a; cbn [size app]; lia. Qed.
Lemma size_rep a : size (repeat O a) = N.of_nat a. Proof. induction a; cbn [size repeat]; lia. Qed.

Lemma pow_shl a s : (2 ^ a) << s = 2 ^ (a + s).
Proof. rewrite N.shiftl_mul_pow2, N.pow_add_r. reflexivity. Qed.
Lemma one_shl s : 1 << s = 2 ^ s. Proof. rewrite N.shiftl_mul_pow2. apply N.mul_1_l. Qed.

Lemma pol_rep a q : D 1 (pol (repeat O a ++ q)) = 2 ^ size q ^^ 2 ^ (size q + N.of_nat a) ^^ D 1 (pol q).
Proof.
  induction a. { cbn [repeat app]. rewrite N.add_0_r. xx. }
  cbn [repeat app pol]. rewrite D_xor, IHa, size_app, size_rep, D1, pow_shl.
  replace (N.of_nat a + size q) with (size q + N.of_nat a) by lia.
  replace (size q + N.of_nat a + 1) with (size q + N.of_nat (S a)) by lia. xx.
Qed.

Definition nb (b : bool) : N := if b then 0 else 1.   (* 1 for the letter Z *)

Lemma out_eq l r : fst (row l r) = xorb l (odd r).
Proof.
  revert l. induction r as [|a r IH]; intro l; cbn [row odd]. destruct l; reflexivity.
  specialize (IH (fst (one l a))). destruct row. cbn [fst] in *. rewrite IH. destruct l, (odd r); reflexivity.
Qed.

Lemma law l r : let '(o, q) := row l r in size q + nb l = size r + nb o /\
  D 1 (pol q) = (pol r << nb o) ^^ nb o ^^ (nb l << size q).
Proof.
  revert l. induction r as [|a r IH]; intro l; cbn [row].
  { split; [reflexivity|]. destruct l; reflexivity. }
  specialize (IH (fst (one l a))). destruct row as [o q]. destruct IH as [h1 h2]. destruct l; cbn [one fst snd nb] in *.
  - cbn [app size pol]. split. lia. rewrite D_xor, h2, D1, shl_xor, !pow_shl, N.shiftl_0_l, one_shl.
    replace (size r + nb o) with (size q + 1) by lia. xx.
  - rewrite pol_rep, h2, size_app, size_rep. cbn [size pol]. split. lia. rewrite shl_xor, pow_shl, N.shiftl_0_l, one_shl.
    replace (size r + nb o) with (size q) by lia. rewrite (N.add_comm (N.of_nat a)). xx.
Qed.

Lemma xor_lt a b k : a < 2 ^ k -> b < 2 ^ k -> a ^^ b < 2 ^ k.
Proof. intros h g. apply lt_pow. intros j l. rewrite N.lxor_spec, !(pow_tb _ k); auto. Qed.
Lemma shl_lt a s k l : a < 2 ^ k -> k + s <= l -> a << s < 2 ^ l.
Proof. intros h g. apply lt_pow. intros j q. rewrite tb_shl, (pow_tb _ k) by (assumption || lia). apply andb_false_r. Qed.
Lemma shr_lt a s k l : a < 2 ^ k -> k <= l + s -> a >> s < 2 ^ l.
Proof. intros h g. apply lt_pow. intros j q. rewrite tb_shr. apply (pow_tb _ k). assumption. lia. Qed.
Lemma lt_le a k l : a < 2 ^ k -> k <= l -> a < 2 ^ l.
Proof. intros h g. eapply N.lt_le_trans. exact h. apply N.pow_le_mono_r. discriminate. exact g. Qed.
Lemma pow_pos k : 0 < 2 ^ k. Proof. apply N.neq_0_lt_0, N.pow_nonzero. discriminate. Qed.
Lemma pol_lt r : pol r < 2 ^ size r.
Proof.
  induction r as [|a r IH]; cbn [pol size]. reflexivity.
  apply xor_lt; [|apply (lt_le _ _ _ IH); lia]. apply N.pow_lt_mono_r; lia.
Qed.

(** The row is determined by its size and its polynomial. *)
Lemma pol_ext r : forall s, size r = size s -> pol r = pol s -> r = s.
Proof.
  assert (T : forall t j, size t <= j -> N.testbit (pol t) j = false) by (intros; eapply pow_tb; [apply pol_lt|assumption]).
  induction r as [|a r IH]; intros [|b s]; cbn [size pol]; intros h g; try lia. reflexivity.
  assert (e : size r = size s).
  { destruct (N.lt_trichotomy (size r) (size s)) as [l|[l|l]]; [|exact l|].
    - apply (f_equal (fun x => N.testbit x (size s))) in g. rewrite !N.lxor_spec, !N.pow2_bits_eqb, N.eqb_refl, !T in g by lia.
      destruct (N.eqb_spec (size r) (size s)); [lia|discriminate].
    - apply (f_equal (fun x => N.testbit x (size r))) in g. rewrite !N.lxor_spec, !N.pow2_bits_eqb, N.eqb_refl, !T in g by lia.
      destruct (N.eqb_spec (size s) (size r)); [lia|discriminate]. }
  rewrite e in g. f_equal. lia. apply IH. exact e.
  transitivity (2 ^ size s ^^ (2 ^ size s ^^ pol r)). xx. rewrite g. xx.
Qed.

(** ** Modulo [1 + x^m] *)
Definition Cg (m P Q : N) : Prop := exists K, P ^^ Q = K ^^ (K << m).
Lemma Cg_refl m P : Cg m P P. Proof. exists 0. rewrite N.lxor_nilpotent. reflexivity. Qed.
Lemma Cg_sym m P Q : Cg m P Q -> Cg m Q P. Proof. intros [K h]. exists K. rewrite N.lxor_comm. exact h. Qed.
Lemma Cg_trans m P Q S : Cg m P Q -> Cg m Q S -> Cg m P S.
Proof.
  intros [K h] [L g]. exists (K ^^ L). rewrite shl_xor. transitivity ((P ^^ Q) ^^ (Q ^^ S)). xx. rewrite h, g. xx.
Qed.
Lemma Cg_xor m P Q S T : Cg m P Q -> Cg m S T -> Cg m (P ^^ S) (Q ^^ T).
Proof.
  intros [K h] [L g]. exists (K ^^ L). rewrite shl_xor. transitivity ((P ^^ Q) ^^ (S ^^ T)). xx. rewrite h, g. xx.
Qed.
Lemma Cg_shl m P Q s : Cg m P Q -> Cg m (P << s) (Q << s).
Proof. intros [K h]. exists (K << s). rewrite <- shl_xor, h, shl_xor, !shl_shl, (N.add_comm m). reflexivity. Qed.
Lemma Cg_half m P Q : Cg (2 * m) P Q -> Cg m P Q.
Proof. intros [K h]. exists (K ^^ (K << m)). rewrite h, shl_xor, shl_shl. replace (2 * m) with (m + m) by lia. xx. Qed.
Lemma Cg_wrap m P : Cg m (P << m) P. Proof. exists P. xx. Qed.
Lemma Cg_wraps m P q : Cg m (P << (m * q)) P.
Proof.
  induction q using N.peano_ind. { rewrite N.mul_0_r, N.shiftl_0_r. apply Cg_refl. }
  rewrite N.mul_succ_r, <- shl_shl. eapply Cg_trans; [apply Cg_wrap|assumption].
Qed.
Lemma Cg_mod m P w : m <> 0 -> Cg m (P << w) (P << (w mod m)).
Proof.
  intro h. rewrite (N.div_mod' w m) at 1. rewrite N.add_comm, <- shl_shl. apply Cg_wraps.
Qed.

Definition low (x m : N) : N := x mod 2 ^ m.
Lemma tb_low x m j : N.testbit (low x m) j = (j <? m) && N.testbit x j.
Proof.
  unfold low. destruct (N.ltb_spec j m). apply N.mod_pow2_bits_low; assumption. apply N.mod_pow2_bits_high; assumption.
Qed.
Lemma low_lt x m : low x m < 2 ^ m. Proof. apply N.mod_lt, N.pow_nonzero. discriminate. Qed.
Lemma low_id x m : x < 2 ^ m -> low x m = x. Proof. apply N.mod_small. Qed.

(** Equality of bits: cases on where the bit is. *)
Ltac tb := repeat first [rewrite N.lxor_spec | rewrite tb_low | rewrite tb_shl | rewrite tb_shr];
  repeat match goal with
  | |- context [?a <=? ?b] => destruct (N.leb_spec a b)
  | |- context [?a <? ?b] => destruct (N.ltb_spec a b) end;
  cbn [andb]; rewrite ?xorb_false_l, ?xorb_false_r; try reflexivity; try lia.
Ltac bits := apply N.bits_inj; intro; tb.

Lemma low_add x m : low x m ^^ ((x >> m) << m) = x.
Proof. bits. f_equal. lia. Qed.
Definition fold (x m : N) := low x m ^^ (x >> m).
Lemma low_xor a b m : low (a ^^ b) m = low a m ^^ low b m. Proof. bits. Qed.
Lemma Cg_fold m x : Cg m x (fold x m).
Proof.
  rewrite <- (low_add x m) at 1. apply Cg_xor. apply Cg_refl. apply Cg_wrap.
Qed.
Lemma fold_lt x m : x < 2 ^ (2 * m) -> fold x m < 2 ^ m.
Proof. intro h. apply xor_lt. apply low_lt. eapply shr_lt. exact h. lia. Qed.

Lemma half_lt M h k : 0 < h -> M ^^ (M << h) < 2 ^ (h + k) -> M < 2 ^ k.
Proof.
  intros h0 b. apply lt_pow. intros j hj.
  destruct (N.lt_ge_cases (N.log2 M) j) as [l|l]. apply N.bits_above_log2; assumption.
  destruct (N.eq_dec M 0) as [->|n]. apply N.bits_0.
  exfalso. assert (e : N.testbit (M ^^ (M << h)) (N.log2 M + h) = false) by (eapply pow_tb; [exact b|lia]).
  revert e. rewrite N.lxor_spec, tb_shl, N.bits_above_log2, N.add_sub, N.bit_log2 by (assumption || lia).
  destruct (N.leb_spec h (N.log2 M + h)); [discriminate|lia].
Qed.

Lemma cancel h P N0 : 0 < h -> N0 < 2 ^ (2 * h) -> Cg (2 * h) (P ^^ (P << h)) N0 -> Cg h P (low N0 h).
Proof.
  intros h0 hN [K e]. set (M := P ^^ K ^^ (K << h)).
  assert (hM : N0 = M ^^ (M << h)).
  { transitivity ((P ^^ (P << h)) ^^ (P ^^ (P << h) ^^ N0)). xx. rewrite e. unfold M.
    rewrite !shl_xor, shl_shl. replace (2 * h) with (h + h) by lia. xx. }
  assert (hl : M < 2 ^ h) by (apply (half_lt M h h h0); rewrite <- hM; replace (h + h) with (2 * h) by lia; exact hN).
  assert (e2 : low N0 h = M).
  { rewrite hM. apply N.bits_inj. intro j. tb. symmetry. apply (pow_tb _ h); assumption. }
  rewrite e2. exists K. unfold M. xx.
Qed.

(** ** Letters *)
Definition lets (c x : N) : list bool := map (fun j => N.testbit x (N.of_nat j)) (seq 0 (N.to_nat c)).
Lemma lets_congr c x y : (forall j, j < c -> N.testbit x j = N.testbit y j) -> lets c x = lets c y.
Proof. intro h. apply map_ext_in. intros j i. apply in_seq in i. apply h. lia. Qed.
Lemma lets_add a b x : lets (a + b) x = lets a x ++ lets b (x >> a).
Proof.
  unfold lets. rewrite N2Nat.inj_add, seq_app, map_app. f_equal. cbn [Nat.add].
  assert (h : forall n s, map (fun j => N.testbit x (N.of_nat j)) (seq (N.to_nat a + s) n) =
    map (fun j => N.testbit (x >> a) (N.of_nat j)) (seq s n)).
  { induction n; intro s; [reflexivity|]. cbn [seq map]. f_equal. rewrite tb_shr. f_equal. lia. rewrite <- IHn, Nat.add_succ_r. reflexivity. }
  rewrite <- h, Nat.add_0_r. reflexivity.
Qed.
Lemma lets_low c x : lets c (low x c) = lets c x. Proof. apply lets_congr. intros. tb. Qed.
Lemma lets_join a b x y : x < 2 ^ a -> lets (a + b) (x ^^ (y << a)) = lets a x ++ lets b y.
Proof.
  intro h. rewrite lets_add. f_equal; apply lets_congr; intros j l; tb. rewrite (pow_tb x a), xorb_false_l, N.add_sub by (assumption || lia). reflexivity.
Qed.
Lemma rows_app t u r : rows (t ++ u) r = (fst (rows t r) ++ fst (rows u (snd (rows t r))), snd (rows u (snd (rows t r)))).
Proof.
  revert r. induction t as [|l t IH]; intro r; cbn [app rows]. destruct rows; reflexivity.
  destruct (row l r) as [o q]. rewrite IH. destruct (rows t q). cbn [fst snd]. reflexivity.
Qed.

(** ** Blocks *)
(** What [c] letters do to every row whose polynomial is [Q] modulo [1 + x^m] and whose size is [v] modulo [m]: the letters written, two
    polynomials, the numbers of [Z] written and read. *)
Record Sp (m c Q v inp out A B E Z : N) : Prop := {
  s_out : out < 2 ^ c; s_A : A < 2 ^ c; s_B : B < 2 ^ c; s_E : E <= c; s_Z : Z <= c;
  s_run : forall xs, Cg m (pol xs) Q -> size xs mod m = v mod m ->
    fst (rows (lets c inp) xs) = lets c out /\ size (snd (rows (lets c inp) xs)) + Z = size xs + E /\
    D c (pol (snd (rows (lets c inp) xs))) = (pol xs << E) ^^ A ^^ (B << size (snd (rows (lets c inp) xs))) }.

Lemma Sp_nil m Q v inp : Sp m 0 Q v inp 0 0 0 0 0.
Proof.
  split; try reflexivity. intros xs _ _. cbn [lets rows seq map N.to_nat fst snd]. split; [reflexivity|]. split; [reflexivity|].
  rewrite D0, N.shiftl_0_r, N.shiftl_0_l. xx.
Qed.

Lemma odd_cg xs : Cg 1 (pol xs) (N.b2n (odd xs)).
Proof.
  induction xs as [|a xs IH]. apply Cg_refl. cbn [pol odd].
  assert (h := Cg_xor _ _ _ _ _ (Cg_wraps 1 1 (size xs)) IH). rewrite N.mul_1_l, one_shl in h. destruct (odd xs); exact h.
Qed.
Lemma cg_one P Q : P < 2 -> Q < 2 -> Cg 1 P Q -> P = Q.
Proof.
  intros hP hQ [K e]. assert (K < 2 ^ 0). { apply (half_lt K 1 0). lia. rewrite <- e. apply (xor_lt _ _ 1); assumption. }
  change (2 ^ 0) with 1 in H. replace K with 0 in e by lia. apply N.lxor_eq. exact e.
Qed.

Lemma one_ok Q v inp : Q < 2 -> let o := (inp mod 2) ^^ Q in Sp 1 1 Q v inp o (1 - o) (1 - inp mod 2) (1 - o) (1 - inp mod 2).
Proof.
  intros hQ o. assert (hi : inp mod 2 < 2) by (apply N.mod_lt; discriminate).
  assert (ho : o < 2) by (apply (xor_lt _ _ 1); assumption).
  assert (hh : forall a, 1 - a < 2 /\ 1 - a <= 1) by (intro; lia).
  split; change (2 ^ 1) with 2; try apply hh; [exact ho|]. intros xs cg _.
  assert (q : N.b2n (odd xs) = Q).
  { apply cg_one; [destruct (odd xs); reflexivity|exact hQ|]. exact (Cg_trans _ _ _ _ (Cg_sym _ _ _ (odd_cg xs)) cg). }
  change (lets 1 inp) with [N.testbit inp 0]. change (lets 1 o) with [N.testbit o 0]. cbn [rows].
  assert (a := out_eq (N.testbit inp 0) xs). assert (b := law (N.testbit inp 0) xs). destruct row as [w x]. cbn [fst snd] in *.
  assert (eb : N.b2n (N.testbit inp 0) = inp mod 2) by apply N.bit0_mod.
  subst o w Q. rewrite <- eb. destruct b as [b1 b2]. destruct (N.testbit inp 0), (odd xs); cbn in b1, b2 |- *; auto.
Qed.

Lemma mod_half h a b : a mod (2 * h) = b mod (2 * h) -> a mod h = b mod h.
Proof.
  assert (e : forall a, a mod h = (a mod (2 * h)) mod h).
  { intro c. rewrite (N.div_mod' c (2 * h)) at 1. replace (2 * h * (c / (2 * h)) + c mod (2 * h)) with (c mod (2 * h) + (2 * (c / (2 * h))) * h) by lia.
    apply N.Div0.mod_add. }
  intro q. rewrite (e a), (e b), q. reflexivity.
Qed.

(** Two blocks. *)
Lemma Sp_comb k c Q v inp v1 N0 o1 A1 B1 E1 Z1 o2 A2 B2 E2 Z2 : let h := 2 ^ k in h <= c ->
  Sp h h (fold Q h) v (low inp h) o1 A1 B1 E1 Z1 ->
  (v1 + Z1) mod (2 * h) = (v + E1) mod (2 * h) ->
  N0 < 2 ^ (2 * h) -> Cg (2 * h) ((Q << E1) ^^ A1 ^^ (B1 << v1)) N0 ->
  Sp h (c - h) (low N0 h) v1 (inp >> h) o2 A2 B2 E2 Z2 ->
  Sp (2 * h) c Q v inp (o1 ^^ (o2 << h)) ((A1 << E2) ^^ A2 ^^ (A2 << h)) ((B1 << Z2) ^^ B2 ^^ (B2 << h)) (E1 + E2) (Z1 + Z2).
Proof.
  intros h hc s1 hv hN cN s2. assert (hp : 0 < h) by apply pow_pos.
  assert (kk : forall x, D h x = x ^^ (x << h)) by (intro; apply D_pow). clearbody h.
  destruct s1 as [o1l A1l B1l E1l Z1l s1], s2 as [o2l A2l B2l E2l Z2l s2].
  remember (c - h) as d. assert (c = h + d) by lia. subst c. clear Heqd hc.
  split; try lia.
  - apply xor_lt; [eapply lt_le|eapply shl_lt]; eauto; lia.
  - apply xor_lt; [apply xor_lt|]; [eapply shl_lt|eapply lt_le|eapply shl_lt]; eauto; lia.
  - apply xor_lt; [apply xor_lt|]; [eapply shl_lt|eapply lt_le|eapply shl_lt]; eauto; lia.
  - intros xs cg sz. specialize (s1 xs (Cg_trans _ _ _ _ (Cg_half _ _ _ cg) (Cg_fold h Q)) (mod_half _ _ _ sz)).
    rewrite lets_low in s1. rewrite lets_add, rows_app. destruct (rows (lets h inp) xs) as [p1 x1]. cbn [fst snd] in *.
    destruct s1 as [e1 [n1 d1]].
    assert (szv : size x1 mod (2 * h) = v1 mod (2 * h)).
    { assert (E := N.mod_lt v1 (2 * h) ltac:(lia)). 
      assert (e : (size x1 + Z1) mod (2 * h) = (v1 + Z1) mod (2 * h)).
      { rewrite n1, hv, N.Div0.add_mod, sz, <- N.Div0.add_mod. reflexivity. }
      apply (f_equal (fun a => (a + (2 * h - Z1)) mod (2 * h))) in e. rewrite !N.Div0.add_mod_idemp_l in e.
      replace (size x1 + Z1 + (2 * h - Z1)) with (size x1 + 1 * (2 * h)) in e by lia.
      replace (v1 + Z1 + (2 * h - Z1)) with (v1 + 1 * (2 * h)) in e by lia.
      rewrite !N.Div0.mod_add in e. exact e. }
    assert (bb : Cg (2 * h) (B1 << size x1) (B1 << v1)).
    { eapply Cg_trans. apply Cg_mod. lia. rewrite szv. apply Cg_sym, Cg_mod. lia. }
    assert (c2 : Cg h (pol x1) (low N0 h)).
    { apply cancel; [assumption|assumption|]. rewrite <- kk, d1. eapply Cg_trans; [|exact cN].
      apply Cg_xor; [apply Cg_xor; [apply Cg_shl; exact cg|apply Cg_refl]|exact bb]. }
    specialize (s2 x1 c2 (mod_half _ _ _ szv)). destruct (rows (lets d (inp >> h)) x1) as [p2 x2]. cbn [fst snd] in *.
    destruct s2 as [e2 [n2 d2]]. split; [|split].
    + rewrite e1, e2, lets_join by assumption. reflexivity.
    + lia.
    + rewrite D_add, d2, !D_xor, !D_shl, d1, !kk, !shl_xor, !shl_shl.
      replace (size x1 + E2) with (Z2 + size x2) by lia. rewrite (N.add_comm h (size x2)). xx.
Qed.

Lemma Sp_weak m c Q v inp o A B E Z : 0 < m -> Sp m c (fold Q m) v inp o A B E Z -> Sp (2 * m) c Q v inp o A B E Z.
Proof.
  intros hm [? ? ? ? ? s]. split; auto. intros xs cg sz. apply s. exact (Cg_trans _ _ _ _ (Cg_half _ _ _ cg) (Cg_fold m Q)).
  apply mod_half. exact sz.
Qed.

(** ** Division *)
Lemma D_lt c X n : X < 2 ^ n -> D c X < 2 ^ (n + c).
Proof.
  intro h. induction c using N.peano_ind. rewrite N.add_0_r. exact h.
  rewrite D_S. apply xor_lt; [eapply lt_le|eapply shl_lt]; eauto; lia.
Qed.
(** [y] is [P / (1 + x^m)] if it solves the equation of the quotient and is a number. *)
Lemma D_inj c X Y : D c X = D c Y -> X = Y.
Proof.
  induction c using N.peano_ind. auto. rewrite !D_S. intro e. apply IHc.
  assert (z : (D c X ^^ D c Y) < 2 ^ 0).
  { apply (half_lt _ 1). lia. rewrite shl_xor.
    replace (D c X ^^ D c Y ^^ ((D c X << 1) ^^ (D c Y << 1))) with 0. reflexivity.
    transitivity ((D c X ^^ (D c X << 1)) ^^ (D c Y ^^ (D c Y << 1))). rewrite e, N.lxor_nilpotent. reflexivity. xx. }
  apply N.lxor_eq. change (2 ^ 0) with 1 in z. lia.
Qed.

Lemma rows_nil t : rows t [] = (t, []).
Proof. induction t as [|l t IH]; cbn [rows row]. reflexivity. rewrite IH. reflexivity. Qed.
