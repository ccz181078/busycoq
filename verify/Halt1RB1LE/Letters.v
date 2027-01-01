(** Words of letters. *)
From Coq Require Import NArith ZArith Uint63 PArray List Bool Lia. Import ListNotations.
From Halt1RB1LE Require Import El RowPoly RowTree RowTreeOk RowStep RowRead RowOk Mach Words Rows Prog Rep Small.
Open Scope N_scope.
Definition WR (w : row) (l : list bool) := exists v, V w (nn (rn w)) v /\ Full w /\ l = lets (nn (rn w)) v.
Lemma lets_len n v : List.length (lets n v) = N.to_nat n. Proof. unfold lets. rewrite map_length, seq_length. reflexivity. Qed.
Lemma WR_len w l : WR w l -> List.length l = N.to_nat (nn (rn w)). Proof. intros (v & _ & _ & ->). apply lets_len. Qed.
Lemma WR0 w l : WR w l -> (rn w =? 0)%uint63 = true -> l = []. Proof. intros h e. apply WR_len in h. rewrite (eqb_t _ _ e) in h. destruct l. reflexivity. discriminate. Qed.
Lemma WR_r0 : WR r0 []. Proof. exists 0. repeat split; discriminate. Qed.
Lemma cat_wr a b c x y : cat a b = Some c -> WR a x -> WR b y -> WR c (y ++ x).
Proof.
  intros h (v & hv & fv & ->) (w & hw & fw & ->). destruct (cat_ok a b c _ _ _ _ h hv hw) as [k f]. assert (e : nn (rn c) = nn (rn a) + nn (rn b)) by apply k.
  exists (v << nn (rn b) ^^ w). rewrite e. split. exact k. split. apply f; assumption. rewrite N.add_comm, N.lxor_comm. symmetry. apply lets_join. apply hw.
Qed.
Lemma ofi_wr n p : nn p < 2 ^ nn n -> nn n <= 62 -> WR (ofi n p) (lets (nn n) (nn p)).
Proof. intros h hn. destruct (ofi_ok n p h hn) as [a b]. exists (nn p). split. exact a. split. exact b. reflexivity. Qed.
(** Two leaves. *)
Definition two (x x2 : int) := nn x ^^ (nn x2 << 32).
Lemma two_wr len x x2 : nn len <= 64 -> nn x < 2 ^ 32 -> nn x2 < 2 ^ 32 -> two x x2 < 2 ^ nn len -> WR (mkrow len 1 (Nd (Lf x) (Lf x2))) (lets (nn len) (two x x2)).
Proof. intros. exists (two x x2). split; [|split; [|reflexivity]]. split. reflexivity. split. reflexivity. split. split; assumption. split. assumption. discriminate. assumption. Qed.
Lemma wr_two w l : WR w l -> nn (rn w) <= 64 -> let t := refit 1 (rd w) (rP w) in let x := lf (lo t) in let x2 := lf (hi t) in
  nn x < 2 ^ 32 /\ nn x2 < 2 ^ 32 /\ two x x2 < 2 ^ nn (rn w) /\ l = lets (nn (rn w)) (two x x2).
Proof.
  intros (v & (_ & <- & w1 & w2 & _) & _ & ->) h. destruct (refit_ok 1 (rd w) (rP w) w1) as [[a0 a1] b]. eapply lt_le. exact w2. change (sz 1) with 64. lia.
  cbv zeta. set (t := refit _ _ _) in *. cbn [val] in b. change (sz 0) with 32 in b. change (nn (lf (lo t)) ^^ (nn (lf (hi t)) << 32)) with (two (lf (lo t)) (lf (hi t))) in b. rewrite b. exact (conj a0 (conj a1 (conj w2 eq_refl))).
Qed.
Lemma halves_wr w a b l : halves w = Some (a, b) -> WR w l -> exists x y, WR a x /\ WR b y /\ l = x ++ y /\ nn (rn b) <> 0 /\ nn (rn a) + nn (rn b) = nn (rn w).
Proof.
  intros h (v & (_ & <- & w1 & w2 & w3) & f & ->). destruct w as [n D t]. cbn [rn rd rP] in *. destruct D as [|d]; [discriminate|]. unfold halves in h. cbv zeta in h. hyp h. injection h as <- <-.
  unfold Full in f. cbn [rn rd] in f. rewrite sz_S in f, w3. assert (sz d <= 2 ^ 44) by (change (2 ^ 45) with (2 * 2 ^ 44) in w3; lia). assert (e1 : nn (32 << inat d)%uint63 = sz d) by (apply size32; eapply N.le_trans; [exact H|discriminate]).
  apply ltb_t in e. rewrite e1 in e. assert (ws : wf d (lo t) /\ wf d (hi t) /\ val (S d) t = val d (lo t) ^^ (val d (hi t) << sz d)) by exact (conj (proj1 w1) (conj (proj2 w1) eq_refl)).
  destruct ws as (k1 & k2 & k3). assert (en : nn (n - (32 << inat d))%uint63 = nn n - sz d) by (rewrite nn_sub; rewrite e1; lia). assert (l0 := val_lt d (lo t) k1).
  assert (hh : val d (hi t) < 2 ^ (nn n - sz d)). { replace (val d (hi t)) with (val (S d) t >> sz d). eapply shr_lt. exact w2. lia. rewrite k3. apply N.bits_inj. intros j. rewrite tb_shr, N.lxor_spec, tb_shl, (pow_tb _ _ _ l0) by lia. destruct (N.leb_spec (sz d) (j + sz d)); [|lia]. rewrite xorb_false_l. cbn [andb]. f_equal. lia. }
  rewrite <- en in hh. destruct (norw_ok _ d (hi t) k2 hh) as [q1 q2]. rewrite en. change (2 ^ 45) with (2 * 2 ^ 44) in w3. lia. exists (lets (sz d) (val d (lo t))), (lets (nn n - sz d) (val d (hi t))).
  split. { exists (val d (lo t)). unfold V, Full. cbn [rn rd rP]. rewrite e1. repeat split; auto. lia. lia. }
  split. { exists (val d (hi t)). split. exact q1. split. exact q2. unfold norw. cbv zeta. cbn [rn]. rewrite en. reflexivity. }
  split. { rewrite k3. replace (nn n) with (sz d + (nn n - sz d)) at 1 by lia. apply lets_join. exact l0. } unfold norw. cbv zeta. cbn [rn]. rewrite en, e1. lia.
Qed.
Section S. Variable tab : array int. Hypothesis readok : forall d len r inp xs, sz d <= 2 ^ 45 -> nn len <= sz d -> wf d inp -> val d inp < 2 ^ nn len -> Rep xs r ->
  size xs + nn len <= 2 ^ 44 -> Reads d xs (nn len) (val d inp) (read tab d len r inp).
Lemma rdw_ok r w o r' c l : rdw tab r w = Some (o, r') -> RC r c -> WR w l -> exists l' c', WR o l' /\ rn o = rn w /\ rd o = rd w /\ RC r' c' /\ Rd c (text l) (text l') c'.
Proof.
  intros h (xs & hx & ->) (v & (_ & <- & w1 & w2 & w3) & f & ->). unfold rdw in h. hyp h. hyp h. apply leb_t in e, e0. rewrite big_v in *.
  assert (k := readok (rd w) (rn w) r (rP w) xs w3 f w1 w2 hx). destruct (read _ _ _ _ _) as [o0 r1]. injection h as <- <-. destruct k as (k1 & k2 & k3 & k4 & _). rewrite (proj1 hx). change (2 ^ 44) with (2 ^ 43 + 2 ^ 43). lia. cbn [fst snd] in *.
  exists (lets (nn (rn w)) (val (rd w) o0)), (cs (snd (rows (lets (nn (rn w)) (val (rd w) (rP w))) xs))). split. exists (val (rd w) o0). split. repeat split; assumption. split. exact f. reflexivity. split. reflexivity. split. reflexivity.
  split. eexists. split. exact k4. reflexivity. rewrite <- k3. apply rows_rd.
Qed.
End S.
Lemma tol_ok n : forall x, tol n x = lets (N.of_nat n) (nn x).
Proof.
  induction n; intros x. reflexivity. cbn [tol]. rewrite IHn. replace (N.of_nat (S n)) with (1 + N.of_nat n) by lia. rewrite lets_add, nn_shr. change (nn 1) with 1. change (lets 1 (nn x)) with [N.testbit (nn x) 0]. cbn [List.app]. f_equal.
  assert (e : nn (x land 1)%uint63 = nn x mod 2) by exact (nn_mod x 2 1 eq_refl). rewrite <- N.bit0_mod in e. destruct (eqb_nn (x land 1)%uint63 1) as [h|h]; rewrite e in h; destruct (N.testbit (nn x) 0); auto; first [discriminate h|elim h; reflexivity].
Qed.
Lemma lst_ok d : forall t, wf d t -> lst d t = lets (sz d) (val d t).
Proof.
  induction d; intros t w. cbn [lst]. rewrite tol_ok. reflexivity.
  destruct w as [w1 w2]. cbn [lst val]. rewrite (IHd _ w1), (IHd _ w2), sz_S. replace (2 * sz d) with (sz d + sz d) by lia. symmetry. apply lets_join. apply val_lt. exact w1.
Qed.
Lemma lets_firstn a b v : a <= b -> firstn (N.to_nat a) (lets b v) = lets a v.
Proof. intros. replace b with (a + (b - a)) by lia. rewrite lets_add, firstn_app, lets_len, Nat.sub_diag, firstn_O, app_nil_r. apply firstn_all2. rewrite lets_len. lia. Qed.
Lemma letters_ok w l : WR w l -> letters w = l.
Proof. intros (v & (_ & <- & w1 & _) & f & ->). unfold letters. rewrite lst_ok by exact w1. apply lets_firstn. exact f. Qed.
Lemma parse_ok : forall u l, parse u = Some l -> u = text l.
Proof.
  fix go 1. intros u l h. destruct u as [|[] u]. injection h as <-. reflexivity.
  - destruct u as [|[] u]; try discriminate h. destruct u as [|[] u]; try discriminate h. destruct u as [|[] u]; try discriminate h. destruct u as [|[] u]; try discriminate h. destruct u as [|[] u]; try discriminate h. destruct u as [|[] u]; try discriminate h. destruct u as [|[] u]; try discriminate h.
    cbn [parse] in h. hyp h. injection h as <-. cbn [text flat_map letter]. rewrite (go _ _ e) at 1. reflexivity.
  - destruct u as [|[] u]; try discriminate h. destruct u as [|[] u]; try discriminate h. destruct u as [|[] u]; try discriminate h. cbn [parse] in h. hyp h. injection h as <-. rewrite (go _ _ e) at 1. reflexivity.
Qed.
Fixpoint vN (l : list bool) : N := match l with [] => 0 | b :: l => N.b2n b ^^ (vN l << 1) end.
Lemma b2n_lt b : N.b2n b < 2 ^ 1. Proof. destruct b; reflexivity. Qed.
Lemma vN_lt l : vN l < 2 ^ N.of_nat (List.length l).
Proof. induction l as [|b l IH]. reflexivity. cbn [vN List.length]. apply xor_lt. eapply lt_le. apply b2n_lt. lia. eapply shl_lt. exact IH. lia. Qed.
Lemma vN_lets l : lets (N.of_nat (List.length l)) (vN l) = l.
Proof. induction l as [|b l IH]. reflexivity. cbn [vN List.length]. replace (N.of_nat (S (List.length l))) with (1 + N.of_nat (List.length l)) by lia. rewrite lets_join by apply b2n_lt. rewrite IH. destruct b; reflexivity. Qed.
Lemma b2n_add b x : N.b2n b ^^ (x << 1) = N.b2n b + 2 * x.
Proof. rewrite N.shiftl_mul_pow2. change (2 ^ 1) with 2. rewrite (N.mul_comm x 2). destruct x, b; reflexivity. Qed.
Lemma vl_ok l : (List.length l <= 62)%nat -> nn (vl l) = vN l.
Proof.
  induction l as [|b l IH]; intros h. reflexivity. cbn [vl vN List.length] in *. assert (k := vN_lt l). rewrite b2n_add.
  assert (hs : nn (vl l << 1)%uint63 = 2 * vN l). { rewrite (nn_shl' _ _ (N.of_nat (List.length l))), IH by (rewrite ?IH by lia; exact k || lia || change (nn 1) with 1; lia). rewrite N.shiftl_mul_pow2. change (2 ^ nn 1) with 2. lia. }
  assert (vN l < 2 ^ 61) by (eapply lt_le; [exact k|lia]). change (2 ^ 61) with 2305843009213693952 in H. rewrite nn_add; rewrite hs; destruct b; change (nn 1) with 1; change (nn 0) with 0; cbn [N.b2n]; try lia; change (2 ^ 63) with 9223372036854775808; lia.
Qed.
Lemma vl_lets l : (List.length l <= 62)%nat -> l = lets (N.of_nat (List.length l)) (nn (vl l)) /\ nn (vl l) < 2 ^ N.of_nat (List.length l).
Proof. intros. rewrite vl_ok by assumption. split. symmetry. apply vN_lets. apply vN_lt. Qed.
Lemma sz_nat d : N.to_nat (sz d) = (32 * Nat.pow 2 d)%nat. Proof. induction d. reflexivity. rewrite sz_S, N2Nat.inj_mul, IHd. cbn [Nat.pow]. change (N.to_nat 2) with 2%nat. lia. Qed.
Lemma vN_split k l : vN l = vN (firstn k l) ^^ (vN (skipn k l) << N.of_nat k).
Proof.
  revert l. induction k; intros l. cbn [firstn skipn vN]. rewrite N.lxor_0_l, N.shiftl_0_r. reflexivity. destruct l as [|b l]. reflexivity. cbn [firstn skipn vN]. rewrite (IHk l) at 1. rewrite shl_xor, shl_shl, N.lxor_assoc. do 3 f_equal. lia.
Qed.
Lemma val_nd' d a b : val (S d) (nd a b) = val d a ^^ (val d b << sz d). Proof. exact (val_nd d a b). Qed.
Lemma tree_ok d : forall l, wf d (tree d l) /\ val d (tree d l) = vN (firstn (N.to_nat (sz d)) l).
Proof.
  induction d; intros l. cbn [tree wf val lf]. rewrite vl_ok by (rewrite firstn_length; lia). change (N.to_nat (sz 0)) with 32%nat. split; [|reflexivity]. eapply lt_le. apply vN_lt. rewrite firstn_length. change (sz 0) with 32. lia.
  cbn [tree]. cbv zeta. destruct (IHd l) as [a b], (IHd (skipn (32 * Nat.pow 2 d) l)) as [a' b']. split. apply wf_nd; assumption. rewrite val_nd', b, b', <- sz_nat. rewrite (vN_split (N.to_nat (sz d)) (firstn (N.to_nat (sz (S d))) l)), N2Nat.id.
  rewrite firstn_firstn, sz_S, N2Nat.inj_mul. change (N.to_nat 2) with 2%nat. rewrite Nat.min_l by lia. rewrite skipn_firstn_comm. do 4 f_equal. lia.
Qed.
Lemma Ni_ok n : n < 2 ^ 63 -> nn (Ni n) = n.
Proof. intros h. unfold Ni, nn. rewrite of_Z_spec, Z.mod_small. apply N2Z.id. split. lia. change wB with (Z.of_N (2 ^ 63)). lia. Qed.
Lemma word_ok l w : word l = Some w -> WR w l.
Proof.
  unfold word. cbv zeta. intros h. hyp h. injection h as <-. apply N.leb_le in e. set (m := N.of_nat _) in *. assert (en : nn (Ni m) = m) by (apply Ni_ok; eapply N.le_lt_trans; [exact e|reflexivity]).
  destruct (dp_ok (Ni m)) as [a b]. rewrite en. eapply N.le_trans. exact e. discriminate. destruct (tree_ok (dp (Ni m)) l) as [c d]. exists (vN l). rewrite en in *.
  assert (q : firstn (N.to_nat (sz (dp (Ni m)))) l = l) by (apply firstn_all2; assert (m = N.of_nat (List.length l)) by reflexivity; clearbody m; lia). rewrite q in d. unfold V, Full. cbn [rn rd rP]. rewrite en. repeat split; auto. apply vN_lt. symmetry. apply vN_lets.
Qed.
