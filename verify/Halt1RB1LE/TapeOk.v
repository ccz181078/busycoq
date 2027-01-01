(** From tape to tape. *)
From Coq Require Import NArith ZArith Uint63 PArray List Bool PrimString Lia. Import ListNotations.
From Halt1RB1LE Require Import El RowPoly RowTree RowTreeOk RowStep RowRead RowOk Mach Words Rows Prog Rep Small Small2 Letters Table Loop Chain Tape Blank.
Open Scope N_scope.
(** ** What a saved tape means *)
Definition lat s (k : N) : bool := N.testbit (nn (ch s (Ni (k / 6)))) (k mod 6).
Definition LS s (i n : N) : list bool := map (fun j => lat s (i + N.of_nat j)) (seq 0 (N.to_nat n)).
Definition PB (p : Pc) : list bool := match p with PL s n => text (LS s 0 (nn n)) | PR s n => bitsn (N.to_nat (nn n)) s 0 end.
Definition tape_of (a : list Pc) := Start (flat_map PB a ;; B0).

Lemma LS_app s i n m : LS s i (n + m) = LS s i n ++ LS s (i + n) m.
Proof.
  unfold LS. rewrite N2Nat.inj_add, seq_app, map_app. f_equal. cbn [Nat.add]. rewrite <- (Nat.add_0_r (N.to_nat n)) at 1. generalize 0%nat. induction (N.to_nat m); intros k; cbn [seq map]. reflexivity. f_equal. f_equal. lia. rewrite <- IHn0, Nat.add_succ_r. reflexivity.
Qed.
Lemma bit0 x : (x land 1 =? 1)%uint63 = N.testbit (nn x) 0.
Proof. assert (h := tol_ok 1 x). cbn in h. injection h as h. exact h. Qed.
Lemma odd0_eq d : forall t, odd0 d t = N.testbit (val d t) 0.
Proof. induction d; intros t; cbn [odd0 val]. apply bit0. rewrite IHd, N.lxor_spec, tb_shl. assert (q := sz_pos d). destruct (N.leb_spec (sz d) 0). lia. rewrite xorb_false_r. reflexivity. Qed.
Lemma ch_lt s i : nn (ch s i) < 2 ^ 6. Proof. unfold ch. rewrite (nn_mask _ 6 eq_refl : nn (_ land 63)%uint63 = _). apply low_lt. Qed.
Lemma nn_div x y : nn (x / y)%uint63 = nn x / nn y.
Proof. unfold nn. rewrite div_spec. apply Z2N.inj_div; apply to_Z_bounded. Qed.
Lemma six (c : N -> N) q r : (forall m, c m < 2 ^ 6) -> q <= 6 -> r < 6 -> let k := 6 * q + r in
  N.testbit (c 0 ^^ (c 1 << 6) ^^ (c 2 << 12) ^^ (c 3 << 18) ^^ (c 4 << 24) ^^ (c 5 << 30) ^^ (c 6 << 36)) k = N.testbit (c q) r.
Proof.
  intros h hq hr k. rewrite !N.lxor_spec, !tb_shl. assert (z : forall m, 6 <= k - 6 * m -> N.testbit (c m) (k - 6 * m) = false) by (intros; apply (pow_tb _ _ _ (h m)); assumption).
  assert (T : forall m, (6 * m <=? k) && N.testbit (c m) (k - 6 * m) = if N.eqb m q then N.testbit (c q) r else false).
  { intros m. destruct (N.eqb_spec m q) as [->|n]. replace (k - 6 * q) with r by lia. destruct (N.leb_spec (6 * q) k); [reflexivity|lia]. destruct (N.leb_spec (6 * m) k); [|reflexivity]. rewrite z by lia. reflexivity. }
  assert (T0 := T 0). change (6 * 0) with 0 in T0. rewrite N.sub_0_r in T0. cbn [N.leb N.compare andb] in T0. replace (0 <=? k) with true in T0 by (symmetry; apply N.leb_le; lia). cbn [andb] in T0. rewrite T0.
  assert (T1 := T 1). change (6 * 1) with 6 in T1. rewrite T1. assert (T2 := T 2). change (6 * 2) with 12 in T2. rewrite T2. assert (T3 := T 3). change (6 * 3) with 18 in T3. rewrite T3. assert (T4 := T 4). change (6 * 4) with 24 in T4. rewrite T4. assert (T5 := T 5). change (6 * 5) with 30 in T5. rewrite T5. assert (T6 := T 6). change (6 * 6) with 36 in T6. rewrite T6.
  assert (Q : q = 0 \/ q = 1 \/ q = 2 \/ q = 3 \/ q = 4 \/ q = 5 \/ q = 6) by lia. repeat destruct Q as [->|Q]; [..|subst q]; cbn [N.eqb Pos.eqb]; rewrite ?xorb_false_l, ?xorb_false_r; reflexivity.
Qed.
Lemma leaf32_ok s i : nn i < 2 ^ 60 -> nn (leaf32 s i) < 2 ^ 32 /\ forall j, j < 32 -> N.testbit (nn (leaf32 s i)) j = lat s (nn i + j).
Proof.
  intros hi. unfold leaf32. cbv zeta. rewrite nn_mask32. split. apply low_lt. intros j hj. rewrite tb_low. destruct (N.ltb_spec j 32); [|lia]. cbn [andb].
  set (b := (i / 6)%uint63). assert (eb : nn b = nn i / 6) by apply nn_div. assert (p : 2 ^ 60 + 1000 < 2 ^ 63) by reflexivity. assert (dm := N.div_mod' (nn i) 6). assert (ml := N.mod_lt (nn i) 6 ltac:(discriminate)).
  assert (e6 : nn (6 * b)%uint63 = 6 * nn b) by (apply nn_mul; change (nn 6) with 6; lia). assert (er : nn (i - 6 * b)%uint63 = nn i mod 6) by (rewrite nn_sub; rewrite e6; lia).
  rewrite nn_shr, tb_shr, er. set (c := fun m => nn (ch s (Ni (nn b + m)))). assert (hc : forall m, c m < 2 ^ 6) by (intros; apply ch_lt).
  assert (C : forall m : int, nn m <= 6 -> nn (ch s (b + m)) = c (nn m)). { intros m hm. unfold c. do 2 f_equal. apply nn_inj. rewrite nn_add by lia. symmetry. apply Ni_ok. lia. }
  assert (C0 : nn (ch s b) = c 0). { unfold c. do 2 f_equal. apply nn_inj. rewrite N.add_0_r. symmetry. apply Ni_ok. lia. }
  assert (Sh : forall (m sh : int), nn m <= 6 -> nn sh <= 40 -> nn (ch s (b + m) << sh)%uint63 = c (nn m) << nn sh). { intros m sh h1 h2. rewrite (nn_shl' _ _ 6), C; [reflexivity|exact h1|apply ch_lt|lia]. }
  rewrite !nn_xor, !Sh, C0 by discriminate. set (k := j + nn i mod 6). assert (dk := N.div_mod' k 6). assert (mk := N.mod_lt k 6 ltac:(discriminate)). assert (E := six c (k / 6) (k mod 6) hc ltac:(lia) mk). cbv zeta in E. rewrite <- dk in E.
  etransitivity. exact E. unfold lat, c. assert (e1 : nn i + j = k + nn b * 6) by lia. rewrite e1, N.div_add, N.Div0.mod_add by discriminate. rewrite (N.add_comm (nn b)). reflexivity.
Qed.
Lemma dect_ok s d : forall z i, nn z = sz d -> nn i + sz d < 2 ^ 60 -> wf d (dect s d z i) /\ forall j, j < sz d -> N.testbit (val d (dect s d z i)) j = lat s (nn i + j).
Proof.
  induction d; intros z i hz hb. apply leaf32_ok. assert (q := sz_pos 0). lia. cbn [dect]. cbv zeta. assert (hh := half_ok _ _ hz). rewrite sz_S in *. set (h := (z >> 1)%uint63) in *. assert (p : 2 ^ 60 < 2 ^ 63) by reflexivity.
  assert (e : nn (i + h)%uint63 = nn i + sz d) by (rewrite nn_add; rewrite hh; lia). destruct (IHd h i hh ltac:(lia)) as [a b]. destruct (IHd h (i + h)%uint63 hh ltac:(lia)) as [a' b']. split. split; assumption. intros j hj. cbn [val lo hi]. rewrite N.lxor_spec, tb_shl.
  destruct (N.leb_spec (sz d) j). rewrite (pow_tb _ _ _ (val_lt _ _ a)) by assumption. rewrite b' by lia. rewrite xorb_false_l. cbn [andb]. f_equal. lia. rewrite b by assumption. apply xorb_false_r.
Qed.
Lemma dec_ok s i n : nn n <= 2 ^ 43 -> nn i <= 2 ^ 43 -> WR (dec s i n) (LS s (nn i) (nn n)).
Proof.
  intros hn hi. unfold dec. cbv zeta. destruct (dp_ok n) as [a b]. eapply N.le_trans. exact hn. discriminate. set (d := dp n) in *. assert (hz := size32 d b). assert (p1 : 2 ^ 45 + 2 ^ 43 < 2 ^ 60) by reflexivity. destruct (dect_ok s d _ i hz) as [c e]. lia.
  destruct (lowb_ok d _ (dect s d (32 << inat d) i) n hz c) as [g h]. exists (low (val d (dect s d (32 << inat d) i)) (nn n)). unfold V, Full. cbn [rn rd rP]. split. split. reflexivity. split. exact h. split. exact g. split. apply low_lt. exact b. split. exact a.
  rewrite lets_low. unfold LS, lets. apply map_ext_in. intros j hj. apply in_seq in hj. symmetry. apply e. lia.
Qed.

(** ** The expected tape *)
Definition EB e := match e with CL s i n => text (LS s (nn i) (nn n - nn i)) | CR u => u end.
Definition TP st := flat_map EB st ;; B0.
Definition Sh e := match e with CL _ _ n => nn n <= 2 ^ 43 | CR _ => True end.
Lemma TP_cons e st : TP (e :: st) = EB e ;; TP st. Proof. unfold TP. cbn [flat_map]. apply app_app. Qed.
Lemma LS_0 s i n : n = 0 -> LS s i n = []. Proof. intros ->. reflexivity. Qed.
Lemma LS_S s i n : 0 < n -> LS s i n = lat s i :: LS s (i + 1) (n - 1).
Proof. intros. replace n with (1 + (n - 1)) at 1 by lia. rewrite LS_app. change (LS s i 1) with [lat s (i + 0)]. rewrite N.add_0_r. reflexivity. Qed.
Lemma letter_cons b : exists c u, letter b = c :: u. Proof. destruct b; eexists; eexists; reflexivity. Qed.
Lemma nn1 n i : nn i < nn n -> nn n <= 2 ^ 43 -> nn (i + 1)%uint63 = nn i + 1. Proof. intros. assert (2 ^ 43 + 1 < 2 ^ 63) by reflexivity. apply nn_add. change (nn 1) with 1. lia. Qed.
Lemma popb_ok st : forall b st', popb st = (b, st') -> Forall Sh st -> TP st = [b] ;; TP st' /\ Forall Sh st'.
Proof.
  induction st as [|e st IH]; intros b st' h k; cbn [popb] in h. { injection h as <- <-. split. symmetry. exact (zeros [false] eq_refl). constructor. }
  assert (k1 := Forall_inv k). assert (k2 := Forall_inv_tail k). rewrite TP_cons. destruct e as [s i n|[|c u]].
  - destruct (leb_nn n i) as [q|q]. cbn [EB]. rewrite LS_0 by lia. exact (IH _ _ h k2). cbn [Sh] in k1.
    assert (e : (leaf32 s i land 1 =? 1)%uint63 = lat s (nn i)). { rewrite bit0. destruct (leaf32_ok s i) as [_ g]. eapply N.lt_trans with (2 ^ 43 + 1). lia. reflexivity. rewrite g by reflexivity. f_equal. lia. }
    rewrite e in h. destruct (letter_cons (lat s (nn i))) as (c & u & ec). rewrite ec in h. injection h as <- <-. split; [|repeat constructor; assumption]. rewrite !TP_cons. cbn [EB]. rewrite LS_S by lia. cbn [text flat_map]. fold (text (LS s (nn i + 1) (nn n - nn i - 1))). rewrite ec, app_app.
    rewrite (nn1 n i) by (assumption || lia). replace (nn n - (nn i + 1)) with (nn n - nn i - 1) by lia. reflexivity.
  - exact (IH _ _ h k2).
  - injection h as <- <-. split; [|repeat constructor; assumption]. rewrite TP_cons. reflexivity.
Qed.
Lemma eatb_ok u : forall st st', eatb u st = Some st' -> Forall Sh st -> TP st = u ;; TP st' /\ Forall Sh st'.
Proof.
  induction u as [|b u IH]; intros st st' h k; cbn [eatb] in h. injection h as <-. auto. destruct (popb st) as [c st1] eqn:e. destruct (popb_ok _ _ _ e k) as [e1 k1]. destruct (Bool.eqb b c) eqn:q; [|discriminate]. apply eqb_prop in q. subst c.
  destruct (IH _ _ h k1) as [e2 k2]. split. rewrite e1, e2. reflexivity. exact k2.
Qed.
Lemma eqT_ok d : forall a b, eqT d a b = true -> val d a = val d b.
Proof.
  induction d; intros a b h.
  - destruct a, b; cbn [eqT] in h; try (apply zer_ok with (d := O) in h; rewrite h); try reflexivity; try (exact (eqb_t _ _ h)).
  - assert (M : (if eqT d (lo a) (lo b) then eqT d (hi a) (hi b) else false) = true -> val (S d) a = val (S d) b). { intros g. destruct (eqT d (lo a) (lo b)) eqn:e; [|discriminate]. cbn [val]. rewrite (IHd _ _ e), (IHd _ _ g). reflexivity. }
    destruct a, b; try exact (M h); cbn [eqT] in h; apply zer_ok with (d := S d) in h; rewrite h, ?val_O; reflexivity.
Qed.
Lemma lets0 n : forallb negb (text (lets n 0)) = true.
Proof. unfold lets. induction (seq 0 (N.to_nat n)) as [|a l IH]. reflexivity. cbn [map text flat_map]. rewrite N.bits_0. exact IH. Qed.
Lemma drp_ok w l k : WR w l -> nn (rn w) <= 2 ^ 43 -> nn k <= nn (rn w) -> exists l1 l2, WR (drp w k) l2 /\ l = l1 ++ l2 /\ rn (drp w k) = (rn w - k)%uint63 /\ forall v, V w (nn (rn w)) v -> l1 = lets (nn k) v.
Proof.
  intros (v & (_ & <- & w1 & w2 & w3) & f & ->) hn hk. destruct w as [n D P]. unfold drp. cbn [rn rd rP] in *. unfold Full in f. cbn [rn rd] in f. destruct (shrr_ok n D P k w1 w3 w2) as [a b]; try lia.
  assert (en : nn (rn (shrr n D P k)) = nn n - nn k) by apply a. exists (lets (nn k) (val D P)), (lets (nn n - nn k) (val D P >> nn k)). split. exists (val D P >> nn k). rewrite en. exact (conj a (conj b eq_refl)). split. rewrite <- lets_add. f_equal. lia. split. reflexivity. intros v (_ & <- & _). reflexivity.
Qed.
Lemma WR_V w l : WR w l -> exists v, V w (nn (rn w)) v /\ l = lets (nn (rn w)) v. Proof. intros (v & a & _ & b). eauto. Qed.
Lemma eatw_ok f : forall w l st st', eatw f w st = Some st' -> WR w l -> Forall Sh st -> TP st = text l ;; TP st' /\ Forall Sh st'.
Proof.
  induction f; intros w l st st' h kw k; [discriminate|]. cbn [eatw] in h. cbv zeta in h. hyp h. apply leb_t in e. rewrite big_v in e. destruct (rn w =? 0)%uint63 eqn:e0. { injection h as <-. rewrite (WR0 _ _ kw e0). auto. }
  destruct (eqb_nn (rn w) 0) as [|n0]; [discriminate|]. change (nn 0) with 0 in n0. clear e0.
  destruct st as [|[s i m|u] st].
  - hyp h. injection h as <-. destruct kw as (v & (_ & <- & _) & _ & ->). rewrite (zer_ok _ _ e0). split. symmetry. apply zeros. apply lets0. constructor.
  - assert (k1 := Forall_inv k). assert (k2 := Forall_inv_tail k). rewrite TP_cons. cbn [Sh EB] in *. destruct (leb_nn m i) as [q|q]. rewrite LS_0 by lia. exact (IHf _ _ _ _ h kw k2).
    assert (ek : nn (m - i)%uint63 = nn m - nn i) by (apply nn_sub; lia). destruct (leb_nn (rn w) (m - i)) as [q1|q1]; rewrite ek in q1; hyp h; apply eqT_ok in e0.
    + injection h as <-. destruct (dec_ok s i (rn w) e ltac:(lia)) as (v & (_ & v1 & _) & vf & v2). destruct kw as (v' & (_ & <- & w1 & w2 & _) & _ & ->). destruct (refit_ok (rd (dec s i (rn w))) (rd w) (rP w) w1) as [_ r2]. eapply lt_le. exact w2. exact vf.
      change (rn (dec s i (rn w))) with (rn w) in v2. rewrite r2, v1 in e0. rewrite e0, <- v2. assert (2 ^ 43 + 2 ^ 43 < 2 ^ 63) by reflexivity. rewrite TP_cons. cbn [EB]. rewrite nn_add by lia. replace (nn m - nn i) with (nn (rn w) + (nn m - (nn i + nn (rn w)))) by lia. rewrite LS_app, text_app, app_app. split. reflexivity. constructor; assumption.
    + destruct (dec_ok s i (m - i) ltac:(lia) ltac:(lia)) as (v & (_ & v1 & _) & _ & v2). change (rn (dec s i (m - i))) with (m - i)%uint63 in v2. destruct (drp_ok w l (m - i) kw e ltac:(lia)) as (l1 & l2 & d1 & -> & _ & d2). destruct (WR_V _ _ kw) as (v' & v3 & _). rewrite (d2 _ v3). clear d2.
      destruct v3 as (_ & <- & w1 & _ & w3). destruct (lowr_ok (rd w) (rP w) (m - i) w1 w3) as [(_ & a1 & _) _]. eapply N.le_trans with (2 ^ 43). lia. discriminate. change (rd (lowr (rd w) (rP w) (m - i))) with (dp (m - i)) in a1. change (rd (dec s i (m - i))) with (dp (m - i)) in e0, v1. rewrite a1, v1 in e0. subst v. rewrite lets_low, ek in v2. rewrite ek, <- v2.
      destruct (IHf _ _ _ _ h d1 k2) as [z1 z2]. rewrite z1, text_app, app_app. auto.
  - assert (Z : (let* st := eatb (letter (odd0 (rd w) (rP w))) (CR u :: st) in eatw f (drp w 1) st) = Some st' -> TP (CR u :: st) = text l ;; TP st' /\ Forall Sh st').
    { clear h. intros h. hyp h. destruct (eatb_ok _ _ _ e0 k) as [z1 z2]. destruct (drp_ok w l 1 kw e) as (l1 & l2 & d1 & -> & _ & d2). change (nn 1) with 1. lia. destruct (WR_V _ _ kw) as (v' & v3 & _). rewrite (d2 _ v3). destruct v3 as (_ & <- & _). destruct (IHf _ _ _ _ h d1 z2) as [z3 z4].
      split; [|exact z4]. rewrite z1, z3, odd0_eq. change (lets (nn 1) ?v) with [N.testbit v 0]. rewrite text_app, app_app. cbn [text flat_map]. rewrite app_nil_r. reflexivity. }
    destruct u as [|b u]; [|exact (Z h)]. rewrite TP_cons. exact (IHf _ _ _ _ h kw (Forall_inv_tail k)).
Qed.
Lemma eatg_ok F l : forall u st st', eatg F l st = Some st' -> GL l u -> Forall Sh st -> TP st = u ;; TP st' /\ Forall Sh st'.
Proof.
  induction l as [|g l IH]; intros u st st' h kg k; cbn [eatg] in h. injection h as <-. cbn in kg. subst u. auto. destruct kg as (a & b & k1 & k2 & ->).
  destruct g as [w|v]; cbn [GS] in k1; hyp h. destruct k1 as (l1 & k1 & ->). destruct (eatw_ok _ _ _ _ _ e k1 k) as [z1 z2]. destruct (IH _ _ _ h k2 z2) as [z3 z4]. rewrite z1, z3, app_app. auto.
  subst v. destruct (eatb_ok _ _ _ e k) as [z1 z2]. destruct (IH _ _ _ h k2 z2) as [z3 z4]. rewrite z1, z3, app_app. auto.
Qed.
Lemma blankX_ok st : blankX st = true -> Forall Sh st -> TP st = B0.
Proof.
  induction st as [|[s i n|u] st IH]; intros h k; cbn [blankX] in h. reflexivity.
  - assert (k1 := Forall_inv k). assert (k2 := Forall_inv_tail k). rewrite TP_cons. cbn [EB Sh] in *. destruct (leb_nn n i) as [q|q]. rewrite LS_0 by lia. auto. destruct (zer _) eqn:e; [|discriminate]. rewrite (IH h k2). apply zer_ok with (d := rd (dec s i (n - i))) in e.
    assert (ek : nn (n - i)%uint63 = nn n - nn i) by (apply nn_sub; lia). destruct (dec_ok s i (n - i) ltac:(lia) ltac:(lia)) as (v & (_ & v1 & _) & _ & v2). rewrite v1 in e. subst v. rewrite ek in v2. rewrite v2. apply zeros, lets0.
  - rewrite TP_cons. destruct (forallb negb u) eqn:e; [|discriminate]. rewrite (IH h (Forall_inv_tail k)). apply zeros. exact e.
Qed.

(** ** Rounds one behind the other *)
Section S. Variables (tab : array int) (F : nat).
Hypothesis readok : forall d len r inp xs, sz d <= 2 ^ 45 -> nn len <= sz d -> wf d inp -> val d inp < 2 ^ nn len -> Rep xs r ->
  size xs + nn len <= 2 ^ 44 -> Reads d xs (nn len) (val d inp) (read tab d len r inp).
Hypothesis tabok : SpI 3 (u8 tab).
(** The first round has read [u]; the last has written the front of [E], and [e] is left. *)
Fixpoint Pipe E (l : list St) (e : list Ex) (u : list bool) : Prop := match l with
  | [] => E = u ;; TP e /\ Forall Sh e
  | s :: l => exists o x, SOk s x /\ Rd [x0] u o x /\ Pipe E l e (false :: o) end.
Lemma push_ok E l : forall g e l' e' u v, push tab F l g e = Some (l', e') -> Pipe E l e u -> GL g v -> Pipe E l' e' (u ++ v).
Proof.
  induction l as [|s l IH]; intros g e l' e' u v h k kg; cbn [push] in h.
  - hyp h. injection h as <- <-. destruct k as [-> k]. destruct (eatg_ok _ _ _ _ _ e0 kg k) as [z1 z2]. split. rewrite z1, app_app. reflexivity. exact z2.
  - hyp h. destruct p as [s1 o1]. hyp h. destruct p as [l1 e9]. injection h as <- <-. destruct k as (o & x & k1 & k2 & k3). destruct (feed_ok tab F readok tabok _ _ _ _ _ _ e0 k1 kg) as (x1 & w & m1 & m2 & m3).
    exists (o ++ w), x1. split. exact m1. split. exact (Rd_seq _ _ _ _ _ _ _ k2 m3). exact (IH _ _ _ _ _ _ e1 k3 m2).
Qed.
Lemma init_ok n : forall e l e', init tab F n e = Some (l, e') -> Forall Sh e -> Pipe (TP e) l e' [].
Proof.
  induction n; intros e l e' h k; cbn [init] in h. injection h as <- <-. split. reflexivity. exact k. hyp h. destruct p as [l1 e1]. hyp h. destruct p as [l2 e5]. hyp h. injection h as <- <-. exists [], [x0]. split. exact (start_ok _ e3). split. apply Rd_refl.
  apply (push_ok _ _ _ _ _ _ _ [false] e2 (IHn _ _ _ e0 k)). apply GL1. reflexivity.
Qed.
Lemma runS_ok E f : forall l s i n e l' e' u, runS tab F f l s i n e = Some (l', e') -> nn n <= 2 ^ 43 -> Pipe E l e u -> Pipe E l' e' (u ++ text (LS s (nn i) (nn n - nn i))).
Proof.
  assert (N : forall l s i n (e : list Ex) l' e' u, nn n <= nn i -> Some (l, e) = Some (l', e') -> Pipe E l e u -> Pipe E l' e' (u ++ text (LS s (nn i) (nn n - nn i)))) by (intros l s i n e l' e' u q h k; injection h as <- <-; rewrite LS_0 by lia; cbn [text flat_map]; rewrite app_nil_r; exact k).
  induction f; intros l s i n e l' e' u h hn k; cbn [runS] in h; destruct (leb_nn n i) as [q|q]; try exact (N _ _ _ _ _ _ _ _ q h k). discriminate.
  cbv zeta in h. set (c := if (n - i <? 16777216)%uint63 then (n - i)%uint63 else 16777216%uint63) in *. assert (ek : nn (n - i)%uint63 = nn n - nn i) by (apply nn_sub; lia). assert (hc : nn c <= nn n - nn i) by (unfold c; destruct (ltb_nn (n - i) 16777216) as [z|z]; rewrite ek in z; lia). clearbody c.
  hyp h. destruct p as [l1 e1]. assert (k1 := push_ok _ _ _ _ _ _ _ (text (LS s (nn i) (nn c))) e0 k ltac:(apply GL1; eexists; split; [apply dec_ok; lia|reflexivity])). assert (k2 := IHf _ _ _ _ _ _ _ _ h hn k1). assert (2 ^ 43 + 2 ^ 43 < 2 ^ 63) by reflexivity.
  rewrite nn_add in k2 by lia. rewrite <- app_assoc, <- text_app, <- LS_app in k2. replace (nn c + (nn n - (nn i + nn c))) with (nn n - nn i) in k2 by lia. exact k2.
Qed.
Lemma runP_ok E a : forall l e l' e' u, runP tab F l a e = Some (l', e') -> forallb short a = true -> Pipe E l e u -> Pipe E l' e' (u ++ flat_map PB a).
Proof.
  induction a as [|p a IH]; intros l e l' e' u h ha k; cbn [runP] in h. injection h as <- <-. cbn. rewrite app_nil_r. exact k. cbn [forallb] in ha. apply andb_prop in ha. destruct ha as [ha ha']. cbn [flat_map]. rewrite app_assoc. destruct p as [s n|s n]; hyp h; destruct p as [l1 e1].
  - apply leb_t in ha. rewrite big_v in ha. apply (IH _ _ _ _ _ h ha'). assert (k1 := runS_ok _ _ _ _ _ _ _ _ _ _ e0 ha k). change (nn 0) with 0 in k1. rewrite N.sub_0_r in k1. exact k1.
  - apply (IH _ _ _ _ _ h ha'). apply (push_ok _ _ _ _ _ _ _ _ e0 k). apply GL1. reflexivity.
Qed.
Lemma tailZ_ok E f : forall s l e k l' e' u o x, tailZ tab F f s l e k = Some (l', e') -> SOk s x -> Rd [x0] u o x -> Pipe E l e (false :: o) ->
  exists z o', forallb negb z = true /\ Rd [x0] (u ++ z) o' [] /\ Pipe E l' e' (false :: o').
Proof.
  assert (N : forall s l e l' e' u o x, sc s = [] -> Some (l, e) = Some (l', e') -> SOk s x -> Rd [x0] u o x -> Pipe E l e (false :: o) -> exists z o', forallb negb z = true /\ Rd [x0] (u ++ z) o' [] /\ Pipe E l' e' (false :: o')).
  { intros s l e l' e' u o x es h [_ k] r q. injection h as <- <-. rewrite es in k. cbn in k. subst x. exists [], o. rewrite app_nil_r. auto. }
  induction f; intros s l e k l' e' u o x h ks r q; cbn [tailZ] in h; destruct (sc s) as [|i c] eqn:es; try exact (N _ _ _ _ _ _ _ _ es h ks r q). discriminate.
  hyp h. hyp h. destruct p as [s1 o1]. hyp h. destruct p as [l1 e3]. apply leb_t in e0. rewrite big_v in e0. destruct (dp_ok k) as [a b]. eapply N.le_trans. exact e0. discriminate.
  assert (kz : WR (mkrow k (dp k) Em) (lets (nn k) 0)). { exists 0. split. split. reflexivity. split. apply val_O. split. apply wf_O. split. apply pow_pos. exact b. split. exact a. reflexivity. }
  destruct (feed_ok tab F readok tabok _ _ _ _ _ (text (lets (nn k) 0)) e1 ks) as (x1 & w & m1 & m2 & m3). apply GL1. eexists. split. exact kz. reflexivity.
  assert (r' := Rd_seq _ _ _ _ _ _ _ r m3). destruct (IHf _ _ _ _ _ _ _ _ _ h m1 r' (push_ok _ _ _ _ _ _ _ _ e2 q m2)) as (z & o' & h1 & h2 & h3). exists (text (lets (nn k) 0) ++ z), o'. split. rewrite forallb_app, lets0. exact h1. rewrite app_assoc. auto.
Qed.
Lemma finish_ok E n : forall l e e' u, finish tab F n l e = Some e' -> Pipe E l e u -> blankX e' = true -> Rch (Start (u ;; B0)) (Start E).
Proof.
  induction n; intros [|s l] e e' u h k hb; cbn [finish] in h; try discriminate; try (injection h as <-; destruct k as [-> k]; rewrite (blankX_ok _ hb k); apply Rch_refl).
  hyp h. destruct p as [l1 e1]. destruct k as (o & x & k1 & k2 & k3). destruct (tailZ_ok _ _ _ _ _ _ _ _ _ _ _ e0 k1 k2 k3) as (z & o' & h1 & h2 & h3). assert (r := round_ok _ _ B0 h2). rewrite app_app, (zeros _ h1) in r. exact (Rch_trans _ _ _ r (IHn _ _ _ _ h h3 hb)).
Qed.
End S.
Theorem run_ok n a b : run n a b = true -> Rch (tape_of a) (tape_of b).
Proof.
  unfold run. destruct (forallb short a && forallb short b) eqn:e; [|discriminate]. apply andb_prop in e. destruct e as [ha hb]. cbn [negb]. cbv zeta. generalize fuel. intros F h.
  destruct (init tab F n (map ex b)) as [[l e]|] eqn:e1; [|discriminate]. destruct (runP tab F l a e) as [[l1 e2]|] eqn:e3; [|discriminate]. destruct (finish tab F n l1 e2) as [e4|] eqn:e5; [|discriminate].
  assert (hs : Forall Sh (map ex b)). { clear - hb. induction b as [|p b IH]. constructor. cbn [forallb] in hb. apply andb_prop in hb. destruct hb as [h1 h2]. constructor; [|exact (IH h2)]. destruct p as [s m|s m]; [|exact I]. apply leb_t in h1. rewrite big_v in h1. exact h1. }
  assert (k1 := init_ok tab F read_ok u8_ok _ _ _ _ e1 hs). assert (k2 := runP_ok tab F read_ok u8_ok _ _ _ _ _ _ _ e3 ha k1). assert (k3 := finish_ok tab F read_ok u8_ok _ _ _ _ _ _ e5 k2 h). cbn [List.app] in k3.
  assert (eb : TP (map ex b) = flat_map PB b ;; B0). { unfold TP. f_equal. clear. induction b as [|p b IH]. reflexivity. cbn [map flat_map]. rewrite IH. f_equal. destruct p; cbn [ex EB PB]; [|reflexivity]. change (nn 0) with 0. rewrite N.sub_0_r. reflexivity. }
  rewrite eb in k3. exact k3.
Qed.
