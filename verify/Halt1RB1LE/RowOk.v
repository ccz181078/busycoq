(** ** A row reads any number of letters *)
From Coq Require Import Arith ZArith NArith List Bool Lia Uint63 PArray.
From Halt1RB1LE Require Import RowPoly RowTree RowTreeOk RowStep RowRead.
Import ListNotations.
Open Scope N_scope.
#[local] Hint Resolve wf_O wf_nd : wf.

Lemma up_ok d t : wf d t -> forall k, wf (k + d) (up k t) /\ val (k + d) (up k t) = val d t.
Proof.
  intro h. induction k as [|k [IH1 IH2]]; cbn [up Nat.add]. auto. split. auto with wf. rewrite val_nd, IH2, val_O, N.shiftl_0_l. apply N.lxor_0_r.
Qed.
Lemma foldt_ok d k : forall t, wf (k + d) t -> wf d (foldt d k t) /\ Cg (sz d) (val (k + d) t) (val d (foldt d k t)).
Proof.
  induction k; intros t h; cbn [foldt]. split. exact h. apply Cg_refl.
  cbn [Nat.add] in *. destruct h as [h1 h2]. destruct (tx_ok _ _ _ h1 h2) as [p1 p2]. destruct (IHk _ p1) as [q1 q2]. split. exact q1.
  eapply Cg_trans; [|exact q2]. rewrite p2.
  assert (dn : forall j P Q, Cg (sz (j + d)) P Q -> Cg (sz d) P Q).
  { induction j; intros P Q c. exact c. apply IHj. apply Cg_half. rewrite <- sz_S. exact c. }
  apply (dn k). cbn [val]. apply Cg_xor. apply Cg_refl. apply Cg_wrap.
Qed.
Lemma down_ok d k : forall t, wf (k + d) t -> val (k + d) t < 2 ^ sz d -> wf d (down k t) /\ val d (down k t) = val (k + d) t.
Proof.
  induction k; intros t h l; cbn [down]. auto. cbn [Nat.add] in *. destruct h as [h1 h2]. assert (a := val_lt _ _ h1).
  assert (e : val (S (k + d)) t = val (k + d) (lo t)).
  { assert (z : val (k + d) (hi t) = 0).
    { replace (val (k + d) (hi t)) with (val (S (k + d)) t >> sz (k + d)) by (cbn [val]; bt).
      assert (u : val (S (k + d)) t >> sz (k + d) < 2 ^ 0) by (eapply shr_lt; [exact l|]; assert (sz d <= sz (k + d)) by (apply sz_mono; lia); lia).
      change (2 ^ 0) with 1 in u. lia. }
    cbn [val]. rewrite z, N.shiftl_0_l. apply N.lxor_0_r. }
  rewrite e in *. apply IHk; assumption.
Qed.

Lemma setx_ok d k : forall z t o y, nn z = sz (k + d) -> wf (k + d) t -> wf d y -> nn o < sz (k + d) ->
  wf (k + d) (setx d k z t o y) /\ val (k + d) (setx d k z t o y) = val (k + d) t ^^ (val d y << (nn o / sz d * sz d)).
Proof.
  induction k; intros z t o y hz ht hy ho; cbn [setx Nat.add] in *.
  - rewrite N.div_small, N.mul_0_l, N.shiftl_0_r by exact ho. apply tx_ok; assumption.
  - destruct ht as [t0 t1]. set (h := (z >> 1)%uint63). assert (hh : nn h = sz (k + d)) by (apply half_ok; exact hz). rewrite sz_S in ho.
    destruct (ltb_nn o h) as [l|l]; rewrite hh in l.
    + destruct (IHk h (lo t) o y) as [p1 p2]; auto. split. auto with wf. rewrite val_nd, p2. cbn [val]. xx.
    + assert (e : nn (o - h)%uint63 = nn o - sz (k + d)) by (rewrite nn_sub, hh; lia).
      destruct (IHk h (hi t) (o - h)%uint63 y) as [p1 p2]; auto; [lia|]. split. auto with wf. rewrite val_nd, p2, e. cbn [val].
      rewrite shl_xor, shl_shl. assert (m : sz (k + d) = 2 ^ N.of_nat k * sz d) by (unfold sz; rewrite <- N.pow_add_r; f_equal; lia).
      assert (hp := sz_pos d).
      assert (q : nn o / sz d = (nn o - sz (k + d)) / sz d + 2 ^ N.of_nat k).
      { rewrite <- N.div_add by lia. f_equal. lia. }
      rewrite q, N.mul_add_distr_r, <- m. xx.
Qed.

Lemma dep_ok f : forall e z n, nn z = sz e -> nn n <= sz (f + e) -> sz (f + e) <= 2 ^ 60 ->
  nn n <= sz (dep f z n + e) /\ (sz (dep f z n + e) <= sz e \/ sz (dep f z n + e) <= 2 * nn n).
Proof.
  induction f; intros e z n hz hn h60; cbn [dep]. auto using N.le_refl.
  destruct (leb_nn n z) as [l|l]; rewrite hz in l. cbn [Nat.add]. split. exact l. left. reflexivity.
  assert (sz (S e) <= sz (S f + e)) by (apply sz_mono; lia). rewrite sz_S in H.
  assert (p63 : 2 ^ 63 = 8 * 2 ^ 60) by reflexivity.
  destruct (IHf (S e) (2 * z)%uint63 n) as [p1 p2].
  - rewrite nn_mul, hz, sz_S; change (nn 2) with 2; lia.
  - rewrite Nat.add_succ_r. exact hn.
  - rewrite Nat.add_succ_r. exact h60.
  - cbn [Nat.add]. rewrite Nat.add_succ_r in *. rewrite sz_S in *. split. exact p1. right. destruct p2 as [p2|p2]; [|exact p2].
    assert (sz e <= sz (dep f (2 * z) n + e)) by (apply sz_mono; lia). rewrite ?sz_S in p2; lia.
Qed.
Lemma dep32 n : nn n <= 2 ^ 44 -> nn n <= sz (dep 50 32 n) /\ sz (dep 50 32 n) <= 2 ^ 45.
Proof.
  intro h. destruct (dep_ok 50 0 32%uint63 n eq_refl) as [a b]. eapply N.le_trans; [exact h|]. discriminate. discriminate.
  rewrite Nat.add_0_r in *. split. exact a. assert (2 ^ 45 = 2 * 2 ^ 44) by reflexivity. change (sz 0) with 32 in b.
  assert (32 <= 2 ^ 45) by discriminate. lia.
Qed.

Lemma inat_ok n : N.of_nat n <= 2 ^ 60 -> nn (inat n) = N.of_nat n.
Proof.
  assert (p63 : 2 ^ 63 = 8 * 2 ^ 60) by reflexivity.
  induction n; intro h. reflexivity. cbn [inat]. rewrite nn_add; rewrite IHn by lia; change (nn 1) with 1; lia.
Qed.
Lemma sz_nat d : sz d <= 2 ^ 45 -> N.of_nat d <= 40.
Proof. intro h. apply N.pow_le_mono_r_iff in h; lia. Qed.
Lemma size32 d : sz d <= 2 ^ 45 -> nn (32 << inat d)%uint63 = sz d.
Proof.
  intro h. assert (a := sz_nat _ h). assert (e : nn (inat d) = N.of_nat d) by (apply inat_ok; assert (40 <= 2 ^ 60) by discriminate; lia).
  rewrite (nn_shl' _ _ 6); [|reflexivity|lia]. rewrite e, N.shiftl_mul_pow2. unfold sz. rewrite N.pow_add_r. reflexivity.
Qed.

Definition Rep (xs : list nat) (r : RowTree.row) : Prop :=
  size xs = nn (rn r) /\ pol xs = val (rd r) (rP r) /\ wf (rd r) (rP r) /\ sz (rd r) <= 2 ^ 45.
Definition Reads (d : nat) (xs : list nat) (len inp : N) (a : T * RowTree.row) : Prop :=
  wf d (fst a) /\ val d (fst a) < 2 ^ len /\ fst (rows (lets len inp) xs) = lets len (val d (fst a)) /\
  Rep (snd (rows (lets len inp) xs)) (snd a) /\ nn (rn (snd a)) <= size xs + len.

Lemma block_ok d z c r inp xs : nn z = sz d -> sz d <= 2 ^ 45 -> nn c <= sz d -> wf d inp -> val d inp < 2 ^ nn c ->
  Rep xs r -> size xs + nn c <= 2 ^ 44 -> Reads d xs (nn c) (val d inp) (block tab d z c r inp).
Proof.
  intros hz h45 hc wi hin [rs [rp [rw rb]]] hn. destruct r as [n D P]. cbn [rn rd rP] in *. unfold block. cbn [rd].
  assert (p60 : 2 ^ 60 = 2 ^ 15 * 2 ^ 45) by reflexivity. assert (p63 : 2 ^ 63 = 2 ^ 18 * 2 ^ 45) by reflexivity. change (2 ^ 15) with 32768 in p60. change (2 ^ 18) with 262144 in p63.
  assert (p44 : 2 ^ 45 = 2 * 2 ^ 44) by reflexivity.
  set (k := (D - d)%nat). set (D1 := (k + d)%nat).
  destruct (up_ok D P rw (D1 - D)) as [w1 v1]. replace (D1 - D + D)%nat with D1 in w1, v1 by lia. set (P1 := up (D1 - D) P) in *.
  destruct (foldt_ok d k P1 w1) as [w2 cg]. 
  assert (s := big_ok d z c (foldt d k P1) n inp hz ltac:(lia) hc w2 wi hin).
  destruct big as [o A B E Z]. destruct s as [wo [wA [wB s]]].
  assert (bE := s_E _ _ _ _ _ _ _ _ _ _ s). assert (bZ := s_Z _ _ _ _ _ _ _ _ _ _ s). assert (bo := s_out _ _ _ _ _ _ _ _ _ _ s).
  change (k + d)%nat with D1 in cg. rewrite v1, <- rp in cg.
  destruct (s_run _ _ _ _ _ _ _ _ _ _ s xs cg ltac:(rewrite rs; reflexivity)) as [r1 [r2 r3]]. clear s.
  set (xs' := snd (rows (lets (nn c) (val d inp)) xs)) in *.
  set (n' := (n + E - Z)%uint63).
  assert (en : nn n' = size xs').
  { unfold n'. rewrite nn_sub; rewrite nn_add; lia. }
  assert (bn : nn n' <= size xs + nn c) by lia.
  set (D' := dep 50 32 n'). destruct (dep32 n') as [d1 d2]. lia. change (dep 50 32 n') with D' in d1, d2.
  set (k' := Nat.max k (D' - d)). set (F := (k' + d)%nat).
  assert (bF : sz F <= 2 ^ 45).
  { assert (q : F = D \/ F = d \/ F = D') by lia. destruct q as [->|[->| ->]]; assumption. }
  assert (sF := size32 F bF). set (z' := (32 << inat F)%uint63) in *.
  destruct (up_ok D1 P1 w1 (F - D1)) as [w3 v3]. replace (F - D1 + D1)%nat with F in w3, v3 by lia. set (P2 := up (F - D1) P1) in *.
  rewrite v1, <- rp in v3.
  destruct (up_ok d A wA k') as [w4 v4]. change (k' + d)%nat with F in w4, v4. set (A2 := up k' A) in *.
  assert (dF : sz d <= sz F) by (apply sz_mono; lia). assert (dF' : sz D' <= sz F) by (apply sz_mono; lia).
  destruct (fnl F z' P2 E A2 sF w3 w4 ltac:(lia)) as [w5 v5]. destruct (fnr F z' P2 E Em sF w3 (wf_O _) ltac:(lia)) as [w6 v6].
  set (S1 := nd (fn F z' P2 Em E A2) (fn F z' Em P2 E Em)).
  assert (t1 : wf (S F) S1 /\ val (S F) S1 = (pol xs << nn E) ^^ val d A).
  { split. apply wf_nd; assumption. unfold S1. rewrite val_nd, v5, v6, val_O, v3, v4, N.lxor_0_r.
    assert (lp : pol xs < 2 ^ sz F) by (rewrite <- v3; apply val_lt; exact w3).
    rewrite <- (two_part (pol xs) (nn E) (sz F)) at 2 by (assumption || lia). xx. }
  destruct t1 as [w7 v7]. clearbody S1.
  set (r := (n' land (z - 1))%uint63).
  assert (er : nn r = nn n' mod sz d) by (apply nn_mod; exact hz). assert (rl : nn r < sz d) by (rewrite er; apply N.mod_lt; assert (h := sz_pos d); lia).
  assert (z2 : nn (2 * z')%uint63 = sz (S F)) by (rewrite nn_mul; rewrite sF; change (nn 2) with 2; rewrite ?sz_S; lia).
  destruct (fnl d z B r Em hz wB (wf_O _) ltac:(lia)) as [w8 v8]. destruct (fnr d z B r Em hz wB (wf_O _) ltac:(lia)) as [w9 v9].
  rewrite val_O, N.lxor_0_r in v8, v9.
  destruct (setx_ok d (S k') (2 * z')%uint63 S1 n' (fn d z B Em r Em)) as [w10 v10]; auto.
  { cbn [Nat.add]. change (k' + d)%nat with F. rewrite sz_S. assert (h := sz_pos F). lia. }
  set (S2 := setx d (S k') (2 * z')%uint63 S1 n' (fn d z B Em r Em)) in *. cbn [Nat.add] in w10, v10. change (k' + d)%nat with F in w10, v10.
  set (S3 := if (r =? 0)%uint63 then _ else _).
  assert (lB := val_lt _ _ wB). assert (hp := sz_pos d). assert (dm := N.div_mod' (nn n') (sz d)). rewrite <- er in dm.
  assert (t3 : wf (S F) S3 /\ val (S F) S3 = (pol xs << nn E) ^^ val d A ^^ (val d B << nn n')).
  { assert (eB : val d B << nn n' = (val d B << nn r) << (nn n' / sz d * sz d)) by (rewrite shl_shl; f_equal; lia).
    unfold S3. destruct (eqb_nn r 0) as [r0|r0]; change (nn 0) with 0 in r0.
    - split. exact w10. rewrite v10, v7, v8, eB, r0, !N.shiftl_0_r, low_id by exact lB. reflexivity.
    - assert (sz F = 2 ^ N.of_nat k' * sz d) by (unfold sz, F; rewrite <- N.pow_add_r; f_equal; lia).
      assert (ne : nn n' <> sz F) by (intro q; apply r0; rewrite er, q, H; apply N.Div0.mod_mul).
      assert (ea : nn (n' + z)%uint63 = nn n' + sz d) by (rewrite nn_add; rewrite hz; lia).
      destruct (setx_ok d (S k') (2 * z')%uint63 S2 (n' + z)%uint63 (fn d z Em B r Em)) as [w11 v11]; auto.
      { cbn [Nat.add]. change (k' + d)%nat with F. rewrite sz_S, ea. lia. }
      cbn [Nat.add] in w11, v11. change (k' + d)%nat with F in w11, v11. split. exact w11. rewrite v11, v10, v7, v8, v9, ea, eB.
      replace ((nn n' + sz d) / sz d) with (nn n' / sz d + 1) by (rewrite <- (N.mul_1_l (sz d)) at 2; rewrite N.div_add by lia; reflexivity).
      rewrite <- (two_part (val d B) (nn r) (sz d)) at 2 by (assumption || lia). rewrite shl_xor, shl_shl, N.mul_add_distr_r, N.mul_1_l, (N.add_comm (sz d)). xx. }
  destruct t3 as [w12 v12]. rewrite en, <- r3 in v12. clearbody S3.
  assert (bd := sz_nat _ h45).
  assert (ei : nn (5 + inat d)%uint63 = 5 + N.of_nat d).
  { assert (e : nn (inat d) = N.of_nat d) by (apply inat_ok; assert (40 <= 2 ^ 60) by discriminate; lia).
    assert (1000 < 2 ^ 63) by reflexivity. rewrite nn_add; rewrite e; change (nn 5) with 5; lia. }
  destruct (dvs_ok (pol xs') c d (S k') (5 + inat d)%uint63 S3 w12 ei) as [w13 v13].
  { cbn [Nat.add]. change (k' + d)%nat with F. rewrite v12. f_equal. symmetry. apply N.mod_small.
    replace (6 + N.of_nat d) with (N.succ (5 + N.of_nat d)) by lia. rewrite N.pow_succ_r'. change (2 ^ (5 + N.of_nat d)) with (sz d). lia. }
  cbn [Nat.add] in w13, v13. change (k' + d)%nat with F in w13, v13.
  destruct (dss_ok (pol xs') (S F) 5 1%uint63 0 c _ eq_refl ltac:(discriminate) w13) as [w14 v14].
  { rewrite v13, N.pow_0_r, N.mul_1_l. reflexivity. }
  set (Q := dss 5 1 (S F) c _) in *.
  assert (eF : (S F - D' + D' = S F)%nat) by lia.
  destruct (down_ok D' (S F - D') Q) as [w15 v15]; rewrite ?eF; [exact w14|rewrite v14; eapply lt_le; [apply pol_lt|lia]|].
  rewrite eF, v14 in v15.
  unfold Reads. cbn [fst snd rn]. split. exact wo. split. exact bo. split. exact r1. split; [|exact bn].
  unfold Rep. cbn [rn rd rP]. split. symmetry. exact en. split. symmetry. exact v15. split. exact w15. exact d2.
Qed.

Lemma Reads_lo d xs len inp o r : Reads d xs len inp (o, r) -> Reads (S d) xs len inp (nd o Em, r).
Proof.
  intros [a [b [c e]]]. cbn [fst snd] in *. unfold Reads. cbn [fst snd]. rewrite val_nd, val_O, N.shiftl_0_l, N.lxor_0_r. split. auto with wf. auto.
Qed.

Lemma go_ok e k : forall z len r inp xs, nn z = sz (k + e) -> sz (k + e) <= 2 ^ 45 -> nn len <= sz (k + e) -> wf (k + e) inp -> val (k + e) inp < 2 ^ nn len ->
  Rep xs r -> size xs + nn len <= 2 ^ 44 -> Reads (k + e) xs (nn len) (val (k + e) inp) (go tab e k z len r inp).
Proof.
  induction k; intros z len r inp xs hz h45 hc wi hin hr hn; cbn [go]. apply block_ok; assumption.
  cbn [Nat.add] in *. set (d := (k + e)%nat) in *. set (h := (z >> 1)%uint63). assert (hh : nn h = sz d) by (apply half_ok; exact hz).
  rewrite sz_S in h45, hc. destruct wi as [i0 i1]. assert (l0 := val_lt _ _ i0). assert (l1 := val_lt _ _ i1). assert (hp := sz_pos d).
  assert (ilo : low (val (S d) inp) (sz d) = val d (lo inp)) by (cbn [val]; bt).
  assert (ihi : val (S d) inp >> sz d = val d (hi inp)) by (cbn [val]; bt).
  destruct (leb_nn len h) as [l|l]; rewrite hh in l.
  - assert (z1 : val d (hi inp) = 0).
    { rewrite <- ihi. assert (u : val (S d) inp >> sz d < 2 ^ 0) by (eapply shr_lt; [exact hin|lia]). change (2 ^ 0) with 1 in u. lia. }
    assert (q : val (S d) inp = val d (lo inp)) by (cbn [val]; rewrite z1, N.shiftl_0_l; apply N.lxor_0_r). rewrite q in *.
    assert (g := IHk h len r (lo inp) xs hh ltac:(lia) l i0 hin hr hn). destruct go as [o r']. apply Reads_lo. exact g.
  - assert (g := IHk h h r (lo inp) xs hh ltac:(lia) ltac:(lia) i0 ltac:(rewrite hh; exact l0) hr ltac:(lia)). rewrite hh in g.
    destruct (go tab e k h h r (lo inp)) as [a r1]. destruct g as [a1 [a2 [a3 [a4 a5]]]]. cbn [fst snd] in *.
    assert (el : nn (len - h)%uint63 = nn len - sz d) by (rewrite nn_sub, hh; lia).
    assert (rl := a4). destruct rl as [rl _].
    assert (g := IHk h (len - h)%uint63 r1 (hi inp) _ hh ltac:(lia) ltac:(lia) i1
      ltac:(rewrite <- ihi, el; eapply shr_lt; [exact hin|lia]) a4 ltac:(lia)). rewrite el in g.
    destruct (go tab e k h (len - h)%uint63 r1 (hi inp)) as [b r2]. destruct g as [b1 [b2 [b3 [b4 b5]]]]. cbn [fst snd] in *.
    replace (nn len) with (sz d + (nn len - sz d)) by lia. unfold Reads. cbn [fst snd].
    rewrite lets_add, <- (lets_low (sz d) (val (S d) inp)), ilo, ihi, rows_app. cbn [fst snd]. rewrite val_nd, a3, b3, lets_join by exact a2.
    split. auto with wf. split. apply xor_lt; [eapply lt_le|eapply shl_lt]; eauto; lia. split. reflexivity. split. exact b4. lia.
Qed.

(** [r] stands for the row [xs]; the letters are the first [len] bits of [inp], a tree of depth [d]. *)
Theorem read_ok d len r inp xs : sz d <= 2 ^ 45 -> nn len <= sz d -> wf d inp -> val d inp < 2 ^ nn len -> Rep xs r ->
  size xs + nn len <= 2 ^ 44 -> Reads d xs (nn len) (val d inp) (read tab d len r inp).
Proof.
  intros h45 hc wi hin hr hn. unfold read. destruct (eqb_nn (rn r) 0) as [e|e]; [|destruct (eqb_nn len 0) as [e'|e']]; cbn [orb].
  - assert (xs = []) as ->. { destruct hr as [q _]. rewrite e in q. destruct xs. reflexivity. cbn [size] in q. change (nn 0) with 0 in q. lia. }
    unfold Reads. rewrite rows_nil. cbn [fst snd size]. rewrite e. change (nn 0) with 0. split. exact wi. split. exact hin. split. reflexivity. split. exact hr. lia.
  - unfold Reads. rewrite e' in *. change (nn 0) with 0 in *. cbn. split. exact wi. split. exact hin. split. reflexivity. split. exact hr. destruct hr as [q _]. lia.
  - set (e0 := Nat.min d (rd r)). assert (q : (d - e0 + e0)%nat = d) by lia. assert (g := go_ok e0 (d - e0) (32 << inat d)%uint63 len r inp xs). rewrite q in g. apply g; try assumption. apply size32. exact h45.
Qed.


