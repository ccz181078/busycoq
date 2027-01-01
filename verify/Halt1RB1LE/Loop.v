(** Blocks of letters go through one irregular element and the row behind it. *)
From Coq Require Import NArith ZArith Uint63 PArray List Bool Lia. Import ListNotations.
From Halt1RB1LE Require Import El RowPoly RowTree RowTreeOk RowStep RowRead RowOk Mach Words Rows Prog Rep Small Small2 Letters Table.
Open Scope N_scope.
Notation "u ;; R" := (Mach.app u R) (at level 60, right associativity).
(** [cX] has read everything, [cx ++ M ++ cy] has still to read [rest], [cY] has still to read [pp]; [lo] is written. *)
Definition G orig I cX cx M cy cY lo pp rest := forall R V0 V1 W, COut cX R V0 -> COut (cx ++ M ++ cy) (text rest ;; V0) V1 -> COut cY (text pp ;; V1) W -> COut orig (text I ;; R) (text lo ;; W).
Lemma G_flush orig I cX cx M cy cY lo pp rest op cY' : Rd cY (text pp) (text op) cY' -> G orig I cX cx M cy cY lo pp rest -> G orig I cX cx M cy cY' (lo ++ op) [] rest.
Proof. intros h g R V0 V1 W a b c. rewrite text_app, app_app. apply (g _ _ _ _ a b). apply h. exact c. Qed.
Lemma G_spillY orig I cX cx M cy cY lo rest : G orig I cX cx M cy cY lo [] rest -> G orig I cX cx M [] (cy ++ cY) lo [] rest.
Proof.
  intros g R V0 V1 W a b c. rewrite app_nil_r in b. apply COut_app in c. destruct c as (V & c1 & c2). apply (g R V0 V W a); [|exact c2].
  rewrite app_assoc. apply COut_app. exists V1. split. exact b. exact c1.
Qed.
Lemma G_spillX orig I cX cx M cy cY lo pp rest o r : Rd cx (text rest) (text o) r -> G orig I cX cx M cy cY lo pp rest -> G orig I (cX ++ r) [] M cy cY lo pp o.
Proof. intros h g R V0 V1 W a b c. apply COut_app in a. destruct a as (V & a1 & a2). apply (g R V V1 W a1); [|exact c]. apply COut_app. eexists. split. apply h. exact a2. exact b. Qed.
Lemma G_eat orig I cX cx M cy cY lo pp l rest wo cx' M' cy' : Rd (cx ++ M ++ cy) (text l) (text wo) (cx' ++ M' ++ cy') -> G orig I cX cx M cy cY lo pp (l ++ rest) -> G orig I cX cx' M' cy' cY lo (pp ++ wo) rest.
Proof. intros h g R V0 V1 W a b c. rewrite text_app, app_app in c. apply (g R V0 _ W a) in c. exact c. rewrite text_app, app_app. apply h. exact b. Qed.
Lemma G_end orig I cX cx M cY lo : G orig I cX cx M [] cY lo [] [] -> Rd orig (text I) (text lo) ((cX ++ cx) ++ M ++ cY).
Proof.
  intros g R W h. rewrite <- app_assoc in h. apply COut_app in h. destruct h as (V & h1 & h2). rewrite app_assoc in h2. apply COut_app in h2. destruct h2 as (U & h2 & h3). apply (g R V U W h1); [|exact h3]. rewrite app_nil_r. exact h2.
Qed.
Lemma G_none orig I cX cY lo rest o cY' : Rd cY (text rest) (text o) cY' -> G orig I cX [] [] [] cY lo [] rest -> Rd orig (text I) (text (lo ++ o)) (cX ++ cY').
Proof. intros h g R W k. apply COut_app in k. destruct k as (V & h1 & h2). rewrite text_app, app_app. eapply (g R V _ _ h1). reflexivity. apply h. exact h2. Qed.
Lemma G_start M cY l : G (M ++ cY) l [] [] M [] cY [] [] l.
Proof. intros R V0 V1 W a b c. cbn in a. subst V0. rewrite app_nil_r in b. apply COut_app. eexists. split. exact b. exact c. Qed.

Lemma G_pullY orig I cX cx M cy z cY lo rest : G orig I cX cx M cy (z ++ cY) lo [] rest -> G orig I cX cx M (cy ++ z) cY lo [] rest.
Proof.
  intros g R V0 V1 W a b c. rewrite !app_assoc in b. apply COut_app in b. destruct b as (U & b1 & b2). rewrite <- app_assoc in b1. apply (g R V0 U W a b1). apply COut_app. exists V1. split. exact b2. exact c.
Qed.
Lemma G_one orig I cX cx M k cy cY lo pp rest : G orig I cX cx M (k :: cy) cY lo pp rest -> G orig I cX cx (M ++ [k]) cy cY lo pp rest.
Proof. unfold G. rewrite <- app_assoc. auto. Qed.
Definition Inv orig I M (s : L) := exists cX cx cy cY lw, RC (lX s) cX /\ RS (xn s) (xp s) cx /\ RS (yn s) (yp s) cy /\ RC (lY s) cY /\ WR (out s) lw /\
  (nn (pl s) <= 56 /\ nn (p s) < 2 ^ nn (pl s)) /\ (nn (len s) <= 64 /\ nn (x s) < 2 ^ 32 /\ nn (x2 s) < 2 ^ 32 /\ two (x s) (x2 s) < 2 ^ nn (len s)) /\
  G orig I cX cx M cy cY lw (lets (nn (pl s)) (nn (p s))) (lets (nn (len s)) (two (x s) (x2 s))).
Ltac inv H := destruct H as (cX & cx & cy & cY & lw & iX & ix & iy & iY & io & ip & ir & ig); cbn [lX xn xp ld yn yp pl p lY out len x x2] in *.
Ltac ex5 a b c d e := exists a, b, c, d, e; cbn [lX xn xp ld yn yp pl p lY out len x x2].
Section S. Variables (tab : array int) (F : nat).
Hypothesis readok : forall d len r inp xs, sz d <= 2 ^ 45 -> nn len <= sz d -> wf d inp -> val d inp < 2 ^ nn len -> Rep xs r ->
  size xs + nn len <= 2 ^ 44 -> Reads d xs (nn len) (val d inp) (read tab d len r inp).
Hypothesis tabok : SpI 3 (u8 tab).
Lemma flush_ok orig I M s s' : flush tab s = Some s' -> Inv orig I M s -> Inv orig I M s' /\ nn (pl s') = 0 /\ ld s' = ld s /\ yn s' = yn s /\ yp s' = yp s.
Proof.
  intros h k. destruct s as [X xn xp d yn yp pl p Y out len x x2]. unfold flush in h. destruct (eqb_nn pl 0) as [e|e]. injection h as <-. repeat split. exact k. exact e.
  hyp h. destruct p0 as [o Y']. hyp h. injection h as <-. inv k. destruct ip as [p1 p2]. assert (w := ofi_wr pl p p2 ltac:(lia)). destruct (rdw_ok tab readok _ _ _ _ _ _ e0 iY w) as (l' & c' & q1 & _ & _ & q2 & q3).
  split; [|repeat split]. ex5 cX cx cy c' (lw ++ l'). split. exact iX. split. exact ix. split. exact iy. split. exact q2. split. exact (cat_wr _ _ _ _ _ e1 q1 io). split. split. discriminate. reflexivity. split. exact ir. exact (G_flush _ _ _ _ _ _ _ _ _ _ _ _ q3 ig).
Qed.
Lemma pl0 s : nn (pl s) = 0 -> lets (nn (pl s)) (nn (p s)) = []. Proof. intros ->. reflexivity. Qed.
Lemma spillY_ok orig I M s s' : spillY tab s = Some s' -> Inv orig I M s -> Inv orig I M s' /\ nn (pl s') = 0 /\ ld s' = ld s /\ yn s' = 0%uint63.
Proof.
  intros h k. unfold spillY in h. hyp h. destruct (flush_ok _ _ _ _ _ e k) as (k' & e1 & e2 & _). clear e k. destruct l as [X xn xp d yn yp pl p Y out len x x2]. hyp h. injection h as <-.
  split; [|repeat split; [exact e1|exact e2]]. inv k'. ex5 cX cx (@nil el) (cy ++ cY) lw. split. exact iX. split. exact ix. split. apply RS00. split. exact (cat_rc _ _ _ _ _ e (ofi_rc _ _ _ iy) iY). split. exact io. split. exact ip. split. exact ir. rewrite e1 in *. exact (G_spillY _ _ _ _ _ _ _ _ _ ig).
Qed.
Lemma spillX_ok orig I M s s' : spillX tab s = Some s' -> Inv orig I M s -> Inv orig I M s' /\ pl s' = pl s /\ ld s' = ld s /\ yn s' = yn s /\ xn s' = 0%uint63.
Proof.
  intros h k. destruct s as [X xn xp d yn yp pl p Y out len x x2]. unfold spillX in h. destruct (eqb_nn xn 0) as [e|e]. injection h as <-. repeat split. exact k. apply nn_inj. exact e.
  hyp h. destruct p0 as [[n D o] r]. hyp h. injection h as <-. inv k. destruct ir as (r1 & r2 & r3 & r4). destruct (rdw_ok tab readok _ _ _ _ _ _ e0 (ofi_rc _ _ _ ix) (two_wr _ _ _ r1 r2 r3 r4)) as (l' & c' & q1 & q4 & q5 & q2 & q3). cbn [rn rd] in q4, q5. subst n D.
  split; [|repeat split]. destruct q1 as (v & (_ & v1 & v2 & v3 & _) & _ & v4). cbn [rn rd rP] in *. subst v. destruct v2 as [v5 v6]. change (val 1 o) with (two (lf (lo o)) (lf (hi o))) in *. subst l'.
  ex5 (cX ++ c') (@nil el) cy cY lw. split. exact (cat_rc _ _ _ _ _ e1 iX q2). split. apply RS00. split. exact iy. split. exact iY. split. exact io. split. exact ip. split. exact (conj r1 (conj v5 (conj v6 v3))). exact (G_spillX _ _ _ _ _ _ _ _ _ _ _ _ q3 ig).
Qed.
Lemma nz0 n q a : RS n q a -> nn n = 0 -> a = []. Proof. apply RS_0. Qed.
Lemma sum47 n m : nn n <= 55 -> nn m <= 55 -> (n + m <=? 47)%uint63 = true -> nn n + nn m <= 47 /\ nn (n + m)%uint63 = nn n + nn m.
Proof. intros a b h. apply leb_t in h. change (nn 47) with 47 in h. assert (100000 < 2 ^ 63) by reflexivity. rewrite nn_add in * by lia. auto. Qed.
Lemma addX_ok orig I M s s' n q a : addX tab s n q = Some s' -> RS n q a -> Inv orig I (a ++ M) s -> Inv orig I M s' /\ ld s' = ld s.
Proof.
  intros h r k. unfold addX in h. destruct (eqb_nn n 0) as [e|e]. injection h as <-. rewrite (RS_0 _ _ _ r e) in k. auto.
  destruct s as [X xn xp d yn yp pl p Y out len x x2]. destruct (n + xn <=? 47)%uint63 eqn:e1.
  - injection h as <-. inv k. apply sum47 in e1; [|apply r|apply ix]. split; [|reflexivity]. ex5 cX (cx ++ a) cy cY lw. split. exact iX. split. { replace (n + xn)%uint63 with (xn + n)%uint63 by (apply nn_inj; assert (100000 < 2 ^ 63) by reflexivity; rewrite !nn_add; lia). apply RS_app. exact ix. exact r. lia. }
    split. exact iy. split. exact iY. split. exact io. split. exact ip. split. exact ir. unfold G in *. rewrite <- !app_assoc in *. exact ig.
  - hyp h. destruct (spillX_ok _ _ _ _ _ e0 k) as (k' & _ & e2 & _ & e3). destruct l as [X' xn' xp' d' yn' yp' pl' p' Y' out' len' x' x2']. injection h as <-. split; [|exact e2]. inv k'. subst xn'.
    rewrite (RS_0 _ _ _ ix eq_refl) in *. ex5 cX a cy cY lw. split. exact iX. split. exact r. split. exact iy. split. exact iY. split. exact io. split. exact ip. split. exact ir. unfold G in *. cbn [List.app] in ig. rewrite <- !app_assoc in ig. exact ig.
Qed.
Lemma addY_ok orig I M s s' n q a : addY tab s n q = Some s' -> RS n q a -> Inv orig I (M ++ a) s -> Inv orig I M s' /\ ld s' = ld s.
Proof.
  intros h r k. unfold addY in h. destruct (eqb_nn n 0) as [e|e]. injection h as <-. rewrite (RS_0 _ _ _ r e), app_nil_r in k. auto.
  destruct s as [X xn xp d yn yp pl p Y out len x x2]. destruct (n + yn <=? 47)%uint63 eqn:e1.
  - injection h as <-. inv k. apply sum47 in e1; [|apply r|apply iy]. split; [|reflexivity]. ex5 cX cx (a ++ cy) cY lw. split. exact iX. split. exact ix. split. apply RS_app. exact r. exact iy. lia.
    split. exact iY. split. exact io. split. exact ip. split. exact ir. unfold G in *. rewrite <- !app_assoc in *. exact ig.
  - hyp h. destruct (spillY_ok _ _ _ _ _ e0 k) as (k' & _ & e2 & e3). destruct l as [X' xn' xp' d' yn' yp' pl' p' Y' out' len' x' x2']. injection h as <-. split; [|exact e2]. inv k'. subst yn'.
    rewrite (RS_0 _ _ _ iy eq_refl) in *. ex5 cX cx a cY lw. split. exact iX. split. exact ix. split. exact r. split. exact iY. split. exact io. split. exact ip. split. exact ir. unfold G in *. rewrite app_nil_r in ig. exact ig.
Qed.
Lemma bit1 p t : (p >> t =? 1)%uint63 = true -> nn (p >> t)%uint63 = 1. Proof. intros h. exact (eqb_t _ _ h). Qed.
Lemma take_ok orig I T s T' s' : take tab T s = Some (T', s') -> TOk T -> ok T (ld s) -> Inv orig I (ev T (ld s)) s -> TOk T' /\ Le T T' /\ ok T' (ld s') /\ Inv orig I (ev T' (ld s')) s'.
Proof.
  intros h t o k. unfold take in h. destruct s as [X xn xp d yn yp pl p Y out len x x2]. cbn [ld] in *. destruct (eqb_nn yn 0) as [e|e]; cbn [negb] in h; cbv zeta in h.
  - hyp h. destruct (flush_ok _ _ _ _ _ e0 k) as (k' & e1 & e2 & e3 & _). clear k e0. destruct l as [X' xn' xp' d' yn' yp' pl' p' Y' out' len' x' x2']. cbn [ld Prog.yn] in e2, e3. subst d' yn'. clear X xn xp yp pl p Y out len x x2.
    destruct (rn Y' =? 0)%uint63; [discriminate|]. inv k'. rewrite (RS_0 _ _ _ iy e) in *. destruct (cut Y' 32) as [a b] eqn:ec. assert (kc := cut_rc Y' 32 cY iY). rewrite ec in kc. destruct kc as (ca & cb & k1 & k2 & ->). rewrite e1 in *.
    destruct (rn a <=? 47)%uint63 eqn:e47.
    + hyp h. hyp h. hyp h. destruct p as [d2 T2]. injection h as <- <-. apply leb_t in e47. change (nn 47) with 47 in e47. assert (ra := toi_rs a ca k1 ltac:(lia)). apply ltb_t in e0. apply bit1 in e2. destruct (take_rs _ _ _ _ ra e0 e2) as (c' & -> & rb).
      destruct (more_ok _ _ _ _ _ t o e3) as (t2 & L & o2 & v). split. exact t2. split. exact L. split. exact o2. ex5 cX cx c' cb lw. split. exact iX. split. exact ix. split. exact rb. split. exact k2. split. exact io. split. rewrite e1. exact ip. split. exact ir.
      rewrite v, e1. apply G_one. exact (G_pullY _ _ _ _ _ [] _ _ _ _ ig).
    + hyp h. destruct p as [k0 Y2]. hyp h. destruct p as [d2 T2]. injection h as <- <-. destruct (pop_rc _ _ _ _ e0 iY) as (c' & rc & ec').
      destruct (more_ok _ _ _ _ _ t o e2) as (t2 & L & o2 & v). split. exact t2. split. exact L. split. exact o2. ex5 cX cx (@nil el) c' lw. split. exact iX. split. exact ix. split. rewrite <- (RS_0 _ _ _ iy e). exact iy. split. exact rc. split. exact io. split. rewrite e1. exact ip. split. exact ir.
      rewrite v, e1, ec' in *. apply G_one. exact (G_pullY _ _ _ _ _ [] [ctrI k0] _ _ _ ig).
  - hyp h. hyp h. hyp h. destruct p0 as [d2 T2]. injection h as <- <-. inv k. apply ltb_t in e0. apply bit1 in e1. destruct (take_rs _ _ _ _ iy e0 e1) as (c' & -> & rb).
    destruct (more_ok _ _ _ _ _ t o e2) as (t2 & L & o2 & v). split. exact t2. split. exact L. split. exact o2. ex5 cX cx c' cY lw. split. exact iX. split. exact ix. split. exact rb. split. exact iY. split. exact io. split. exact ip. split. exact ir.
    rewrite v. apply G_one. exact ig.
Qed.
Lemma fit_ok orig I M s s' : fit tab s = Some s' -> Inv orig I M s -> Inv orig I M s' /\ ld s' = ld s /\ nn (xn s') <= 47 /\ nn (yn s') <= 47.
Proof.
  intros h k. unfold fit in h. hyp h. assert (A : Inv orig I M l /\ ld l = ld s /\ nn (xn l) <= 47).
  { destruct (ltb_nn 47 (xn s)) as [q|q]. destruct (spillX_ok _ _ _ _ _ e k) as (a & _ & b & _ & c). rewrite c. split. exact a. split. exact b. discriminate. injection e as <-. split. exact k. split. reflexivity. change (nn 47) with 47 in q. lia. }
  clear e k. destruct A as (k & e1 & e2). destruct (ltb_nn 47 (yn l)) as [q|q].
  - assert (B : xn s' = xn l). { unfold spillY, flush in h. destruct l as [X xn xp d yn yp pl p Y out len x x2]. destruct (pl =? 0)%uint63. hyp h. injection h as <-. reflexivity. hyp h. hyp e. destruct p0. hyp e. injection e as <-. hyp h. injection h as <-. reflexivity. }
    destruct (spillY_ok _ _ _ _ _ h k) as (a & _ & b & c). rewrite c, b, B. split. exact a. split. exact e1. split. exact e2. discriminate.
  - injection h as <-. change (nn 47) with 47 in q. split. exact k. split. exact e1. split. exact e2. lia.
Qed.
Lemma adv_ok c x x2 : nn c <= 32 -> nn x < 2 ^ 32 -> nn x2 < 2 ^ 32 -> let '(y, y2) := adv c x x2 in nn y < 2 ^ 32 /\ nn y2 < 2 ^ 32 /\ two y y2 = two x x2 >> nn c.
Proof.
  intros hc h1 h2. unfold adv. assert (e : nn (((x >> c) lxor (x2 << (32 - c))) land RowTree.mask)%uint63 = low (two x x2 >> nn c) 32).
  { rewrite nn_mask32, nn_xor, nn_shr, nn_shl, nn_sub by exact hc. change (nn 32) with 32. unfold two. bits. f_equal. f_equal. lia. }
  split. rewrite e. apply low_lt. split. rewrite nn_shr. eapply shr_lt. exact h2. lia. unfold two at 1. rewrite e, nn_shr. rewrite <- (low_add (two x x2 >> nn c) 32) at 2. do 2 f_equal. unfold two. bits. rewrite (pow_tb _ 32 _ h1) by lia. rewrite xorb_false_l. f_equal. lia.
Qed.
Lemma eat_ok orig I T s s' c un uP uo a e : eat tab s c un uP e = Some s' -> Inv orig I (ev T (ld s)) s -> nn (yn s) <= 47 -> nn c <= nn (len s) -> nn c <= 3 -> RS un uP a ->
  (forall cx, RS (xn s) (xp s) cx -> Rd cx (text (lets (nn c) (two (x s) (x2 s)))) (text (lets (nn c) (nn uo))) a) -> ES T (ev T (ld s)) (nn c) (nn uo) e -> Inv orig I (ev T (ld s')) s' /\ ok T (ld s').
Proof.
  intros h k hy hc h3 ru rd es. destruct e as [| |m o exn exp d' eyn eyp]; try discriminate. destruct s as [X xn xp d yn yp pl p Y out len x x2]. unfold eat in h. hyp h. rename e into hp. apply leb_t in hp. change (nn 48) with 48 in hp.
  cbn [ES ld Prog.yn Prog.xn Prog.xp Prog.len Prog.x Prog.x2] in *. destruct es as (m8 & mo & o' & _ & _ & ea & ey & r1 & r2 & r3). destruct k as (cX & cx & cy & cY & lw & iX & ix & iy & iY & io & ip & ir & ig). cbn [lX Prog.xn Prog.xp Prog.yn Prog.yp Prog.pl Prog.p lY Prog.out Prog.len Prog.x Prog.x2] in *.
  assert (q := small_ok tab tabok m yn yp o cy iy hy m8 mo). destruct (small tab m yn yp o) as [wo wn wP]. destruct q as (q1 & q2 & cy' & q3 & q4). destruct ir as (i1 & i2 & i3 & i4). assert (q5 := adv_ok c x x2 ltac:(lia) i2 i3). destruct (adv c x x2) as [y y2]. destruct q5 as (j1 & j2 & j3).
  hyp h. hyp h. rename l into s1, l0 into s2. destruct ip as [p1 p2].
  assert (em : nn (pl + m)%uint63 = nn pl + nn m) by (apply nn_add; assert (100000 < 2 ^ 63) by reflexivity; lia).
  assert (K : Inv orig I (ea ++ ev T d' ++ ey) (mkL X un uP d' wn wP (pl + m) (p lxor (wo << pl)) Y out (len - c) y y2)).
  { ex5 cX a cy' cY lw. split. exact iX. split. exact ru. split. exact q3. split. exact iY. split. exact io. assert (es : nn (p lxor (wo << pl))%uint63 = nn p ^^ (nn wo << nn pl)) by (rewrite nn_xor, (nn_shl' wo pl (nn m)); [reflexivity|exact q1|lia]). assert (el : nn (len - c)%uint63 = nn len - nn c) by (apply nn_sub; exact hc).
    split. { rewrite em, es. split. lia. apply xor_lt. eapply lt_le. exact p2. lia. eapply shl_lt. exact q1. lia. } split. { rewrite el, j3. split. lia. split. exact j1. split. exact j2. eapply shr_lt. exact i4. lia. }
    rewrite em, es, lets_join by exact p2. rewrite el, j3. eapply G_eat; [|replace (nn len) with (nn c + (nn len - nn c)) in ig by lia; rewrite lets_add in ig; exact ig].
    eapply Rd_par. exact (rd cx ix). assert (z := Rd_par _ _ _ _ _ _ _ r3 q4). rewrite <- !app_assoc in *. exact z. }
  assert (K2 : Inv orig I (ea ++ ev T d' ++ ey) s1 /\ ld s1 = d'). { destruct (48 <? pl + m)%uint63. destruct (flush_ok _ _ _ _ _ e K) as (a1 & _ & a2 & _). auto. injection e as <-. auto. } clear K e. destruct K2 as [K e].
  destruct (addX_ok _ _ _ _ _ _ _ _ e0 r1 K) as [K2 e2]. destruct (addY_ok _ _ _ _ _ _ _ _ h r2 K2) as [K3 e3]. assert (e4 : ld s' = d') by congruence. rewrite e4. split. exact K3. exact o'.
Qed.
Definition Res orig I T T' q X d Y := TOk T' /\ Le T T' /\ ok T' d /\ exists l cx cy, WR q l /\ RC X cx /\ RC Y cy /\ Rd orig (text I) (text l) (cx ++ ev T' d ++ cy).
Lemma Res_le orig I T U T' q X d Y : Le T U -> Res orig I U T' q X d Y -> Res orig I T T' q X d Y.
Proof. intros h (a & b & c). split. exact a. split. exact (Le_trans _ _ _ h b). exact c. Qed.
Lemma Inv_le orig I T U s : Le T U -> ok T (ld s) -> Inv orig I (ev T (ld s)) s -> Inv orig I (ev U (ld s)) s.
Proof. intros h o k. destruct (h _ o) as [_ e]. rewrite e. exact k. Qed.
Lemma loop_ok orig I : forall f T s T' q X d Y, loop tab F f T s = Some (T', q, X, d, Y) -> TOk T -> ok T (ld s) -> Inv orig I (ev T (ld s)) s -> Res orig I T T' q X d Y.
Proof.
  induction f; intros T s T' q X d Y h t o k; [discriminate|]. cbn [loop] in h. destruct (eqb_nn (len s) 0) as [e|e]; [|destruct (eqb_nn (ld s) 0) as [e'|e']].
  - assert (e9 : len s = 0%uint63) by (apply nn_inj; exact e). hyp h. destruct (spillY_ok _ _ _ _ _ e0 k) as (k' & e1 & e2 & e3). assert (e4 : len l = len s). { unfold spillY, flush in e0. destruct s as [X1 xn xp d1 yn yp pl p Y1 out len x x2]. destruct (pl =? 0)%uint63. hyp e0. injection e0 as <-. reflexivity. hyp e0. hyp e4. destruct p0. hyp e4. injection e4 as <-. hyp e0. injection e0 as <-. reflexivity. }
    rewrite e9 in e4. clear k e0. destruct l as [X1 xn xp d1 yn yp pl p Y1 out len x x2]. hyp h. injection h as <- <- <- <- <-. inv k'. subst len yn. rewrite (RS_0 _ _ _ iy eq_refl), e1 in *. split. exact t. split. apply Le_refl. rewrite e2. split. exact o. exists lw, (cX ++ cx), cY.
    split. exact io. split. exact (cat_rc _ _ _ _ _ e0 iX (ofi_rc _ _ _ ix)). split. exact iY. exact (G_end _ _ _ _ _ _ _ ig).
  - hyp h. hyp h. destruct (spillX_ok _ _ _ _ _ e0 k) as (k1 & _ & a1 & _ & a2). destruct (spillY_ok _ _ _ _ _ e1 k1) as (k2 & b1 & b2 & b3).
    assert (B : xn l0 = xn l). { unfold spillY, flush in e1. destruct l as [X1 xn xp d1 yn yp pl p Y1 out len x x2]. destruct (pl =? 0)%uint63. hyp e1. injection e1 as <-. reflexivity. hyp e1. hyp e2. destruct p0. hyp e2. injection e2 as <-. hyp e1. injection e1 as <-. reflexivity. }
    rewrite a2 in B. clear k k1 e0 e1. destruct l0 as [X1 xn xp d1 yn yp pl p Y1 out len x x2]. hyp h. destruct p0 as [o1 Y2]. hyp h. hyp h. injection h as <- <- <- <- <-. inv k2. subst xn yn. rewrite (RS_0 _ _ _ iy eq_refl), (RS_0 _ _ _ ix eq_refl), b1 in *.
    apply nn_inj in e'. rewrite e', (t_0 _ t) in ig. destruct ir as (r1 & r2 & r3 & r4). destruct (rdw_ok tab readok _ _ _ _ _ _ e0 iY (two_wr _ _ _ r1 r2 r3 r4)) as (l' & c' & q1 & _ & _ & q2 & q3). split. exact t. split. apply Le_refl. split. apply ok0. exists (lw ++ l'), (cX ++ c'), (@nil el).
    split. exact (cat_wr _ _ _ _ _ e1 q1 io). split. exact (cat_rc _ _ _ _ _ e2 iX q2). split. apply RC_r0. rewrite (t_0 _ t), app_nil_r. exact (G_none _ _ _ _ _ _ _ _ q3 ig).
  - hyp h. destruct (fit_ok _ _ _ _ _ e0 k) as (k1 & a1 & a2 & a3). clear k e0. rename l into s1. rewrite <- a1 in o, k1. set (c := if (len s1 <? 3)%uint63 then len s1 else 3%uint63) in *. cbv zeta in h.
    assert (hc : nn c <= 3 /\ nn c <= nn (len s1)) by (unfold c; destruct (ltb_nn (len s1) 3) as [z|z]; change (nn 3) with 3 in *; lia). clearbody c. destruct hc as [c3 cl].
    assert (el : nn (x s1 land ((1 << c) - 1))%uint63 = low (nn (x s1)) (nn c)) by (apply nn_mask; lia).
    assert (S : exists cx, RS (xn s1) (xp s1) cx) by (destruct k1 as (? & cx & ? & ? & ? & _ & z & _); eauto). destruct S as [cx S].
    assert (K := fun cx S => small_ok tab tabok c (xn s1) (xp s1) (x s1 land ((1 << c) - 1))%uint63 cx S a2 ltac:(lia) ltac:(rewrite el; apply low_lt)). destruct (small tab c (xn s1) (xp s1) _) as [uo un uP]. assert (K1 := K cx S). destruct K1 as (u1 & u2 & a & u3 & u4).
    hyp h. destruct p as [e2 T2]. destruct (ask_ok F _ _ _ _ _ _ t o c3 u1 e0) as (t2 & L & es). assert (o2 := proj1 (L _ o)). assert (k2 := Inv_le _ _ _ _ _ L o k1). rewrite <- (proj2 (L _ o)) in es.
    assert (TK : forall r, (let* (T, s) := take tab T2 s1 in loop tab F f T s) = Some r -> r = (T', q, X, d, Y) -> Res orig I T T' q X d Y).
    { intros r h' ->. hyp h'. destruct p as [T3 s3]. destruct (take_ok _ _ _ _ _ _ e1 t2 o2 k2) as (t3 & L3 & o3 & k3). eapply Res_le; [|exact (IHf _ _ _ _ _ _ _ h' t3 o3 k3)]. exact (Le_trans _ _ _ L L3). }
    destruct e2 as [| |m o4 exn exp d4 eyn eyp]; [exact (TK _ h eq_refl)|exact (TK _ h eq_refl)|]. clear TK. hyp h. eapply Res_le. exact L.
    assert (E : forall cx, RS (xn s1) (xp s1) cx -> Rd cx (text (lets (nn c) (two (x s1) (x2 s1)))) (text (lets (nn c) (nn uo))) a).
    { intros cx' S'. assert (cx' = cx) as ->. { destruct S as (_ & xs & z1 & z2 & ->), S' as (_ & ys & z3 & z4 & ->). f_equal. apply pol_ext; congruence. } rewrite el in u4. rewrite lets_low in u4. replace (lets (nn c) (two (x s1) (x2 s1))) with (lets (nn c) (nn (x s1))). exact u4. apply lets_congr. intros j hj. unfold two. rewrite N.lxor_spec, tb_shl. destruct (N.leb_spec 32 j); [lia|]. rewrite xorb_false_r. reflexivity. }
    destruct (eat_ok _ _ _ _ _ _ _ _ _ _ _ e1 k2 a3 cl c3 u3 E es) as [k3 o3]. exact (IHf _ _ _ _ _ _ _ h t2 o3 k3).
Qed.
Lemma dfct_ok : forall f T d Y w T' q X d' Y' l cy, dfct tab F f T d Y w = Some (T', q, X, d', Y') -> TOk T -> ok T d -> RC Y cy -> WR w l -> Res (ev T d ++ cy) l T T' q X d' Y'.
Proof.
  induction f; intros T d Y w T' q X d' Y' l cy h t o ry rw; [discriminate|]. cbn [dfct] in h. destruct (leb_nn (rn w) 64) as [e|e].
  - unfold leaf in h. cbv zeta in h. destruct (wr_two w l rw e) as (r1 & r2 & r3 & r4). change (nn 64) with 64 in e. refine (loop_ok _ _ _ _ _ _ _ _ _ _ h t o _). cbn [ld]. ex5 (@nil el) (@nil el) (@nil el) cy (@nil bool). split. apply RC_r0. split. apply RS00. split. apply RS00. split. exact ry. split. apply WR_r0.
    split. split. discriminate. reflexivity. split. exact (conj e (conj r1 (conj r2 r3))). rewrite <- r4. apply G_start.
  - hyp h. destruct p as [w1 w2]. destruct (halves_wr _ _ _ _ e0 rw) as (l1 & l2 & h1 & h2 & -> & _). destruct (cut Y _) as [g r] eqn:ec. assert (kc := cut_rc Y (2 * rn w + 64) cy ry). rewrite ec in kc. destruct kc as (cg & cr & rg & rr & ->).
    hyp h. destruct p as [[[[T1 o1] X1] d1] Y1]. destruct (IHf _ _ _ _ _ _ _ _ _ _ _ e1 t o rg h1) as (t1 & L1 & k1 & (m1 & x1 & y1 & a1 & a2 & a3 & a4)).
    hyp h. destruct p as [b X2]. destruct (rdw_ok tab readok _ _ _ _ _ _ e2 a2 h2) as (m2 & x2 & b1 & _ & _ & b2 & b3).
    hyp h. destruct p as [[[[T2 o2] X3] d2] Y2]. destruct (IHf _ _ _ _ _ _ _ _ _ _ _ e3 t1 k1 a3 b1) as (t2 & L2 & k2 & (m3 & x3 & y3 & c1 & c2 & c3 & c4)).
    hyp h. hyp h. destruct p as [q0 r']. assert (wo := cat_wr _ _ _ _ _ e4 c1 a1). destruct (rdw_ok tab readok _ _ _ _ _ _ e5 rr wo) as (m4 & x4 & g1 & _ & _ & g2 & g3). hyp h. hyp h. injection h as <- <- <- <- <-.
    split. exact t2. split. exact (Le_trans _ _ _ L1 L2). split. exact k2. exists m4, (x2 ++ x3), (y3 ++ x4). split. exact g1. split. exact (cat_rc _ _ _ _ _ e6 b2 c2). split. exact (cat_rc _ _ _ _ _ e7 c3 g2).
    rewrite text_app in g3 |- *. assert (z := Rd_seq _ _ _ _ _ _ _ a4 (Rd_par _ _ _ _ _ _ _ b3 c4)). assert (z2 := Rd_par _ _ _ _ _ _ _ z g3). rewrite <- !app_assoc in *. exact z2.
Qed.
End S.
