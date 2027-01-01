(** The table of irregular elements. *)
From Coq Require Import NArith ZArith Uint63 PArray List Bool Lia. Import ListNotations.
From Halt1RB1LE Require Import El RowPoly RowTree RowTreeOk RowStep Mach Words Rows Prog Rep Small Letters.
Open Scope N_scope.
Lemma eqe_ok x y : eqe x y = true -> x = y.
Proof.
  destruct x as [e d p a], y as [e' d' p' a']. unfold eqe. intros h.
  destruct (match e, e' with F n, F m => N.eqb n m | Op n, Op m => N.eqb n m | _, _ => false end) eqn:h1; [|discriminate]. assert (e = e') as <-. { destruct e, e'; try discriminate; apply N.eqb_eq in h1; congruence. }
  destruct (Z.eqb_spec d d') as [<-|]; [|discriminate]. destruct (Bool.eqb a a') eqn:h2; [|discriminate]. apply eqb_prop in h2. subst a'. f_equal.
  revert p' h. induction p as [|b p IH]; intros [|b' p'] h; try discriminate. reflexivity. destruct (Bool.eqb b b') eqn:h2; [|discriminate]. apply eqb_prop in h2. f_equal; auto.
Qed.
Lemma eqs_ok a : forall b, eqs a b = true -> a = b.
Proof. induction a as [|x a IH]; intros [|y b] h; try discriminate. reflexivity. cbn [eqs] in h. destruct (eqe x y) eqn:e; [|discriminate]. apply eqe_ok in e. f_equal; auto. Qed.
Lemma look_ok l x : look l x = 0%uint63 \/ In (x, look l x) l.
Proof. induction l as [|[y i] l IH]; cbn [look In]. auto. destruct (eqs x y) eqn:e. apply eqs_ok in e. subst y. auto. tauto. Qed.
Lemma isC_ok x k : isC x = Some k -> x = ctr k.
Proof.
  destruct x as [[a|a] d p al]; [|discriminate]. cbn [isC]. destruct p as [|[] [|]]; try discriminate. destruct al; [discriminate|]. cbv zeta. destruct (N.eqb_spec a (3 * (a / 3))) as [e|]; [|discriminate].
  destruct (Z.eqb_spec d (-2 - 2 * Z.of_N (a / 3))) as [->|]; [|discriminate]. intros h. injection h as <-. unfold ctr. rewrite <- e. reflexivity.
Qed.
Lemma front_ok l : forall a b, front l = (a, b) -> l = map ctr a ++ b.
Proof. induction l as [|x l IH]; intros a b h; cbn [front] in h. injection h as <- <-. reflexivity. destruct (isC x) eqn:e; [|injection h as <- <-; reflexivity]. destruct (front l). injection h as <- <-. apply isC_ok in e. subst x. cbn. f_equal. auto. Qed.
Lemma back_ok l : forall a b, back l = (a, b) -> l = a ++ map ctr b.
Proof.
  induction l as [|x l IH]; intros a b h; cbn [back] in h. injection h as <- <-. reflexivity. destruct (back l) as [m k]. specialize (IH _ _ eq_refl). subst l.
  destruct m; [destruct (isC x) eqn:e|]; injection h as <- <-; try reflexivity. apply isC_ok in e. subst x. reflexivity.
Qed.
Lemma cs_N a : cs (map N.to_nat a) = map ctr a. Proof. unfold cs. rewrite map_map. apply map_ext. intros. rewrite N2Nat.id. reflexivity. Qed.
Lemma sizeN_ok a : size (map N.to_nat a) = sizeN a. Proof. induction a; cbn [map size sizeN]; lia. Qed.
Lemma polN_ok a : pol (map N.to_nat a) = polN a. Proof. induction a; cbn [map pol polN]. reflexivity. rewrite IHa, sizeN_ok. reflexivity. Qed.
Lemma N_rs a : sizeN a <= 47 -> RS (Ni (sizeN a)) (Ni (polN a)) (map ctr a) /\ nn (Ni (sizeN a)) <= 47.
Proof.
  intros h. assert (l := pol_lt (map N.to_nat a)). rewrite sizeN_ok, polN_ok in l. assert (e1 : nn (Ni (sizeN a)) = sizeN a) by (apply Ni_ok; eapply N.le_lt_trans; [exact h|reflexivity]).
  assert (e2 : nn (Ni (polN a)) = polN a) by (apply Ni_ok; eapply lt_le; [exact l|lia]). rewrite e1. split; [|exact h]. split. rewrite e1. lia. exists (map N.to_nat a). rewrite sizeN_ok, polN_ok, cs_N. auto.
Qed.

Polymorphic Lemma get_set@{u} {A : Type@{u}} (t : array A) i a j : (i = j /\ t.[i <- a].[j] = a) \/ t.[i <- a].[j] = t.[j].
Proof.
  destruct (eqb_nn i j) as [e|e]. apply nn_inj in e. subst j. destruct (i <? PArray.length t)%uint63 eqn:l. left. split. reflexivity. apply get_set_same. exact l.
  right. rewrite !get_out_of_bounds, default_set. reflexivity. exact l. rewrite length_set. exact l. right. apply get_set_other. congruence.
Qed.
Definition ev (T : Tb) (d : int) := (xsof T).[d].
Definition ok (T : Tb) (d : int) := nn d <= nn (cnt T).
Definition Le (T T' : Tb) := forall d, ok T d -> ok T' d /\ ev T' d = ev T d.
Definition ES (T : Tb) (x : list el) (c l : N) (e : ent) : Prop := match e with Ent m o xn xp d yn yp => nn m <= 8 /\ nn o < 2 ^ nn m /\ ok T d /\ nn xn <= 47 /\ nn yn <= 47 /\
  exists a y, RS xn xp a /\ RS yn yp y /\ Rd x (text (lets c l)) (text (lets (nn m) (nn o))) (a ++ ev T d ++ y) | _ => True end.
Record TOk (T : Tb) : Prop := {
  t_c : nn (cnt T) <= 65000; t_l : PArray.length (xsof T) = 65536%uint63; t_0 : ev T 0 = [];
  t_i : forall h x i, In (x, i) (ids T).[h] -> ok T i /\ ev T i = x;
  t_m : forall j, (memo T).[j] = Un \/ exists d c l, ok T d /\ nn c <= 3 /\ nn l < 2 ^ nn c /\ j = slot d c l /\ ES T (ev T d) (nn c) (nn l) (memo T).[j];
  t_a : forall j, (app T).[j] = 0%uint63 \/ exists d k, ok T d /\ nn k <= 15 /\ nn j = nn d * 16 + nn k /\ ok T (app T).[j] /\ ev T (app T).[j] = ev T d ++ [ctrI k] }.
Lemma Le_refl T : Le T T. Proof. intros d h. auto. Qed.
Lemma Le_trans T U V : Le T U -> Le U V -> Le T V. Proof. intros h k d o. destruct (h d o) as [a b]. destruct (k d a) as [c e]. split. exact c. congruence. Qed.
Lemma ES_le T U x c l e : Le T U -> ES T x c l e -> ES U x c l e.
Proof. intros h. destruct e as [| |m o xn xp d yn yp]; auto. cbn [ES]. intros (a & b & o1 & e1 & f & g). destruct (h d o1) as [o2 e2]. rewrite e2. repeat (split; [assumption|]). exact g. Qed.
Lemma ok0 T : ok T 0. Proof. apply N.le_0_l. Qed.
Lemma newT_ok : TOk (newT tt).
Proof.
  split. discriminate. reflexivity. unfold ev, newT. cbn [xsof]. apply get_make. intros h x i. unfold newT. cbn [ids]. rewrite get_make. intros []. intros j. left. unfold newT. cbn [memo]. apply get_make. intros j. left. unfold newT. cbn [app]. apply get_make.
Qed.
Lemma intern_ok T x d T' : TOk T -> intern T x = Some (d, T') -> TOk T' /\ Le T T' /\ ok T' d /\ ev T' d = x.
Proof.
  intros k h. unfold intern in h. destruct x as [|x0 x1]. { injection h as <- <-. split. exact k. split. apply Le_refl. split. apply ok0. apply k. }
  assert (ne : x0 :: x1 <> []) by discriminate. set (x := x0 :: x1) in *. cbv zeta in h. set (j := hsh _ _) in *. clearbody x j. destruct T as [c J X M A]. destruct (look_ok J.[j] x) as [e|e].
  - rewrite e in h. cbn in h. hyp h. injection h as <- <-. apply ltb_t in e0. change (nn 65000) with 65000 in e0. assert (p : 100000 < 2 ^ 63) by reflexivity.
    assert (ec : nn (c + 1)%uint63 = nn c + 1) by (apply nn_add; change (nn 1) with 1; lia). destruct k as [k1 k2 k3 k4 k5 k6]. unfold ev, ok in *. cbn [cnt xsof ids memo app] in *.
    set (T' := mkT (c + 1) J.[j <- (x, c + 1)%uint63 :: J.[j]] X.[c + 1 <- x] M A). change (TOk T' /\ Le (mkT c J X M A) T' /\ ok T' (c + 1) /\ ev T' (c + 1) = x).
    assert (L : Le (mkT c J X M A) T').
    { intros d. unfold ok, ev, T'. cbn [cnt xsof]. intros h. split. lia. apply get_set_other. intros <-. lia. }
    assert (N : ok T' (c + 1) /\ ev T' (c + 1) = x).
    { split. apply N.le_refl. apply get_set_same. rewrite k2. destruct (ltb_nn (c + 1) 65536) as [_|l]. reflexivity. change (nn 65536) with 65536 in l. lia. }
    split; [|split; [exact L|exact N]]. split.
    + cbn. lia.
    + cbn. rewrite length_set. exact k2.
    + rewrite <- k3. apply (L 0%uint63). apply ok0.
    + intros j' y i hi. unfold T' in hi. cbn [ids] in hi. destruct (get_set J j ((x, (c + 1)%uint63) :: J.[j]) j') as [[<- q]|q]; rewrite q in hi; [destruct hi as [hi|hi]|]; [injection hi as <- <-; exact N| |]; destruct (k4 _ _ _ hi) as [o1 <-]; exact (L _ o1).
    + intros j'. destruct (k5 j') as [q|(d & c0 & l & o1 & o2 & o3 & o4 & o5)]; [left; exact q|right]. exists d, c0, l. destruct (L d o1) as [o6 o7]. rewrite o7. split. exact o6. repeat (split; [assumption|]). exact (ES_le _ _ _ _ _ _ L o5).
    + intros j'. destruct (k6 j') as [q|(d & c0 & o1 & o2 & o3 & o4 & o5)]; [left; exact q|right]. exists d, c0. destruct (L d o1) as [o6 o7]. destruct (L _ o4) as [o8 o9]. change ((app T').[j']) with (A.[j']). rewrite o7, o9. repeat split; assumption.
  - set (i := look J.[j] x) in *. clearbody i. destruct (i =? 0)%uint63 eqn:z.
    + (* a stored list is not empty, and the number 0 stands for the empty list *) exfalso. apply eqb_t, nn_inj in z. subst i. destruct (t_i _ k _ _ _ e) as [_ q]. rewrite (t_0 _ k) in q. exact (ne (eq_sym q)).
    + injection h as <- <-. split. exact k. split. apply Le_refl. exact (t_i _ k _ _ _ e).
Qed.

Section S. Variable F : nat.
Lemma entry_ok T d c l e T' : TOk T -> ok T d -> nn c <= 3 -> entry F T d c l = Some (e, T') -> TOk T' /\ Le T T' /\ ES T' (ev T d) (nn c) (nn l) e.
Proof.
  intros k o hc h. assert (NO : forall T, TOk T -> TOk T /\ Le T T /\ ES T (ev T d) (nn c) (nn l) No) by (intros; split; [assumption|split; [apply Le_refl|exact I]]).
  unfold entry in h. rewrite tol_ok, iN_nn, N2Nat.id in h. fold (ev T d) in h. destruct (feedC F (ev T d) _) as [[u ys]|] eqn:e1; [|injection h as <- <-; auto]. apply feedC_ok in e1.
  destruct (parse u) as [w|] eqn:e2; [|injection h as <- <-; auto]. apply parse_ok in e2. subst u. cbv zeta in h. set (m := N.of_nat (List.length w)) in *. destruct (N.ltb_spec 8 m) as [|hm]; [injection h as <- <-; auto|].
  destruct (front ys) as [a r] eqn:e3. destruct (back r) as [b y] eqn:e4. apply front_ok in e3. apply back_ok in e4. subst ys r. destruct (N.leb_spec (sizeN a) 47) as [ha|]; [|injection h as <- <-; auto]. destruct (N.leb_spec (sizeN y) 47) as [hy|]; [|injection h as <- <-; auto].
  hyp h. destruct p as [i U]. injection h as <- <-. destruct (intern_ok _ _ _ _ k e0) as (k2 & L & o2 & e5). split. exact k2. split. exact L. assert (em : nn (Ni m) = m) by (apply Ni_ok; eapply N.le_lt_trans; [exact hm|reflexivity]).
  destruct (N_rs a ha) as [q1 q2]. destruct (N_rs y hy) as [q3 q4]. destruct (vl_lets w) as [v1 v2]. unfold m in hm. lia. cbn [ES]. rewrite em, e5. fold m in v1, v2. split. exact hm. split. exact v2. split. exact o2. split. exact q2. split. exact q4.
  exists (map ctr a), (map ctr y). split. exact q1. split. exact q3. rewrite <- v1. exact e1.
Qed.
Lemma slot_v T d c l : TOk T -> ok T d -> nn c <= 3 -> nn l < 2 ^ nn c -> nn (slot d c l) = nn d * 16 + (2 ^ nn c + nn l) /\ 2 ^ nn c + nn l < 16 /\ nn d * 16 < 2 ^ 21.
Proof.
  intros k o hc hl. assert (h := t_c _ k). unfold ok in o. assert (p : 2 ^ nn c <= 2 ^ 3) by (apply N.pow_le_mono_r; lia). change (2 ^ 3) with 8 in p. assert (p63 : 2 ^ 21 + 1000 < 2 ^ 63) by reflexivity. change (2 ^ 21) with 2097152 in *.
  assert (e1 : nn (d * 16)%uint63 = nn d * 16) by (apply nn_mul; change (nn 16) with 16; lia). assert (e2 := nn1shl c ltac:(lia)). unfold slot. rewrite nn_add; rewrite nn_add; rewrite e1, e2; lia.
Qed.
Lemma slot_inj a b x y : x < 16 -> y < 16 -> a * 16 + x = b * 16 + y -> a = b /\ x = y. Proof. lia. Qed.
Lemma pow_inj3 a b x y : a <= 3 -> b <= 3 -> x < 2 ^ a -> y < 2 ^ b -> 2 ^ a + x = 2 ^ b + y -> a = b /\ x = y.
Proof.
  intros ha hb hx hy e. assert (a = b) as <-. { destruct (N.lt_trichotomy a b) as [q|[q|q]]; [|exact q|]; exfalso; [assert (2 ^ (a + 1) <= 2 ^ b)|assert (2 ^ (b + 1) <= 2 ^ a)]; try (apply N.pow_le_mono_r; lia); rewrite N.pow_add_r in H; change (2 ^ 1) with 2 in H; lia. }
  split. reflexivity. lia.
Qed.
Lemma ask_ok T d c l e T' : TOk T -> ok T d -> nn c <= 3 -> nn l < 2 ^ nn c -> ask F T d c l = Some (e, T') -> TOk T' /\ Le T T' /\ ES T' (ev T d) (nn c) (nn l) e.
Proof.
  intros k o hc hl h. unfold ask in h. cbv zeta in h. set (j := slot d c l) in *. destruct (t_m _ k j) as [q|(d' & c' & l' & o1 & o2 & o3 & o4 & o5)].
  - rewrite q in h. hyp h. destruct p as [x U]. destruct (entry_ok _ _ _ _ _ _ k o hc e0) as (k2 & L & s). destruct U as [C J X M A]. injection h as <- <-. set (U := mkT C J X M A) in *. set (U' := mkT C J X M.[j <- x] A).
    assert (s' : ES U' (ev T d) (nn c) (nn l) x) by exact s. split; [|split; [exact L|exact s']]. destruct (L d o) as [o6 o7]. destruct k2 as [a1 a2 a3 a4 a5 a6]. split; try assumption.
    intros j'. change ((memo U').[j']) with (M.[j <- x].[j']). destruct (get_set M j x j') as [[<- r]|r]; rewrite r; [right|exact (a5 j')]. exists d, c, l. change (ev U' d) with (ev U d). rewrite o7. repeat (split; [assumption|]). split. reflexivity. exact s'.
  - assert (d' = d /\ c' = c /\ l' = l) as (-> & -> & ->). { destruct (slot_v T d c l k o hc hl) as (e1 & e2 & _). destruct (slot_v T d' c' l' k o1 o2 o3) as (e3 & e4 & _). apply (f_equal nn) in o4. fold j in e1. rewrite e3, e1 in o4. destruct (slot_inj _ _ _ _ e2 e4 o4) as [r1 r2]. destruct (pow_inj3 _ _ _ _ hc o2 hl o3 r2) as [r3 r4]. split; [|split]; apply nn_inj; symmetry; assumption. }
    destruct ((memo T).[j]) as [| |m b xn xp i yn yp] eqn:q.
    + hyp h. destruct p as [x U]. destruct (entry_ok _ _ _ _ _ _ k o hc e0) as (k2 & L & s). destruct U as [C J X M A]. injection h as <- <-. set (U := mkT C J X M A) in *. set (U' := mkT C J X M.[j <- x] A).
      assert (s' : ES U' (ev T d) (nn c) (nn l) x) by exact s. split; [|split; [exact L|exact s']]. destruct (L d o) as [o6 o7]. destruct k2 as [a1 a2 a3 a4 a5 a6]. split; try assumption.
      intros j'. change ((memo U').[j']) with (M.[j <- x].[j']). destruct (get_set M j x j') as [[<- r]|r]; rewrite r; [right|exact (a5 j')]. exists d, c, l. change (ev U' d) with (ev U d). rewrite o7. repeat (split; [assumption|]). exact s'.
    + injection h as <- <-. split. exact k. split. apply Le_refl. exact I.
    + injection h as <- <-. split. exact k. split. apply Le_refl. exact o5.
Qed.
End S.
Lemma more_ok T d k d' T' : TOk T -> ok T d -> more T d k = Some (d', T') -> TOk T' /\ Le T T' /\ ok T' d' /\ ev T' d' = ev T d ++ [ctrI k].
Proof.
  intros q o h. unfold more in h. cbv zeta in h. fold (ev T d) in h. change (ctr (iN k)) with (ctrI k) in h. destruct (ltb_nn 15 k) as [hk|hk]. exact (intern_ok _ _ _ _ q h).
  set (j := (d * 16 + k)%uint63) in *. change (nn 15) with 15 in hk. assert (ej : nn j = nn d * 16 + nn k). { assert (g := t_c _ q). unfold ok in o. assert (p63 : 2 ^ 21 + 1000 < 2 ^ 63) by reflexivity. change (2 ^ 21) with 2097152 in p63.
    assert (e1 : nn (d * 16)%uint63 = nn d * 16) by (apply nn_mul; change (nn 16) with 16; lia). unfold j. rewrite nn_add; rewrite e1; lia. }
  destruct (eqb_nn ((app T).[j]) 0) as [e|e].
  - hyp h. destruct p as [x U]. destruct (intern_ok _ _ _ _ q e0) as (k2 & L & s1 & s2). destruct U as [C J X M A]. injection h as <- <-. set (U := mkT C J X M A) in *. set (U' := mkT C J X M A.[j <- x]).
    split; [|split; [exact L|split; [exact s1|exact s2]]]. destruct (L d o) as [o6 o7]. destruct k2 as [a1 a2 a3 a4 a5 a6]. split; try assumption.
    intros j'. change ((app U').[j']) with (A.[j <- x].[j']). destruct (get_set A j x j') as [[<- r]|r]; rewrite r; [right|exact (a6 j')]. exists d, k. change (ev U' d) with (ev U d). rewrite o7. split. exact o6. split. lia. split. exact ej. split. exact s1. exact s2.
  - injection h as <- <-. split. exact q. split. apply Le_refl. destruct (t_a _ q j) as [z|(d0 & k0 & o1 & o2 & o3 & o4 & o5)]. rewrite z in e. elim e. reflexivity.
    rewrite ej in o3. apply slot_inj in o3; [destruct o3 as [r1 r2]|lia|lia]. apply nn_inj in r1, r2. subst d0 k0. split. exact o4. exact o5.
Qed.
