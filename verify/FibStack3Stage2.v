(** * The third machine: from block 272,334,775 to the halt *)
From BusyCoq Require Import FibBig FibStack3 FibStack3Hard FibStack3Laws GoldenLog FibStack3Read FibStack3Log
  FibStack3Run FibStack3Exact FibStack3Events FibStack3Third FibStack3Bound FibStack3Window FibStack3End
    FibStack3Fourth.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Ltac Zify.zify_post_hook ::= idtac.
Open Scope Z_scope.
Open Scope list_scope.

Section Finish.
Variable Dead : nat*nat*list nat*nat -> Prop.
Hypothesis R : Rules Dead.
Variables (C : Con) (lo hi E : Z).
Hypothesis (OC : forall κ, @Ok (par_reader Dead R κ) C lo hi) (HE : 0 <= E <= cP C) (Hhi : 100 <= hi).
Notation e := (2^(cP C - E)).
(* the window: k1 even pairs, up to the exponent u, have caught up with the bound g; then the segments gs behind the
  block 3 2^u, and the fatal block *)
Definition winOk κ g k1 gs fF rF u z d : bool := let I := sint C d in let i3 := I F3 0 in
  let a1 := (fst (I F1 0) - t2 C - e) / cD C - 1 in let l1 := top C E d F1 3 in let n1 := Z.to_nat (l1 + 6 - a1) in
  let a2 := (fst i3 - e) / cD C - 1 in let l2 := top C E d F1 4 in let n2 := Z.to_nat (l2 + 6 - a2) in
  (g + 4*k1 <=? l1 + 3*z + 5) && (2*E + 40 <=? a1 + 3*z) && (2*E + 40 <=? a2 + 3*z) && (2*E + 40 <=? l1 + 3*z) &&
  (2*E + 40 <=? l2 + 3*z) && negb (Z.odd z) &&
  match wstep C e true i3 (wstart a1 n1), wstep C e false i3 (wstart a1 n1) with Some A, Some B =>
    match wrun C e I u gs (A ++ B), wrun C e I u gs (wstart a2 n2) with Some S1, Some S2 =>
      wend C e κ (I fF rF) S1 && wend C e κ (I fF rF) S2 | _, _ => false end | _, _ => false end.
Lemma div_level a D x : 0 < D -> x = a / D -> D * x <= a. Proof. intros H ->. now apply Z.mul_div_le. Qed.
Lemma cl_last q k : forall i l, Cl lo hi q i (S k) l -> exists l' b, l = l' ++ [b] /\ Bl lo hi F1 (i + 3 * Z.of_nat k +
  2) b.
Proof.
  induction k as [|k IH]; intros i l (a & b & l' & -> & B1 & B2 & _ & _ & B5).
  - cbn [Cl] in B5. subst l'. exists [a], b. split; [reflexivity|].
    now replace (i + 3 * Z.of_nat 0 + 2) with (i+2) by lia.
  - destruct (IH _ _ B5) as (l2 & b' & -> & B). exists (a :: b :: l2), b'. split; [reflexivity|].
    now replace (i + 3 * Z.of_nat (S k) + 2) with (i + 3 + 3 * Z.of_nat k + 2) by lia.
Qed.
Lemma cl_pz q k (lo0 : 0 < lo) : forall i l, 0 <= i -> Cl lo hi q i k l -> pz l.
Proof.
  induction k as [|k IH]; intros i l Hi B; cbn [Cl] in B; [subst l; constructor|].
  destruct B as (a & b & l' & -> & B1 & B2 & _ & _ & B5).
    apply (Bl_hi lo hi lo0 Hhi _ _ _ 7) in B1, B2; try (cbn; lia); try lia.
  constructor; [lia|]. constructor; [lia|]. apply (IH (i+3)); [lia|exact B5].
Qed.
Lemma finish_ok κ k1 k2 u z d gs fF eF m x j f q g0 g i qa qb F t : winOk κ (Z.of_nat g) (Z.of_nat (S k1))
  (One F1 (u+2) false :: Clm (u+3) (Z.of_nat k2) false :: gs) fF (eF-u) u z d = true ->
  0 <= i -> u = i + 3 * Z.of_nat (S k1) -> u <= eF -> Shift C u z d -> J g0 m x j -> Grs g0 (f :: q) g -> (1 <= f)%nat
    ->
  (100 * f <= cn t * v m)%nat -> (t = 2%nat -> Far f) -> Tn t f (q ++ NL (qa ++ qb)) ->
  Cl lo hi false i (S k1 + S k2) qa -> Bs lo hi gs qb -> Bl lo hi fF eF F ->
  Z.odd (Z.of_nat m + Z.of_nat x + V (Z.of_nat m + 1) + (Z.of_nat f + Z.of_nat j + Z.of_nat (sumn q) + sm qa + sm qb)) =
    κ ->
  DeadAt Dead m x ((f+j)%nat :: q ++ NL (qa ++ qb ++ [F])).
Proof.
  intros W Hi Eu HeF Sh HJ HG Hf1 Hf2 Hf3 HT Ba Bb BF Hκ. pose proof (OC true) as OK. pose proof (olo _ _ _ OK) as lo0.
  pose proof (olh _ _ _ OK) as lh.
  assert (D0 : 0 < cD C) by (rewrite (oD _ _ _ OK); apply Z.pow_pos_nonneg; [lia|apply (oP _ _ _ OK)]).
  assert (e0 : 0 < e) by (apply Z.pow_pos_nonneg; lia).
  unfold winOk in W. cbv zeta in W. set (a1 := _ / cD C - 1) in W at 1.
    set (a2 := (fst (sint C d F3 0) - e) / cD C - 1) in W.
  set (l1 := top C E d F1 3) in *. set (l2 := top C E d F1 4) in *.
  fold a1 in W. rewrite !andb_true_iff, !Z.leb_le, negb_true_iff in W.
    destruct W as [ [ [ [ [ [W1 W2] W3] W4] W5] Z2] W].
  destruct (wstep C e true _ _) as [A|] eqn:KA; [|discriminate].
    destruct (wstep C e false _ _) as [B|] eqn:KB; [|discriminate].
  destruct (wrun _ _ _ _ _ (A ++ B)) as [S1|] eqn:R1; [|discriminate].
    destruct (wrun _ _ _ _ _ (wstart a2 _)) as [S2|] eqn:R2; [|discriminate].
  apply andb_true_iff in W as [We1 We2].
  destruct (Cl_split C lo hi E false (S k1) i (S k2) qa Ba) as (c1 & c2 & -> & B1 & B2). rewrite <-Eu in B2.
  destruct (cl_last false k1 i c1 B1) as (c0 & b & -> & Bb1).
    replace (i + 3 * Z.of_nat k1 + 2) with (u-1) in Bb1 by lia.
  destruct B2 as (y & y2 & c3 & -> & By & By2 & _ & Oy2 & B3).
  assert (Bbs : Bs lo hi (One F1 (u+2) false :: Clm (u+3) (Z.of_nat k2) false :: gs) (y2 :: c3 ++ qb)).
  { exists y2, (c3 ++ qb). split; [reflexivity|]. split; [exact By2|]. split; [exact Oy2|]. exists c3, qb.
    split; [reflexivity|]. rewrite Nat2Z.id. now split. }
  assert (u0 : 0 <= u) by lia. assert (Bu : 2^u = 2 * 2^(u-1)) by (rewrite <-Z.pow_succ_r by lia; f_equal; lia).
  pose proof (Z.pow_pos_nonneg 2 (u-1) ltac:(lia) ltac:(lia)) as P1.
  assert (ph : 100 <= 2^u*hi) by (apply (pow_hi lo hi lo0 Hhi lh); exact u0).
  (* the bound for the level *)
  assert (G1 : Hb (Z.to_nat (2^u*hi)) (Z.to_nat (l1 + 3*z + 5))).
  { apply (top_Hb C lo hi E OK HE Hhi u z d 3); [exact u0|lia|exact Sh|reflexivity|exact W4|clear - ph; lia|].
    rewrite Z.pow_add_r by (clear - u0; lia). change (2^3) with 8. clear - ph. lia. }
  assert (HG' : Grs g0 (f :: q ++ NL (c0 ++ [b])) (Z.to_nat (l1 + 3*z + 5))).
  { change (f :: q ++ NL (c0 ++ [b])) with ((f :: q) ++ NL (c0 ++ [b])). refine (Grs_trans _ _ _ _ _ HG _).
    apply (cl_grs lo hi lo0 Hhi lh (S k1) i); try assumption; [|lia]. unfold HB. now rewrite <-Eu. }
  destruct (Bl_hi lo hi lo0 Hhi F3 u y 3 u0 ltac:(cbn; lia) By) as [y0 y1].
  assert (G2 : Hb (Z.to_nat y) (Z.to_nat (l2 + 3*z + 5))).
  { apply (top_Hb C lo hi E OK HE Hhi u z d 4); [exact u0|lia|exact Sh|reflexivity|exact W5|clear - y0; lia|].
    rewrite Z.pow_add_r by (clear - u0; lia). change (2^4) with 16. clear - ph y1. lia. }
  assert (La : last (q ++ NL (c0 ++ [b])) f = Z.to_nat b) by (rewrite map_app, app_assoc; apply last_last).
  destruct Bb1 as [Bb1 Bb2]. cbn [fz] in Bb1, Bb2. assert (b0 : 0 < b) by (clear - Bb1 lo0 P1; nia).
  assert (Lo1 : V (a1 + 3*z + 1) < b).
  { assert (B2b : Bl lo hi F1 (u+0) (2*b)) by (rewrite Z.add_0_r; unfold Bl; cbn [fz]; rewrite Bu; split; lia).
    pose proof (sint_Sz C lo hi u z d F1 0 (2*b) OK u0 (Z.le_refl 0) Sh B2b) as S.
    pose proof (c_gt2 (Rr:=par_reader Dead R κ) C e E HE eq_refl (oD _ _ _ OK) (ot2 _ _ _ OK) (oL2 _ _ _ OK)
      _ _ (a1 + 3*z + 1) S ltac:(lia)) as
      K.
    unfold sh in K. cbn [fst] in K. pose proof (div_level (fst (sint C d F1 0) - t2 C - e) (cD C) (a1+1) D0 ltac:(unfold
      a1; lia)).
    specialize (K ltac:(lia)). lia. }
  assert (Lo2 : V (a2 + 3*z + 1) < y).
  { pose proof (sint_Sz C lo hi u z d F3 0 y OK u0 (Z.le_refl 0) Sh ltac:(now rewrite Z.add_0_r)) as S.
    pose proof (c_gt (Rr:=par_reader Dead R κ) C e E HE eq_refl (oD _ _ _ OK) _ _ (a2 + 3*z + 1) S ltac:(lia)) as K.
    unfold sh in K. cbn [fst] in K. pose proof (div_level (fst (sint C d F3 0) - e) (cD C) (a2+1) D0 ltac:(unfold a2;
      lia)).
    specialize (K ltac:(lia)). lia. }
  assert (Pc : pz c0).
  { apply (cl_pz _ _ lo0) in B1; [|assumption]. now apply Forall_app in B1. }
  pose proof (list_sum_len c0 Pc) as Lc.
  replace (q ++ NL (((c0 ++ [b]) ++ y :: y2 :: c3) ++ qb ++ [F])) with ((q ++ NL (c0 ++ [b])) ++ NL (y :: (y2 :: c3 ++
    qb) ++ [F]))
    by (rewrite <-app_assoc, <-map_app; f_equal; f_equal; rewrite <-!app_assoc; cbn [List.app]; rewrite <-?app_assoc;
      reflexivity).
  apply (last_ok Dead R C lo hi E OC HE z u d Z2 u0 Sh m x j f _ y (y2 :: c3 ++ qb) F g0 _ (Z.to_nat (l2 + 3*z + 5)) t
    (One F1 (u+2) false :: Clm (u+3) (Z.of_nat k2) false :: gs) fF eF a1 (Z.to_nat (l1+6-a1)) a2 (Z.to_nat (l2+6-a2)) κ
    A B S1 S2 HJ HG'
    Hf1 Hf2 Hf3); try eassumption; rewrite ?La; try lia.
  - apply (Tn_app (NL (y2 :: c3 ++ qb))). rewrite <-!app_assoc. cbn [List.app].
    replace (NL (((c0 ++ [b]) ++ y :: y2 :: c3) ++ qb)) with (NL (c0 ++ [b]) ++ Z.to_nat y :: NL (y2 :: c3 ++ qb)) in
      HT; [exact HT|].
    rewrite <-app_assoc, (map_app Z.to_nat (c0 ++ [b])). reflexivity.
  - rewrite <-Hκ. f_equal. rewrite list_sum_app, map_app, list_sum_app.
    change (sumn (NL [b])) with (Z.to_nat b + 0)%nat.
    change (sm (y2 :: c3 ++ qb)) with (y2 + sm (c3 ++ qb)). rewrite !sm_app. cbn [fold_right]. lia.
Qed.
End Finish.

Fixpoint spar (g:list seg) := match g with [] => false | One _ _ q :: g => xorb q (spar g) | Clm _ _ _ :: g => spar g
  end.
Section Segs.
Variables lo hi : Z.
Lemma cl_par q k : forall i l, Cl lo hi q i k l -> Z.odd (sm l) = false.
Proof.
  induction k as [|k IH]; intros i l B; cbn [Cl] in B; [subst l; reflexivity|].
  destruct B as (a & b & l' & -> & _ & _ & B3 & B4 & B5). cbn [fold_right]. rewrite !Z.odd_add, (IH _ _ B5), B3, B4.
    now destruct q.
Qed.
Lemma bs_par : forall g l, Bs lo hi g l -> Z.odd (sm l) = spar g.
Proof.
  induction g as [|[f i q|i k q] g IH]; intros l B; cbn [Bs spar] in *; [subst l; reflexivity|..].
  - destruct B as (b & l' & -> & _ & B2 & B3). cbn [fold_right]. now rewrite Z.odd_add, B2, (IH _ B3).
  - destruct B as (l1 & l2 & -> & B1 & B3). rewrite sm_app, Z.odd_add, (cl_par _ _ _ _ B1), (IH _ B3).
    apply xorb_false_l.
Qed.
Lemma bs_split g' : forall g l, Bs lo hi (g ++ g') l -> exists l1 l2, l = l1 ++ l2 /\ Bs lo hi g l1 /\ Bs lo hi g' l2.
Proof.
  induction g as [|[f i q|i k q] g IH]; intros l B; cbn [Bs List.app] in *; [exists [], l; auto|..].
  - destruct B as (b & l' & -> & B1 & B2 & B3). destruct (IH _ B3) as (l1 & l2 & -> & K1 & K2).
    exists (b::l1), l2. split; [reflexivity|]. split; [exists b, l1; auto|exact K2].
  - destruct B as (l0 & l' & -> & B1 & B3). destruct (IH _ B3) as (l1 & l2 & -> & K1 & K2).
    exists (l0++l1), l2. split; [apply app_assoc|]. split; [exists l0, l1; auto|exact K2].
Qed.
Lemma bs_app g' l' : Bs lo hi g' l' -> forall g l, Bs lo hi g l -> Bs lo hi (g ++ g') (l ++ l').
Proof.
  intro B'. induction g as [|[f i q|i k q] g IH]; intros l B; cbn [Bs List.app] in *; [now subst l|..].
  - destruct B as (b & l1 & -> & B1 & B2 & B3). exists b, (l1++l'). auto.
  - destruct B as (l0 & l1 & -> & B1 & B3). exists l0, (l1++l'). split; [symmetry; apply app_assoc|auto].
Qed.
End Segs.
(** ** Kinds and parity of the segments *)
Definition nxtB t f e f' e' := if (e' <=? e+$10)%B && (e <=? e'+$10)%B then
  let d := val (e'-e)%B in nxt t f (Z.max 0 (-d)) f' (Z.max 0 d) else None.
Lemma nxtB_ok t f e f' e' : nxtB t f e f' e' = nxt t f (val e) f' (val e').
Proof.
  unfold nxtB, nxt. vals. destruct (Z.leb_spec (val e') (val e + 10)), (Z.leb_spec (val e) (val e' + 10)); cbn [andb];
    try reflexivity.
  replace (Z.max 0 (val e' - val e) <=? Z.max 0 (-(val e' - val e)) + 10) with true by (symmetry; apply Z.leb_le; lia).
  replace (Z.max 0 (-(val e' - val e)) <=? Z.max 0 (val e' - val e) + 10) with true by (symmetry; apply Z.leb_le; lia).
  cbn [andb]. replace (Z.max 0 (Z.max 0 (-(val e' - val e)) - Z.max 0 (val e' - val e))) with (Z.max 0 (val e - val e'))
    by lia.
  now replace (Z.max 0 (Z.max 0 (val e' - val e) - Z.max 0 (-(val e' - val e)))) with (Z.max 0 (val e' - val e)) by lia.
Qed.
Fixpoint chkB t f e g := match g with [] => true
  | OneB f' e' _ :: g => match nxtB t f e f' e' with Some t' => chkB t' f' e' g | None => false end
  | ClmB e' k _ :: g => if (k <=? $0)%B then chkB t f e g else
    match nxtB t f e F3 e' with Some 1%nat => chkB 0%nat F1 (e'+$3*k-$1)%B g | _ => false end end.
Lemma chkB_ok g : forall t f e, chkB t f e g = chk t f (val e) (map vg g).
Proof.
  induction g as [|[f' e' q|e' k q] g IH]; intros t f e; cbn [chkB chk map vg]; [reflexivity|..]; rewrite nxtB_ok; vals.
  - destruct (nxt _ _ _ _ _); [apply IH|reflexivity].
  - destruct (_ <=? 0); [apply IH|]. destruct (nxt _ _ _ _ _) as [ [|[|] ]|]; try reflexivity. rewrite IH. now vals.
Qed.
Fixpoint sparB g := match g with [] => false | OneB _ _ q :: g => xorb q (sparB g) | ClmB _ _ _ :: g => sparB g end.
Lemma sparB_ok g : sparB g = spar (map vg g).
Proof. induction g as [|[] g IH]; cbn [sparB spar map vg]; now rewrite ?IH. Qed.
Definition segsB := forallb (fun x => match x with OneB _ i _ | ClmB i _ _ => ($0 <=? i)%B end).
Lemma segsB_ok g : segsB g = segs_ok (map vg g).
Proof. unfold segsB. induction g as [|[] g IH]; cbn [forallb segs_ok map vg]; [reflexivity|..]; rewrite IH;
  now vals. Qed.

(** ** The bound for the level *)
Definition bmx x y := if (x <=? y)%B then y else x.
Lemma bmx_ok x y : val (bmx x y) = Z.max (val x) (val y).
Proof. unfold bmx. rewrite bleb_ok. destruct (Z.leb_spec (val x) (val y)); lia. Qed.
Section Bound.
Variables lo hi : Z.
Hypothesis (Hlo : 0 < lo) (Hhi : 100 <= hi) (Hlh : lo <= hi).
Variable h : BZ -> option BZ.
Hypothesis Hh : forall e y, 0 <= val e -> h e = Some y -> HB hi (val e) (Z.to_nat (val y)).
Fixpoint gsegsB g s := match s with [] => Some g
  | OneB f e _ :: s => match h (e+$3)%B with Some y => gsegsB (bmx (g+$3)%B y) s | None => None end
  | ClmB e k q :: s => if negb q && ($0 <=? k)%B then match h (e+$3*k)%B with Some y => gsegsB (bmx (g+$4*k)%B y) s
    | None => None end else None end.
Lemma gsegsB_ok : forall s g g' l, 0 <= val g -> segs_ok (map vg s) = true -> gsegsB g s = Some g' ->
  Bs lo hi (map vg s) l -> 0 <= val g' /\ Grs (Z.to_nat (val g)) (NL l) (Z.to_nat (val g')).
Proof.
  induction s as [|[f e q|e k q] s IH]; intros g g' l Hg S K B; cbn [gsegsB Bs segs_ok map vg] in *.
  - apply some_inj in K. subst g' l. split; [exact Hg|]. cbn [map Grs]. lia.
  - destruct B as (b & l' & -> & B1 & _ & B3). apply andb_true_iff in S as [S0 S]. apply Z.leb_le in S0.
    destruct (h _) as [y|] eqn:Y; [|discriminate]. apply Hh in Y; [|vals; lia].
    destruct (IH (bmx (g+$3)%B y) _ _ ltac:(rewrite bmx_ok; vals; lia) S K B3) as [G1 G2]. rewrite bmx_ok in G2. vals.
    split; [exact G1|]. cbn [map Grs].
    exists (Z.to_nat (Z.max (val g+3) (val y))). split; [split; [right; lia|]|exact G2].
    refine (Hb_mono _ _ _ _ _ _ Y); [|lia]. destruct (Bl_hi lo hi Hlo Hhi f (val e) b 7 S0 ltac:(destruct f; cbn;
      lia) B1) as [b0 b1].
    pose proof (pow_hi lo hi Hlo Hhi Hlh (val e) S0). rewrite Z.pow_add_r by lia. change (2^3) with 8. lia.
  - destruct B as (l1 & l2 & -> & B1 & B3). apply andb_true_iff in S as [S0 S]. apply Z.leb_le in S0.
    destruct (negb q && _) eqn:Q; [|discriminate]. apply andb_true_iff in Q as [Q k0]. apply negb_true_iff in Q.
      subst q.
    vals. apply Z.leb_le in k0. destruct (h _) as [y|] eqn:Y; [|discriminate]. apply Hh in Y; [|vals; lia].
    destruct (IH (bmx (g+$4*k)%B y) _ _ ltac:(rewrite bmx_ok; vals; lia) S K B3) as [G1 G2]. rewrite bmx_ok in G2. vals.
    split; [exact G1|]. rewrite map_app.
    refine (Grs_trans _ _ _ _ _ _ G2). apply (cl_grs lo hi Hlo Hhi Hlh (Z.to_nat (val k)) (val e)); try assumption;
      [|lia].
    replace (val e + 3 * Z.of_nat (Z.to_nat (val k))) with (val e + 3*val k) by lia.
      refine (Hb_mono _ _ _ _ (le_n _) _ Y). lia.
Qed.
End Bound.

(** ** The window *)
Definition shg u s := match s with One f i q => One f (i-u) q | Clm i k q => Clm (i-u) k q end.
Lemma wrun_shift C e I u g : forall Y, wrun C e I u g Y = wrun C e I 0 (map (shg u) g) Y.
Proof.
  assert (X : forall i, (0 <=? i - u) = (u <=? i)) by (intro i; destruct (Z.leb_spec 0 (i-u)), (Z.leb_spec u i);
    lia || reflexivity).
  induction g as [|[f i q|i k q] g IH]; intro Y; cbn [wrun map shg]; [reflexivity|..]; rewrite X, Z.sub_0_r;
    (destruct (u <=? i); [|reflexivity]).
  - destruct (wstep _ _ _ _ _); [apply IH|reflexivity].
  - destruct (wclm _ _ _ _ _ _ _); [apply IH|reflexivity].
Qed.
Definition winOkB C E κ g k1 gs fF rF z d : bool := let e := 2^(cP C - E) in let I := sint C d in let i3 := I F3 0 in
  let a1 := (fst (I F1 0) - t2 C - e) / cD C - 1 in let l1 := top C E d F1 3 in let n1 := Z.to_nat (l1 + 6 - a1) in
  let a2 := (fst i3 - e) / cD C - 1 in let l2 := top C E d F1 4 in let n2 := Z.to_nat (l2 + 6 - a2) in
  let z3 := ($3*z)%B in let G := bz (2*E+40) in
  (g + $4*k1 <=? $l1 + z3 + $5)%B && (G <=? $a1 + z3)%B && (G <=? $a2 + z3)%B && (G <=? $l1 + z3)%B &&
  (G <=? $l2 + z3)%B && negb (bodd z) &&
  match wstep C e true i3 (wstart a1 n1), wstep C e false i3 (wstart a1 n1) with Some A, Some B =>
    match wrun C e I 0 gs (A ++ B), wrun C e I 0 gs (wstart a2 n2) with Some S1, Some S2 =>
      wend C e κ (I fF rF) S1 && wend C e κ (I fF rF) S2 | _, _ => false end | _, _ => false end.
Lemma winOkB_ok C E κ g k1 gs fF rF u z d : winOkB C E κ g k1 (map (shg u) gs) fF rF z d =
  winOk C E κ (val g) (val k1) gs fF rF u (val z) d.
Proof.
  unfold winOkB, winOk. cbv zeta. vals. destruct (wstep _ _ _ _ _); [|reflexivity].
    destruct (wstep _ _ _ _ _); [|reflexivity].
  now rewrite <-!wrun_shift.
Qed.

(** ** The computation *)
Section Stage2.
Variable mu : BZ -> BZ -> BZ.
Hypothesis mu_ok : forall x y, val (mu x y) = val x * val y.
(* P, pr, E: the precision; KP: the pairs of blocks before the fatal one that are read; l2: log_φ 2 to q bits *)
Variables (P E KP q : Z) (pr : nat) (l2 : BZ).
(* a level above 2^e hi *)
Definition hBdB C e := let (z,d) := shiftOf mu P q l2 e in let l := ($(top C E d F1 3) + $3 * z)%B in
  if ($(2*E + 40) <=? l)%B then Some (l + $5)%B else None.
Definition stage2 (y:Mid1) : bool :=
  match mkCon true P pr (y_lo y) (y_hi y) with None => false | Some C0 =>
  let e0 := ($(y_e2 y) + y_e y)%B in let lo1 := 999 * y_lo y / 1000 - 1 in let hi1 := 1001 * y_hi y / 1000 + 1 in
  if (cP C0 =? P) && (0 <=? E) && (E <=? P) && (P <=? q) && (0 <=? y_e2 y) && ($0 <=? y_e y)%B && ($1 <=? e0)%B &&
    (0 <=? y_m y) && ($1 <=? y_x y)%B && ($0 <=? y_6 y)%B && ($0 <=? y_7 y)%B && ($1 <=? y_f y)%B && (0 <=? y_k y) &&
    (0 <? lo1) && (100 * hi1 <=? 101 * lo1) && ($0 <=? l2)%B && (y_T y <=? bshlb (y_e2 y) (bz (y_hi y)))%B &&
    forallb (fun u => ($0 <=? u)%B && let (z,d) := shiftOf mu P q l2 ($(y_e2 y) + u)%B in farOk C0 E z d) (y_us y) then
  let (v0,v1) := vf mu (y_m y) in if negb (bsz ($64*(v0+v1+$4)) <=? e0)%B then false else
  let s0 := negb (xorb (xorb (bodd (y_x y)) (bodd v0)) (bodd v1)) in
  match itn pstep 8 (y_m y, v0, v1, y_x y, [y_6 y; y_7 y; y_f y], e0, bz (y_lo y - 1), bz (y_hi y + 1), s0, []) with
  | Some (m,v0,v1,j,[f],_,lo,hi,s,g) => let ss := rev g in let pre := firstn 8 ss in let lo := val lo in let hi := val
    hi in
    match skipn 8 ss with
    | ClmB i k false :: OneB f1 e1 q1 :: OneB f2 e2 q2 :: OneB f3 e3 q3 :: OneB fF eF qF :: rest =>
      let k1 := (k - $KP)%B in let u := (i + $3*k1)%B in
      let sb := [One f1 (val (e1-u)%B) q1; One f2 (val (e2-u)%B) q2; One f3 (val (e3-u)%B) q3] in
      match mkCon true P pr lo hi with None => false | Some C => match hBdB C (bz (y_e2 y + 10)) with None => false |
        Some b =>
      let (z,d) := shiftOf mu P q l2 u in let g0 := bmx (bz (m+3)) b in
      let κ := xorb (xorb (xorb (negb (Z.odd m)) (pvZ (m+1))) s) (xorb qF (sparB rest)) in
      (cP C =? P) && (j =? $3)%B && (f =? y_f y + $1)%B && (46 <=? m) && ($100 * y_f y <=? $797 * v0)%B && (lo1 <=? lo)
        &&
      (hi <=? hi1) && (100 <=? hi) && (y_hi y <=? hi) && (1 <=? KP) && ($1 <=? k1)%B && (u <=? eF)%B &&
      segsB ss &&
      chkB 0 F1 (e0 - $1)%B (pre ++ [ClmB i k false; OneB f1 e1 q1; OneB f2 e2 q2; OneB f3 e3 q3]) &&
      match gsegsB (hBdB C) (g0 + $3 * ($(2 + 2 * y_k y) + y_n y))%B pre with None => false | Some g' =>
        winOkB C E κ g' k1 (One F1 2 false :: Clm 3 (KP-1) false :: sb) fF (val (eF-u)%B) z d end
      end end
    | _ => false end
  | _ => false end else false end.

(** ** The check is right *)
Hypothesis (HE : 0 <= E <= P) (HPq : P <= q) (Hl0 : 0 <= val l2) (HL1 : Lw q #2 (val l2)) (HL2 : Uw q #2 (val l2 + 1)).
Lemma shift_at C u : cD C = 2^cP C -> cP C = P -> 0 <= val u ->
  let (z,d) := shiftOf mu P q l2 u in Shift C (val u) (val z) d.
Proof.
  intros HD <- Hu. pose proof (shiftOf_ok mu mu_ok C q l2 u HD ltac:(lia) Hu Hl0 HL1 HL2) as S.
  now destruct (shiftOf _ _ _ _ _) as [z d].
Qed.
Lemma hBdB_ok {Rr:Reader} C lo hi (OK : Ok C lo hi) (EP : cP C = P) (Hhi : 100 <= hi) e y : 0 <= val e ->
  hBdB C e = Some y -> HB hi (val e) (Z.to_nat (val y)).
Proof.
  intros He K. unfold hBdB in K. pose proof (shift_at C e (oD _ _ _ OK) EP He) as S.
  destruct (shiftOf _ _ _ _ _) as [z d]. cbv zeta in K. rewrite bleb_ok in K. vals.
  destruct (Z.leb_spec (2*E+40) (top C E d F1 3 + 3 * val z)) as [H|]; [|discriminate].
  apply some_inj in K. subst y. vals. set (e' := val e) in *. clearbody e'. clear e. rename e' into e.
    pose proof (olo _ _ _ OK) as lo0. pose proof (olh _ _ _ OK) as lh.
  pose proof (pow_hi lo hi lo0 Hhi lh e He) as ph. unfold HB.
  apply (top_Hb C lo hi E OK ltac:(rewrite EP; exact HE) Hhi e (val z) d 3);
    [exact He|lia|exact S|reflexivity|exact H|clear - ph; lia|].
  rewrite Z.pow_add_r by (clear - He; lia). change (2^3) with 8. clear - ph. lia.
Qed.
Lemma Half_Bl e lo hi lo1 hi1 St d : 1 <= e -> Bl lo hi F1 e (Z.of_nat St) -> Half d St -> 1000 * lo1 <= 999 * lo ->
  1001 * hi <= 1000 * hi1 -> Bl lo1 hi1 F1 (e-1) (Z.of_nat d).
Proof.
  intros He [B1 B2] [H1 H2] L1 L2. cbn [fz] in *. unfold Bl. cbn [fz].
  assert (X : 2^e = 2 * 2^(e-1)) by (rewrite <-Z.pow_succ_r by lia; f_equal; lia). rewrite X in *.
  pose proof (Z.pow_pos_nonneg 2 (e-1) ltac:(lia) ltac:(lia)) as c0. set (c := 2^(e-1)) in *. clearbody c. clear X.
  pose proof (Z.mul_le_mono_nonneg_l _ _ c ltac:(lia) L1). pose proof (Z.mul_le_mono_nonneg_l _ _ c ltac:(lia) L2).
    split; lia.
Qed.

Notation R := rules.
Theorem stage2_ok y s w N : Mid1_ok y s w N -> stage2 y = true -> Dead s.
Proof.
  intros [O1 O2 O3 O4 O5 O6] K. unfold stage2 in K.
  destruct (mkCon _ _ _ (y_lo y) _) as [C0|] eqn:E0; [|discriminate]. cbv zeta in K.
  set (e0 := y_e2 y + val (y_e y)) in *. set (lo1 := 999 * y_lo y / 1000 - 1) in *.
    set (hi1 := 1001 * y_hi y / 1000 + 1) in *.
  destruct (_ && _) eqn:Q in K; [|discriminate].
  repeat (apply andb_true_iff in Q as [Q ?]). vals.
  repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H | H : (_ <? _) = true |- _ => apply Z.ltb_lt
    in H
    | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H end.
  match goal with H : forallb _ _ = true |- _ => rename H into Us end. rewrite forallb_forall in Us.
  assert (OC0 : forall κ, @Ok (par_reader Dead R κ) C0 (y_lo y) (y_hi y)) by (intro κ;
    exact (@mkCon_ok (par_reader Dead R κ) _ _ _ _ _ _ (fun _ => eq_refl) E0)).
  pose proof (OC0 true) as OK0. pose proof (olo _ _ _ OK0) as ylo. pose proof (olh _ _ _ OK0) as ylh.
  destruct (vf_ok mu mu_ok (y_m y) ltac:(assumption)) as [Vm0 Vm1]. destruct (vf mu (y_m y)) as [v0 v1].
    cbn [fst snd] in Vm0, Vm1.
  destruct (negb _) eqn:Sp in K; [discriminate|]. apply negb_false_iff in Sp. vals. apply Z.leb_le in Sp.
    fold e0 in Sp. pose proof (bsz_ok ($64*(v0+v1+$4))%B) as Sp'. pose proof (Z.pow_le_mono_r 2 _ _ ltac:(lia) Sp).
    clear Sp. rename Sp' into Sp. vals.
  destruct (itn pstep 8 _) as [ [ [ [ [ [ [ [ [ [m v0'] v1'] j] [|f [|] ] ] e'] lo] hi] sg] g]|] eqn:EP;
    try discriminate.
  destruct (skipn 8 (rev g)) as [|[|iB kB [|] ] sr] eqn:EsB; try discriminate.
  destruct sr as [|[f1 e1B q1|] [|[f2 e2B q2|] [|[f3 e3B q3|] [|[fF eFB qF|] restB] ] ] ]; try discriminate.
  destruct (mkCon true P pr (val lo) (val hi)) as [C|] eqn:EC; [|discriminate].
  destruct (hBdB _ (bz (y_e2 y + 10))) as [bB|] eqn:Hb0; [|discriminate].
  set (uB := (iB + $3*(kB - $KP))%B) in *. destruct (shiftOf mu P q l2 uB) as [z d] eqn:Sz0.
  rewrite chkB_ok, map_app, sparB_ok, segsB_ok in K.
  destruct (_ && _) eqn:Q' in K; [|discriminate]. repeat (apply andb_true_iff in Q' as [Q' ?]). vals.
  repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H | H : (_ <? _) = true |- _ => apply Z.ltb_lt
    in H
    | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H end.
  match goal with H : chk _ _ _ _ = true |- _ => rename H into Hchk end.
  match goal with H : segs_ok _ = true |- _ => rename H into J1 end. rewrite map_rev in J1.
  destruct (gsegsB _ _ _) as [gB|] eqn:G; [|discriminate]. clear K.
  match goal with H : winOkB _ _ _ _ _ _ _ _ _ _ = true |- _ => rename H into Hwin end.
  assert (Es : skipn 8 (rev (map vg g)) = Clm (val iB) (val kB) false :: One f1 (val e1B) q1 :: One f2 (val e2B) q2 ::
    One f3 (val e3B) q3 :: One fF (val eFB) qF :: map vg restB) by now rewrite <-map_rev, skipn_map, EsB.
  cbn [map vg] in Hchk. rewrite <-firstn_map, map_rev in Hchk. vals.
  assert (Eu : val uB = val iB + 3*(val kB - KP)) by (unfold uB; vals; reflexivity).
  assert (Hw : winOk C E (xorb (xorb (xorb (negb (Z.odd m)) (pvZ (m+1))) sg) (xorb qF (spar (map vg restB)))) (val gB)
    (val kB - KP) (One F1 (val uB+2) false :: Clm (val uB+3) (KP-1) false :: [One f1 (val e1B) q1; One f2 (val e2B) q2;
    One f3 (val e3B) q3]) fF (val eFB - val uB) (val uB) (val z) d = true).
  { replace (val kB - KP) with (val (kB - $KP)%B) by (now vals). rewrite <-winOkB_ok. refine (eq_trans _ Hwin).
    cbn [map shg].
    replace (val uB + 2 - val uB) with 2 by lia. replace (val uB + 3 - val uB) with 3 by lia. reflexivity. }
  clear Hwin. rename Hw into Hwin. rewrite Eu in *.
  set (ss := rev (map vg g)) in *. set (rest := map vg restB) in *.
    assert (Epre : firstn 8 ss = map vg (firstn 8 (rev g)))
    by (unfold ss; now rewrite <-map_rev, firstn_map).
  set (i := val iB) in *. set (k := val kB) in *. set (e1 := val e1B) in *. set (e2 := val e2B) in *.
  set (e3 := val e3B) in *. set (eF := val eFB) in *. set (u := i + 3*(k-KP)) in *. set (g' := val gB) in *.
    set (b := val bB) in *.
  assert (OC : forall κ, @Ok (par_reader Dead R κ) C (val lo) (val hi)) by (intro κ;
    exact (@mkCon_ok (par_reader Dead R κ) _ _ _ _ _ _ (fun _ => eq_refl) EC)).
  pose proof (OC true) as OK. pose proof (olo _ _ _ OK) as lo0. pose proof (olh _ _ _ OK) as lh.
  (* the moves *)
  set (nU := natB (y_9 y) :: y_c y ++ w) in *. set (U := map (fun n => bz (Z.of_nat n)) nU).
  assert (EU : NL (map val U) = nU).
  { unfold U. rewrite !map_map. rewrite <-(map_id nU) at 2. apply map_ext. intro n. now rewrite bz_ok, Nat2Z.id. }
  assert (PU : pz (map val U)).
  { unfold U. rewrite map_map. apply Forall_map, Forall_forall. intros n _. rewrite bz_ok. lia. }
  set (r := map val ([y_6 y; y_7 y; y_f y] ++ U)).
  assert (Er : NL r = y_r y w) by (unfold r; rewrite map_app, map_app, EU; reflexivity).
  assert (Pr : pz r) by (unfold r; cbn [List.app map]; repeat (constructor; [lia|]); exact PU).
  pose proof (list_sum_len r Pr) as Sr. rewrite Er in Sr. destruct O2 as [T1 T2].
  set (t0 := (_, _, _, _, _, _, _, _, _, _)) in EP at 1.
  assert (ylo1 : 1 < y_lo y) by (pose proof (Z.mul_div_le (999 * y_lo y) 1000 ltac:(lia)); unfold lo1 in *; lia).
  assert (I0 : PI (more t0 U) r).
  { unfold t0, more, PI. vals. fold e0. split; [exact Vm0|]. split; [exact Vm1|]. split; [lia|]. split; [lia|].
    split; [lia|].
    split; [lia|]. split; [rewrite <-Sr; destruct O4 as [B1 B2]; cbn [fz] in B1, B2; unfold spare;
      fold e0 in B1, B2; lia|].
    split; [|split; [exact Pr|exists []; split; [symmetry; apply app_nil_r|reflexivity] ] ].
    rewrite <-Sr, Vm0, Vm1. apply (f_equal Z.of_nat) in T2. rewrite Nat2Z.inj_mod in T2.
      change (Z.of_nat 2) with 2 in T2.
    rewrite Zmod_odd in T2. rewrite !Nat2Z.inj_add, vVS, vV, !Z2Nat.id, !Z.odd_add in T2 by (try apply V_ge; lia).
    destruct (Z.odd (Z.of_nat _)), (Z.odd (val (y_x y))), (Z.odd (V (y_m y))), (Z.odd (V (y_m y + 1))); cbn in T2;
      try discriminate; reflexivity. }
  assert (EN : (Z.to_nat (y_m y), natB (y_x y), y_r y w, N) = sT (y_m y) (val (y_x y)) r).
  { unfold sT. rewrite Er. f_equal. rewrite <-Sr. lia. }
  rewrite EN in O1. apply O1, DT_dead, (piter 8 _ _ (piter_more U 8 _ _ EP)); [|exact I0]. clear I0 EP t0.
  intros r' I1. unfold more in I1 |- *. unfold PI in I1. fold ss in I1. apply DT_dead.
  destruct I1 as (V0' & V1' & m0 & _ & _ & _ & _ & Os & Pr' & l & Er' & Bl').
  rewrite <-(firstn_skipn 8 ss), Es in Bl', J1. set (pre := firstn 8 ss) in *. clearbody pre. clear Es.
  rewrite segs_app in J1. apply andb_true_iff in J1 as [Jp J1].
  destruct (bs_split _ _ _ _ _ Bl') as (D1 & D2 & -> & B1 & (qa & D3 & -> & Ba & B2)).
  change (One f1 e1 q1 :: One f2 e2 q2 :: One f3 e3 q3 :: One fF eF qF :: rest) with ([One f1 e1 q1; One f2 e2 q2;
    One f3 e3 q3] ++ (One fF eF qF :: rest)) in B2, J1.
  destruct (bs_split _ _ _ _ _ B2) as (qb & D4 & -> & Bb & (F & lr & -> & BF & OF & Blr)).
  cbn [segs_ok] in J1. apply andb_true_iff in J1 as [Ji J1]. apply Z.leb_le in Ji.
  (* the kinds of the blocks *)
  set (sb := [One f1 e1 q1; One f2 e2 q2; One f3 e3 q3]) in *.
  assert (Far0 : forall c, Ev (Z.to_nat (y_lo y)) (Z.to_nat (y_hi y)) (Z.to_nat (y_e2 y)) (NL (map val (y_us y))) c ->
    FibStack3Bound.Far c).
  { intros c Hc. apply Ev_Bl in Hc; try lia.
    - destruct Hc as (n & Hn & Bn). apply in_map_iff in Hn as (x & <- & Hx). specialize (Us x Hx).
      apply andb_true_iff in Us as [x0 Us].
      vals. apply Z.leb_le in x0. pose proof (shiftOf_ok mu mu_ok C0 q l2 ($(y_e2 y) + x)%B (oD _ _ _ OK0) ltac:(lia)
        ltac:(vals; lia) Hl0 HL1 HL2) as S.
      rewrite Q in S. destruct (shiftOf _ _ _ _ _) as [z0 d0]. vals.
      exact (farOk_ok C0 (y_lo y) (y_hi y) E (y_e2 y + val x) z0 d0 c OK0 ltac:(rewrite Q; lia) ltac:(lia) S Us Bn).
    - apply Forall_forall. intros n Hn. apply in_map_iff in Hn as (x & <- & Hx). specialize (Us x Hx).
      apply andb_true_iff in Us as [x0 _].
      vals. now apply Z.leb_le in x0. }
  assert (Jsb : segs_ok (pre ++ Clm i k false :: sb) = true).
  { rewrite segs_app, Jp. rewrite segs_app in J1. apply andb_true_iff in J1 as [J1 _]. cbn [segs_ok andb].
    rewrite J1, (proj2 (Z.leb_le 0 i) Ji). reflexivity. }
  assert (Bsb : Bs (val lo) (val hi) (pre ++ Clm i k false :: sb) (D1 ++ qa ++ qb)) by (apply bs_app; [exists qa, qb;
    auto|exact B1]).
  assert (Tn1 : Tn 1 (natB (y_f y)) (nU ++ NL (D1 ++ qa ++ qb))).
  { refine (Ch_tn _ _ _ Far0 _ _ _ _ O5). intros d' Hd. rewrite <-(Nat2Z.id d').
    apply (chain_bs lo1 hi1 ltac:(assumption) ltac:(assumption) (pre ++ Clm i k false :: sb) 0 F1 (e0-1));
      [lia|exact Jsb| |exact Hchk|].
    - apply (Half_Bl e0 (y_lo y) (y_hi y) _ _ (sumn (y_r y w))); try assumption.
      + unfold lo1. pose proof (Z.mul_div_le (999 * y_lo y) 1000). lia.
      + unfold hi1. pose proof (Z.mod_pos_bound (1001 * y_hi y) 1000). pose proof (Z.div_mod (1001 * y_hi y) 1000). lia.
    - apply (Bs_mono (val lo) (val hi)); assumption. }
  (* the bound for the level *)
  assert (Hh : forall e y0, 0 <= val e -> hBdB C e = Some y0 -> HB (val hi) (val e) (Z.to_nat (val y0)))
    by (intros e y0; apply (hBdB_ok C (val lo) (val hi) OK); assumption).
  apply Hh in Hb0; [|vals; lia]. rewrite bz_ok in Hb0. fold b in Hb0.
  assert (Len : Z.of_nat (length (natB (y_f y) :: nU)) = 2 + 2 * y_k y + val (y_n y)).
  { unfold nU, y_c. cbn [length]. rewrite length_app, length_map, climb_len. lia. }
  assert (Gr1 : Grs (Z.to_nat (Z.max (m+3) b)) (natB (y_f y) :: nU) (Z.to_nat (Z.max (m+3) b) + 3 * length (natB (y_f y)
    :: nU))).
  { apply (Gw_grs _ _ _ O6). refine (Hb_mono _ _ _ _ _ _ Hb0); [|lia].
    match goal with H : val (y_T y) <= _ |- _ => rename H into HT end. rewrite bshlb_ok, bz_ok in HT by assumption.
    rewrite Z.pow_add_r by lia. change (2^10) with 1024.
    pose proof (Z.pow_pos_nonneg 2 (y_e2 y) ltac:(lia) ltac:(assumption)) as P2.
    assert (HT2 : 2^y_e2 y * y_hi y <= 2^y_e2 y * val hi) by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (HT3 : val (y_T y) <= 2^y_e2 y * val hi) by (eapply Z.le_trans; [exact HT|exact HT2]). clear - HT3. lia. }
  assert (hi100 : 100 <= val hi) by assumption.
  rewrite Epre in Jp, B1.
  assert (Eg : val (bmx $(m+3) bB + $3 * ($(2 + 2 * y_k y) + y_n y))%B = Z.max (m+3) b + 3 * (2 + 2 * y_k y + val (y_n
    y)))
    by (rewrite badd_ok, bmul_ok, badd_ok, bmx_ok, !bz_ok; reflexivity).
  assert (Gp : 0 <= Z.max (m+3) b + 3 * (2 + 2 * y_k y + val (y_n y))) by lia. rewrite <-Eg in Gp.
  destruct (gsegsB_ok (val lo) (val hi) lo0 hi100 lh _ Hh _ _ gB D1 Gp Jp G B1) as [g0' Gr2].
  rewrite Eg in Gr2. fold g' in Gr2, g0'. clear Gp Eg.
  assert (Gr3 : Grs (Z.to_nat (Z.max (m+3) b)) (natB (y_f y) :: nU ++ NL D1) (Z.to_nat g')).
  { change (natB (y_f y) :: nU ++ NL D1) with ((natB (y_f y) :: nU) ++ NL D1). refine (Grs_trans _ _ _ _ _ Gr1 _).
    replace (Z.to_nat (Z.max (m+3) b) + 3 * length (natB (y_f y) :: nU))%nat with (Z.to_nat (Z.max (m+3) b + 3 * (2 + 2
      * y_k y + val (y_n y)))) by lia.
    exact Gr2. }
  (* the states *)
  match goal with H : val j = 3 |- _ => rename H into Hj end.
    match goal with H : val f = _ |- _ => rename H into Hf end.
  unfold sT. rewrite Hj.
    change (Z.to_nat 3) with 3%nat.
  set (N' := Z.to_nat (sm r' + 3 - 1)). clearbody N'.
  assert (Er2 : NL r' = (natB (y_f y) + 1)%nat :: (nU ++ NL D1) ++ NL (qa ++ qb ++ [F]) ++ NL lr).
  { rewrite Er'. cbn [List.app map]. rewrite Hf. f_equal; [lia|]. rewrite !map_app, EU, <-!app_assoc. reflexivity. }
  rewrite Er2.
  assert (Pd : pz D1 /\ pz qa /\ pz qb /\ pz (F :: lr)).
  { rewrite Er' in Pr'. apply Forall_app in Pr' as [_ Pr']. apply Forall_app in Pr' as [? Pr'].
    apply Forall_app in Pr' as [? Pr'].
    apply Forall_app in Pr' as [? Pr']. auto. }
  destruct Pd as (Pd1 & Pqa & Pqb & PFl).
  assert (DA : DeadAt Dead (Z.to_nat m) 3 ((natB (y_f y) + 1)%nat :: (nU ++ NL D1) ++ NL (qa ++ qb ++ [F]))).
  { apply (finish_ok Dead R C (val lo) (val hi) E OC ltac:(lia) hi100) with (k1 := (Z.to_nat (k-KP) - 1)%nat) (k2 :=
    Z.to_nat (KP-1))
      (u := u) (z := val z) (d := d) (gs := sb) (fF := fF) (eF := eF) (g0 := Z.to_nat (Z.max (m+3) b)) (g := Z.to_nat
        g') (i := i) (t := 1%nat)
      (κ := xorb (xorb (xorb (negb (Z.odd m)) (pvZ (m+1))) sg) (xorb qF (spar rest))).
    - rewrite !Z2Nat.id by lia. replace (Z.of_nat (Datatypes.S (Z.to_nat (k-KP) - 1))) with (k-KP) by lia. exact Hwin.
    - exact Ji.
    - unfold u. lia.
    - assumption.
    - pose proof (shift_at C uB (oD _ _ _ OK) ltac:(assumption) ltac:(rewrite Eu; unfold u; lia)) as S.
      now rewrite Sz0, Eu in S.
    - pose proof (FibStack3Laws.v_mono 2 (Z.to_nat m) ltac:(lia)) as v2. change (v 2) with 3%nat in v2.
      pose proof (ps_le (Z.to_nat m) 3). constructor; try lia. cbn [Nat.eqb]. lia.
    - exact Gr3.
    - lia.
    - pose proof (vV m) as vm. pose proof (V_ge m). cbn [cn]. lia.
    - discriminate.
    - rewrite <-app_assoc, <-map_app. exact Tn1.
    - replace (S (Z.to_nat (k - KP) - 1) + S (Z.to_nat (KP - 1)))%nat with (Z.to_nat k) by lia. exact Ba.
    - exact Bb.
    - exact BF.
    - rewrite Er' in Os. rewrite <-Os. rewrite !map_app. cbn [map List.app fold_right]. rewrite !sm_app.
      cbn [fold_right].
      rewrite Hf, !Z.odd_add, OF, <-(bs_par _ _ _ _ Blr).
      rewrite list_sum_app, Nat2Z.inj_add, (list_sum_len D1 Pd1), <-EU, (list_sum_len _ PU).
      rewrite !Z2Nat.id by lia. change (Z.of_nat 3) with 3. change (Z.of_nat 1) with 1. rewrite !Z.odd_add.
      rewrite pv_V by lia. cbn [Z.odd].
      destruct (Z.odd m), (pvZ (m+1)), (Z.odd (val (y_f y))), (Z.odd (sm (map val U))), (Z.odd (sm D1)),
        (Z.odd (sm qa)), (Z.odd (sm qb)), qF, (Z.odd (sm lr)); reflexivity. }
  specialize (DA (NL lr) N'). cbn [List.app] in DA. rewrite <-!app_assoc in *. exact DA.
Qed.
End Stage2.
