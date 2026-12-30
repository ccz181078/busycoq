(** * From blocks known by their ratios, through blocks known by size, to a fatal block *)
From BusyCoq Require Import FibBig FibStack3 FibStack3Hard FibStack3Laws GoldenLog FibStack3Read FibStack3Log
  FibStack3Run FibStack3Exact FibStack3Events FibStack3Bound FibStack3Window.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Ltac Zify.zify_post_hook ::= idtac.
Open Scope Z_scope.
Open Scope list_scope.
Notation sumn := list_sum.

Lemma V_nat m : V (Z.of_nat m) = Z.of_nat (v m). Proof. unfold V. now rewrite Nat2Z.id. Qed.
Lemma V_nat1 m : V (Z.of_nat m + 1) = Z.of_nat (v (S m)).
Proof. rewrite <-V_nat. f_equal. lia. Qed.
Lemma mod2_odd a b : (a mod 2 = b mod 2)%nat -> Z.odd (Z.of_nat a) = Z.odd (Z.of_nat b).
Proof.
  intro M. apply (f_equal Z.of_nat) in M. rewrite !Nat2Z.inj_mod in M. change (Z.of_nat 2) with 2 in M.
  rewrite !Zmod_odd in M. destruct (Z.odd (Z.of_nat a)), (Z.odd (Z.of_nat b)); congruence.
Qed.
Lemma V_mono a b : a <= b -> V a <= V b. Proof. intro H. unfold V. pose proof (v_mono (Z.to_nat a) (Z.to_nat b)). lia.
    Qed.

Section End1.
Variable Dead : nat*nat*list nat*nat -> Prop.
Hypothesis R : Rules Dead.
Variables (C : Con) (lo hi E : Z).
Hypothesis (OC : forall κ, @Ok (par_reader Dead R κ) C lo hi) (HE : 0 <= E <= cP C).
Notation e := (2^(cP C - E)).
Variables (z u : Z) (d : Z*Z).
Hypothesis (Z2 : Z.odd z = false) (Hu : 0 <= u) (Sh : Shift C u z d).
Notation I := (sint C d).

Lemma wend_ok κ i S F : Sz C (sh C z i) F -> wend C e κ i S = true -> forall s, In s S ->
  @Rdz (par_reader Dead R (xorb κ (Z.odd F))) E z [F] s.
Proof.
  intros SF W s Hs Hl x Hx Hp. pose proof (OC (xorb κ (Z.odd F))) as OK. unfold wend in W. rewrite forallb_forall in W.
  specialize (W s Hs). apply orb_true_iff in W as [W|W].
  - intro P. exfalso. cbn [fold_right] in P. rewrite Z.add_0_r, Z.odd_add in P.
    replace (fst s + 3*z + 1) with (fst s + 1 + 3*z) in P by ring.
    rewrite !Z.odd_add, (pv_V C E HE), pv_shift, Hp, Z.odd_mul, Z2 in P by lia. cbn [Z.odd andb] in P.
    rewrite xorb_false_r in P. rewrite negb_true_iff in W.
    destruct (Z.odd (fst s)), (snd s), (pvZ (fst s + 1)), κ, (Z.odd F); discriminate.
  - destruct (wz C e 1 (fst s) (snd s) false i) as [ [|]|] eqn:K; try discriminate.
    assert (K' : wz C e 1 (fst s) (snd s) (Z.odd (F+0)) i = Some None).
    { cbn [wz] in *. destruct (eqb _ _); [discriminate|]. destruct (fine _ _ _ _); [discriminate|exact K]. }
    rewrite <-(Z.add_0_r F) at 2.
    apply (@wz_ok C e (par_reader Dead R (xorb κ (Z.odd F))) (par_fatals Dead R _) E HE eq_refl (oD _ _ _ OK) (ot1 _ _
        _ OK)
      (ot2 _ _ _ OK) (oL1 _ _ _ OK) (oL2 _ _ _ OK) eq_refl z i F SF 1 _ _ _ x 0 None Hl Hx Hp eq_refl ltac:(lia)
          ltac:(lia) K').
    constructor.
Qed.

(* all blocks up to a fatal one: f :: q are blocks known by their ratios, y too; y :: bs is known by size *)
Lemma last_ok m x j f q y bs F g g' g2 t gs fF eF a1 n1 a2 n2 κ A B S1 S2 : J g m x j -> Grs g (f :: q) g' -> (1 <=
    f)%nat ->
  (100 * f <= cn t * v m)%nat -> (t = 2%nat -> Far f) -> Tn t f (q ++ [Z.to_nat y]) ->
  Bl lo hi F3 u y -> Bs lo hi gs bs -> Bl lo hi fF eF F -> u <= eF ->
  wstep C e true (I F3 0) (wstart a1 n1) = Some A -> wstep C e false (I F3 0) (wstart a1 n1) = Some B ->
  wrun C e I u gs (A ++ B) = Some S1 -> wrun C e I u gs (wstart a2 n2) = Some S2 ->
  wend C e κ (I fF (eF-u)) S1 = true -> wend C e κ (I fF (eF-u)) S2 = true ->
  V (a1+3*z+1) < Z.of_nat (last q f) -> V (a2+3*z+1) < Z.of_nat (last q f) + y ->
  Z.of_nat g' < a1 + Z.of_nat n1 + 3*z -> Hb (Z.to_nat y) g2 -> Z.of_nat g2 < a2 + Z.of_nat n2 + 3*z ->
  2*E + 40 <= a1 + 3*z -> 2*E + 40 <= a2 + 3*z ->
  Z.odd (Z.of_nat m + Z.of_nat x + V (Z.of_nat m + 1) + (Z.of_nat f + Z.of_nat j + Z.of_nat (sumn q) + y + sm bs)) = κ
      ->
  DeadAt Dead m x ((f+j)%nat :: q ++ NL (y :: bs ++ [F])).
Proof.
  intros HJ HG Hf1 Hf2 Hf3 HT By Bbs BF HeF KA KB R1 R2 W1 W2 Lo1 Lo2 Hi1 Hg2 Hi2 HE1 HE2 Hκ.
  set (κF := xorb κ (Z.odd F)). pose proof (OC κF) as OK.
  assert (SI : forall f r a, 0 <= r -> Bl lo hi f (u+r) a -> Sz C (sh C z (I f r)) a)
    by (intros f0 r a Hr; exact (sint_Sz C lo hi u z d f0 r a OK Hu Hr Sh)).
  assert (SF : Sz C (sh C z (I fF (eF-u))) F) by (apply SI; [lia|now replace (u+(eF-u)) with eF by ring]).
  assert (Sy : Sz C (sh C z (I F3 0)) y) by (apply SI; [lia|now rewrite Z.add_0_r]).
  pose proof (proj1 SF) as F0. pose proof (proj1 Sy) as y0. assert (PF : pz [F]) by (constructor; [lia|constructor]).
  pose proof (wend_ok κ _ _ F SF W1) as G1. pose proof (wend_ok κ _ _ F SF W2) as G2. fold κF in G1, G2.
  destruct (@wrun_ok C e (par_reader Dead R κF) (par_fatals Dead R _) E HE eq_refl (oD _ _ _ OK) (ot1 _ _ _ OK)
    (ot2 _ _ _ OK) (oL1 _ _ _ OK) (oL2 _ _ _ OK) eq_refl z lo hi u I SI [F] PF gs bs _ _ Bbs R1 G1) as [Pb G3].
  destruct (@wrun_ok C e (par_reader Dead R κF) (par_fatals Dead R _) E HE eq_refl (oD _ _ _ OK) (ot1 _ _ _ OK)
    (ot2 _ _ _ OK) (oL1 _ _ _ OK) (oL2 _ _ _ OK) eq_refl z lo hi u I SI [F] PF gs bs _ _ Bbs R2 G2) as [_ G4].
  assert (PL : pz (bs ++ [F])) by (apply Forall_app; now split).
  assert (Low : forall a l', V (a+3*z+1) < Z.of_nat (v (S (S l'))) -> a + 3*z <= Z.of_nat l').
  { intros a l' H. destruct (Z.le_gt_cases (a+3*z) (Z.of_nat l')) as [|G]; [assumption|exfalso].
    pose proof (V_mono (Z.of_nat (S (S l'))) (a+3*z+1) ltac:(lia)) as M. rewrite V_nat in M. lia. }
  pose proof (V_nat1 m) as Vm. pose proof (sm_pz bs Pb) as sb. pose proof (list_sum_len bs Pb) as Lb.
  (* the parity, carried to the state after the first blocks *)
  assert (Par : forall l' x' r w, Mid m x ((f+j)%nat :: q ++ [Z.to_nat y]) l' x' [w] \/ (w = 0%nat /\ Mid m x
      ((f+j)%nat :: q ++ [Z.to_nat y]) l' x' []) ->
    r = Z.of_nat w + sm (bs ++ [F]) -> Z.odd (Z.of_nat l' + Z.of_nat x' + V (Z.of_nat l' + 1) + r) = κF).
  { intros l' x' r w M ->. rewrite V_nat1. unfold κF. rewrite <-Hκ, Vm, <-Z.odd_add, sm_app. cbn [fold_right].
    assert (M' : ((m + x + v (S m) + sumn ((f+j)%nat :: q ++ [Z.to_nat y])) mod 2 = (l' + x' + v (S l') + w) mod
        2)%nat).
    { destruct M as [ [M _]|[-> [M _] ] ]; rewrite M; cbn [list_sum fold_right]; f_equal; lia. }
    change (sumn ((f+j)%nat :: q ++ [Z.to_nat y])) with ((f+j) + sumn (q ++ [Z.to_nat y]))%nat in M'. rewrite
        list_sum_app in M'.
    change (sumn [Z.to_nat y]) with (Z.to_nat y + 0)%nat in M'. apply mod2_odd in M'.
    replace (Z.of_nat l' + Z.of_nat x' + Z.of_nat (v (S l')) + (Z.of_nat w + (sm bs + (F + 0)))) with
      (Z.of_nat (l' + x' + v (S l') + w) + (sm bs + F)) by lia. rewrite Z.odd_add, <-M', <-Z.odd_add. f_equal. lia. }
  destruct (traverse Dead R (Z.to_nat y) (length q) q (le_n _) f t g g' m x j HJ HG Hf1 Hf2 Hf3 HT)
    as [D|[(l' & x' & j' & k & h' & Le)|(l' & x' & k & h' & Le)] ].
  - pose proof (DeadAt_app Dead _ _ _ D (NL (bs ++ [F]))) as D'. cbn [List.app] in D'. rewrite <-app_assoc in D'.
      exact D'.
  - pose proof (Mid_app _ _ _ _ _ _ k (NL (bs ++ [F]))) as k'. cbn [List.app] in k'. rewrite <-app_assoc in k'.
    apply (Mid_dead Dead R _ _ _ _ _ _ k'). destruct h' as [h1 h2 h3 h4 h5].
    pose proof (Low a1 l' ltac:(lia)) as L1. pose proof (ps_le l' x').
    assert (Up : Z.of_nat l' < a1 + Z.of_nat n1 + 3*z) by (destruct (j' =? 0)%nat; lia).
    pose proof (wstart_in (Z.of_nat l' - 3*z) (Z.odd (Z.of_nat x')) n1 a1 ltac:(lia)) as In1.
    assert (Q : @Rdz (par_reader Dead R κF) E z (y + Z.of_nat j' :: bs ++ [F]) (Z.of_nat l' - 3*z, Z.odd (Z.of_nat
        x'))).
    { destruct (Z.odd (y + Z.of_nat j')) eqn:O.
      - refine (@wstep_ok C e (par_reader Dead R κF) (par_fatals Dead R _) E HE eq_refl (oD _ _ _ OK) (ot1 _ _ _ OK)
          (ot2 _ _ _ OK) (oL1 _ _ _ OK) (oL2 _ _ _ OK) eq_refl z _ y true (Z.of_nat j') _ Sy PL ltac:(lia) O _ _ KA _
              _ In1).
        intros s Hs. apply G3, in_app_iff. now left.
      - refine (@wstep_ok C e (par_reader Dead R κF) (par_fatals Dead R _) E HE eq_refl (oD _ _ _ OK) (ot1 _ _ _ OK)
          (ot2 _ _ _ OK) (oL1 _ _ _ OK) (oL2 _ _ _ OK) eq_refl z _ y false (Z.of_nat j') _ Sy PL ltac:(lia) O _ _ KB _
              _ In1).
        intros s Hs. apply G3, in_app_iff. now right. }
    unfold Rdz in Q. cbn [fst snd] in Q. replace (Z.of_nat l' - 3*z + 3*z) with (Z.of_nat l') in Q by ring.
    specialize (Q ltac:(lia) (Z.of_nat x') ltac:(rewrite V_nat; lia) eq_refl). cbn [RD par_reader] in Q. unfold RP in Q.
    rewrite !Nat2Z.id in Q. cbn [map] in Q. replace (Z.to_nat (y + Z.of_nat j')) with (Z.to_nat y + j')%nat in Q by
        lia. apply Q.
    apply (Par l' x' _ (Z.to_nat y + j')%nat); [left; exact k|]. change (sm (y + Z.of_nat j' :: bs ++ [F])) with (y +
        Z.of_nat j' + sm (bs ++ [F])). lia.
  - pose proof (Mid_app _ _ _ _ _ _ k (NL (bs ++ [F]))) as k'. cbn [List.app] in k'. rewrite <-app_assoc in k'.
    apply (Mid_dead Dead R _ _ _ _ _ _ k'). destruct (h' g2 Hg2) as [h1 h2 h3 h4 h5].
    pose proof (Low a2 l' ltac:(lia)) as L1. pose proof (ps_le l' x').
    assert (Up : Z.of_nat l' < a2 + Z.of_nat n2 + 3*z) by (cbn [Nat.eqb] in h5; lia).
    pose proof (wstart_in (Z.of_nat l' - 3*z) (Z.odd (Z.of_nat x')) n2 a2 ltac:(lia)) as In1.
    pose proof (G4 _ In1) as Q. unfold Rdz in Q. cbn [fst snd] in Q. replace (Z.of_nat l' - 3*z + 3*z) with (Z.of_nat
        l') in Q by ring.
    specialize (Q ltac:(lia) (Z.of_nat x') ltac:(rewrite V_nat; lia) eq_refl). cbn [RD par_reader] in Q. unfold RP in Q.
    rewrite !Nat2Z.id in Q. apply Q. apply (Par l' x' _ 0%nat); [right; now split|]. lia.
Qed.
End End1.
