(** * F03 pair: [valid] is closed under [stepMacro1], which stops only at E facing [D011]

    Port of the preservation proof (validState is preserved by
    stepMacro1, and stepMacro1_none_halts) of Google DeepMind's word-run reduction for
    1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB--- (cryptids PR 61, file
    BusyBeaver/BB6/Accelerations/WordRunReduction/
    M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RBHHH.lean, Apache 2.0). *)

From BusyCoq Require Import Eqv_F03_Defs Eqv_F03_Valid Eqv_F03_Frames Eqv_F03_LStack Eqv_F03_Inv Eqv_F03_RStack.
Require Import List Lia PeanoNat Bool.
Import ListNotations.
Import F03D F03V F03F F03L F03I F03R.

Module F03P.

Local Open Scope nat_scope.

Lemma vsb_O1_ep n m d0 d1 sl R : sl <> [] -> isEpL ((O01, 0) :: (O1, d1) :: sl) = true ->
  validSlStruct sl = true -> 1 <= d1 / 2 ->
  validStateBool n m ((O1, d0) :: (O01, 0) :: (O1, d1) :: sl) R =
  match m with
  | ER => (d0 mod 3 =? 0) && okErEp n (d0 / 3) (d1 / 2) (compSl sl) (lenL sl) R true
  | BR => (d0 mod 3 =? 2) && match R with
      | [] => okEr n 0 (2 ^ (d1 / 2 + 1) * compSl sl - 1) (lenL sl + 2 * (d1 / 2) + 2) (pushZerosR d0 [(W01, 0)]) true
      | _ => false end
  | _ => false
  end.
Proof.
  intros Hn He Hv Hj. destruct sl as [|g sl]; [congruence|].
  unfold validStateBool; cbn beta iota. rewrite He, Hv.
  replace (1 <=? d1 / 2) with true by (symmetry; apply Nat.leb_le; exact Hj). reflexivity.
Qed.

Lemma vsb_O1_normal n m d0 xs R : validSlStruct xs = true -> isEpL xs = false ->
  validStateBool n m ((O1, d0) :: xs) R =
  match m with
  | ER => (d0 mod 3 =? 0) && okEr n (d0 / 3) (compSl xs) (lenL xs) R true
  | BR => (d0 mod 3 =? 2) && match R with [] => okClXs n (compSl xs) (lenL xs) (pushZerosR d0 [(W01, 0)]) true | _ => false end
  | _ => false
  end.
Proof.
  intros Hv He. destruct (validSlStruct_shape xs Hv) as (d & f & r & -> & _).
  unfold validStateBool; cbn beta iota. rewrite He, Hv. reflexivity.
Qed.

Lemma vsb_FR_normal n d1 xs R : validSlStruct xs = true -> isEpL xs = false ->
  validStateBool n FR ((O01, 0) :: (O1, d1) :: xs) R = (d1 mod 3 =? 0) && okFr n (d1 / 3) (compSl xs) (lenL xs) R true.
Proof.
  intros Hv He. destruct (validSlStruct_shape xs Hv) as (d & f & r & -> & _).
  unfold validStateBool; cbn beta iota. rewrite He, Hv. reflexivity.
Qed.

Lemma vsb_CL_ep n d1 sl R : sl <> [] -> isEpL ((O01, 0) :: (O1, d1) :: sl) = true ->
  validStateBool n CL ((O01, 0) :: (O1, d1) :: sl) R =
  validSlStruct sl && (1 <=? d1 / 2) && okEr n 0 (2 ^ (d1 / 2 + 1) * compSl sl - 1) (lenL sl + 2 * (d1 / 2) + 2) R true.
Proof. intros Hn He. destruct sl; [congruence|]. unfold validStateBool; cbn beta iota. rewrite He. reflexivity. Qed.

Lemma mergedR_cons0 t R : t <> W001 -> mergedR R -> mergedR ((t, 0) :: R).
Proof. intros Ht H. destruct R as [|[t2 d2] R]; cbn; [intros; reflexivity|]. split; [intros; reflexivity|]. split; [intro E; congruence|exact H]. Qed.

Lemma anchoredR_cons0 t R : t <> Z00 -> anchoredR R -> anchoredR ((t, 0) :: R).
Proof. intros Ht H. destruct R; cbn; auto. Qed.

Lemma anchoredR_tl f R : anchoredR (f :: R) -> anchoredR R.
Proof. destruct R; [constructor|]. destruct f; auto. Qed.

Lemma pushO1_O1 n d xs : pushO1 n ((O1, d) :: xs) = (O1, d + n + 1) :: xs.
Proof. reflexivity. Qed.

Definition stuck (s:sys) : Prop := md s = ER /\ exists d rest, RR s = (D011, d) :: rest.


Ltac fin_valid := unfold valid; cbn [LL RR md].

Lemma pres_BR L R : valid (mk BR L R) -> exists s', stepMacro1 (mk BR L R) = Some s' /\ valid s'.
Proof.
  intros (HmL & HmR & HaR & n & Hv). cbn [LL RR md] in *.
  destruct (valid_BR n L R Hv) as [(d0 & xs & -> & -> & Hcl)|[(d1 & sl & -> & Hn & Hd & Hvs & Hok)|[(He & Hvs & Hc & d1 & Hok & d0 & r & EL)|(He & Hvs & Hc & Hok)]]].
  - eexists. split; [reflexivity|]. fin_valid.
    split; [eapply mergedL_cons_inv; eauto|].
    split; [apply mergedR_pushZerosR; cbn; auto; congruence|].
    split; [apply anchoredR_pushZerosR; [discriminate|cbn; intros; reflexivity|cbn; discriminate]|].
    exists n. exact Hcl.
  - assert (HT : (sl = [] /\ compSl sl = 1 /\ lenL sl = 1 /\ 4 <= d1) \/
      (exists f2 r2, sl = f2 :: r2 /\ mergedL sl /\ validSlStruct sl = true /\ compSl sl = compSl sl /\ lenL sl = lenL sl)).
    { right. destruct sl as [|f2 r2]; [congruence|]. exists f2, r2. repeat split; auto.
      do 2 eapply mergedL_cons_inv; eauto. }
    destruct (stepBrEp_alg n d1 sl R (compSl sl) (lenL sl) Hd HT HmR HaR Hok) as (s' & Hs & _ & H1 & H2 & H3 & H4).
    exists s'. split; [exact Hs|]. unfold valid; auto.
  - destruct (compSl_eq_one_iff L HmL Hvs He Hc) as (j & Hj & EL' & Hl). rewrite EL' in EL.
    injection EL as <- <- <-.
    assert (HT : ([] : list (tokL * nat)) = [] /\ 1 = 1 /\ 1 = 1 /\ 4 <= 2 * j) by (repeat split; lia).
    destruct (stepBrEp_alg n (2 * j) [] R 1 1 ltac:(dlia) (or_introl HT) HmR HaR Hok) as (s' & Hs & _ & H1 & H2 & H3 & H4).
    exists s'. rewrite EL'. split; [exact Hs|]. unfold valid; auto.
  - destruct (stepBrNormal_alg n L R HmL Hvs He HmR HaR Hok) as (s' & Hs & _ & H1 & H2 & H3 & H4).
    exists s'. split; [|unfold valid; auto].
    destruct (validSlStruct_shape L Hvs) as (d & f & r & -> & _). exact Hs.
Qed.

Lemma pres_CL L R : valid (mk CL L R) -> exists s', stepMacro1 (mk CL L R) = Some s' /\ valid s'.
Proof.
  intros (HmL & HmR & HaR & n & Hv). cbn [LL RR md] in *.
  destruct (valid_CL n L R Hv) as [(d1 & sl & -> & Hn & Hd & Hvs & Hj & Hok)|(He & Hvs & Hok)].
  - assert (Hms : mergedL sl) by (do 2 eapply mergedL_cons_inv; eauto).
    destruct (stepClChain_ep_alg n d1 sl R Hd Hj Hms Hvs HmR HaR Hok) as (s' & Hs & _ & H1 & H2 & H3 & H4).
    exists s'. split; [exact Hs|]. unfold valid; auto.
  - destruct (stepClChain_alg n L R HmL Hvs He HmR HaR Hok) as (s' & Hs & H1 & H2 & H3 & H4).
    exists s'. split; [|unfold valid; auto].
    destruct (validSlStruct_shape L Hvs) as (d & f & r & -> & _). exact Hs.
Qed.

Lemma pres_FR L R : valid (mk FR L R) -> exists s', stepMacro1 (mk FR L R) = Some s' /\ valid s'.
Proof.
  intros (HmL & HmR & HaR & n & Hv). cbn [LL RR md] in *.
  destruct (valid_FR n L R Hv) as (d1 & sl & -> & Hn & He & Hvs & Hd & Hok).
  assert (Hm1 := mergedL_cons_inv _ _ HmL).
  destruct (fr_353_alg n d1 sl R Hd Hm1 He Hvs HmR HaR Hok) as (Hx & H1 & H2 & H3 & H4).
  exists (finishOnesB (pushZeroFromO1 (pushO1 2 ((O1, d1) :: sl))) (fst (peelZeroR (snd (peelZeroR R)))) (snd (peelZeroR (snd (peelZeroR R))))).
  split; [|unfold valid; split; [exact H1|split; [exact H2|split; [exact H3|exact H4]]]].
  unfold stepMacro1; cbn [md LL RR].
  destruct (peelZeroR R) as [ex1 Rs] eqn:E1. cbn [fst] in Hx. subst ex1. cbn [Nat.eqb].
  cbn [snd]. destruct (peelZeroR Rs) as [ex2 Rs2] eqn:E2. reflexivity.
Qed.

Lemma okEr_S_W001 n k c b d rest ar : okEr (S n) k c b ((W001, d) :: rest) ar = okEr n (k + d + 1) c b rest ar.
Proof. reflexivity. Qed.
Lemma okEr_S_W01 n k c b d rest ar : okEr (S n) k c b ((W01, d) :: rest) ar = (1 <=? c) && (2 * k + 3 <=? b) && okFr n k c b rest ar.
Proof. reflexivity. Qed.
Lemma okEr_S_D0011 n k c b d rest ar : okEr (S n) k c b ((D0011, d) :: rest) ar = (1 <=? c) && (2 * k + 3 <=? b) && okD0011 n k c b rest ar.
Proof. reflexivity. Qed.

Lemma mergedR_Rnew t Rs : t <> W001 -> mergedR Rs -> forall q, mergedR (pushZerosR q ((t, 0) :: Rs)).
Proof. intros Ht H q. apply mergedR_pushZerosR, mergedR_cons0; auto. Qed.

Lemma anchoredR_Rnew t Rs : t <> W001 -> t <> Z00 -> mergedR Rs -> anchoredR Rs -> forall q, anchoredR (pushZerosR q ((t, 0) :: Rs)).
Proof.
  intros Ht Hz Hm Ha q. apply anchoredR_pushZerosR; [discriminate| |].
  - apply mergedR_cons0; auto.
  - apply anchoredR_cons0; auto.
Qed.

Lemma pres_ER_normal n d0 xs R : d0 mod 3 = 0 -> mergedL ((O1, d0) :: xs) -> mergedR R -> anchoredR R ->
  isEpL xs = false -> validSlStruct xs = true -> okEr n (d0 / 3) (compSl xs) (lenL xs) R true = true ->
  stuck (mk ER ((O1, d0) :: xs) R) \/ exists s', stepMacro1 (mk ER ((O1, d0) :: xs) R) = Some s' /\ valid s'.
Proof.
  intros Hd HmL HmR HaR He Hvs Hok.
  assert (Hmx := mergedL_cons_inv _ _ HmL).
  destruct (validSlStruct_props _ Hmx Hvs) as (Hbo & H7 & Hco & Hc1 & _).
  set (k := d0 / 3) in *. assert (Ed : d0 = 3 * k) by (subst k; dlia). clearbody k. subst d0.
  destruct n as [|n]; [discriminate|].
  destruct R as [|[t d] rest].
  - (* empty right stack: bounce *)
    right. destruct (empty_R_bounce k (compSl xs) (lenL xs) Hbo H7 Hco Hc1 Hok) as (n' & Hn').
    eexists. split; [reflexivity|]. fin_valid. cbn [pushO1].
    split; [apply (mergedL_pushO1 1 _ HmL)|]. split; [exact I|]. split; [exact I|].
    exists n'. rewrite vsb_O1_normal; auto.
    replace (3 * k + 1 + 1) with (3 * k + 2) by lia.
    replace ((3 * k + 2) mod 3 =? 2) with true by (symmetry; apply Nat.eqb_eq; dlia). exact Hn'.
  - destruct t.
    + (* W001 *)
      right. rewrite okEr_S_W001 in Hok. eexists. split; [reflexivity|]. fin_valid. cbn [pushO1].
      split; [apply (mergedL_pushO1 (3 * d + 2) _ HmL)|].
      split; [eapply mergedR_cons_inv; eauto|]. split; [eapply anchoredR_tl; eauto|].
      exists n. rewrite vsb_O1_normal; auto.
      replace (3 * k + (3 * d + 2) + 1) with (3 * (k + d + 1)) by lia.
      replace (3 * (k + d + 1) mod 3 =? 0) with true by (symmetry; apply Nat.eqb_eq; dlia).
      replace (3 * (k + d + 1) / 3) with (k + d + 1) by dlia. exact Hok.
    + (* Z00 *)
      right. destruct (z00_step_ok (S n) k (compSl xs) (lenL xs) d rest HmR HaR Hbo H7 Hco Hc1 Hok) as (Hne & Hcase).
      assert (HmR1 : mergedR rest) by (eapply mergedR_cons_inv; eauto).
      assert (HaR1 : anchoredR rest) by (eapply anchoredR_cons_inv; eauto).
      assert (HmRs := mergedR_peelZeroR _ HmR1).
      assert (HaRs := anchoredR_peelZeroR _ HmR1 HaR1).
      destruct (validSlStruct_shape xs Hvs) as (dd & f & r & Ex & _).
      destruct (peelZeroR rest) as [e Rs] eqn:Ep. cbn [fst snd] in *.
      destruct Hcase as [(-> & n' & Hn')|(-> & n' & Hn')].
      * destruct (stepClChain_alg n' xs (pushZerosR (3 * k + 2) ((W01, 0) :: Rs)) Hmx Hvs He
          (mergedR_Rnew W01 Rs ltac:(discriminate) HmRs _) (anchoredR_Rnew W01 Rs ltac:(discriminate) ltac:(discriminate) HmRs HaRs _) Hn')
          as (s' & Hs & H1 & H2 & H3 & H4).
        exists s'. split; [|unfold valid; auto].
        unfold stepMacro1; cbn [md LL RR]. rewrite Ex in *. rewrite Ep. cbn [Nat.eqb]. exact Hs.
      * eexists. split.
        { unfold stepMacro1; cbn [md LL RR]. rewrite Ex. rewrite Ep. cbn [Nat.eqb]. reflexivity. }
        fin_valid. split; [exact Hmx|].
        split; [apply mergedR_Rnew; [discriminate|exact HmRs]|].
        split; [apply anchoredR_Rnew; [discriminate|discriminate|exact HmRs|exact HaRs]|].
        exists n'. rewrite vsb_CL; auto.
    + (* W01 -> FR *)
      right. rewrite okEr_S_W01 in Hok. bsplit.
      eexists. split; [reflexivity|]. fin_valid. cbn [pushO01].
      split; [apply (mergedL_pushO01 0 _ HmL)|].
      split; [eapply mergedR_cons_inv; eauto|]. split; [eapply anchoredR_tl; eauto|].
      exists n. rewrite vsb_FR_normal; auto.
      replace (3 * k mod 3 =? 0) with true by (symmetry; apply Nat.eqb_eq; dlia).
      replace (3 * k / 3) with k by dlia. assumption.
    + (* D011: stuck *)
      left. split; [reflexivity|]. exists d, rest; reflexivity.
    + (* D0011 *)
      right. rewrite okEr_S_D0011 in Hok. bsplit.
      assert (Hok' : okD0011 n ((3 * k) / 3) (compSl xs) (lenL xs) rest true = true)
        by (replace (3 * k / 3) with k by dlia; assumption).
      destruct (d0011_L_alg n (3 * k) xs rest ltac:(dlia) HmL He Hvs Hok') as (n' & Hn').
      eexists. split; [reflexivity|]. fin_valid.
      split; [rewrite pushO1_O1; apply mergedL_pushZeroFromO1; exact HmL|].
      split; [eapply mergedR_cons_inv; eauto|]. split; [eapply anchoredR_tl; eauto|].
      exists n'. exact Hn'.
Qed.

Lemma pres_ER_ep n d0 d1 sl R : d0 mod 3 = 0 -> mergedL ((O1, d0) :: (O01, 0) :: (O1, d1) :: sl) ->
  mergedR R -> anchoredR R -> sl <> [] -> d1 mod 2 = 0 -> validSlStruct sl = true -> 1 <= d1 / 2 ->
  okErEp n (d0 / 3) (d1 / 2) (compSl sl) (lenL sl) R true = true ->
  stuck (mk ER ((O1, d0) :: (O01, 0) :: (O1, d1) :: sl) R) \/
  exists s', stepMacro1 (mk ER ((O1, d0) :: (O01, 0) :: (O1, d1) :: sl) R) = Some s' /\ valid s'.
Proof.
  intros Hd HmL HmR HaR Hn Hd1 Hvs Hj Hok.
  assert (Hmx := mergedL_cons_inv _ _ HmL).
  assert (Hms : mergedL sl) by (do 3 eapply mergedL_cons_inv; eauto).
  assert (He : isEpL ((O01, 0) :: (O1, d1) :: sl) = true)
    by (destruct sl; [congruence|]; cbn [isEpL]; apply Nat.eqb_eq; exact Hd1).
  set (k := d0 / 3) in *. assert (Ed : d0 = 3 * k) by (subst k; dlia). clearbody k. subst d0.
  destruct n as [|n]; [discriminate|].
  destruct R as [|[t d] rest].
  - right. cbn [okErEp] in Hok.
    eexists. split; [reflexivity|]. fin_valid. cbn [pushO1].
    split; [apply (mergedL_pushO1 1 _ HmL)|]. split; [exact I|]. split; [exact I|].
    exists n. rewrite vsb_O1_ep; auto.
    replace (3 * k + 1 + 1) with (3 * k + 2) by lia.
    replace ((3 * k + 2) mod 3 =? 2) with true by (symmetry; apply Nat.eqb_eq; dlia). exact Hok.
  - destruct t.
    + right. cbn [okErEp] in Hok. eexists. split; [reflexivity|]. fin_valid. cbn [pushO1].
      split; [apply (mergedL_pushO1 (3 * d + 2) _ HmL)|].
      split; [eapply mergedR_cons_inv; eauto|]. split; [eapply anchoredR_tl; eauto|].
      exists n. rewrite vsb_O1_ep; auto.
      replace (3 * k + (3 * d + 2) + 1) with (3 * (k + d + 1)) by lia.
      replace (3 * (k + d + 1) mod 3 =? 0) with true by (symmetry; apply Nat.eqb_eq; dlia).
      replace (3 * (k + d + 1) / 3) with (k + d + 1) by dlia. exact Hok.
    + right. destruct rest as [|g gs]; [discriminate|].
      assert (HmR1 : mergedR (g :: gs)) by (eapply mergedR_cons_inv; eauto).
      assert (HaR1 : anchoredR (g :: gs)) by (eapply anchoredR_cons_inv; [discriminate|eauto]).
      assert (HmRs := mergedR_peelZeroR _ HmR1).
      assert (HaRs := anchoredR_peelZeroR _ HmR1 HaR1).
      cbn [okErEp] in Hok.
      destruct (peelZeroR (g :: gs)) as [e Rs] eqn:Ep. cbn [fst snd] in *.
      destruct (e =? 0) eqn:E0; [apply Nat.eqb_eq in E0; subst e|].
      * destruct (stepClChain_ep_alg n d1 sl (pushZerosR (3 * k + 2) ((W01, 0) :: Rs)) Hd1 Hj Hms Hvs
          (mergedR_Rnew W01 Rs ltac:(discriminate) HmRs _) (anchoredR_Rnew W01 Rs ltac:(discriminate) ltac:(discriminate) HmRs HaRs _) Hok)
          as (s' & Hs & _ & H1 & H2 & H3 & H4).
        exists s'. split; [|unfold valid; auto].
        unfold stepMacro1; cbn [md LL RR]. rewrite Ep. cbn [Nat.eqb].
        replace (3 * k + 2) with (3 * k + 2) by reflexivity. exact Hs.
      * destruct (e =? 1) eqn:E1; [apply Nat.eqb_eq in E1; subst e|discriminate].
        eexists. split.
        { unfold stepMacro1; cbn [md LL RR]. rewrite Ep. cbn [Nat.eqb]. reflexivity. }
        fin_valid. split; [exact Hmx|].
        split; [apply mergedR_Rnew; [discriminate|exact HmRs]|].
        split; [apply anchoredR_Rnew; [discriminate|discriminate|exact HmRs|exact HaRs]|].
        exists n. rewrite vsb_CL_ep; auto. rewrite Hvs.
        replace (1 <=? d1 / 2) with true by (symmetry; apply Nat.leb_le; exact Hj). exact Hok.
    + cbn [okErEp] in Hok. discriminate.
    + left. split; [reflexivity|]. exists d, rest; reflexivity.
    + cbn [okErEp] in Hok. discriminate.
Qed.

Lemma pres_ER L R : valid (mk ER L R) ->
  stuck (mk ER L R) \/ exists s', stepMacro1 (mk ER L R) = Some s' /\ valid s'.
Proof.
  intros (HmL & HmR & HaR & n & Hv). cbn [LL RR md] in *.
  destruct (valid_ER n L R Hv) as (d0 & xs & -> & Hd & [(He & Hvs & Hok)|(d1 & sl & -> & Hn & Hd1 & Hvs & Hj & Hok)]).
  - eapply pres_ER_normal; eauto.
  - eapply pres_ER_ep; eauto.
Qed.

Theorem valid_step s : valid s -> stuck s \/ exists s', stepMacro1 s = Some s' /\ valid s'.
Proof.
  destruct s as [[] L R]; intro H.
  - right. apply pres_BR, H.
  - right. apply pres_CL, H.
  - apply pres_ER, H.
  - right. apply pres_FR, H.
Qed.

End F03P.
