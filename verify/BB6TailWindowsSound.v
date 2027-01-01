(* Machine 726, part 2b: the window invariant is preserved by run-level steps. *)
From BusyCoq Require Import Individual62.
From Coq Require Import String Lia List Bool Arith PeanoNat.
From BusyCoq Require Import BB6TailRuns BB6TailWindows.
Import ListNotations.
Import M726 I726.
Close Scope sym.
Local Open Scope nat_scope.

Module S726.

Section Sound.
Variables A Z : tr.
Hypothesis HC : closed A Z = true.

Lemma closed_win a b c d : inA A a b c d = true -> chk_win A Z [a; b; c; d] = true.
Proof.
  intro Hm. unfold closed in HC. apply andb_true_iff in HC. destruct HC as [H _].
  rewrite forallb_forall in H. apply H. apply tkeys_complete; [reflexivity | exact Hm].
Qed.

Lemma closed_state o1 o2 o3 p f cur i1 i2 i3 :
  inS Z o1 o2 o3 p f cur i1 i2 i3 = true -> chk_state A Z (stkey o1 o2 o3 p f cur i1 i2 i3) = true.
Proof.
  intro Hm. unfold closed in HC. apply andb_true_iff in HC. destruct HC as [_ H].
  rewrite forallb_forall in H. apply H. apply tkeys_complete; [reflexivity | exact Hm].
Qed.

Lemma in_text a b c y : inA A a b c y = true -> In y (text [a; b; c] A).
Proof. intro H. apply tmem_ext. exact H. Qed.

Lemma adv i1 i2 i3 qs :
  Wd A ([i1; i2; i3] ++ rsyms qs) ->
  In (fst (cur_rest qs)) (text [i1; i2; i3] A) /\
  Wd A ([i2; i3; fst (cur_rest qs)] ++ snd (cur_rest qs)).
Proof.
  rewrite rsyms_cur. intro H. split.
  - apply in_text. exact (Wd_head _ _ _ _ _ _ H).
  - exact (Wd_tail _ _ _ H).
Qed.

Lemma okin_J qs : Forall (fun x => x <> 0) qs -> okin (fst (cur_rest qs)) = true.
Proof. destruct qs as [|[|c] qs]; cbn; auto. intro H. inversion H. congruence. Qed.

Lemma rev3 (o3 o2 o1 : rsym) X : rev (o3 :: o2 :: o1 :: X) = rev X ++ [o1; o2; o3].
Proof. cbn. repeat rewrite <- app_assoc. reflexivity. Qed.

Lemma lsyms_cons e ls : lsyms (e :: ls) = R e :: lsyms ls.
Proof. reflexivity. Qed.

Lemma emit ls o3 o2 o1 X e :
  lsyms ls = o3 :: o2 :: o1 :: X -> Wd A (rev (lsyms ls)) -> inA A o1 o2 o3 (R e) = true ->
  Wd A (rev (lsyms (e :: ls))).
Proof.
  intros Hl Hw Hi. rewrite lsyms_cons. cbn [rev]. rewrite Hl in *. rewrite rev3 in *.
  rewrite <- app_assoc. apply Wd_snoc; assumption.
Qed.

Lemma Wd_snoc2 P a b c d e :
  Wd A (P ++ [a; b; c]) -> inA A a b c d = true -> inA A b c d e = true ->
  Wd A (P ++ [a; b; c; d; e]).
Proof.
  intros H1 H2 H3. change (P ++ [a; b; c; d; e]) with (P ++ [a] ++ [b; c; d; e]).
  rewrite app_assoc. apply Wd_snoc; [|exact H3].
  rewrite <- app_assoc. apply Wd_snoc; assumption.
Qed.

Lemma okR a : a <> 0 -> okin (R a) = true.
Proof. destruct a; [congruence | reflexivity]. Qed.

Lemma fin_sound o2 o3 e i2 i3 r1 qs P :
  chk_fin A o2 o3 e i2 i3 r1 = true -> Forall (fun x => x <> 0) qs ->
  Wd A ([i2; i3; r1] ++ rsyms qs) -> Wd A (P ++ [o2; o3; e]) ->
  Wd A (P ++ [o2; o3; e] ++ rsyms qs).
Proof.
  intros Hc HJ Hr Hl. apply Wd_join; [exact Hl|].
  unfold chk_fin in Hc. rewrite forallb_forall in Hc.
  destruct qs as [|a qs].
  - cbn in *. specialize (Hc ST (in_text _ _ _ _ (Wd_head _ _ _ _ _ _ Hr))).
    cbn in Hc. apply andb_true_iff in Hc. destruct Hc as [Hc _]. now apply Wd_one.
  - inversion HJ as [|? ? Ha HJ']; subst. cbn [rsyms map app] in *.
    specialize (Hc (R a) (in_text _ _ _ _ (Wd_head _ _ _ _ _ _ Hr))).
    rewrite (okR a Ha) in Hc. cbn [negb orb] in Hc.
    apply andb_true_iff in Hc. destruct Hc as [Hc1 Hc].
    rewrite forallb_forall in Hc. pose proof (Wd_tail _ _ _ Hr) as Hr1.
    destruct qs as [|b qs].
    + cbn in *. specialize (Hc ST (in_text _ _ _ _ (Wd_head _ _ _ _ _ _ Hr1))).
      cbn in Hc. apply andb_true_iff in Hc. destruct Hc as [Hc _].
      apply Wd_cons; [exact Hc1 | now apply Wd_one].
    + inversion HJ' as [|? ? Hb HJ'']; subst. cbn [map app] in *.
      specialize (Hc (R b) (in_text _ _ _ _ (Wd_head _ _ _ _ _ _ Hr1))).
      rewrite (okR b Hb) in Hc. cbn [negb orb] in Hc.
      apply andb_true_iff in Hc. destruct Hc as [Hc2 Hc].
      rewrite forallb_forall in Hc. pose proof (Wd_tail _ _ _ Hr1) as Hr2.
      destruct qs as [|c qs].
      * cbn in *. specialize (Hc ST (in_text _ _ _ _ (Wd_head _ _ _ _ _ _ Hr2))).
        cbn in Hc.
        apply Wd_cons; [exact Hc1|]. apply Wd_cons; [exact Hc2 | now apply Wd_one].
      * inversion HJ'' as [|? ? Hcc HJ3]; subst. cbn [map app] in *.
        specialize (Hc (R c) (in_text _ _ _ _ (Wd_head _ _ _ _ _ _ Hr2))).
        rewrite (okR c Hcc) in Hc. cbn [negb orb] in Hc.
        apply Wd_cons; [exact Hc1|]. apply Wd_cons; [exact Hc2|].
        apply Wd_cons; [exact Hc|]. exact (Wd_tail _ _ _ Hr2).
Qed.

Ltac d2 K Ka Kb := apply andb_true_iff in K; destruct K as [Ka Kb].
Ltac d3 K K1 K2 K3 := d2 K K K3; d2 K K1 K2.

Lemma okin_or y b : okin y = true -> negb (okin y) || b = true -> b = true.
Proof. intros H1 H2. rewrite H1 in H2. exact H2. Qed.

Lemma J_tail c qs : Forall (fun x => x <> 0) (c :: qs) -> Forall (fun x => x <> 0) qs.
Proof. intro H. now inversion H. Qed.

Theorem inv1_step c f c' :
  J c -> I1 A Z c f -> rstep c = Some c' -> J c' /\ I1 A Z c' (fstep c).
Proof.
  destruct c as [ls qs n|p ls qs n]; cbn [J I1 rstep fstep].
  - (* C *)
    intros HJ HW.
    destruct ls as [|[|[|r]] ls].
    + (* left edge *)
      intro H; inversion H; subst. split; [exact HJ|]. cbn [I1 J].
      cbn in HW. rewrite rsyms_cur in HW.
      exists SL; exists SL; exists SL; exists (@nil rsym); exists SL; exists SL; exists (fst (cur_rest qs)).
      split; [reflexivity|]. split; [apply Wd_short; cbn; lia|]. split.
      * pose proof (closed_win _ _ _ _ (Wd_head _ _ _ _ _ _ HW)) as K.
        cbn [chk_win] in K. d3 K K1 K2 K3. d2 K2 K2a K2b.
        eapply okin_or; [apply okin_J, HJ | exact K2b].
      * exact (Wd_tail _ _ _ HW).
    + destruct ls as [|q ls]; intro H; inversion H; subst; (split; [exact HJ|]); cbn [I1 J].
      * (* [0] at the left edge *)
        cbn in HW. rewrite rsyms_cur in HW.
        exists SL; exists SL; exists SL; exists (@nil rsym); exists SL; exists (R 0); exists (fst (cur_rest qs)).
        split; [reflexivity|]. split; [apply Wd_short; cbn; lia|]. split.
        -- pose proof (closed_win _ _ _ _ (Wd_head _ _ _ _ _ _ HW)) as K.
           cbn [chk_win] in K. d3 K K1 K2 K3. d2 K2 K2a K2b.
           rewrite forallb_forall in K2a.
           eapply okin_or; [apply okin_J, HJ|]. apply K2a.
           apply in_text. exact (Wd_head _ _ _ _ _ _ (Wd_tail _ _ _ HW)).
        -- exact (Wd_tail _ _ _ (Wd_tail _ _ _ HW)).
      * (* fill *)
        destruct (lsyms_split ls) as (o3 & o2 & o1 & X & Hl).
        assert (E : rev (lsyms (0 :: q :: ls)) ++ rsyms qs =
                    rev X ++ o1 :: o2 :: o3 :: R q :: R 0 :: fst (cur_rest qs) :: snd (cur_rest qs)).
        { rewrite !lsyms_cons. cbn [rev]. rewrite Hl, rev3, rsyms_cur.
          repeat rewrite <- app_assoc. reflexivity. }
        rewrite E in HW.
        exists o3; exists o2; exists o1; exists X; exists (R q); exists (R 0); exists (fst (cur_rest qs)).
        split; [exact Hl|]. split; [|split].
        -- rewrite Hl, rev3. apply (Wd_app_l A _ (R q :: R 0 :: fst (cur_rest qs) :: snd (cur_rest qs))).
           rewrite <- app_assoc. exact HW.
        -- pose proof (Wd_app_r _ _ _ HW) as HW'.
           pose proof (closed_win _ _ _ _ (Wd_head _ _ _ _ _ _ HW')) as K.
           cbn [chk_win] in K. d3 K K1 K2 K3.
           pose proof (Wd_tail _ _ _ HW') as HW1. pose proof (Wd_tail _ _ _ HW1) as HW2.
           rewrite (Wd_head _ _ _ _ _ _ HW1) in K1. cbn [negb orb] in K1.
           rewrite forallb_forall in K1.
           eapply okin_or; [apply okin_J, HJ|]. apply K1.
           apply in_text. exact (Wd_head _ _ _ _ _ _ HW2).
        -- pose proof (Wd_app_r _ _ _ HW) as HW'.
           exact (Wd_tail _ _ _ (Wd_tail _ _ _ (Wd_tail _ _ _ HW'))).
    + (* run 1 on the left *)
      destruct qs as [|x qs]; intro H; inversion H; subst.
      * split; [constructor|]. cbn [I1].
        destruct (lsyms_split ls) as (o3 & o2 & o1 & X & Hl).
        rewrite lsyms_cons in HW. cbn [rev] in HW. rewrite Hl, rev3 in *.
        assert (E : ((rev X ++ [o1; o2; o3]) ++ [R 1]) ++ rsyms [] = rev X ++ o1 :: o2 :: o3 :: R 1 :: [ST]).
        { cbn. repeat rewrite <- app_assoc. reflexivity. }
        rewrite E in HW.
        pose proof (Wd_app_r _ _ _ HW) as HW'.
        pose proof (closed_win _ _ _ _ (Wd_head _ _ _ _ _ _ HW')) as K.
        cbn [chk_win] in K. d3 K K1 K2 K3.
        rewrite (Wd_head _ _ _ _ _ _ (Wd_tail _ _ _ HW')) in K3. cbn [negb orb] in K3.
        change (rsyms []) with [ST]. rewrite <- app_assoc. apply Wd_snoc; [|exact K3].
        apply (Wd_app_l A _ [R 1; ST]). rewrite <- app_assoc. exact HW.
      * split; [constructor; [discriminate | exact HJ]|]. cbn [I1].
        rewrite lsyms_cons in HW. cbn [rev] in HW. rewrite <- app_assoc in HW. exact HW.
    + intro H; inversion H; subst.
      split; [constructor; [discriminate | exact HJ]|]. cbn [I1].
      rewrite lsyms_cons in HW. cbn [rev] in HW. rewrite <- app_assoc in HW. exact HW.
  - (* B *)
    intros HJ (o3 & o2 & o1 & X & i1 & i2 & i3 & Hl & HL & HS & HR).
    pose proof (closed_state _ _ _ _ _ _ _ _ _ HS) as K.
    destruct qs as [|[|[|[|[|x]]]] qs].
    + (* end of the known part: the tail *)
      cbn [cur_rest fst snd stkey chk_state] in *.
      intro H; inversion H; subst; clear H.
      destruct p as [|[|p]]; (split; [constructor|]); cbn [I1].
      * d2 K Ka Kb. rewrite lsyms_cons. cbn [rev]. rewrite Hl, rev3 in *.
        change (rsyms []) with [ST]. repeat rewrite <- app_assoc.
        apply Wd_snoc2; assumption.
      * rewrite Hl, rev3 in *. change (rsyms []) with [ST]. rewrite <- app_assoc.
        apply Wd_snoc; assumption.
      * d2 K Ka Kb. rewrite lsyms_cons. cbn [rev]. rewrite Hl, rev3 in *.
        change (rsyms []) with [ST]. repeat rewrite <- app_assoc.
        apply Wd_snoc2; assumption.
    + discriminate.
    + (* run 1 *)
      cbn [cur_rest fst snd stkey chk_state] in *.
      intro H; inversion H; subst; clear H.
      pose proof (J_tail _ _ HJ) as HJ'. split; [exact HJ'|]. cbn [I1].
      d2 K Ka K. rewrite forallb_forall in K.
      destruct (adv _ _ _ _ HR) as [Hin HR'].
      exists (R p); exists o3; exists o2; exists (o1 :: X); exists i2; exists i3; exists (fst (cur_rest qs)).
      split; [rewrite lsyms_cons, Hl; reflexivity|].
      split; [eapply emit; eassumption|]. split; [|exact HR'].
      eapply okin_or; [apply okin_J, HJ' | apply K, Hin].
    + (* run 2 *)
      cbn [cur_rest fst snd stkey chk_state] in *.
      pose proof (J_tail _ _ HJ) as HJ'.
      rewrite forallb_forall in K.
      destruct (adv _ _ _ _ HR) as [Hin HR']. specialize (K _ Hin).
      destruct qs as [|[|[|y]] qs].
      * destruct n; intro H; inversion H; subst; clear H.
        split; [constructor|]. cbn [I1]. cbn [cur_rest fst] in K. d2 K Ka Kb.
        rewrite lsyms_cons. cbn [rev]. rewrite Hl, rev3 in *.
        change (rsyms []) with [ST]. repeat rewrite <- app_assoc.
        apply Wd_snoc2; assumption.
      * discriminate.
      * intro H; inversion H; subst; clear H.
        pose proof (J_tail _ _ HJ') as HJ''. split; [exact HJ''|]. cbn [I1].
        cbn [cur_rest fst snd] in K, HR'. d2 K Ka K.
        rewrite lsyms_cons. cbn [rev]. rewrite Hl, rev3 in *.
        repeat rewrite <- app_assoc. cbn [app].
        change (Wd A (rev X ++ [o1] ++ ([o2; o3; R (4 + p)] ++ rsyms qs))).
        rewrite app_assoc. eapply fin_sound; [exact K | exact HJ'' | exact HR' |].
        rewrite <- app_assoc. apply Wd_snoc; assumption.
      * intro H; inversion H; subst; clear H.
        split; [constructor; [discriminate | exact (J_tail _ _ HJ')]|]. cbn [I1].
        cbn [cur_rest fst snd] in K, HR' |- *.
        exists o3; exists o2; exists o1; exists X; exists i2; exists i3; exists (R (S (S y))).
        split; [exact Hl|]. split; [exact HL|]. split; [exact K | exact HR'].
    + (* run 3 *)
      cbn [cur_rest fst snd stkey chk_state] in *.
      intro H; inversion H; subst; clear H.
      pose proof (J_tail _ _ HJ) as HJ'. split; [exact HJ'|]. cbn [I1].
      rewrite forallb_forall in K.
      destruct (adv _ _ _ _ HR) as [Hin HR'].
      exists o3; exists o2; exists o1; exists X; exists i2; exists i3; exists (fst (cur_rest qs)).
      split; [exact Hl|]. split; [exact HL|]. split; [|exact HR'].
      eapply okin_or; [apply okin_J, HJ' | apply K, Hin].
    + (* run of length at least 4 *)
      cbn [cur_rest fst snd stkey chk_state] in *.
      intro H; inversion H; subst; clear H.
      split; [constructor; [discriminate | exact (J_tail _ _ HJ)]|]. cbn [I1].
      d2 K Ka K. cbn [cur_rest fst snd].
      exists (R (S (S p))); exists o3; exists o2; exists (o1 :: X); exists i1; exists i2; exists i3.
      split; [rewrite lsyms_cons, Hl; reflexivity|].
      split; [eapply emit; eassumption|]. split; [exact K | exact HR].
Qed.

End Sound.
End S726.
