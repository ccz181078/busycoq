(** Cursor of the oldest-first queue.  Its price is P(e) or P(e-1)+1,
    depending on whether a comparison is pending. *)
From BusyCoq Require Import Individual62 WordRunBase.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Local Close Scope sym_scope.
Local Open Scope Z_scope.

Fixpoint pzn (n : nat) : nat := match n with O => O | S m => (pzn m + bf n + 1)%nat end.

Definition zpz (n : Z) : Z := Z.of_nat (pzn (Z.to_nat n)).

Lemma zpz_S n : 0 <= n -> zpz (n + 1) = zpz n + zb (n + 1) + 1.
Proof.
  intro H. unfold zpz, zb. replace (Z.to_nat (n + 1)) with (S (Z.to_nat n)) by lia.
  cbn [pzn]. lia.
Qed.

Lemma bf_par n : Nat.odd (bf n) = negb (Nat.eqb (n mod 3) 0).
Proof.
  induction n as [n IH] using (well_founded_induction Wf_nat.lt_wf).
  destruct n as [|[|[|n]]]; try reflexivity.
  assert (E : bf (S (S (S n))) = (bf n + 2 * (bf (S n) + 2))%nat).
  { rewrite (bf_SS (S n)), (bf_SS n). lia. }
  rewrite E, Nat.odd_add_mul_2, IH by lia.
  replace (S (S (S n))) with (n + 1 * 3)%nat by lia.
  rewrite Nat.Div0.mod_add. reflexivity.
Qed.

Lemma zb_odd e : 0 <= e -> Z.odd (zb e) = negb (e mod 3 =? 0).
Proof.
  intro H. unfold zb.
  assert (O : forall k, Z.odd (Z.of_nat k) = Nat.odd k).
  { induction k as [|k IH]; [reflexivity|].
    rewrite Nat2Z.inj_succ, Z.odd_succ, Nat.odd_succ, <- Z.negb_odd, <- Nat.negb_odd, IH.
    reflexivity. }
  rewrite O, bf_par. f_equal.
  assert (M : Z.of_nat (Z.to_nat e mod 3) = e mod 3).
  { rewrite Nat2Z.inj_mod, Z2Nat.id by exact H. reflexivity. }
  destruct (Nat.eqb_spec (Z.to_nat e mod 3) 0), (Z.eqb_spec (e mod 3) 0); try reflexivity; lia.
Qed.

Lemma zpz_odd e : 0 <= e -> Z.odd (zpz e) = Z.odd (e / 3).
Proof.
  revert e. apply natlike_ind; [reflexivity|].
  intros e He IH. change (Z.succ e) with (e + 1). rewrite zpz_S by exact He.
  rewrite !Z.odd_add, IH, zb_odd by lia. change (Z.odd 1) with true.
  destruct (Z.eqb_spec ((e + 1) mod 3) 0) as [M|M]; cbn [negb].
  - assert (D : (e + 1) / 3 = e / 3 + 1).
    { Z.to_euclidean_division_equations. lia. }
    rewrite D, Z.odd_add. change (Z.odd 1) with true.
    destruct (Z.odd (e / 3)); reflexivity.
  - assert (D : (e + 1) / 3 = e / 3).
    { Z.to_euclidean_division_equations. lia. }
    rewrite D. destruct (Z.odd (e / 3)); reflexivity.
Qed.

Section Read.
Variable tm : TM.
Variable G : nat -> nat -> list nat -> Q * tape.
Hypothesis RL : rules tm G.
Variable S0 : Z.

Definition lam (g : Z) : Z := 2 ^ g - 1.

Definition item (g E : Z) (r : bool) (v : Z) : Prop :=
  1 <= v /\ Z.odd v = r /\ Z.abs (v - lam g * S0 * 2 ^ E) <= 2 ^ (E + 104).

Definition Cur (e : Z) (f : bool) (w : list Z) : Prop :=
  exists J, posz J /\ reached tm (zcfg G e (if f then 1 else zb e + 1) (w ++ J)).

Lemma D_star h : 2 <= h -> forall n x w, posz w -> 2 <= x -> x <= zb h + 2 ->
  (Z.to_nat (zb h + 1 - x) <= n)%nat ->
  exists J x', posz J /\ zb h + 1 <= x' <= zb h + 2 /\ Z.odd x' = Z.odd x /\
  zcfg G h x w -[ tm ]->* zcfg G h x' (w ++ J).
Proof.
  intro Hh. induction n as [|n IH]; intros x w Hw Hx Hx2 Hn.
  - exists (@nil Z), x. rewrite app_nil_r. repeat split; try lia; [apply posz_nil|apply evstep_refl].
  - destruct (Z_le_gt_dec x (zb h)) as [L|L].
    + pose proof (sumz_pos w Hw) as SP. pose proof (zb_3 h Hh) as B.
      pose proof (zb_nonneg (h - 1)) as B1.
      pose proof (Z_D tm G RL h x w Hh Hw Hx L) as S. cbv zeta in S.
      set (w1 := 3 * sumz w + zb h + x - 3) in *.
      set (w2 := w1 + sumz w + x + zb (h - 1) + 2) in *.
      assert (P : posz [w1; w2]).
      { repeat apply posz_cons; try apply posz_nil; unfold w2, w1; lia. }
      destruct (IH (x + 2) (w ++ [w1; w2])) as (J & x' & PJ & R & O & T);
        [apply posz_app; assumption|lia|lia|lia|].
      exists ([w1; w2] ++ J), x'. split; [apply posz_app; assumption|]. split; [exact R|].
      split.
      { rewrite O, Z.odd_add. change (Z.odd 2) with false. apply xorb_false_r. }
      rewrite app_assoc. eapply evstep_trans; eassumption.
    + exists (@nil Z), x. rewrite app_nil_r. repeat split; try lia; [apply posz_nil|apply evstep_refl].
Qed.

Lemma climb h : 1 <= h -> forall n x w, posz w ->
  zpz (h - 1 + Z.of_nat n) - zpz (h - 1) + 1 <= x ->
  exists J, posz J /\
  zcfg G h x w -[ tm ]->*
  zcfg G (h + Z.of_nat n) (x - (zpz (h - 1 + Z.of_nat n) - zpz (h - 1))) (w ++ J).
Proof.
  intro Hh. induction n as [|n IH]; intros x w Hw Hx.
  - change (Z.of_nat 0) with 0 in *. rewrite !Z.add_0_r, Z.sub_diag, Z.sub_0_r.
    exists (@nil Z). split; [apply posz_nil|]. rewrite app_nil_r. apply evstep_refl.
  - set (k := h + Z.of_nat n).
    assert (E : h - 1 + Z.of_nat (S n) = k) by (unfold k; lia).
    assert (E' : h - 1 + Z.of_nat n = k - 1) by (unfold k; lia).
    rewrite E in *.
    assert (Hk : 1 <= k) by (unfold k; lia).
    pose proof (zpz_S (k - 1) ltac:(lia)) as S. replace (k - 1 + 1) with k in S by lia.
    pose proof (zb_nonneg k) as B.
    destruct (IH x w Hw) as (J & PJ & T); [rewrite E'; lia|].
    rewrite E' in T. fold k in T.
    set (y := x - (zpz (k - 1) - zpz (h - 1))) in *.
    assert (Y : zb k + 2 <= y) by (unfold y; lia).
    pose proof (sumz_pos (w ++ J) (posz_app _ _ Hw PJ)) as SP.
    exists (J ++ [sumz (w ++ J) + y - 1]).
    split; [apply posz_app; [exact PJ|apply posz_cons; [lia|apply posz_nil]]|].
    rewrite app_assoc. replace (h + Z.of_nat (Datatypes.S n)) with (k + 1) by (unfold k; lia).
    replace (x - (zpz k - zpz (h - 1))) with (y - zb k - 1) by (unfold y; lia).
    eapply evstep_trans; [exact T|].
    apply (Z_R tm G RL k y (w ++ J) Hk); [apply posz_app; assumption|exact Y].
Qed.

Lemma pop_step e a ws j : 21000 <= e -> posz ws -> 1 <= a -> (1 <= j <= 4)%nat ->
  a + 2 <= zpz (e + Z.of_nat j) - zpz e ->
  zpz (e + Z.of_nat j - 1) - zpz e < a + 1 ->
  Cur e false (a :: ws) ->
  let k := e + Z.of_nat j in
  let m := Z.odd (a + zpz k - zpz e) in
  Cur (k + Z.b2z m) m ws.
Proof.
  intros He Hw Ha Hj U Lo (J & PJ & R) k m.
  change ((a :: ws) ++ J) with (a :: (ws ++ J)) in R.
  assert (PW : posz (ws ++ J)) by (apply posz_app; assumption).
  pose proof (Z_Z tm G RL e a (ws ++ J) ltac:(lia) PW Ha) as S. cbv zeta in S.
  set (w1 := sumz (ws ++ J) + a + zb (e + 2)) in *.
  set (w2 := 2 * (sumz (ws ++ J) + a) + zb (e + 2) + zb e + 2) in *.
  pose proof (sumz_pos _ PW) as SP. pose proof (zb_nonneg (e + 2)). pose proof (zb_nonneg e).
  assert (P12 : posz [w1; w2]).
  { repeat apply posz_cons; try apply posz_nil; unfold w2, w1; lia. }
  set (n := (j - 1)%nat).
  assert (Ek : e + 1 - 1 + Z.of_nat n = k - 1) by (unfold n, k; lia).
  destruct (climb (e + 1) ltac:(lia) n (a + 2) ((ws ++ J) ++ [w1; w2])) as (J2 & PJ2 & T).
  { apply posz_app; assumption. }
  { rewrite Ek. replace (e + 1 - 1) with e by lia. unfold k in *. lia. }
  rewrite Ek in T. replace (e + 1 - 1) with e in T by lia.
  replace (e + 1 + Z.of_nat n) with k in T by (unfold n, k; lia).
  set (x := a + 2 - (zpz (k - 1) - zpz e)) in *.
  pose proof (zpz_S (k - 1) ltac:(unfold k; lia)) as Sk. replace (k - 1 + 1) with k in Sk by lia.
  assert (X : 2 <= x <= zb k + 1) by (unfold x, k in *; lia).
  assert (Hk : 2 <= k) by (unfold k; lia).
  destruct (D_star k Hk (Z.to_nat (zb k + 1 - x)) x (((ws ++ J) ++ [w1; w2]) ++ J2))
    as (J3 & x' & PJ3 & RX & O & T2);
    [repeat apply posz_app; assumption|lia|lia|lia|].
  set (JJ := J ++ [w1; w2] ++ J2 ++ J3).
  assert (PJJ : posz JJ) by (unfold JJ; repeat apply posz_app; assumption).
  assert (EW : (((ws ++ J) ++ [w1; w2]) ++ J2) ++ J3 = ws ++ JJ)
    by (unfold JJ; rewrite <- !app_assoc; reflexivity).
  rewrite EW in T2.
  assert (R2 : reached tm (zcfg G k x' (ws ++ JJ))).
  { eapply reached_step; [exact R|]. eapply evstep_trans; [exact S|].
    eapply evstep_trans; [exact T|exact T2]. }
  assert (M : m = negb (Bool.eqb (Z.odd x') (Z.odd (zb k + 1)))).
  { unfold m. rewrite O. unfold x.
    replace (a + 2 - (zpz (k - 1) - zpz e))
      with ((a + zpz k - zpz e) + (zb k + 1) + 2 * (1 - zpz k + zpz e)) by lia.
    rewrite Z.odd_add_mul_2, Z.odd_add.
    destruct (Z.odd (a + zpz k - zpz e)), (Z.odd (zb k + 1)); reflexivity. }
  assert (XX : x' = zb k + 1 /\ m = false \/ x' = zb k + 2 /\ m = true).
  { assert (O1 : Z.odd (zb k + 2) = negb (Z.odd (zb k + 1))).
    { replace (zb k + 2) with (Z.succ (zb k + 1)) by lia. rewrite Z.odd_succ, <- Z.negb_odd.
      reflexivity. }
    assert (XC : x' = zb k + 1 \/ x' = zb k + 2) by lia.
    destruct XC as [XC|XC]; [left|right]; (split; [exact XC|]); rewrite M, XC.
    - now rewrite eqb_reflx.
    - rewrite O1. destruct (Z.odd (zb k + 1)); reflexivity. }
  destruct XX as [[X1 M1]|[X1 M1]]; rewrite M1; cbn [Z.b2z].
  - rewrite Z.add_0_r. exists JJ. split; [exact PJJ|]. cbv iota. rewrite <- X1. exact R2.
  - assert (PW2 : posz (ws ++ JJ)) by (apply posz_app; assumption).
    pose proof (Z_R tm G RL k x' (ws ++ JJ) ltac:(lia) PW2 ltac:(lia)) as T3.
    replace (x' - zb k - 1) with 1 in T3 by lia.
    pose proof (sumz_pos _ PW2) as SP2.
    exists (JJ ++ [sumz (ws ++ JJ) + x' - 1]).
    split; [apply posz_app; [exact PJJ|apply posz_cons; [lia|apply posz_nil]]|].
    cbv iota. rewrite app_assoc. eapply reached_step; [exact R2|exact T3].
Qed.

Definition xpre (e a : Z) : Prop :=
  a + 2 <= zb e \/
  (zb e + 2 <= a /\ a < 2 * zb e) \/
  (2 * zb e + 3 <= a /\ a < zb e + zb (e + 1)) \/
  (zb (e + 2) + 1 <= a /\ a + 3 <= 2 * zb (e + 2)).

Lemma compare_step e a ws : 21000 <= e -> posz ws -> 1 <= a -> xpre e a ->
  Cur e true (a :: ws) ->
  (e mod 3 <> 0 -> Cur e false ((a + 1) :: ws)) /\
  (e mod 3 = 0 -> Cur (e + 1) true ((a + 1) :: ws)).
Proof.
  intros He Hw Ha X (J & PJ & R).
  change ((a :: ws) ++ J) with (a :: (ws ++ J)) in R.
  assert (PW : posz (ws ++ J)) by (apply posz_app; assumption).
  pose proof (sumz_pos _ PW) as SP. pose proof (zb_3 e ltac:(lia)) as B.
  pose proof (zb_nonneg (e - 1)) as B1. pose proof (zb_nonneg (e + 1)) as B2.
  assert (Y : exists x0 J1, posz J1 /\ (x0 = 2 \/ x0 = 4) /\
              zcfg G e 1 (a :: (ws ++ J)) -[ tm ]->* zcfg G e x0 ((a + 1) :: (ws ++ J) ++ J1)).
  { destruct X as [X|[X|[X|X]]].
    - pose proof (Z_X1 tm G RL e a (ws ++ J) ltac:(lia) PW Ha X) as S. cbv zeta in S.
      eexists 2, _. split; [|split; [now left|exact S]].
      repeat apply posz_cons; try apply posz_nil; lia.
    - pose proof (Z_X2 tm G RL e a (ws ++ J) ltac:(lia) PW (or_introl X)) as S. cbv zeta in S.
      eexists 2, _. split; [|split; [now left|exact S]].
      repeat apply posz_cons; try apply posz_nil; lia.
    - pose proof (Z_X2 tm G RL e a (ws ++ J) ltac:(lia) PW (or_intror X)) as S. cbv zeta in S.
      eexists 2, _. split; [|split; [now left|exact S]].
      repeat apply posz_cons; try apply posz_nil; lia.
    - destruct X as [X1 X2].
      pose proof (Z_X3 tm G RL e a (ws ++ J) ltac:(lia) PW X1 X2) as S. cbv zeta in S.
      assert (BB : zb e + 2 <= zb (e + 2)).
      { replace (e + 2) with (e + 1 + 1) by lia. rewrite (zb_SS (e + 1)) by lia.
        replace (e + 1 - 1) with e by lia. lia. }
      eexists 4, _. split; [|split; [now right|exact S]].
      repeat apply posz_cons; try apply posz_nil; lia. }
  destruct Y as (x0 & J1 & PJ1 & X0 & T).
  assert (Bx : x0 <= zb e + 2) by lia.
  assert (PV : posz ((a + 1) :: (ws ++ J) ++ J1)).
  { apply posz_cons; [lia|]. apply posz_app; assumption. }
  destruct (D_star e ltac:(lia) (Z.to_nat (zb e + 1 - x0)) x0 _ PV ltac:(lia) Bx ltac:(lia))
    as (J2 & x' & PJ2 & RX & O & T2).
  set (JJ := J ++ J1 ++ J2).
  assert (PJJ : posz JJ) by (unfold JJ; repeat apply posz_app; assumption).
  assert (EW : ((a + 1) :: (ws ++ J) ++ J1) ++ J2 = ((a + 1) :: ws) ++ JJ).
  { unfold JJ. cbn [app]. rewrite <- !app_assoc. reflexivity. }
  rewrite EW in T2.
  assert (R2 : reached tm (zcfg G e x' (((a + 1) :: ws) ++ JJ))).
  { eapply reached_step; [exact R|]. eapply evstep_trans; [exact T|exact T2]. }
  assert (O0 : Z.odd x' = false) by (rewrite O; destruct X0 as [-> | ->]; reflexivity).
  pose proof (zb_odd e ltac:(lia)) as ZO.
  split; intro M.
  - assert (Od : Z.odd (zb e) = true).
    { rewrite ZO. destruct (Z.eqb_spec (e mod 3) 0); [contradiction|reflexivity]. }
    assert (XE : x' = zb e + 1).
    { assert (x' = zb e + 1 \/ x' = zb e + 2) as [K|K] by lia; [exact K|].
      rewrite K, Z.odd_add, Od in O0. discriminate. }
    exists JJ. split; [exact PJJ|]. cbv iota. rewrite <- XE. exact R2.
  - assert (Od : Z.odd (zb e) = false).
    { rewrite ZO. destruct (Z.eqb_spec (e mod 3) 0); [reflexivity|contradiction]. }
    assert (XE : x' = zb e + 2).
    { assert (x' = zb e + 1 \/ x' = zb e + 2) as [K|K] by lia; [|exact K].
      rewrite K, Z.odd_add, Od in O0. discriminate. }
    assert (PW2 : posz (((a + 1) :: ws) ++ JJ)).
    { apply posz_app; [apply posz_cons; [lia|exact Hw]|exact PJJ]. }
    pose proof (Z_R tm G RL e x' _ ltac:(lia) PW2 ltac:(lia)) as T3.
    replace (x' - zb e - 1) with 1 in T3 by lia.
    pose proof (sumz_pos _ PW2) as SP2.
    exists (JJ ++ [sumz (((a + 1) :: ws) ++ JJ) + x' - 1]).
    split; [apply posz_app; [exact PJJ|apply posz_cons; [lia|apply posz_nil]]|].
    cbv iota. rewrite app_assoc. eapply reached_step; [exact R2|exact T3].
Qed.

Definition dlt (e : Z) (f : bool) := f && (e mod 3 =? 0).

End Read.
