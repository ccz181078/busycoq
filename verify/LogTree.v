From BusyCoq Require Import BigUint FibBig BigMul LogSer.
From Coq Require Import Reals Lra Lia ZArith Uint63 Bool List.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The series by binary splitting *)
(* m words of 54 bits, times 2^(54 e): lower bounds of a number, the relative error is counted in units u = 2^-(54
    (W-1)) *)
Notation num := (BigUint * Z)%type.
Section Num.
Variable (W W1 : int).
(* from the word i on *)
Fixpoint adv (m:BigUint) (i:int) := match m with BigUintNil => BigUintNil | BigUintCons _ r => if (i =? 0)%uint63 then
    m else
  adv r (i-1)%uint63 end.
Definition big m := negb (is0 (adv m W1)).
Fixpoint lock (p m:BigUint) (e:Z) : num := match p, m with BigUintCons _ p, BigUintCons _ m => lock p m (Z.succ e) |
    _, _ =>
  (m,e) end.
Definition rnd (f:num) : num := let (m,e) := f in match adv m W with BigUintNil => f | p => let (m',e') := lock p m e in
  if big m' then (m',e') else f end.
Definition nm (f g:num) := rnd (mulb (fst f) (fst g), snd f + snd g).
Definition na (f g:num) := let '(f,g) := if snd g <=? snd f then (f,g) else (g,f) in let d := Z.to_nat (snd f - snd g)
    in
  if big (fst f) then (BigUint.add (fst f) (shrw d (fst g)), snd f) else (BigUint.add (shlw d (fst f)) (fst g), snd g).

Definition bw e := IZR (2^(54*e)).
Lemma bw_add e f : 0 <= e -> 0 <= f -> bw (e+f) = (bw e * bw f)%R.
Proof. intros. unfold bw. rewrite <-mult_IZR, <-Z.pow_add_r by lia. do 2 f_equal. lia. Qed.
Lemma bw_pos e : 0 <= e -> (1 <= bw e)%R.
Proof. intro. unfold bw. apply IZR_le. pose proof (Z.pow_pos_nonneg 2 (54*e)). lia. Qed.
Let u := (/ bw (to_Z W1))%R.
Lemma u_pos : (0 < u)%R.
Proof. unfold u. apply Rinv_0_lt_compat. pose proof (bw_pos (to_Z W1) (proj1 (to_Z_bounded W1))). lra. Qed.
Definition vl (f:num) := (IZR (toZ (fst f)) * bw (snd f))%R.
Definition Is k (f:num) x := 0 <= snd f /\ (vl f <= x <= vl f * (1+u)^k)%R.
Lemma vl_pos f : 0 <= snd f -> (0 <= vl f)%R.
Proof. intro H. apply Rmult_le_pos; [apply IZR_le, toZ_ge0|]. pose proof (bw_pos _ H). lra. Qed.
Lemma Is_mono k k' f x : (k <= k')%nat -> Is k f x -> Is k' f x.
Proof.
  intros H (E & A & B). split; [exact E|]. split; [exact A|]. eapply Rle_trans; [exact B|]. apply Rmult_le_compat_l;
    [now apply vl_pos|]. apply Rle_pow; [pose proof u_pos; lra|exact H].
Qed.
Lemma adv_ok : forall m i, 2^(54 * to_Z i) * toZ (adv m i) <= toZ m.
Proof.
  induction m as [|x m IH]; intro i; cbn [adv]; [cbn; lia|]. destruct (i =? 0)%uint63 eqn:N.
  - apply eqb_correct in N. subst i. change (to_Z 0) with 0. rewrite Z.mul_1_l. reflexivity.
  - assert (E : to_Z i = to_Z (i-1)%uint63 + 1) by (rewrite Uint63.sub_spec; change (to_Z 1) with 1;
      pose proof (to_Z_bounded i); assert (to_Z i <> 0) by (intro K; apply eqb_false_spec in N; apply N, to_Z_inj;
          exact K); rewrite Z.mod_small; lia).
    specialize (IH (i-1)%uint63). rewrite E. pose proof (to_Z_bounded (i-1)%uint63).
    replace (54 * (to_Z (i-1)%uint63 + 1)) with (54 * to_Z (i-1)%uint63 + 54) by lia. rewrite Z.pow_add_r by lia.
    cbn [toZ]. pose proof (to_Z_bounded (x land mask)%uint63). nia.
Qed.
Lemma big_ok m : big m = true -> 2^(54 * to_Z W1) <= toZ m.
Proof.
  unfold big. intro H. apply negb_true_iff in H. destruct (is0_spec (adv m W1)) as [|N]; [discriminate|].
  pose proof (adv_ok m W1). pose proof (toZ_ge0 (adv m W1)). pose proof (to_Z_bounded W1).
  pose proof (Z.pow_pos_nonneg 2 (54*to_Z W1)). nia.
Qed.
Lemma big_u m e : 0 <= e -> big m = true -> (bw e <= u * vl (m,e))%R.
Proof.
  intros He H. apply big_ok in H. apply IZR_le in H. fold (bw (to_Z W1)) in H. unfold vl, u. cbn [fst snd].
  pose proof (bw_pos e He). pose proof (bw_pos (to_Z W1) (proj1 (to_Z_bounded W1))) as P.
  apply Rmult_le_reg_l with (r := bw (to_Z W1)); [lra|]. rewrite <-!Rmult_assoc, Rinv_r, Rmult_1_l by lra. nra.
Qed.
Lemma lock_ok : forall p m e, 0 <= e -> let (m',e') := lock p m e in e <= e' /\ toZ m' * 2^(54*(e'-e)) <= toZ m <
  (toZ m' + 1) * 2^(54*(e'-e)).
Proof.
  induction p as [|x p IH]; intros m e He; [cbn [lock]|destruct m as [|y m]; cbn [lock]].
  1,2: rewrite Z.sub_diag; change (2^(54*0)) with 1; lia.
  specialize (IH m (Z.succ e) ltac:(lia)). destruct (lock p m (Z.succ e)) as [m' e']. destruct IH as (A & B & C).
  split; [lia|]. replace (54*(e'-e)) with (54*(e'-Z.succ e)+54) by lia. rewrite Z.pow_add_r by lia. cbn [toZ].
  pose proof (mask_spec y). pose proof (Z.mod_pos_bound (to_Z y) (2^54) ltac:(lia)). rewrite <-H in *. nia.
Qed.
Lemma rnd_ok k f x : Is k f x -> Is (S k) (rnd f) x.
Proof.
  intro H. assert (D : Is (S k) f x) by (eapply Is_mono; [|exact H]; lia). destruct f as [m e]. unfold rnd.
  destruct (adv m W) as [|y p]; [exact D|]. destruct H as (He & A & B). cbn [snd] in He.
  pose proof (lock_ok (BigUintCons y p) m e He) as L. destruct (lock _ m e) as [m' e']. destruct (big m') eqn:G;
      [|exact D].
  destruct L as (E & L1 & L2). apply (big_u m' e') in G; [|lia]. split; [cbn; lia|].
  assert (E' : bw e' = (IZR (2^(54*(e'-e))) * bw e)%R) by (change (bw e' = bw (e'-e) * bw e)%R; rewrite <-bw_add by lia;
    f_equal; lia).
  apply IZR_le in L1. apply IZR_lt in L2. rewrite mult_IZR in L1. rewrite mult_IZR, plus_IZR in L2.
  pose proof (bw_pos e He) as P. unfold vl in *. cbn [fst snd] in *. pose proof u_pos as U.
  assert (V1 : (IZR (toZ m') * bw e' <= IZR (toZ m) * bw e)%R) by (rewrite E'; nra).
  assert (V2 : (IZR (toZ m) * bw e <= IZR (toZ m') * bw e' * (1+u))%R) by (rewrite E' in *; nra).
  split; [lra|]. eapply Rle_trans; [exact B|]. cbn [pow]. rewrite <-Rmult_assoc. apply Rmult_le_compat_r; [apply
      pow_le; lra|
    exact V2].
Qed.
Lemma Is_pos k f x : Is k f x -> (0 <= x)%R.
Proof. intros (E & A & _). pose proof (vl_pos f E). lra. Qed.
Lemma nm_ok j k f g x y : Is j f x -> Is k g y -> Is (S (j+k)) (nm f g) (x*y).
Proof.
  intros H H'. pose proof (Is_pos _ _ _ H). pose proof (Is_pos _ _ _ H'). apply rnd_ok. destruct H as (E & A & B), H'
      as (E'
    & A' & B'). pose proof (vl_pos f E). pose proof (vl_pos g E'). split; [cbn; lia|].
  replace (vl (mulb (fst f) (fst g), snd f + snd g)) with (vl f * vl g)%R by (unfold vl; cbn [fst snd]; rewrite
      mulb_ok, mult_IZR,
    bw_add by assumption; ring).
  rewrite pow_add. split; [now apply Rmult_le_compat|]. replace (vl f * vl g * ((1+u)^j * (1+u)^k))%R with
    (vl f * (1+u)^j * (vl g * (1+u)^k))%R by ring. now apply Rmult_le_compat.
Qed.
Lemma na_ok k f g x y : Is k f x -> Is k g y -> Is (S k) (na f g) (x+y).
Proof.
  intros H H'. assert (G : exists f' g' x' y', (if snd g <=? snd f then (f,g) else (g,f)) = (f',g') /\ (x + y = x' +
      y')%R /\
    Is k f' x' /\ Is k g' y' /\ snd g' <= snd f').
  { destruct (Z.leb_spec (snd g) (snd f)); [exists f, g, x, y|exists g, f, y, x]; repeat split; try (lia || lra);
      assumption ||
      apply H || apply H'. }
  unfold na. destruct G as (f' & g' & x' & y' & -> & -> & (E & A & B) & (E' & A' & B') & L).
  clear H H' f g x y. rename f' into f, g' into g, x' into x, y' into y.
  destruct f as [m e], g as [m' e']. cbn [fst snd] in *. pose proof u_pos as U. pose proof (pow_R1_Rle (1+u) k
      ltac:(lra)) as K.
  assert (T : forall v, (x + y <= v * (1+u)^k)%R -> (0 <= v)%R -> (x + y <= v * (1+u)^S k)%R).
  { intros v H1 H2. eapply Rle_trans; [exact H1|]. apply Rmult_le_compat_l; [exact H2|]. apply Rle_pow; [lra|lia]. }
  assert (Q : wz (Z.to_nat (e-e')) = 54*(e-e')) by (unfold wz; lia).
  assert (E2 : bw e = (IZR (2^(54*(e-e'))) * bw e')%R) by (change (bw e = bw (e-e') * bw e')%R; rewrite <-bw_add by lia;
    f_equal; lia).
  pose proof (bw_pos e' E') as P'. pose proof (bw_pos e E) as P. pose proof (toZ_ge0 m) as M. pose proof (toZ_ge0 m')
      as M'.
  apply IZR_le in M. apply IZR_le in M'. destruct (big m) eqn:G.
  - apply (big_u m e E) in G. split; [exact E|]. unfold vl in *. cbn [fst snd] in *.
    rewrite BigUint.add_spec, shrw_ok, Q, plus_IZR. set (d := 2^(54*(e-e'))) in *.
    assert (D : 0 < d) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.mul_div_le (toZ m') d D) as L1. pose proof (Z.mul_succ_div_gt (toZ m') d D) as L2.
    pose proof (Z.div_pos (toZ m') d (toZ_ge0 m') D) as L3. set (r := toZ m' / d) in *. clearbody r. apply IZR_le in
        L1, L3.
    apply IZR_lt in L2. rewrite mult_IZR in L1. rewrite mult_IZR, succ_IZR in L2. clearbody d. split; [rewrite E2 in
        *; nra|].
    cbn [pow]. set (v := ((1+u)^k)%R) in *. clearbody v.
    assert (S1 : (IZR (toZ m') * bw e' <= IZR r * bw e + bw e)%R) by (rewrite E2; nra).
    apply Rle_trans with ((IZR (toZ m) * bw e + (IZR r * bw e + bw e)) * v)%R; [rewrite Rmult_plus_distr_r; apply
        Rplus_le_compat;
      [exact B|eapply Rle_trans; [exact B'|apply Rmult_le_compat_r; lra]]|].
    rewrite <-Rmult_assoc. apply Rmult_le_compat_r; [lra|].
    assert (0 <= IZR r * bw e * u)%R by (repeat apply Rmult_le_pos; lra). lra.
  - split; [exact E'|]. unfold vl in *. cbn [fst snd] in *. rewrite BigUint.add_spec, shlw_ok, Q, plus_IZR, mult_IZR.
    rewrite E2 in *. set (d := IZR (2^(54*(e-e')))) in *. split; [lra|]. apply T; [lra|]. clear T.
    assert (0 <= d)%R by (apply IZR_le, Z.pow_nonneg; lia). apply Rmult_le_pos; [|lra]. apply Rplus_le_le_0_compat;
        [now apply
      Rmult_le_pos|exact M'].
Qed.
End Num.

(** ** The tree *)
(* a constant below 2^54 in two halves *)
Definition cval (o:int*int) := to_Z (fst o) * 2^27 + to_Z (snd o).
Definition pok (o:int*int) := (fst o <? 134217728)%uint63 && (snd o <? 134217728)%uint63.
Definition mp x (o:int*int) := mla x (fst o) (snd o) 0%uint63.
Definition cz (x:Z) := let o := Uint63.of_Z x in ((o >> hwB')%uint63, (o land hmask)%uint63).
Lemma mp_ok x o : pok o = true -> toZ (mp x o) = toZ x * cval o.
Proof.
  intro H. apply andb_true_iff in H. destruct H as [A B]. apply Uint63.ltb_spec in A, B. change (to_Z 134217728) with
      (2^27) in *.
  unfold mp, cval. rewrite mla_ok by (assumption || reflexivity). change (to_Z 0) with 0. ring.
Qed.
Lemma cz_ok x : 0 <= x < 2^54 -> pok (cz x) = true /\ cval (cz x) = x.
Proof.
  intro H. unfold cz, pok, cval. cbn [fst snd]. assert (E : to_Z (Uint63.of_Z x) = x) by (rewrite of_Z_spec; apply
      Z.mod_small;
    change wB with (2^63); lia).
  set (o := Uint63.of_Z x) in *. assert (A : to_Z (o >> hwB')%uint63 = x / 2^27) by (rewrite lsr_Z, E; reflexivity).
  assert (B : to_Z (o land hmask)%uint63 = x mod 2^27) by (rewrite hmask_spec, E; reflexivity).
  pose proof (Z.mod_pos_bound x (2^27) ltac:(lia)). pose proof (Z.div_mod x (2^27) ltac:(lia)).
  split; [|rewrite A, B; lia]. apply andb_true_iff. split; apply Uint63.ltb_spec; change (to_Z 134217728) with (2^27);
    rewrite ?A, ?B; [apply Z.div_lt_upper_bound; lia|lia].
Qed.
Section Tree.
Variables (W W1 : int) (p q : int*int) (c : nat).
Notation nm := (nm W W1).
Notation na := (na W1).
Fixpoint leaf n a := match n with O => (BigUintCons 1 BigUintNil, BigUintCons 1 BigUintNil, BigUintNil) | S n =>
  let '(b,d,t) := leaf n (Z.succ a) in let o := cz (2*a+1) in
  (mp b o, mp (mp d o) q, mp (BigUint.add d (mp t o)) p) end.
Definition join (P Q:num) (x y:num*num) : num*num := let (b1,t1) := x in let (b2,t2) := y in
  (nm b1 b2, na (nm t1 (nm b2 Q)) (nm (nm b1 P) t2)).
Fixpoint node (l:list (num*num*Z)) a : num*num := match l with
  | [] => let '(b,d,t) := leaf c a in ((b,0),(t,0))
  | (P,Q,o)::l => join P Q (node l a) (node l (a+o)) end.
Fixpoint pows n x o := match n with O => x | S n => mp (pows n x o) o end.
Fixpoint lev h := match h with
  | O => ([], (pows c (BigUintCons 1 BigUintNil) p, 0), (pows c (BigUintCons 1 BigUintNil) q, 0), Z.of_nat c)
  | S h => let '(l,P,Q,o) := lev h in ((P,Q,o)::l, nm P P, nm Q Q, 2*o) end.
Hypothesis (Hp : pok p = true) (Hq : pok q = true) (Q0 : 0 < cval q).
Notation p' := (IZR (cval p)).
Notation q' := (IZR (cval q)).
Notation z := (p'/q')%R.
Notation Is := (Is W1).
Fixpoint bt a n : R := match n with O => 1%R | S n => (od a * bt (Z.succ a) n)%R end.
Definition tsum a n := (sm z a n * (bt a n * q'^n))%R.
Lemma bt_app m : forall n a, bt a (n+m) = (bt a n * bt (a + Z.of_nat n)%Z m)%R.
Proof.
  induction n as [|n IH]; intro a; cbn [bt Nat.add]; [rewrite Z.add_0_r; ring|]. rewrite IH.
  replace (Z.succ a + Z.of_nat n) with (a + Z.of_nat (S n)) by lia. ring.
Qed.
Lemma q_nz : q' <> 0%R. Proof. apply not_0_IZR. lia. Qed.
Lemma od_nz a : od a <> 0%R. Proof. apply not_0_IZR. lia. Qed.
Lemma tsum_app a n : tsum a (n+n) = (tsum a n * (bt (a + Z.of_nat n)%Z n * q'^n) + bt a n * p'^n * tsum (a + Z.of_nat
    n)%Z n)%R.
Proof.
  unfold tsum. rewrite sm_app, bt_app, pow_add. unfold Rdiv at 2. rewrite Rpow_mult_distr, pow_inv by exact q_nz. field.
  apply pow_nonzero, q_nz.
Qed.
Lemma one_v : toZ (BigUintCons 1 BigUintNil) = 1. Proof. reflexivity. Qed.
Lemma leaf_ok : forall n a, 0 <= a -> a + Z.of_nat n <= 2^50 -> let '(b,d,t) := leaf n a in IZR (toZ b) = bt a n /\
  IZR (toZ d) = (bt a n * q'^n)%R /\ IZR (toZ t) = tsum a n.
Proof.
  induction n as [|n IH]; intros a A B; [cbn [leaf bt pow]; rewrite one_v; unfold tsum; cbn; repeat split; ring|]. cbn
      [leaf].
  specialize (IH (Z.succ a) ltac:(lia) ltac:(lia)). destruct (leaf n (Z.succ a)) as [ [b d] t]. destruct IH as (E1 &
      E2 & E3).
  destruct (cz_ok (2*a+1) ltac:(lia)) as [O1 O2]. unfold tsum in *. cbn [bt sm pow]. change (a+1) with (Z.succ a) in *.
  rewrite !mp_ok, BigUint.add_spec, !mp_ok, !mult_IZR, plus_IZR, mult_IZR, O2 by assumption. rewrite E1, E2, E3.
  fold (od a). pose proof (od_nz a). pose proof q_nz. repeat split; [ring|ring|]. field. split; assumption.
Qed.
Lemma pows_ok o x : pok o = true -> forall n, IZR (toZ (pows n x o)) = (IZR (toZ x) * IZR (cval o)^n)%R.
Proof. intros H. induction n as [|n IH]; cbn [pows pow]; [ring|]. rewrite mp_ok, mult_IZR, IH by exact H. ring. Qed.
Fixpoint Kf h : nat := match h with O => O | S h => (4 * Kf h + 3)%nat end.
Lemma Is_ex m x : IZR (toZ m) = x -> Is 0 (m,0) x.
Proof. intros <-. split; [cbn; lia|]. unfold vl, bw. cbn [fst snd pow]. change (2^(54*0)) with 1. lra. Qed.
(* c 2^h terms from a on; the powers for that many terms *)
Definition Nd h a (x:num*num) := Is (Kf h) (fst x) (bt a (c*2^h)) /\ Is (Kf h) (snd x) (tsum a (c*2^h)).
Definition Pw h (P Q:num) := Is (Kf h) P (p'^(c*2^h)) /\ Is (Kf h) Q (q'^(c*2^h)).
Lemma two_n h : (c * 2^S h)%nat = (c*2^h + c*2^h)%nat. Proof. cbn [Nat.pow]. lia. Qed.
Lemma Pw_S h P Q : Pw h P Q -> Pw (S h) (nm P P) (nm Q Q).
Proof. intros [A B]. unfold Pw. rewrite two_n, !pow_add. split; (eapply Is_mono; [|apply nm_ok; eassumption]); cbn
    [Kf]; lia. Qed.
Lemma join_ok h a P Q x y : Pw h P Q -> Nd h a x -> Nd h (a + Z.of_nat (c*2^h)) y -> Nd (S h) a (join P Q x y).
Proof.
  intros [IP IQ] [B1 T1] [B2 T2]. destruct x as [b1 t1], y as [b2 t2]. cbn [fst snd] in *. unfold Nd, join. cbn [fst
      snd].
  rewrite two_n, tsum_app, bt_app. cbn [Kf]. set (n := (c*2^h)%nat) in *. clearbody n.
  split; [eapply Is_mono; [|apply nm_ok; eassumption]; lia|]. eapply Is_mono; [|apply na_ok with (k := (3 * Kf h +
      2)%nat)]; [lia|..].
  - eapply Is_mono; [|apply nm_ok; [exact T1|apply nm_ok; eassumption] ]; lia.
  - eapply Is_mono; [|apply nm_ok; [apply nm_ok; eassumption|exact T2] ]; lia.
Qed.
Lemma lev_ok h : let '(l,P,Q,o) := lev h in o = Z.of_nat (c*2^h) /\ Pw h P Q /\
  forall a, 0 <= a -> a + Z.of_nat (c*2^h) <= 2^50 -> Nd h a (node l a).
Proof.
  induction h as [|h IH].
  - cbn [lev]. unfold Nd, Pw. cbn [Nat.pow Kf]. rewrite Nat.mul_1_r. split; [reflexivity|]. split; [split|].
    1,2: apply Is_ex; rewrite pows_ok, one_v by assumption; ring.
    intros a A B. cbn [node]. pose proof (leaf_ok c a A B) as L. destruct (leaf c a) as [ [b d] t]. cbn [fst snd].
    destruct L as (L1 & _ & L3). split; now apply Is_ex.
  - cbn [lev]. destruct (lev h) as [ [ [l P] Q] o]. destruct IH as (Eo & I1 & IH). split; [rewrite two_n; lia|].
      split; [now apply Pw_S|].
    rewrite two_n. intros a A B. cbn [node]. rewrite Eo. apply join_ok; [exact I1|apply IH; lia..].
Qed.
End Tree.
