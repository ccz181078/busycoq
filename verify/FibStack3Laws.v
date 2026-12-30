(** * Laws of the blocks nobody knows: what the counter does with the blocks at the front, whatever stands behind them
    *)
From BusyCoq Require Import FibStack3 FibStack3Hard.
Require Import Lia Arith ZArith ZifyNat List Bool.
Import ListNotations.
Ltac Zify.zify_post_hook ::= Z.to_euclidean_division_equations.
Local Open Scope nat_scope.

(* nat literals above 5000 are abstract for lia, so the large constants are products *)
Notation K7 := (1000*1000*10).
Notation K4 := (100*100).

Lemma Rounds_trans s t u : Rounds s t -> Rounds t u -> Rounds s u.
Proof. induction 1; [easy|]. intro. eapply rs_step; eauto. Qed.
Lemma Rounds_one s t : Round s t -> Rounds s t.
Proof. intro. eapply rs_step; [eassumption|apply rs_refl]. Qed.
Lemma Rounds_next s t : Next s t -> Rounds s t.
Proof. intro. apply Rounds_one, r_next. assumption. Qed.
Lemma Rounds_hard s t : Hard s t -> Rounds s t.
Proof. intro. apply Rounds_one, r_hard. assumption. Qed.

(** ** Rounds that eat known blocks *)

(* the total N right after an up *)
Definition Tied m x St N := N + 1 = St + x /\ (St + x + v m + v (S m)) mod 2 = 1.
(* the blocks St have e doublings of a number between lo and hi, with V to spare *)
Definition Sz V lo hi e St := 2^e * lo + V <= St /\ St + V <= 2^e * hi.
(* how large the numbers in front are *)
Definition Wt m x l := x + v (S m) + sum l + length l + 1.
(* the last block is half of the total *)
Definition Half b St := 999 * St <= 2000 * b /\ 2000 * b <= 1001 * St.
(* b is p/q times a, up to one percent *)
Definition Near p q a b := 99 * (p * a) <= 100 * (q * b) /\ 100 * (q * b) <= 101 * (p * a).
(* the ratios of neighbours in the queue *)
Definition Rat a b := Near 2 1 a b \/ Near 6 1 a b \/ Near 4 3 a b \/ Near 14 1 a b \/ Near 8 7 a b \/ Near 4 1 a b.
(* which ratio may follow which: 0 after a ratio 2, 4/3 or 8/7, 1 after 6 or 4, 2 after 14 *)
Definition Tg t a b t' :=
  (t = 0 /\ Near 2 1 a b /\ t' = 0) \/ (t = 0 /\ Near 6 1 a b /\ t' = 1) \/ (t = 1 /\ Near 4 3 a b /\ t' = 0) \/
  (t = 0 /\ Near 14 1 a b /\ t' = 2) \/ (t = 2 /\ Near 8 7 a b /\ t' = 0) \/ (t = 1 /\ Near 4 1 a b /\ t' = 1).

Lemma Tg_rat t a b t' : Tg t a b t' -> Rat a b.
Proof. unfold Tg, Rat. tauto. Qed.

(* the blocks w behind b, the last one half of the total; the blocks after a ratio 14 have the property Pr *)
Fixpoint Ch (Pr : nat -> Prop) t b w St : Prop := match w with
  | [] => t = 0 /\ Half b St
  | c :: w => exists t', Tg t b c t' /\ (t' = 2 -> Pr c) /\ Ch Pr t' c w St end.

Lemma Ch_trans Pr St St' w' : (forall b, Half b St -> Ch Pr 0 b w' St') ->
  forall w t b, Ch Pr t b w St -> Ch Pr t b (w ++ w') St'.
Proof.
  intros Hw w. induction w as [|c w IH]; intros t b H; cbn [Ch app] in *.
  - destruct H as [-> Hb]. apply Hw, Hb.
  - destruct H as (t' & H1 & H2 & H3). exists t'. auto.
Qed.
Lemma Ch_mono (Pr Q : nat -> Prop) St : (forall c, Pr c -> Q c) -> forall w t b, Ch Pr t b w St -> Ch Q t b w St.
Proof.
  intros HQ w. induction w as [|c w IH]; intros t b H; cbn [Ch] in *; [exact H|].
  destruct H as (t' & H1 & H2 & H3). exists t'. auto.
Qed.

(* the blocks grow by a factor of at most 4, from A on *)
Fixpoint Gw A w : Prop := match w with [] => True | c :: w => c <= A /\ Gw (4*A) w end.
Lemma Gw_mono w A B : A <= B -> Gw A w -> Gw B w.
Proof.
  revert A B. induction w as [|c w IH]; cbn [Gw]; [auto|].
  intros A B H [H1 H2]. split; [lia|]. apply (IH (4*A)); [lia|assumption].
Qed.
Lemma Gw_trans w' w A : Gw A w -> Gw (4^length w * A) w' -> Gw A (w ++ w').
Proof.
  revert A. induction w as [|c w IH]; intros A H K; cbn [app length Gw] in *.
  - rewrite Nat.pow_0_r, Nat.mul_1_l in K. exact K.
  - destruct H as [H1 H2]. split; [exact H1|]. apply IH; [exact H2|].
    rewrite Nat.pow_succ_r' in K. replace (4 ^ length w * (4 * A)) with (4 * 4 ^ length w * A) by ring. exact K.
Qed.
Lemma Gw_of_le w A : (forall c, In c w -> c <= A) -> Gw A w.
Proof.
  revert A. induction w as [|c w IH]; intros A H; cbn [Gw]; [exact I|].
  split; [apply H; left; reflexivity|]. apply IH. intros d Hd. specialize (H d (or_intror Hd)). lia.
Qed.
Lemma Rat_le a b : Rat a b -> a <= b.
Proof. unfold Rat, Near. lia. Qed.
(* a chain only grows *)
Lemma Ch_le Pr St w : forall t b, Ch Pr t b w St -> b <= St /\ forall c, In c w -> c <= St.
Proof.
  induction w as [|c w IH]; intros t b H; cbn [Ch] in H.
  - destruct H as [_ H]. unfold Half in H. split; [lia|intros c Hc; destruct Hc].
  - destruct H as (t' & H0 & _ & H). destruct (IH _ _ H) as [H1 H2]. apply Tg_rat, Rat_le in H0.
    split; [lia|]. intros d [<-|Hd]; auto.
Qed.

(* c is k St, up to d *)
Definition Ab d St k c := k * St <= c + d /\ c <= k * St + d.

(* what n pushes with e doublings do to the numbers in front *)
Record Law m x l m' x' l' n e : Prop := {
  l_count : n + (x + v (S m) + sum l + length l) = x' + v (S m') + sum l' + length l';
  l_par : (n + m + length l) mod 2 = (m' + length l') mod 2;
  l_dbl : 2*e + m' + length l = 3*n + m + length l' }.

(* c is 7 times a total that had doubled u times, u in the list *)
Definition Ev lo hi e0 us c := exists u, In u us /\ 7 * 2^(e0+u) * lo <= c /\ c <= 7 * 2^(e0+u) * hi.

(* what the pushes w do to the total St; us are the doublings before the blocks of 7 times the total *)
Record Push st st' e us St w St' : Prop := {
  p_size : forall V lo hi e0, 1000 * st' <= V -> Sz V lo hi e0 St -> Sz V lo hi (e0 + e) St';
  p_big : exists f, 1 <= f /\ (w = [] \/ 2 <= f) /\ st' <= f * st /\ (K7 * st <= St -> f * St <= St');
  p_ch : K7 * st <= St -> forall V lo hi e0, 1000 * st' <= V -> Sz V lo hi e0 St ->
    forall b, Half b St -> Ch (Ev lo hi e0 us) 0 b w St';
  p_grow : 1 <= st -> K7 * st <= St -> St' <= 4^length w * St /\ Gw (1024 * St) w }.

(* the same with e and us known *)
Definition GoU e us m x l m' x' l' :=
  exists n, Law m x l m' x' l' n e /\ forall z N, exists w N', length w = n /\
    Rounds [[m, x, l ++ z, N]] [[m', x', l' ++ (z ++ w), N']] /\ (Tied m x (sum (l ++ z)) N ->
      Tied m' x' (sum (l' ++ (z ++ w))) N' /\ Push (Wt m x l) (Wt m' x' l') e us (sum (l ++ z)) w (sum (l' ++ (z ++
          w)))).

(* u = false: no block of 7 times the total is pushed *)
Definition Go (u : bool) m x l m' x' l' := exists e us, (u = false -> us = []) /\ GoU e us m x l m' x' l'.

Lemma GoU_go e m x m' x' l l' u : GoU e [] m x l m' x' l' -> Go u m x l m' x' l'.
Proof. intro H. exists e, []. split; [reflexivity|exact H]. Qed.
Lemma GoU_refl m x l : GoU 0 [] m x l m x l.
Proof.
  exists 0. split; [constructor; lia|]. intros z N. exists [], N. rewrite app_nil_r.
  split; [reflexivity|]. split; [apply rs_refl|]. intro Ht. split; [exact Ht|]. constructor.
  - intros. rewrite Nat.add_0_r. assumption.
  - exists 1. split; [lia|]. split; [left; reflexivity|]. lia.
  - intros _ V lo hi e0 _ _ b Hb. cbn [Ch]. split; [reflexivity|exact Hb].
  - intros. cbn [length]. rewrite Nat.pow_0_r. split; [lia|exact I].
Qed.
Lemma Go_refl u m x l : Go u m x l m x l.
Proof. apply (GoU_go 0), GoU_refl. Qed.

(* what is small stays small *)
Lemma Push_small a b e St St' us w : Push a b e us St w St' -> forall K, K7 <= K -> K * a <= St -> K * b <= St'.
Proof.
  intros Hp K HK Hs. destruct (p_big _ _ _ _ _ _ _ Hp) as (f & H1 & _ & H2 & H3).
  assert (K7 * a <= St) by (eapply Nat.le_trans; [apply Nat.mul_le_mono_r; exact HK|exact Hs]).
  transitivity (K * (f * a)); [apply Nat.mul_le_mono_l; exact H2|].
  transitivity (f * St); [|apply H3; assumption].
  rewrite Nat.mul_assoc, (Nat.mul_comm K f), <-Nat.mul_assoc. apply Nat.mul_le_mono_l. exact Hs.
Qed.
Lemma Push_trans a b c e e' St St' St'' us us' w w' : Push a b e us St w St' -> Push b c e' us' St' w' St'' ->
  b <= c -> 1 <= b -> Push a c (e+e') (us ++ map (Nat.add e) us') St (w ++ w') St''.
Proof.
  intros h k h3 h4. constructor.
  - intros V lo hi e0 hV hs. rewrite Nat.add_assoc. apply (p_size _ _ _ _ _ _ _ k); [exact hV|].
    apply (p_size _ _ _ _ _ _ _ h); [lia|exact hs].
  - destruct (p_big _ _ _ _ _ _ _ h) as (f & f1 & f0 & f2 & f3).
    destruct (p_big _ _ _ _ _ _ _ k) as (g & g1 & g0 & g2 & g3).
    exists (g * f). split; [nia|]. split.
    + destruct f0 as [f0|f0]; [|right; nia]. destruct g0 as [g0|g0]; [|right; nia]. left. subst. reflexivity.
    + split; [nia|]. intro hs. specialize (f3 hs).
      assert (K7 * b <= St') by (apply (Push_small _ _ _ _ _ _ _ h); [lia|exact hs]).
      specialize (g3 H). nia.
  - intros hs V lo hi e0 hV hz b0 hb.
    assert (hb' : K7 * b <= St') by (apply (Push_small _ _ _ _ _ _ _ h); [lia|exact hs]).
    apply Ch_trans with (St := St').
    + intros b' Hb'. eapply Ch_mono; [|apply (p_ch _ _ _ _ _ _ _ k hb' V lo hi (e0+e)); [exact hV|idtac|exact Hb'] ].
      * intros cc (u & hu & u1 & u2). exists (e+u). rewrite Nat.add_assoc.
        split; [apply in_or_app; right; apply in_map; exact hu|auto].
      * apply (p_size _ _ _ _ _ _ _ h); [lia|exact hz].
    + eapply Ch_mono; [|apply (p_ch _ _ _ _ _ _ _ h hs V lo hi e0); [lia|exact hz|exact hb] ].
      intros cc (u & hu & u1). exists u. split; [apply in_or_app; left; exact hu|exact u1].
  - intros ha hs. destruct (p_grow _ _ _ _ _ _ _ h ha hs) as [p1 p2].
    assert (hb' : K7 * b <= St') by (apply (Push_small _ _ _ _ _ _ _ h); [lia|exact hs]).
    destruct (p_grow _ _ _ _ _ _ _ k h4 hb') as [q1 q2]. split.
    + rewrite length_app, Nat.pow_add_r. transitivity (4^length w' * St'); [exact q1|].
      rewrite (Nat.mul_comm (4^length w)), <-Nat.mul_assoc. apply Nat.mul_le_mono_l, p1.
    + apply Gw_trans; [exact p2|]. eapply Gw_mono; [|exact q2].
      transitivity (1024 * (4^length w * St)); [apply Nat.mul_le_mono_l, p1|lia].
Qed.
Lemma GoU_trans e e' m x m' x' m'' x'' us us' l l' l'' : GoU e us m x l m' x' l' -> GoU e' us' m' x' l' m'' x'' l'' ->
  GoU (e+e') (us ++ map (Nat.add e) us') m x l m'' x'' l''.
Proof.
  intros (n & [a1 a2 a3] & h) (n' & [b1 b2 b3] & k).
  exists (n+n'). split; [constructor; lia|]. intros z N.
  destruct (h z N) as (w & N' & c & r & s).
  destruct (k (z ++ w) N') as (w' & N'' & c' & r' & s').
  rewrite <-app_assoc in r', s'.
  exists (w ++ w'), N''. split; [rewrite length_app; lia|]. split; [eapply Rounds_trans; eassumption|].
  intro ht. destruct (s ht) as [t s1]. destruct (s' t) as [t' s1']. split; [exact t'|].
  apply Push_trans with (b := Wt m' x' l') (St' := sum (l' ++ z ++ w)); [exact s1|exact s1'|unfold Wt; lia|unfold Wt;
      lia].
Qed.
Ltac sums := unfold Tied, Wt, Half, Near, Ab in *; repeat rewrite ?list_sum_app, ?length_app, ?sum_cons,
    ?Nat.pow_succ_r', ?Nat.pow_0_r in *;
  cbn [list_sum fold_right length] in *.
Ltac pow_cmp := match goal with |- 2^_ <= _ => cbn; lia end.
(* blocks further behind do not matter *)
Lemma GoU_app e m x m' x' us l l' : GoU e us m x l m' x' l' -> forall y, GoU e us m x (l ++ y) m' x' (l' ++ y).
Proof.
  intros (n & [a1 a2 a3] & h) y. exists n. split; [constructor; rewrite ?list_sum_app, ?length_app; lia|].
  intros z N. destruct (h (y ++ z) N) as (w & N' & c & r & s).
  exists w, N'. rewrite <-!app_assoc in *. split; [exact c|]. split; [exact r|]. intro ht.
  destruct (s ht) as [t [s1 s2 s3 s4] ]. split; [exact t|].
  assert (g1 : Wt m x (l ++ y) = Wt m x l + sum y + length y) by (unfold Wt; rewrite list_sum_app, length_app; lia).
  assert (g2 : Wt m' x' (l' ++ y) = Wt m' x' l' + sum y + length y) by (unfold Wt; rewrite list_sum_app, length_app;
      lia).
  rewrite g1, g2. constructor.
  - intros V lo hi e0 hV. apply s1. lia.
  - destruct s2 as (f & f1 & f0 & f2 & f3). exists f. split; [exact f1|]. split; [exact f0|]. split; [nia|].
    intro hs. apply f3. lia.
  - intros hs V lo hi e0 hV. apply s3; lia.
  - intros h1 hs. apply s4; unfold Wt in *; lia.
Qed.
Lemma Go_trans u m x m' x' m'' x'' l l' l'' : Go u m x l m' x' l' -> Go u m' x' l' m'' x'' l'' -> Go u m x l m'' x''
    l''.
Proof.
  intros (e & us & h0 & h) (e' & us' & k0 & k). exists (e+e'), (us ++ map (Nat.add e) us').
  split; [intro c; rewrite (h0 c), (k0 c); reflexivity|]. eapply GoU_trans; eassumption.
Qed.
Lemma Go_app u m x m' x' l l' : Go u m x l m' x' l' -> forall y, Go u m x (l ++ y) m' x' (l' ++ y).
Proof. intros (e & us & h0 & h) y. exists e, us. split; [exact h0|]. apply GoU_app, h. Qed.
(* the rounds alone *)
Lemma Go_rounds u m x m' x' l l' : Go u m x l m' x' l' -> forall z N, exists w N', Rounds [[m, x, l ++ z, N]] [[m',
    x', l' ++ (z ++ w), N']].
Proof. intros (e & us & _ & n & _ & h) z N. destruct (h z N) as (w & N' & _ & r & _). exists w, N'. exact r. Qed.
Lemma v_mono a b : a <= b -> v a <= v b.
Proof. induction 1; [lia|]. etransitivity; [eassumption|apply v_le]. Qed.

(* one step: what has to be checked *)
Lemma Push_step st st' e d St St' f us w (Pr : nat -> Prop) :
  (forall c, Pr c -> 1 <= d /\ exists u, In u us /\ Ab d St (7*2^u) c) -> d <= 1000 * st' -> 1 <= e ->
  2^e * St <= St' + d -> St' <= 2^e * St + d -> 2 <= f -> st' <= f * st -> (K7 * st <= St -> f * St <= St') ->
  (K7 * st <= St -> forall b, Half b St -> Ch Pr 0 b w St') ->
  2^(e+1) <= 4^length w -> 2^(e+1) <= 1024 -> f <= 1000 -> Push st st' e us St w St'.
Proof.
  intros hP hd he h1 h2 hf h5 h3 h4 x1 x2 x3.
  assert (p : 2 <= 2^e) by (change 2 with (2^1); apply Nat.pow_le_mono_r; lia).
  assert (g2 : K7 * st <= St -> St' <= 2^(e+1) * St). {
    intro hS. rewrite Nat.add_1_r, Nat.pow_succ_r'.
    pose proof (Nat.mul_le_mono_r _ _ st x3). pose proof (Nat.mul_le_mono_r _ _ St p). lia. }
  constructor.
  - intros V lo hi e0 hV [a1 a2]. unfold Sz. rewrite Nat.pow_add_r.
    pose proof (Nat.mul_le_mono_l _ _ (2^e) a1). pose proof (Nat.mul_le_mono_l _ _ (2^e) a2).
    pose proof (Nat.mul_le_mono_r _ _ V p). lia.
  - exists f. split; [lia|]. split; [right; exact hf|]. split; [exact h5|exact h3].
  - intros hS V lo hi e0 hV [z1 z2] b hb. eapply Ch_mono; [|apply h4; assumption]. intros c hc.
    destruct (hP c hc) as (d1 & u & hu & g3 & g4). exists u. split; [exact hu|]. rewrite Nat.pow_add_r.
    pose proof (Nat.pow_nonzero 2 u ltac:(lia)).
    pose proof (Nat.mul_le_mono_l _ _ (7*2^u) z1). pose proof (Nat.mul_le_mono_l _ _ (7*2^u) z2).
    pose proof (Nat.mul_le_mono_r 1 (7*2^u) V ltac:(lia)). lia.
  - intros hs hS. specialize (g2 hS). split.
    + transitivity (2^(e+1)*St); [exact g2|apply Nat.mul_le_mono_r, x1].
    + apply Gw_of_le. intros c hc.
      assert (Hh : Half (St/2) St) by (unfold Half; lia).
      destruct (Ch_le _ _ _ _ _ (h4 hS (St/2) Hh)) as [_ H]. specialize (H c hc).
      transitivity St'; [exact H|]. transitivity (2^(e+1)*St); [exact g2|apply Nat.mul_le_mono_r, x2].
Qed.

Lemma t2 a b : Near 2 1 a b -> Tg 0 a b 0.
Proof. intro h. unfold Tg. left. split; [reflexivity|split; [exact h|reflexivity] ]. Qed.
Lemma t6 a b : Near 6 1 a b -> Tg 0 a b 1.
Proof. intro h. unfold Tg. right; left. split; [reflexivity|split; [exact h|reflexivity] ]. Qed.
Lemma t43 a b : Near 4 3 a b -> Tg 1 a b 0.
Proof. intro h. unfold Tg. right; right; left. split; [reflexivity|split; [exact h|reflexivity] ]. Qed.
Lemma t14 a b : Near 14 1 a b -> Tg 0 a b 2.
Proof. intro h. unfold Tg. do 3 right; left. split; [reflexivity|split; [exact h|reflexivity] ]. Qed.
Lemma t87 a b : Near 8 7 a b -> Tg 2 a b 0.
Proof. intro h. unfold Tg. do 4 right; left. split; [reflexivity|split; [exact h|reflexivity] ]. Qed.
Lemma t4 a b : Near 4 1 a b -> Tg 1 a b 1.
Proof. intro h. unfold Tg. do 5 right. split; [reflexivity|split; [exact h|reflexivity] ]. Qed.

Lemma GoU_up m x l : v m + 2 <= x -> GoU 1 [] m x l (S m) (x - v m - 1) l.
Proof.
  intro h. pose proof (v_SS m) as e2. exists 1. split; [constructor; lia|]. intros z N.
  set (e := x - v m - 2).
  exists [S N], (S N + e + sum (l ++ z)). split; [reflexivity|]. split.
  - replace x with (v m + S (S e)) by lia. replace (v m + S (S e) - v m - 1) with (S e) by lia.
    rewrite app_assoc. apply Rounds_next, n_up.
  - intro ht. split; [sums; lia|].
    apply (Push_step _ _ 1 (v m + e + 2) _ _ 2 _ _ (fun _ => False)); try (sums; lia); try pow_cmp; try (intros c Hc;
        destruct Hc; fail).
    intros hs b hb. cbn [Ch]. exists 0. split; [apply t2|split; [lia|split; [reflexivity|] ] ]; sums; lia.
Qed.

Ltac chstep k := exists k; split;
  [first [apply t2; unfold Near; lia|apply t6; unfold Near; lia|apply t43; unfold Near; lia|apply t14; unfold Near; lia
    |apply t87; unfold Near; lia|apply t4; unfold Near; lia]
  |split; [first [intro; lia|intros _; assumption]|] ].
Section Chains.
Variable Pr : nat -> Prop.
Lemma ch64 d St b c1 c2 St' : K4 * d <= St -> Ab d St 3 c1 -> Ab d St 4 c2 -> Ab d St 8 St' -> Half b St ->
  Ch Pr 0 b [c1; c2] St'.
Proof. intros. unfold Ab, Half in *. cbn [Ch]. chstep 1. chstep 0. split; [reflexivity|unfold Half; lia]. Qed.
Lemma ch22 d St b c1 c2 St' : K4 * d <= St -> Ab d St 1 c1 -> Ab d St 2 c2 -> Ab d St 4 St' -> Half b St ->
  Ch Pr 0 b [c1; c2] St'.
Proof. intros. unfold Ab, Half in *. cbn [Ch]. chstep 0. chstep 0. split; [reflexivity|unfold Half; lia]. Qed.
Lemma ch264 d St b c1 c2 c3 St' : K4 * d <= St -> Ab d St 1 c1 -> Ab d St 6 c2 -> Ab d St 8 c3 -> Ab d St 16 St' ->
  Half b St -> Ch Pr 0 b [c1; c2; c3] St'.
Proof. intros. unfold Ab, Half in *. cbn [Ch]. chstep 0. chstep 1. chstep 0. split; [reflexivity|unfold Half; lia]. Qed.
Lemma ch22643 d St b c1 c2 c3 c4 c5 St' : K4 * d <= St -> Ab d St 1 c1 -> Ab d St 2 c2 -> Ab d St 12 c3 ->
  Ab d St 48 c4 -> Ab d St 64 c5 -> Ab d St 128 St' -> Half b St -> Ch Pr 0 b [c1; c2; c3; c4; c5] St'.
Proof. intros. unfold Ab, Half in *. cbn [Ch]. chstep 0. chstep 0. chstep 1. chstep 1. chstep 0. split;
    [reflexivity|unfold Half; lia]. Qed.
Lemma ch22278 d St b c1 c2 c3 c4 c5 St' : K4 * d <= St -> Ab d St 1 c1 -> Ab d St 2 c2 -> Ab d St 4 c3 ->
  Ab d St 56 c4 -> Ab d St 64 c5 -> Ab d St 128 St' -> Half b St -> Pr c4 -> Ch Pr 0 b [c1; c2; c3; c4; c5] St'.
Proof. intros. unfold Ab, Half in *. cbn [Ch]. chstep 0. chstep 0. chstep 0. chstep 2. chstep 0. split;
    [reflexivity|unfold Half; lia]. Qed.
End Chains.

(* one turn of a climb, from any total: down (or below), up, up *)
Lemma turnx m x r M : 1 <= x -> x + 1 <= v (S (S m)) ->
  exists c1 c2 N', Rounds [[S (S m), x, r, M]] [[S (S m), x+2, r ++ [c1; c2], N']] /\ c1 + x = 2*M + sum r + v (S (S
      m)) /\
    c2 + v m = c1 + v (S (S m)) + x + sum r + 1 /\ N' + 1 = sum r + c1 + c2 + x + 2.
Proof.
  intros h1 h2. pose proof (v_SS m) as e2. replace (x+2) with (S (x+1)) by lia.
  destruct (Nat.eq_dec (v (S (S m))) (x+1)) as [h|h].
  - set (e := 2 * v (S m) + v m + 3).
    pose proof (n_below m x e r M ltac:(lia) ltac:(lia)) as k.
    pose proof (n_up (S m) (x+1) (r ++ [2*M+1+sum r]) (2*M + 1 + sum r + e + sum r)) as k2.
    replace (v (S m) + S (S (x+1))) with (S e) in k2 by lia. rewrite <-app_assoc in k2.
    eexists _, _, _. split; [eapply Rounds_trans; [apply Rounds_next, k|apply Rounds_next, k2]|].
    rewrite ?list_sum_app, ?sum_cons. cbn [list_sum fold_right]. lia.
  - set (q := v (S (S m)) - x - 2). set (N1 := 2*M + sum r + q + 1). set (e1 := v (S (S m)) + x - v m).
    pose proof (n_down m x q r M ltac:(lia)) as k.
    pose proof (n_up m e1 r N1) as k2. replace (v m + S (S e1)) with (v (S (S m)) + x + 2) in k2 by lia.
    pose proof (n_up (S m) (x+1) (r ++ [S N1]) (S N1 + e1 + sum r)) as k3.
    replace (v (S m) + S (S (x+1))) with (S e1) in k3 by lia. rewrite <-app_assoc in k3.
    eexists _, _, _. split; [eapply Rounds_trans; [apply Rounds_next, k|eapply Rounds_trans; [apply Rounds_next,
        k2|apply Rounds_next, k3] ]|].
    rewrite ?list_sum_app, ?sum_cons. cbn [list_sum fold_right]. lia.
Qed.
Lemma GoU_trans0 e e' m x m' x' m'' x'' l l' l'' : GoU e [] m x l m' x' l' -> GoU e' [] m' x' l' m'' x'' l'' ->
  GoU (e+e') [] m x l m'' x'' l''.
Proof. intros h k. exact (GoU_trans _ _ _ _ _ _ _ _ [] [] _ _ _ h k). Qed.
Lemma GoU_turn m x l : 1 <= x -> x + 1 <= v (S (S m)) -> GoU 3 [] (S (S m)) x l (S (S m)) (x+2) l.
Proof.
  intros h1 h2. pose proof (v_SS m) as e2. pose proof (v_SS (S m)) as e3.
  exists 2. split; [constructor; lia|]. intros z N.
  destruct (turnx m x (l ++ z) N h1 h2) as (c1 & c2 & N' & r & g1 & g2 & g3).
  rewrite <-app_assoc in r. exists [c1; c2], N'. split; [reflexivity|]. split; [exact r|]. intro ht. clear r.
  rewrite app_assoc, (list_sum_app (l ++ z)).
  split; [sums; lia|].
  apply (Push_step _ _ 3 (10 * (v (S (S (S m))) + x)) _ _ 3 _ _ (fun _ => False)); try (sums; lia); try pow_cmp;
    try (intros c Hc; destruct Hc; fail).
  intros hs b hb. apply (ch64 _ (10 * (v (S (S (S m))) + x)) (sum (l ++ z)) b c1 c2); try (sums; lia).
Qed.
Lemma GoU_turns m x l k : 1 <= x -> x + 2*k <= v (S (S m)) + 1 -> GoU (3*k) [] (S (S m)) x l (S (S m)) (x+2*k) l.
Proof.
  induction k as [|k IH]; intros h1 h2.
  - replace (x + 2*0) with x by lia. apply GoU_refl.
  - replace (3 * S k) with (3*k + 3) by lia. replace (x + 2 * S k) with ((x + 2*k) + 2) by lia.
    apply GoU_trans0 with (m' := S (S m)) (x' := x + 2*k) (l' := l); [apply IH; lia|apply GoU_turn; lia].
Qed.
Lemma Go_climb u m x l : 1 <= x -> x <= v (S (S m)) ->
  Go u (S (S m)) x l (S (S m)) (if x mod 2 =? v (S (S m)) mod 2 then v (S (S m)) else v (S (S m)) + 1) l.
Proof.
  intros h1 h2. destruct (Nat.eqb_spec (x mod 2) (v (S (S m)) mod 2)) as [h|h].
  - pose proof (GoU_turns m x l ((v (S (S m)) - x)/2) h1 ltac:(lia)) as g.
    replace (x + 2 * ((v (S (S m)) - x) / 2)) with (v (S (S m))) in g by lia. exact (GoU_go _ _ _ _ _ _ _ u g).
  - pose proof (GoU_turns m x l ((v (S (S m)) + 1 - x)/2) h1 ltac:(lia)) as g.
    replace (x + 2 * ((v (S (S m)) + 1 - x) / 2)) with (v (S (S m)) + 1) in g by lia. exact (GoU_go _ _ _ _ _ _ _ u g).
Qed.
Lemma GoU_eat m a l : GoU 2 [] (S m) (v (S m)) (a :: l) (S (S m)) (a+1) l.
Proof.
  pose proof (v_SS m) as e2. pose proof (v_SS (S m)) as e3.
  exists 2. split; [constructor; sums; lia|]. intros z N.
  set (N1 := N + v (S (S m)) + 2). set (e1 := v (S m) + 1 + a).
  pose proof (n_eat m a (l ++ z) N) as k.
  pose proof (n_up m e1 (l ++ z) N1) as k2. replace (v m + S (S e1)) with (v (S (S m)) + 1 + a) in k2 by lia.
  pose proof (n_up (S m) a ((l ++ z) ++ [S N1]) (S N1 + e1 + sum (l ++ z))) as k3.
  replace (v (S m) + S (S a)) with (S e1) in k3 by lia. rewrite <-!app_assoc in k3. replace (S a) with (a+1) in k3 by
      lia. rewrite <-app_assoc in k2.
  eexists _, _. split; [|split; [eapply Rounds_trans; [apply Rounds_next, k|eapply Rounds_trans; [apply Rounds_next,
      k2|apply Rounds_next, k3] ]|] ];
    [reflexivity|]. intro ht. clear k k2 k3. unfold N1, e1 in *.
  replace ((a :: l) ++ z) with (a :: l ++ z) in * by reflexivity.
  split; [sums; lia|].
  apply (Push_step _ _ 2 (10 * (a + v (S (S (S m))))) _ _ 3 _ _ (fun _ => False)); try (sums; lia); try pow_cmp;
    try (intros c Hc; destruct Hc; fail).
  intros hs b hb. apply (ch22 _ (10 * (a + v (S (S (S m))))) (sum (a :: l ++ z)) b); try (sums; lia).
Qed.
Lemma Go_up u m x l : v m + 2 <= x -> Go u m x l (S m) (x - v m - 1) l.
Proof. intro h. apply (GoU_go 1), GoU_up, h. Qed.
Lemma Go_turns u m x l k : 1 <= x -> x + 2*k <= v (S (S m)) + 1 -> Go u (S (S m)) x l (S (S m)) (x+2*k) l.
Proof. intros h1 h2. apply (GoU_go (3*k)), GoU_turns; assumption. Qed.
Lemma Go_eat u m a l : Go u (S m) (v (S m)) (a :: l) (S (S m)) (a+1) l.
Proof. apply (GoU_go 2), GoU_eat. Qed.

(* the sizes that zero does not cover at level m: five exact ones, and the fatal ones *)
Definition Bad m a := a = v (S m) \/ a = v (S m) + 1 \/ a + 1 = v (S (S (S m))) \/ a = v (S (S (S m))) \/
  2 * v (S (S (S m))) <= a + 1.
Lemma ab_mono d d' St k c : d <= d' -> Ab d St k c -> Ab d' St k c.
Proof. unfold Ab. lia. Qed.

(* three pushes St, 6 St, 8 St *)
Lemma zero3 m a l :
  (forall r N, exists c1 c2 c3 N',
    Rounds [[S m, v (S m) + 1, a :: r, N]] [[S (S m), 1, (a+1) :: (r ++ [c1; c2; c3]), N']] /\
    forall St, St = a + sum r -> N = St + v (S m) ->
      N' = St + 1 + c1 + c2 + c3 /\ c3 = St + 1 + c1 + c2 + v (S m) + 2 /\
      Ab (10 * (a + v (S (S (S (S m)))))) St 1 c1 /\ Ab (10 * (a + v (S (S (S (S m)))))) St 6 c2) ->
  GoU 4 [] (S m) (v (S m) + 1) (a :: l) (S (S m)) 1 ((a+1) :: l).
Proof.
  intro h. pose proof (v_SS m) as e2. pose proof (v_SS (S m)) as e3. pose proof (v_SS (S (S m))) as e4.
  exists 3. split; [constructor; sums; lia|]. intros z N.
  destruct (h (l ++ z) N) as (c1 & c2 & c3 & N' & r & hh). clear h.
  rewrite <-app_assoc in r.
  exists [c1; c2; c3], N'. split; [reflexivity|]. split; [exact r|]. intro ht. clear r.
  replace ((a :: l) ++ z) with (a :: l ++ z) in * by reflexivity.
  assert (hN : N = sum (a :: l ++ z) + v (S m)) by (sums; lia).
  destruct (hh (sum (a :: l ++ z)) ltac:(rewrite sum_cons; reflexivity) hN) as (g1 & g2 & b1 & b2). clear hh.
  split; [sums; lia|].
  apply (Push_step _ _ 4 (100 * (a + v (S (S (S (S m)))))) _ _ 4 _ _ (fun _ => False)); try (sums; lia); try pow_cmp;
    try (intros c Hc; destruct Hc; fail).
  intros hs b hb. apply (ch264 _ (100 * (a + v (S (S (S (S m)))))) (sum (a :: l ++ z)) b); try (sums; lia).
Qed.
(* a hard round and a turn *)
Lemma zero5 m a k1 k2 k3 K us l : 3 <= v (S (S m)) ->
  (forall d St b c1 c2 c3 c4 c5 St', K4 * d <= St -> Ab d St k1 c1 -> Ab d St k2 c2 -> Ab d St k3 c3 ->
    Ab d St (2*K+k1+k2+k3+1) c4 -> Ab d St (2*K+2*(k1+k2+k3+1)) c5 -> Ab d St 128 St' -> Half b St ->
    Ch (fun c => c = c4 /\ us = [3]) 0 b [c1; c2; c3; c4; c5] St') /\ 4*K + 4*(k1+k2+k3+1) = 128 ->
  (us = [3] -> 2*K+k1+k2+k3+1 = 56) ->
  (forall r N, exists c1 c2 c3 M,
    Rounds [[S m, v (S m) + 1, a :: r, N]] [[S (S m), 1, (a+1) :: (r ++ [c1; c2; c3]), M]] /\
    forall St, St = a + sum r -> N = St + v (S m) ->
      Ab (10 * (a + v (S (S (S (S m)))))) St k1 c1 /\ Ab (10 * (a + v (S (S (S (S m)))))) St k2 c2 /\
      Ab (10 * (a + v (S (S (S (S m)))))) St k3 c3 /\ Ab (10 * (a + v (S (S (S (S m)))))) St K M) ->
  GoU 7 us (S m) (v (S m) + 1) (a :: l) (S (S m)) 3 ((a+1) :: l).
Proof.
  intros hv [hk h7] hu h. pose proof (v_SS m) as e2. pose proof (v_SS (S m)) as e3. pose proof (v_SS (S (S m))) as e4.
  exists 5. split; [constructor; sums; lia|]. intros z N.
  destruct (h (l ++ z) N) as (c1 & c2 & c3 & M & r & hh). clear h.
  destruct (turnx m 1 ((a+1) :: (l ++ z) ++ [c1; c2; c3]) M ltac:(lia) ltac:(lia)) as (c4 & c5 & N' & r' & g1 & g2 &
      g3).
  exists [c1; c2; c3; c4; c5], N'. split; [reflexivity|]. split.
  { replace (((a+1) :: l) ++ z ++ [c1; c2; c3; c4; c5]) with (((a+1) :: (l ++ z) ++ [c1; c2; c3]) ++ [c4; c5])
      by (cbn [app]; rewrite <-!app_assoc; reflexivity).
    eapply Rounds_trans; [exact r|exact r']. }
  intro ht. clear r r'.
  replace ((a :: l) ++ z) with (a :: l ++ z) in * by reflexivity.
  assert (hN : N = sum (a :: l ++ z) + v (S m)) by (sums; lia).
  destruct (hh (sum (a :: l ++ z)) ltac:(rewrite sum_cons; reflexivity) hN) as (h1 & h2 & h3 & h4). clear hh.
  set (D := a + v (S (S (S (S m))))).
  assert (a4 : Ab (100 * D) (sum (a :: l ++ z)) (2*K+k1+k2+k3+1) c4) by (unfold D in *; sums; lia).
  assert (a5 : Ab (150 * D) (sum (a :: l ++ z)) (2*K+2*(k1+k2+k3+1)) c5) by (unfold D in *; sums; lia).
  assert (a6 : Ab (300 * D) (sum (a :: l ++ z)) 128 (sum (((a+1) :: l) ++ z ++ [c1; c2; c3; c4; c5])))
    by (rewrite <-h7; unfold D in *; sums; lia).
  split; [sums; lia|].
  assert (hD : 1 <= D) by (unfold D; lia).
  apply (Push_step _ _ 7 (300 * D) _ _ 6 _ _ (fun c => c = c4 /\ us = [3])); try (unfold D in *; sums; lia); try
      pow_cmp.
  - intros c [-> hus]. specialize (hu hus). subst us. split; [lia|]. exists 3. split; [left; reflexivity|].
    change (7 * 2^3) with 56. rewrite <-hu. eapply ab_mono; [|exact a4]. lia.
  - intros hs b hb. eapply (hk (300 * D)); try (eapply ab_mono; [|eassumption]; unfold D; lia); try assumption.
    unfold Wt, D in *. rewrite ?sum_cons, ?list_sum_app in *. lia.
Qed.
(* after mid, top and upper a turn follows, so that the state is tied again *)
Lemma GoU_zero m a l : ~ Bad (S m) a ->
  GoU (if v (S (S m)) <? a then 7 else 4) (if v (S (S (S (S m)))) <? a then [3] else []) (S m) (v (S m) + 1) (a :: l)
    (S (S m)) (if v (S (S m)) <? a then 3 else 1) ((a+1) :: l).
Proof.
  intro h. pose proof (v_SS m) as e2. pose proof (v_SS (S m)) as e3. pose proof (v_SS (S (S m))) as e4.
  assert (hv : 3 <= v (S (S m))) by (apply (v_mono 2); lia).
  unfold Bad in h.
  destruct (Nat.le_gt_cases (a + 2) (v (S (S m)))) as [d1|d1].
  { rewrite (proj2 (Nat.ltb_ge _ _)) by lia. rewrite (proj2 (Nat.ltb_ge (v (S (S (S (S m))))) a)) by lia.
    apply zero3. intros r N.
    pose proof (n_bump m a (v (S (S m)) - a - 2) r N ltac:(lia)) as k.
    set (N1 := 3*N + 3*sum r + a + v (S (S m))) in k.
    pose proof (n_up m (v (S m) + 1) (S a :: r ++ [S N]) N1) as k2.
    replace (v m + S (S (v (S m) + 1))) with (v (S (S m)) + 1) in k2 by lia.
    set (N2 := S N1 + (v (S m) + 1) + sum (S a :: r ++ [S N])) in k2.
    pose proof (n_up (S m) 0 ((S a :: r ++ [S N]) ++ [S N1]) N2) as k3.
    replace (v (S m) + 2) with (S (v (S m) + 1)) in k3 by lia.
    exists (S N), (S N1), (S N2), (S N2 + 0 + sum ((S a :: r ++ [S N]) ++ [S N1])). split.
    - replace ((a+1) :: (r ++ [S N; S N1; S N2])) with (((S a :: r ++ [S N]) ++ [S N1]) ++ [S N2])
        by (replace (a+1) with (S a) by lia; cbn [app]; rewrite <-!app_assoc; reflexivity).
      eapply Rounds_trans; [apply Rounds_next, k|eapply Rounds_trans; [apply Rounds_next, k2|apply Rounds_next, k3] ].
    - intros St hS hN. unfold N2, N1 in *. sums; lia. }
  destruct (Nat.eq_dec (a + 1) (v (S (S m)))) as [d2|d2].
  { rewrite (proj2 (Nat.ltb_ge _ _)) by lia. rewrite (proj2 (Nat.ltb_ge (v (S (S (S (S m))))) a)) by lia.
    apply zero3. intros r N.
    pose proof (h_low (S m) a r N ltac:(lia)) as k.
    set (X1 := 2*(N + a + sum r) + 1 + sum (r ++ [S N])) in k.
    set (Y := X1 + (v (S m) + 1) + sum (S a :: r ++ [S N])) in k.
    pose proof (n_up (S m) 0 (S a :: (r ++ [S N]) ++ [X1]) Y) as k2.
    exists (S N), X1, (S Y), (S Y + 0 + sum (S a :: (r ++ [S N]) ++ [X1])). split.
    - replace ((a+1) :: (r ++ [S N; X1; S Y])) with ((S a :: (r ++ [S N]) ++ [X1]) ++ [S Y])
        by (replace (a+1) with (S a) by lia; cbn [app]; rewrite <-!app_assoc; reflexivity).
      eapply Rounds_trans; [apply Rounds_hard, k|apply Rounds_next, k2].
    - intros St hS hN. unfold Y, X1 in *. sums; lia. }
  rewrite (proj2 (Nat.ltb_lt _ _)) by lia.
  destruct (Nat.le_gt_cases (a + 3) (v (S (S (S (S m)))))) as [d3|d3].
  { rewrite (proj2 (Nat.ltb_ge (v (S (S (S (S m))))) a)) by lia.
    apply (zero5 m a 1 2 12 16 [] l hv); [split; [intros; eapply ch22643; eassumption|reflexivity]|intro H;
        discriminate H|].
    intros r N.
    pose proof (n_mid (S m) a r N ltac:(lia) d3) as k.
    set (Y := 6*N + 6*sum r + 4*a + v (S m) + 4) in k.
    pose proof (n_up (S m) 0 (S a :: r3 a r N) Y) as k2.
    exists (S N), (S (N + a + sum r)), (S Y), (S Y + 0 + sum (S a :: r3 a r N)). split.
    - replace ((a+1) :: (r ++ [S N; S (N + a + sum r); S Y])) with ((S a :: r3 a r N) ++ [S Y])
        by (replace (a+1) with (S a) by lia; cbn [app]; rewrite <-!app_assoc; reflexivity).
      eapply Rounds_trans; [apply Rounds_next, k|apply Rounds_next, k2].
    - intros St hS hN. unfold Y in *. sums; lia. }
  destruct (Nat.eq_dec (a + 2) (v (S (S (S (S m)))))) as [d4|d4].
  { rewrite (proj2 (Nat.ltb_ge (v (S (S (S (S m))))) a)) by lia.
    apply (zero5 m a 1 2 12 16 [] l hv); [split; [intros; eapply ch22643; eassumption|reflexivity]|intro H;
        discriminate H|].
    intros r N.
    pose proof (h_top (S m) a r N d4) as k.
    exists (S N), (S (N + a + sum r)), (2 * N3 (S m) a r N + 1 + sum (r3 a r N)),
      (2 * N3 (S m) a r N + 1 + sum (r3 a r N) + sum (S a :: r3 a r N)). split.
    - replace ((a+1) :: (r ++ [S N; S (N + a + sum r); 2 * N3 (S m) a r N + 1 + sum (r3 a r N)]))
        with (S a :: r3 a r N ++ [2 * N3 (S m) a r N + 1 + sum (r3 a r N)])
        by (replace (a+1) with (S a) by lia; rewrite <-!app_assoc; reflexivity).
      apply Rounds_hard, k.
    - intros St hS hN. unfold N3 in *. sums; lia. }
  rewrite (proj2 (Nat.ltb_lt (v (S (S (S (S m))))) a)) by lia.
  apply (zero5 m a 1 2 4 24 [3] l hv); [split; [intros; eapply ch22278; try eassumption; split;
      reflexivity|reflexivity]|reflexivity|].
  intros r N. set (y := a - v (S (S (S (S m)))) - 1).
  pose proof (n_upper (S m) y a r N ltac:(lia) ltac:(lia)) as k.
  exists (S N), (S (N + a + sum r)), (S (N3 (S m) a r N)),
    (2*N4 (S m) y a r N + 1 + sum (r3 a r N ++ [S (N3 (S m) a r N)]) + (v (S (S (S (S m)))) - y - 3)). split.
  - replace ((a+1) :: (r ++ [S N; S (N + a + sum r); S (N3 (S m) a r N)]))
      with (S a :: r3 a r N ++ [S (N3 (S m) a r N)]) by (replace (a+1) with (S a) by lia; rewrite <-!app_assoc;
          reflexivity).
    apply Rounds_next, k.
  - intros St hS hN. unfold y, N3 in *. sums; lia.
Qed.
Lemma Go_zero u m a l : ~ Bad (S m) a -> (u = false -> a <= v (S (S (S (S m))))) ->
  Go u (S m) (v (S m) + 1) (a :: l) (S (S m)) (if v (S (S m)) <? a then 3 else 1) ((a+1) :: l).
Proof.
  intros h hu. eexists _, _. split; [|apply GoU_zero, h].
  intro e. specialize (hu e). rewrite (proj2 (Nat.ltb_ge _ _)) by lia. reflexivity.
Qed.
(* the fatal block *)
Lemma Go_fatal u m x m' a l l' : Go u m x l (S m') (v (S m') + 1) (a :: l') -> 2 * v (S (S (S (S m')))) <= a ->
  forall z N, exists t, Rounds [[m, x, l ++ z, N]] t /\ Fatal t.
Proof.
  intros h ha z N. destruct (Go_rounds _ _ _ _ _ _ _ h z N) as (w & N' & r).
  eexists. split; [exact r|]. replace a with (2 * v (S (S (S (S m')))) + (a - 2 * v (S (S (S (S m')))))) by lia.
  apply fatal_.
Qed.

(** ** Reading blocks nobody knows *)

(* what is needed about the exact sizes, and the states from which the machine halts *)
Record Rules (Dead : nat*nat*list nat*nat -> Prop) : Prop := {
  ru_back : forall s t, Rounds s t -> Dead t -> Dead s;
  ru_fatal : forall s, Fatal s -> Dead s;
  ru_r2 : forall m a n r N, a = v (S (S (S (S m)))) -> a <= n -> Dead [[S m, v (S m) + 1, a :: n :: r, N]];
  ru_r3 : forall m a n r N, a = v (S (S m)) + 1 -> n + 2 <= v (S (S (S m))) ->
    exists w N', Rounds [[S m, v (S m) + 1, a :: n :: r, N]] [[S m, v (S m) + 2, a :: (n+1) :: (r ++ w), N']];
  ru_r4 : forall m a n r N, a = v (S (S m)) + 1 -> v (S (S (S m))) + 2 <= n -> n + 3 <= v (S (S (S (S (S m))))) ->
    exists w N', Rounds [[S m, v (S m) + 1, a :: n :: r, N]] [[S (S m), 1, a :: (n+1) :: (r ++ w), N']];
  ru_r5 : forall m a n r N, a = v (S (S m)) + 1 -> v (S (S (S (S (S m))))) <= n + 1 ->
    Dead [[S m, v (S m) + 1, a :: n :: r, N]] }.
Arguments ru_back {Dead}. Arguments ru_fatal {Dead}. Arguments ru_r2 {Dead}.
Arguments ru_r3 {Dead}. Arguments ru_r4 {Dead}. Arguments ru_r5 {Dead}.

(* rounds that use up l; one parity is kept *)
Definition Mid m x l m' x' l' :=
  (m + x + v (S m) + sum l) mod 2 = (m' + x' + v (S m') + sum l') mod 2 /\
  forall z N, exists w N', Rounds [[m, x, l ++ z, N]] [[m', x', l' ++ (z ++ w), N']].

Lemma Go_mid u m x m' x' l l' : Go u m x l m' x' l' -> Mid m x l m' x' l'.
Proof.
  intro h. split; [|apply (Go_rounds u), h].
  destruct h as (e & us & _ & n & [a b _] & _). lia.
Qed.
Lemma Mid_trans m x m' x' m'' x'' l l' l'' : Mid m x l m' x' l' -> Mid m' x' l' m'' x'' l'' -> Mid m x l m'' x'' l''.
Proof.
  intros [h1 h2] [k1 k2]. split; [congruence|]. intros z N.
  destruct (h2 z N) as (w & N' & r). destruct (k2 (z ++ w) N') as (w' & N'' & r').
  exists (w ++ w'), N''. rewrite <-app_assoc in r'. eapply Rounds_trans; eassumption.
Qed.
Lemma Mid_app m x m' x' l l' : Mid m x l m' x' l' -> forall y, Mid m x (l ++ y) m' x' (l' ++ y).
Proof.
  intros [h1 h2] y. split; [rewrite !list_sum_app; lia|]. intros z N.
  destruct (h2 (y ++ z) N) as (w & N' & r). exists w, N'. rewrite <-!app_assoc in *. exact r.
Qed.
Lemma Mid_lvl m x m' m'' x' l l' : m' = m'' -> Mid m x l m' x' l' -> Mid m x l m'' x' l'.
Proof. intros <-. auto. Qed.
Lemma Mid_ctr m x m' x' x'' l l' : x' = x'' -> Mid m x l m' x' l' -> Mid m x l m' x'' l'.
Proof. intros <-. auto. Qed.

(* the machine halts, whatever stands behind l *)
Definition DeadAt (Dead : nat*nat*list nat*nat -> Prop) m x l := forall z N, Dead [[m, x, l ++ z, N]].

Section Middle.
Variable Dead : nat*nat*list nat*nat -> Prop.

Lemma Mid_dead (H : Rules Dead) m x m' x' l l' : Mid m x l m' x' l' -> DeadAt Dead m' x' l' -> DeadAt Dead m x l.
Proof.
  intros [_ h] k z N. destruct (h z N) as (w & N' & r). eapply ru_back; [exact H|exact r|]. exact (k (z ++ w) N').
Qed.
End Middle.

(* neighbours, up to a few units: a, b are blocks with small additions *)
Definition Nb a b := exists a0 b0 i j, a = a0 + i /\ b = b0 + j /\ i <= 8 /\ j <= 8 /\ Rat a0 b0.

(* a merged block: it has no exact size at its level or the next one *)
Definition Merged M C := forall i, i <= 3 ->
  (~ Bad M (C+i) \/ 2 * v (S (S (S M))) <= C+i) /\ (~ Bad (S M) (C+i) \/ 2 * v (S (S (S (S M)))) <= C+i).

(* sizes of the levels in one unit *)
Notation K8 := (1000*1000*100).
Fixpoint vpZ m : Z * Z := match m with O => (0, 1)%Z | S m => let '(a, b) := vpZ m in (b, b + a + 2)%Z end.
Lemma vpZ_v m : vpZ m = (Z.of_nat (v m), Z.of_nat (v (S m))).
Proof.
  induction m as [|m IH]; [reflexivity|]. cbn [vpZ]. rewrite IH. f_equal. rewrite v_SS. lia.
Qed.
Lemma v40 : Z.of_nat (v 40) = 433494435%Z /\ Z.of_nat (v 41) = 701408731%Z /\ Z.of_nat (v 42) = 1134903168%Z.
Proof.
  pose proof (f_equal fst (vpZ_v 40)) as a. pose proof (f_equal snd (vpZ_v 40)) as b.
  pose proof (f_equal snd (vpZ_v 41)) as c. cbn [fst snd] in a, b, c.
  replace (fst (vpZ 40)) with 433494435%Z in a by (vm_compute; reflexivity).
  replace (snd (vpZ 40)) with 701408731%Z in b by (vm_compute; reflexivity).
  replace (snd (vpZ 41)) with 1134903168%Z in c by (vm_compute; reflexivity).
  split; [symmetry; exact a|split; [symmetry; exact b|symmetry; exact c] ].
Qed.
Lemma v_big m : 40 <= m -> K8 <= v m.
Proof. intro h. pose proof (v_mono _ _ h). pose proof v40. lia. Qed.
Lemma levels m : 40 <= m -> K8 <= v m /\ (1618*100+3) * v m <= (1000*100) * v (S m) /\
  (1000*100) * v (S m) <= (1618*100+4) * v m + 2000*100.
Proof.
  intro h. split; [apply v_big, h|].
  enough (H : (1618*100+3) * v m <= (1000*100) * v (S m) /\ (1000*100) * v (S m) <= (1618*100+4) * v m + 2000*100 /\
    (1618*100+3) * v (S m) <= (1000*100) * v (S (S m)) /\ (1000*100) * v (S (S m)) <= (1618*100+4) * v (S m) + 2000*100)
    by tauto.
  induction h as [|m h IH].
  - pose proof v40. lia.
  - pose proof (v_SS (S m)). lia.
Qed.

(* the ratios again, in numbers for lia *)
Lemma Nb_cases a b : Nb a b -> K8 <= a ->
  (98 * (2 * a) <= 100 * b /\ 100 * b <= 102 * (2 * a)) \/ (98 * (6 * a) <= 100 * b /\ 100 * b <= 102 * (6 * a)) \/
  (98 * (4 * a) <= 100 * (3 * b) /\ 100 * (3 * b) <= 102 * (4 * a)) \/ (98 * (14 * a) <= 100 * b /\ 100 * b <= 102 *
      (14 * a)) \/
  (98 * (8 * a) <= 100 * (7 * b) /\ 100 * (7 * b) <= 102 * (8 * a)) \/ (98 * (4 * a) <= 100 * b /\ 100 * b <= 102 * (4
      * a)).
Proof. intros (a0 & b0 & i & j & -> & -> & hi & hj & h) ha. unfold Rat, Near in h. lia. Qed.

Lemma Mid_up m x l x' : v m + 2 <= x -> x' + v m + 1 = x -> Mid m x l (S m) x' l.
Proof. intros h e. replace x' with (x - v m - 1) by lia. apply (Go_mid true), Go_up, h. Qed.

Lemma merged_of M a b C : 40 <= M -> Nb a b -> a + b <= C -> C <= a + b + 2 ->
  a = v (S (S M)) \/ a + 1 = v (S (S (S (S M)))) -> Merged (S (S M)) C.
Proof.
  intros hM h h1 h2 ha. destruct (levels (S (S M)) ltac:(lia)) as (l1 & l2 & l3).
  pose proof (v_SS (S (S M))). pose proof (v_SS (S (S (S M)))). pose proof (v_SS (S (S (S (S M))))).
  pose proof (v_SS (S (S (S (S (S M)))))).
  pose proof (Nb_cases a b h ltac:(lia)). intros i hi. unfold Bad. lia.
Qed.

(* parity of v m *)
Definition pv m := if m mod 3 =? 0 then 0 else 1.
Lemma pv_eq m : pv m = v m mod 2.
Proof.
  assert (H : forall k, v (3*k) mod 2 = 0 /\ v (3*k+1) mod 2 = 1 /\ v (3*k+2) mod 2 = 1).
  { induction k as [|k IH]; [repeat split; reflexivity|].
    pose proof (v_SS (3*k+1)) as a1. pose proof (v_SS (3*k+2)) as a2. pose proof (v_SS (3*k+3)) as a3.
    replace (S (S (3*k+1))) with (3 * S k) in a1 by lia. replace (S (3*k+1)) with (3*k+2) in a1 by lia.
    replace (S (S (3*k+2))) with (3 * S k + 1) in a2 by lia. replace (S (3*k+2)) with (3 * S k) in a2 by lia.
    replace (S (S (3*k+3))) with (3 * S k + 2) in a3 by lia. replace (S (3*k+3)) with (3 * S k + 1) in a3 by lia.
    replace (3*k+3) with (3 * S k) in a3 by lia. lia. }
  destruct (H (m/3)) as (h0 & h1 & h2). unfold pv.
  destruct (Nat.eqb_spec (m mod 3) 0) as [e|e].
  - replace m with (3*(m/3)) by lia. lia.
  - destruct (Nat.eq_dec (m mod 3) 1) as [e'|e'].
    + replace m with (3*(m/3)+1) by lia. lia.
    + replace m with (3*(m/3)+2) by lia. lia.
Qed.
Lemma pv_cases m : (pv m = 0 \/ pv m = 1) /\ (pv m = 1 \/ pv (S m) = 1) /\ (m mod 3 = 0 <-> pv m = 0).
Proof. unfold pv. destruct (Nat.eqb_spec (m mod 3) 0), (Nat.eqb_spec (S m mod 3) 0); lia. Qed.

(* how many times 1 is added to a block that is met at level l with parity p *)
Definition zc l p := if p =? pv l then 0 else if pv (S l) =? 1 then 1 else 2.
Lemma zc_succ l p : p <> pv l -> zc l p = 1 + zc (S l) 1.
Proof.
  intro h. unfold zc. pose proof (pv_cases l) as [p1 [p2 _] ]. pose proof (pv_cases (S l)) as [q1 [q2 _] ].
  destruct (Nat.eqb_spec p (pv l)); [lia|].
  destruct (Nat.eqb_spec (pv (S l)) 1), (Nat.eqb_spec 1 (pv (S l))), (Nat.eqb_spec (pv (S (S l))) 1); lia.
Qed.
Lemma zc_le l p : zc l p <= 2.
Proof. unfold zc. destruct (p =? pv l), (pv (S l) =? 1); lia. Qed.
Lemma pv_next l : 1 <> pv l -> pv (S l) = 1.
Proof. pose proof (pv_cases l). lia. Qed.
Lemma zc_eq l p : p = pv l -> zc l p = 0.
Proof. intro h. unfold zc. rewrite (proj2 (Nat.eqb_eq _ _) h). reflexivity. Qed.

(* the outcomes when the blocks a, b are in front *)
Definition Out (Dead : nat*nat*list nat*nat -> Prop) l x a b z k :=
  DeadAt Dead l x [a; b] \/ (exists c j, 1 <= c /\ c <= k /\ j <= k /\ Mid l x [a; b] (l+1+z) (a+c) [b+j]) \/
  exists c, 1 <= c /\ c <= 3 * k - 1 /\ Mid l x [a; b] (l+1+z) (a+b+c) [].

Lemma Nb_add a b i j : (exists a0 b0 i0 j0, a = a0 + i0 /\ b = b0 + j0 /\ i0 + i <= 8 /\ j0 + j <= 8 /\ Rat a0 b0) ->
  Nb (a+i) (b+j).
Proof. intros (a0 & b0 & i0 & j0 & -> & -> & h1 & h2 & r). exists a0, b0, (i0+i), (j0+j). repeat split; try lia; exact
    r. Qed.

Lemma Mid_climb M x a y : 1 <= x -> x <= v (S (S M)) + 1 ->
  (x mod 2 = pv (S (S M)) /\ Mid (S (S M)) x (a :: y) (S (S (S M))) (a+1) y) \/
  (x mod 2 <> pv (S (S M)) /\ Mid (S (S M)) x (a :: y) (S (S M)) (v (S (S M)) + 1) (a :: y)).
Proof.
  intros hx hx'. rewrite pv_eq.
  destruct (Nat.eq_dec x (v (S (S M)) + 1)) as [h0|h0].
  - right. subst x. split; [lia|]. apply (Go_mid true), Go_refl.
  - pose proof (Go_climb true M x (a :: y) hx ltac:(lia)) as g.
    destruct (Nat.eqb_spec (x mod 2) (v (S (S M)) mod 2)) as [h|h].
    + left. split; [exact h|]. apply (Go_mid true). eapply Go_trans; [exact g|apply Go_eat].
    + right. split; [exact h|]. apply (Go_mid true), g.
Qed.

Section Middle2.
Variable Dead : nat*nat*list nat*nat -> Prop.
Variable H : Rules Dead.

(* One hard round in general: x = v M + 1 in front of the blocks a, b.  The machine halts, or the level goes up by one
   and x is 1 or 3, with the blocks still there or merged. *)
Lemma zstep M a b : 40 <= M -> Nb a b -> 1 <= b -> a + 1 <> 2 * v (S (S (S (S M)))) ->
  DeadAt Dead (S M) (v (S M) + 1) [a; b] \/
  (exists x' i j, (x' = 1 \/ x' = 3) /\ i <= 1 /\ j <= 1 /\ Mid (S M) (v (S M) + 1) [a; b] (S (S M)) x' [a+i; b+j]) \/
  exists C, a + b <= C /\ C <= a + b + 2 /\ Merged (S (S M)) C /\ Mid (S M) (v (S M) + 1) [a; b] (S (S M)) 1 [C].
Proof.
  intros hM h hb hne.
  destruct (levels (S (S M)) ltac:(lia)) as (l1 & l2 & l3).
  pose proof (v_SS M) as e2. pose proof (v_SS (S M)) as e3. pose proof (v_SS (S (S M))) as e4.
  pose proof (v_SS (S (S (S M)))) as e5.
  destruct (Nat.eq_dec a (v (S (S M)))) as [c1|c1].
  { (* merge *)
    right; right. exists (a + 1 + b). split; [lia|]. split; [lia|]. split; [apply (merged_of M a b); auto; lia|].
    apply Mid_trans with (m' := S M) (x' := v (S M) + 2) (l' := [a + 1 + b]); [|apply Mid_up; lia].
    split; [cbn [list_sum fold_right]; lia|]. intros z N.
    pose proof (h_merge (S M) (b-1) (b :: z) (z ++ [S N]) N ltac:(cbn [app]; f_equal; lia)) as k.
    exists [S N], (N + v (S (S M)) + sum (b :: z) + v (S (S M)) + v (S M) + 4).
    rewrite c1. replace (v (S (S M)) + 1 + S (b - 1)) with (v (S (S M)) + 1 + b) in k by lia. apply Rounds_hard, k. }
  destruct (Nat.eq_dec a (v (S (S M)) + 1)) as [c2|c2].
  { pose proof (v_big (S (S M)) ltac:(lia)). pose proof (Nb_cases a b h ltac:(lia)).
    destruct (le_lt_dec (b+2) (v (S (S (S M))))) as [d1|d1].
    - right; left. exists 1, 0, 1. split; [auto|]. split; [lia|]. split; [lia|]. rewrite Nat.add_0_r.
      apply Mid_trans with (m' := S M) (x' := v (S M) + 2) (l' := [a; b+1]); [|apply Mid_up; lia].
      split; [cbn [list_sum fold_right]; lia|]. intros z N.
      destruct (ru_r3 H M a b z N c2 d1) as (w & N' & r). exists w, N'. exact r.
    - destruct (le_lt_dec (v (S (S (S (S (S M)))))) (b+1)) as [d2|d2].
      + left. intros z N. apply (ru_r5 H M a b z N c2 d2).
      + right; left. exists 1, 0, 1. split; [auto|]. split; [lia|]. split; [lia|]. rewrite Nat.add_0_r.
        split; [cbn [list_sum fold_right]; lia|]. intros z N.
        destruct (ru_r4 H M a b z N c2 ltac:(lia) ltac:(lia)) as (w & N' & r). exists w, N'. exact r. }
  destruct (Nat.eq_dec (a+1) (v (S (S (S (S M)))))) as [c3|c3].
  { (* merge at the top *)
    right; right. exists (a + 1 + b). split; [lia|]. split; [lia|]. split; [apply (merged_of M a b); auto; lia|].
    split; [cbn [list_sum fold_right]; lia|]. intros z N.
    pose proof (h_mergeTop (S M) a (b-1) (b :: z) ((z ++ [S N]) ++ [S (N + a + sum (b :: z))]) N c3
      ltac:(cbn [app]; f_equal; lia)) as k.
    exists ([S N] ++ [S (N + a + sum (b :: z))]), (N3 (S M) a (b :: z) N + a + 3).
    replace (a + 1 + S (b - 1)) with (a + 1 + b) in k by lia. rewrite <-app_assoc in k. apply Rounds_hard, k. }
  pose proof (v_big (S (S M)) ltac:(lia)).
  destruct (Nat.eq_dec a (v (S (S (S (S M)))))) as [c4|c4].
  { left. intros z N. apply (ru_r2 H M a b z N c4). pose proof (Nb_cases a b h ltac:(lia)). lia. }
  destruct (le_lt_dec (2 * v (S (S (S (S M))))) (a+1)) as [c5|c5].
  { left. intros z N. apply (ru_fatal H). cbn [app].
    replace a with (2 * v (S (S (S (S M)))) + (a - 2 * v (S (S (S (S M)))))) by lia. apply fatal_. }
  right; left. exists (if v (S (S M)) <? a then 3 else 1), 1, 0. split; [destruct (_ <? _); auto|].
  split; [lia|]. split; [lia|]. rewrite Nat.add_0_r. apply (Go_mid true), Go_zero; [unfold Bad; lia|discriminate].
Qed.

Lemma merged_read M C x : x = 1 \/ x = 3 -> Merged (S (S M)) C ->
  DeadAt Dead (S (S M)) x [C] \/ exists c, 1 <= c /\ c <= 3 /\ Mid (S (S M)) x [C] (S (S (S M)) + zc (S (S M)) 1)
      (C+c) [].
Proof.
  intros hx h. assert (hv : forall M, 3 <= v (S (S M))) by (intro; apply (v_mono 2); lia).
  assert (hx1 : x mod 2 = 1) by lia.
  destruct (Mid_climb M x C [] ltac:(lia) ltac:(specialize (hv M); lia)) as [ [p g]|[p g] ].
  - right. exists 1. split; [lia|]. split; [lia|]. rewrite zc_eq by lia. eapply Mid_lvl; [|exact g]. lia.
  - rewrite hx1 in p. pose proof (pv_next _ p) as p'.
    destruct (h 0 ltac:(lia)) as [ [nb|f] _]; rewrite Nat.add_0_r in *.
    + pose proof (Go_mid true _ _ _ _ _ _ (Go_zero true (S M) C [] nb ltac:(discriminate))) as g2.
      set (x' := if v (S (S (S M))) <? C then 3 else 1) in g2.
      assert (hx' : x' = 1 \/ x' = 3) by (unfold x'; destruct (_ <? _); auto).
      destruct (Mid_climb (S M) x' (C+1) [] ltac:(lia) ltac:(specialize (hv (S M)); lia)) as [ [q k]|[q k] ].
      * right. exists 2. split; [lia|]. split; [lia|]. rewrite (zc_succ _ _ p), zc_eq by lia.
        eapply Mid_lvl; [|eapply Mid_ctr; [|eapply Mid_trans; [exact g|eapply Mid_trans; [exact g2|exact k] ] ] ]; lia.
      * exfalso. lia.
    + left. eapply Mid_dead; [exact H|exact g|]. intros z N. apply (ru_fatal H). cbn [app].
      replace C with (2 * v (S (S (S (S (S M))))) + (C - 2 * v (S (S (S (S (S M))))))) by lia. apply fatal_.
Qed.

(* the same from x = 1 or 3: at most one more hard round *)
Lemma read0 M a b x : 40 <= M -> x = 1 \/ x = 3 -> Nb a b -> 1 <= b -> a + 1 <> 2 * v (S (S (S (S (S M))))) ->
  Out Dead (S (S M)) x a b (zc (S (S M)) 1) 2.
Proof.
  intros hM hx h hb hne. assert (hv : forall M, 3 <= v (S (S M))) by (intro; apply (v_mono 2); lia).
  assert (hx1 : x mod 2 = 1) by lia.
  destruct (Mid_climb M x a [b] ltac:(lia) ltac:(specialize (hv M); lia)) as [ [p g]|[p g] ].
  { right; left. exists 1, 0. split; [lia|]. split; [lia|]. split; [lia|]. rewrite zc_eq by lia.
    eapply Mid_lvl; [|eapply Mid_ctr; [|rewrite Nat.add_0_r; exact g] ]; lia. }
  rewrite hx1 in p. pose proof (pv_next _ p) as p'.
  destruct (zstep (S M) a b ltac:(lia) h hb hne) as [d|[(x' & i & j & hx' & hi & hj & g')|(C & h1 & h2 & h3 & g')] ].
  - left. eapply Mid_dead; [exact H|exact g|exact d].
  - destruct (Mid_climb (S M) x' (a+i) [b+j] ltac:(lia) ltac:(specialize (hv (S M)); lia)) as [ [q k]|[q k] ].
    + right; left. exists (i+1), j. split; [lia|]. split; [lia|]. split; [lia|]. rewrite (zc_succ _ _ p), zc_eq by lia.
      eapply Mid_lvl; [|eapply Mid_ctr; [|eapply Mid_trans; [exact g|eapply Mid_trans; [exact g'|exact k] ] ] ]; lia.
    + exfalso. lia.
  - destruct (merged_read (S M) C 1 ltac:(lia) h3) as [d|(c & c1 & c3 & k)].
    + left. eapply Mid_dead; [exact H|eapply Mid_trans; [exact g|exact g']|exact d].
    + right; right. exists (C - (a+b) + c). split; [lia|]. split; [lia|]. rewrite (zc_succ _ _ p).
      eapply Mid_lvl; [|eapply Mid_ctr; [|eapply Mid_trans; [exact g|eapply Mid_trans; [exact g'|exact k] ] ] ]; lia.
Qed.

(* One block, or two merged ones: from x below the level *)
Lemma read1 M a b x : 40 <= M -> 1 <= x -> x <= v (S (S M)) + 1 ->
  (exists a0 b0 i0 j0, a = a0 + i0 /\ b = b0 + j0 /\ i0 <= 7 /\ j0 <= 7 /\ Rat a0 b0) -> 1 <= b ->
  (forall k i, 5 + M <= k -> i <= 3 -> a + i + 1 <> 2 * v k) ->
  Out Dead (S (S M)) x a b (zc (S (S M)) (x mod 2)) 3.
Proof.
  intros hM hx hx' h hb hne.
  destruct (Mid_climb M x a [b] hx hx') as [ [p g]|[p g] ].
  { right; left. exists 1, 0. split; [lia|]. split; [lia|]. split; [lia|]. rewrite zc_eq by exact p.
    eapply Mid_lvl; [|eapply Mid_ctr; [|rewrite Nat.add_0_r; exact g] ]; lia. }
  assert (h0 : Nb a b) by (destruct h as (a0 & b0 & i0 & j0 & h1 & h2 & h3 & h4 & r);
    exists a0, b0, i0, j0; repeat split; try lia; exact r).
  rewrite (zc_succ _ _ p).
  destruct (zstep (S M) a b ltac:(lia) h0 hb ltac:(specialize (hne (S (S (S (S (S M))))) 0 ltac:(lia) ltac:(lia)); lia))
    as [d|[(x' & i & j & hx2 & hi & hj & g')|(C & h1 & h2 & h3 & g')] ].
  - left. eapply Mid_dead; [exact H|exact g|exact d].
  - assert (h' : Nb (a+i) (b+j)) by (apply Nb_add; destruct h as (a0 & b0 & i0 & j0 & h1 & h2 & h3 & h4 & r);
      exists a0, b0, i0, j0; repeat split; try lia; exact r).
    pose proof (Mid_trans _ _ _ _ _ _ _ _ _ g g') as gg.
    destruct (read0 (S M) (a+i) (b+j) x' ltac:(lia) hx2 h' ltac:(lia) ltac:(specialize (hne (S (S (S (S (S (S M))))))
        i ltac:(lia) ltac:(lia)); lia))
      as [d|[(c & j' & c1 & c2 & hj' & k)|(c & c1 & c2 & k)] ].
    + left. eapply Mid_dead; [exact H|exact gg|exact d].
    + right; left. exists (i+c), (j+j'). split; [lia|]. split; [lia|]. split; [lia|].
      eapply Mid_lvl; [|eapply Mid_ctr; [|eapply Mid_trans; [exact gg|] ] ].
      3: { replace (b + (j + j')) with (b + j + j') by lia. exact k. }
      all: lia.
    + right; right. exists (i+j+c). split; [lia|]. split; [lia|].
      eapply Mid_lvl; [|eapply Mid_ctr; [|eapply Mid_trans; [exact gg|exact k] ] ]; lia.
  - destruct (merged_read (S M) C 1 ltac:(lia) h3) as [d|(c & c1 & c3 & k)].
    + left. eapply Mid_dead; [exact H|eapply Mid_trans; [exact g|exact g']|exact d].
    + right; right. exists (C - (a+b) + c). split; [lia|]. split; [lia|].
      eapply Mid_lvl; [|eapply Mid_ctr; [|eapply Mid_trans; [exact g|eapply Mid_trans; [exact g'|exact k] ] ] ]; lia.
Qed.
End Middle2.
