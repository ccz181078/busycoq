(** Elements read words: [Rd a u o b]: the chain [a] reads the bits [u], writes [o] and becomes [b]. *)
From BusyCoq Require Import Individual62.
From Coq Require Import NArith ZArith List Bool Lia. Import ListNotations.
From Halt1RB1LE Require Import El Mach.
Set Default Goal Selector "1".
Notation t := true. Notation f := false. Notation tape := (Stream Sym).
Open Scope Z_scope.
Definition Fits (x : el) (m z : nat) := Z.of_nat m = ed x + 2 + Z.of_nat z /\ (al x = true -> m = O).
Definition XOut (x : el) (R W : tape) := forall m z, Fits x m z -> Out (al x) (ee x) m (app (ep x) R) (rep z [f] W).
Fixpoint COut (c : list el) (R W : tape) : Prop := match c with [] => R = W | x :: c => exists V, XOut x R V /\ COut c V W end.
Definition Rd (a : list el) (u o : list bool) (b : list el) := forall R W, COut b R W -> COut a (app u R) (app o W).

Lemma app_zs n R : app (zs n []) R = rep n [f] R. Proof. rewrite app_copies. reflexivity. Qed.
Lemma early x k R W : XOut (mkel (ee x) (ed x - Z.of_nat k) (ep x) (al x)) R W -> XOut x R (rep k [f] W).
Proof. intros h m z [q1 q2]. rewrite <- rep_add. apply (h m (z + k)%nat). split; cbn. lia. exact q2. Qed.
Lemma norm_out x R W : XOut (norm x) R W -> XOut x R (rep (due x) [f] W).
Proof. intros h. apply early. unfold norm, due in *. replace (Z.of_nat (Z.to_nat (ed x - low x))) with (Z.max 0 (ed x - low x)) by lia. exact h. Qed.

Lemma put e d p a b e' d' p' a' (j : nat) : d' = d + Z.of_nat j -> (a' = false \/ a' = a /\ j = O) ->
  (forall m R, Go e m (app p (app [b] R)) e' (m + j) (app p' R)) -> forall R W, XOut (mkel e' d' p' a') R W -> XOut (mkel e d p a) (app [b] R) W.
Proof.
  intros hd ha g R W h m z [q1 q2]. cbn in *. eapply Go_out. apply g.
  assert (k : Out a' e' (m + j) (app p' R) (rep z [f] W)).
  { apply (h (m + j)%nat z). split; cbn. lia. intros e1. destruct ha as [ha|[ha ->]]. congruence. rewrite q2. reflexivity. congruence. }
  destruct ha as [->|[-> _]]. apply Out_weak. exact k. exact k.
Qed.
Lemma Go_r e m R : Go e m R e m R. Proof. intros y L. apply evstep_refl. Qed.
Lemma done_ e d p a b s w : (forall m n R, Z.of_nat m + s = Z.of_nat n + 2 -> Out a e m (app p (app [b] R)) (rep n [f] (app w R))) ->
  0 <= d + s -> forall R, XOut (mkel e d p a) (app [b] R) (rep (Z.to_nat (d + s)) [f] (app w R)).
Proof. intros h hz R m z [q1 _]. cbn in *. rewrite <- rep_add. apply h. lia. Qed.
Lemma below_out a' d a m z V W : XOut (below d a) V W -> Z.of_nat m = d + 2 + Z.of_nat z -> OutR a' a m V (rep z [f] W).
Proof. intros h e. destruct a; unfold OutR; apply Out_weak; apply (h m z); split; cbn; (exact e || discriminate). Qed.

Definition Good (x : el) (b : bool) (c : action) : Prop := match c with
  | Put x' => forall R W, XOut x' R W -> XOut x (app [b] R) W
  | Done z w => 0 <= z -> forall R, XOut x (app [b] R) (rep (Z.to_nat z) [f] (app w R))
  | Push x' y => forall R V W, XOut x' R V -> XOut y V W -> XOut x (app [b] R) W
  | Bad => True end.
Ltac pt j := refine (put _ _ _ _ _ _ _ _ _ j _ _ _).
Ltac same := pt O; [lia | auto | intros m R; rewrite Nat.add_0_r].
Lemma F2 (a : N) : (2 <= a)%N -> a = N.succ (N.succ (a - 2)). Proof. lia. Qed.
Lemma push_ok d al p : (2 <= N.pos p)%N -> Good (mkel (F (N.pos p)) d [f; f] al) f (Push (mkel (F 0) 1 [t] f) (below (d + 2) (N.pos p - 2))).
Proof.
  intros h2 R V W h k m z [q1 q2]. cbn in *. rewrite (F2 _ h2). apply (out_push al _ m R V).
  apply (h 3%nat O). split; cbn. lia. discriminate. apply (below_out al (d + 2)). exact k. lia.
Qed.
Lemma act_ok x b : Good x b (act x b).
Proof.
  destruct x as [e d p al].
  destruct p as [|[] [|[] [|]]]; try exact I; destruct b; cbn [act].
  - same. apply Go_r. - same. apply Go_r.
  - (* 1 1 *) destruct e as [a|s].
    + pt 1%nat; [lia|auto|]. intros m R. rewrite Nat.add_1_r. apply F11.
    + intros hz. rewrite <- (app_nil_r (copies _ _ _)). 
      assert (forall R, app (t :: copies [f; t] (S (N.to_nat s)) []) R = app [t] (rep (S (N.to_nat s)) [f; t] R)) as E.
      { intros R. change (t :: copies [f; t] (S (N.to_nat s)) []) with ([t] ++ copies [f; t] (S (N.to_nat s)) []). rewrite app_app, app_copies. reflexivity. }
      rewrite app_nil_r. intros R. rewrite E. rewrite <- E. revert R. refine (done_ _ _ _ _ _ _ _ _ _); [|exact hz]. intros m n R q. rewrite E. replace m with (S n) by lia. apply out_Q11.
  - same. destruct e. apply F10. apply Q10.
  - same. apply Go_r. - same. apply Go_r.
  - destruct e; exact I.
  - (* 0 1 0 *) destruct e as [a|[|s]]; [| |exact I].
    + intros R V W h k m z [q1 q2]. cbn in *. apply (out_F010 al a m R V). apply (h 1%nat O). split; cbn. lia. discriminate.
      apply (below_out al (d + 1)). exact k. lia.
    + pt O; [lia|auto|]. intros m R. rewrite Nat.add_0_r. apply Q010.
  - same. destruct e. apply F001. apply Q001.
  - (* 0 0 0 *) destruct e as [[|[p|p|]]|[|[p|p|]]]; try exact I; try (apply push_ok; lia).
    + destruct al.
      * intros R W h m z [q1 q2]. cbn in q1, q2. rewrite (q2 eq_refl) in *. intros y L c. eapply Rt. exact (alone R y L c).
        eapply Rt. 2: { apply (h 3%nat z). split; cbn. lia. discriminate. discriminate. }
        cbn [ee ep app sy]. eapply Rt. apply (F11 0 0 (app [t; t] R) y L). eapply Rt. apply (F11 0 1 (app [t] R) y L). apply (F11 0 2 R y L).
      * refine (done_ _ _ _ _ _ _ _ _). intros m n R q. replace m with (S n) by lia. apply out_F0.
    + refine (done_ _ _ _ _ _ _ _ _). intros m n R q. replace m with n by lia. apply out_F1.
    + assert (k := done_ (Op 0) d [f; f] al f 0 [t; t; t; t; t]). rewrite Z.add_0_r in k. refine (k _). intros m n R q. replace m with (S (S n)) by lia. apply out_Q0.
    + refine (done_ _ _ _ _ _ _ _ _). intros m n R q. replace m with n by lia. eapply Go_out. apply Q1000. apply (out_Q11 al 0 n (app [t; t] R)).
Qed.

Lemma COut_app a b : forall R W, COut (a ++ b) R W <-> exists V, COut a R V /\ COut b V W.
Proof.
  induction a as [|x a IH]; intros R W; cbn. split. eauto. intros (V & -> & h). exact h.
  split. intros (V & h & k). apply IH in k. destruct k as (U & k1 & k2). eauto 6.
  intros (V & (U & h & k) & k2). exists U. split. exact h. apply IH. eauto.
Qed.
Lemma feedX_ok n : forall x u o c, feedX n x u = Some (o, c) -> Rd [x] u o c.
Proof.
  assert (N : forall x o c, Some ([], [x]) = Some (o, c) -> Rd [x] [] o c). { intros x o c h. injection h as <- <-. intros R W h. exact h. }
  induction n; intros x [|b u] o c h; cbn [feedX] in h; try exact (N _ _ _ h). discriminate.
  assert (k := act_ok x b). destruct (act x b) as [x'|z w|x' y|]; cbn [Good] in k.
  - destruct (feedX n (norm x') u) as [[o' c']|] eqn:e; [|discriminate]. injection h as <- <-. intros R W h.
    destruct (IHn _ _ _ _ e R W h) as (V & h1 & h2). cbn in h2. subst V. eexists. split; [|reflexivity]. rewrite app_copies. apply (k (app u R)), norm_out, h1.
  - destruct (Z.leb_spec 0 z); [|discriminate]. injection h as <- <-. intros R W h. cbn in h. subst W. eexists. split; [|reflexivity].
    rewrite app_copies, app_app. apply (k H (app u R)).
  - destruct (feedX n (norm x') u) as [[v c1]|] eqn:e1; [|discriminate]. destruct (feedX n (norm y) (zs (due x') v)) as [[o' c2]|] eqn:e2; [|discriminate]. injection h as <- <-.
    intros R W h. apply COut_app in h. destruct h as (V & h1 & h2).
    destruct (IHn _ _ _ _ e1 R V h1) as (V1 & h3 & h4). destruct (IHn _ _ _ _ e2 V W h2) as (V2 & h5 & h6). cbn in h4, h6. subst V1 V2.
    eexists. split; [|reflexivity]. rewrite app_copies in *. apply (k (app u R) _ _ (norm_out _ _ _ h3)). apply norm_out. exact h5.
  - discriminate.
Qed.

Lemma Rd_refl a : Rd a [] [] a. Proof. intros R W h. exact h. Qed.
Lemma Rd_nil u : Rd [] u u []. Proof. intros R W h. cbn in *. congruence. Qed.
Lemma Rd_seq a u o b u' o' c : Rd a u o b -> Rd b u' o' c -> Rd a (u ++ u') (o ++ o') c.
Proof. intros h k R W q. rewrite !app_app. auto. Qed.
Lemma Rd_par a u v a' c o c' : Rd a u v a' -> Rd c v o c' -> Rd (a ++ c) u o (a' ++ c').
Proof. intros h k R W q. apply COut_app in q. destruct q as (V & q1 & q2). apply COut_app. eauto. Qed.
Lemma feedC_ok n c : forall u o c', feedC n c u = Some (o, c') -> Rd c u o c'.
Proof.
  induction c as [|x c IH]; intros u o c' h; cbn [feedC] in h. injection h as <- <-. apply Rd_nil.
  destruct u as [|b u]. injection h as <- <-. apply Rd_refl.
  destruct (feedX n x (b :: u)) as [[v a]|] eqn:e; [|discriminate]. destruct (feedC n c v) as [[o' b']|] eqn:e2; [|discriminate]. injection h as <- <-.
  exact (Rd_par [x] _ v a c _ _ (feedX_ok _ _ _ _ _ e) (IH _ _ _ e2)).
Qed.

(** ** Rounds *)
Definition Start (W : tape) : cfg := B' (app [t] (const S0)) W.
Lemma round_ok u o R : Rd [x0] u o [] -> Rch (Start (app u R)) (Start (app (f :: o) R)).
Proof.
  intros h. destruct (h R R eq_refl) as (V & k & e). cbn in e. subst V.
  specialize (k O O ltac:(split; reflexivity) O (const S0) ltac:(split; reflexivity)). cbn [ee x0 place ep app rep resume] in k.
  assert (e : blk (N.to_nat 0) 1 (blk 0 0 (const S0)) = app [t] (const S0)).
  { change (app [t] (app [f] (app [f] (app [f] (app [f] (const S0))))) = app [t] (const S0)). rewrite !blank. reflexivity. }
  unfold Sb in k. rewrite e in k. exact k.
Qed.

(** ** Counters read letters *)
Definition c0 := ctr 0.
Lemma fits_ctr k m z : Fits (ctr k) m z <-> z = (m + 2 * N.to_nat k)%nat. Proof. unfold Fits, ctr. cbn [ed al]. split. lia. intros. split. lia. discriminate. Qed.
Lemma ctr_G k R W : XOut (ctr (N.succ k)) R W -> XOut (ctr k) (app G R) (app [f; f; f; f] W).
Proof.
  intros h m z q. apply fits_ctr in q. subst z. assert (k1 := h (S (S m)) (m + 2 * N.to_nat k + 4)%nat ltac:(apply fits_ctr; lia)). rewrite rep_add in k1.
  cbn [ee al ep ctr] in *. eapply Go_out; [|exact k1]. replace (3 * N.succ k)%N with (N.succ (N.succ (N.succ (3 * k)))) by lia.
  eapply Go_t. apply (F11 _ m (app [f; t; f; t; f; t; t] R)). eapply Go_t. apply (F10 _ _ (app [t; f; t; f; t; t] R)).
  eapply Go_t. apply (F10 _ _ (app [t; f; t; t] R)). eapply Go_t. apply (F10 _ _ (app [t; t] R)). apply F11.
Qed.
Lemma zero_out n : forall m R W, COut (repeat c0 n) R W ->
  Out f (F (N.succ (3 * N.of_nat n))) m (app [f; f; f] R) (rep (m + 2 * n) [f] (app G W)).
Proof.
  induction n; intros m R W h. cbn in h. subst W. replace (m + 2 * 0)%nat with m by lia. apply (out_F1 f m R).
  destruct h as (V & h1 & h2). replace (N.succ (3 * N.of_nat (S n))) with (N.succ (N.succ (N.succ (N.succ (3 * N.of_nat n))))) by lia.
  apply (out_push f _ m R (rep 3 [f] V)). apply (h1 3%nat 3%nat). apply fits_ctr. reflexivity.
  assert (k := IHn (S (S m)) V W h2). replace (S (S m) + 2 * n)%nat with (m + 2 * S n)%nat in k by lia. destruct (N.succ (N.succ (3 * N.of_nat n))) eqn:e. lia.
  unfold OutR. replace (N.pred (N.pos p)) with (N.succ (3 * N.of_nat n)) by lia. exact k.
Qed.
Lemma ctr_Z n R W : COut (repeat c0 n) R W -> XOut (ctr (N.of_nat n)) (app [f; f; f; f] R) (app G W).
Proof. intros h m z q. apply fits_ctr in q. subst z. eapply Go_out. apply (F10 _ m (app [f; f; f] R)). rewrite Nat2N.id. apply zero_out. exact h. Qed.
