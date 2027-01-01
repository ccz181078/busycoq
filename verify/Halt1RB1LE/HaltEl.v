(** The halting side of the elements: [XH x R]: on [R] the machine halts before [x] is done. *)
From BusyCoq Require Import Individual62.
From Coq Require Import NArith ZArith List Bool Lia. Import ListNotations.
From Halt1RB1LE Require Import El Mach Words.
Set Default Goal Selector "1".
Notation t := true. Notation f := false. Notation tape := (Stream Sym).
Open Scope Z_scope.
Definition HC (c : cfg) := halts tm c.
Lemma Rch_h a b : Rch a b -> HC b -> HC a. Proof. intros. eapply halts_evstep; eassumption. Qed.
Definition OutH (al : bool) (e : en) (m : nat) (R : tape) := forall y L, Ctx al y L -> HC (place e (blk y m L) R).
Definition OutRH (al : bool) (a : N) (m : nat) (V : tape) := match a with N0 => OutH al (Op 0) m (app [f] V) | _ => OutH al (F (N.pred a)) m V end.
Lemma OutH_weak al e m R : OutH false e m R -> OutH al e m R. Proof. intros h y L _. apply h. discriminate. Qed.
Lemma Go_outH al e m R e' m' R' : Go e m R e' m' R' -> OutH al e' m' R' -> OutH al e m R.
Proof. intros g h y L c. eapply Rch_h. apply g. apply h. exact c. Qed.
Lemma below_stepH al a m y L V : Ctx al y L -> OutRH al a (S m) V -> HC (resume (N.to_nat a) (blk y m L) V).
Proof.
  intros c k. destruct a as [|p]. exact (k y L c). unfold OutRH in k. specialize (k y L c). cbn [place] in k. rewrite N2Nat.inj_pred in k.
  destruct (N.to_nat (N.pos p)) eqn:e. lia. exact k.
Qed.
Definition XH (x : el) (R : tape) := forall m z, Fits x m z -> OutH (al x) (ee x) m (app (ep x) R).
Lemma norm_H x R : XH (norm x) R -> XH x R.
Proof. intros h m z [q1 q2]. apply (h m (z + due x)%nat). split; cbn; [unfold due; lia|exact q2]. Qed.
Lemma putH e d p a b e' d' p' a' (j : nat) : d' = d + Z.of_nat j -> (a' = false \/ a' = a /\ j = O) ->
  (forall m R, Go e m (app p (app [b] R)) e' (m + j) (app p' R)) -> forall R, XH (mkel e' d' p' a') R -> XH (mkel e d p a) (app [b] R).
Proof.
  intros hd ha g R h m z [q1 q2]. cbn in *. eapply Go_outH. apply g.
  assert (k : OutH a' e' (m + j) (app p' R)).
  { apply (h (m + j)%nat z). split; cbn. lia. intros e1. destruct ha as [ha|[ha ->]]. congruence. rewrite q2. reflexivity. congruence. }
  destruct ha as [->|[-> _]]. apply OutH_weak. exact k. exact k.
Qed.
Lemma below_outH a' d a m z V : XH (below d a) V -> Z.of_nat m = d + 2 + Z.of_nat z -> OutRH a' a m V.
Proof. intros h e. destruct a; unfold OutRH; apply OutH_weak; apply (h m z); split; cbn; (exact e || discriminate). Qed.
(** [0 1 1] halts. *)
Lemma halt_011 e L R : HC (place e L (app [f; t; t] R)).
Proof.
  assert (h : forall L, HC (B' L (app [f; t; t] R))). { intros M. eapply Rch_h. unfold Rch, B'; cbn. eapply evstep_step; [prove_step|cbn]. eapply evstep_step; [prove_step|cbn]. apply evstep_refl. apply halted_halts. reflexivity. }
  destruct e; apply h.
Qed.
Definition GoodH (x : el) (b : bool) (c : action) : Prop := match c with
  | Put x' => forall R, XH x' R -> XH x (app [b] R)
  | Push x' y => (forall R, XH x' R -> XH x (app [b] R)) /\ forall R V, XOut x' R V -> XH y V -> XH x (app [b] R)
  | _ => True end.
Ltac ph j := refine (putH _ _ _ _ _ _ _ _ _ j _ _ _).
Ltac sameH := ph O; [lia | auto | intros m R; rewrite Nat.add_0_r].
Lemma push_okH d al p : (2 <= N.pos p)%N -> GoodH (mkel (F (N.pos p)) d [f; f] al) f (Push (mkel (F 0) 1 [t] f) (below (d + 2) (N.pos p - 2))).
Proof.
  intros h2. split.
  - intros R h m z _ y L c. cbn [ee ep]. rewrite (F2 _ h2). cbn [place]. rewrite !N2Nat.inj_succ. eapply Rch_h. apply push. apply (h 3%nat O). split; cbn. lia. discriminate. discriminate.
  - intros R V h k m z [q1 q2] y L c. cbn in q1. cbn [ee ep]. rewrite (F2 _ h2). cbn [place]. rewrite !N2Nat.inj_succ. eapply Rch_h. apply push. eapply Rch_h. apply (h 3%nat O). split; cbn. lia. discriminate. discriminate.
    apply (below_stepH al _ (S m) y L V c). apply (below_outH al (d + 2) _ _ z). exact k. lia.
Qed.
Lemma act_okH x b : GoodH x b (act x b).
Proof.
  destruct x as [e d p al].
  destruct p as [|[] [|[] [|]]]; try exact I; destruct b; cbn [act].
  - sameH. apply Go_r. - sameH. apply Go_r.
  - destruct e as [a|s]; [|exact I]. ph 1%nat; [lia|auto|]. intros m R. rewrite Nat.add_1_r. apply F11.
  - sameH. destruct e. apply F10. apply Q10.
  - sameH. apply Go_r. - sameH. apply Go_r.
  - destruct e; exact I.
  - destruct e as [a|[|s]]; [| |exact I].
    + split.
      * intros R h m z _ y L c. cbn [ee ep place]. eapply Rch_h. apply read_010. apply (h 1%nat O). split; cbn. lia. discriminate. discriminate.
      * intros R V h k m z [q1 q2] y L c. cbn in q1. cbn [ee ep place]. eapply Rch_h. apply read_010. eapply Rch_h. apply (h 1%nat O). split; cbn. lia. discriminate. discriminate.
        apply (below_stepH al _ m y L V c). apply (below_outH al (d + 1) _ _ z). exact k. lia.
    + ph O; [lia|auto|]. intros m R. rewrite Nat.add_0_r. apply Q010.
  - sameH. destruct e. apply F001. apply Q001.
  - destruct e as [[|[p|p|]]|[|[p|p|]]]; try exact I; try (apply push_okH; lia).
    destruct al; [|exact I]. intros R h m z [q1 q2]. cbn in q1, q2. rewrite (q2 eq_refl) in *. intros y L c. eapply Rch_h. exact (alone R y L c).
    eapply Rch_h. 2: { apply (h 3%nat z). split; cbn. lia. discriminate. discriminate. }
    cbn [ee ep app sy]. eapply Rt. apply (F11 0 0 (app [t; t] R) y L). eapply Rt. apply (F11 0 1 (app [t] R) y L). apply (F11 0 2 R y L).
Qed.
Definition stops (x : el) (b : bool) := match ep x, b with [false; true], true => true | _, _ => false end.
(** [x] reads [u], and the machine halts once the elements that are given back are done with the rest. *)
Fixpoint feedH (n : nat) (x : el) (u : list bool) : option (list el) := match u, n with [], _ | _, O => None | b :: u, S n =>
  if stops x b then Some [] else match act x b with
  | Put x' => feedH n (norm x') u
  | Push x' y => match feedX n (norm x') u with
    | Some (v, c) => match feedH n (norm y) (zs (due x') v) with Some c' => Some (c ++ c') | None => None end
    | None => feedH n (norm x') u end
  | _ => None end end.
Lemma feedH_ok n : forall x u c, feedH n x u = Some c -> forall R V, COut c R V -> XH x (app u R).
Proof.
  induction n; intros x [|b u] c h R V k; try discriminate. cbn [feedH] in h. destruct (stops x b) eqn:e.
  { intros m z _ y L _. destruct x as [e' d p al]. destruct p as [|[] [|[] [|]]]; try discriminate e. destruct b; [|discriminate e]. apply halt_011. }
  assert (g := act_okH x b). destruct (act x b) as [x'|z w|x' y|]; cbn [GoodH] in g; try discriminate.
  - apply (g (app u R)), norm_H. exact (IHn _ _ _ h R V k).
  - destruct g as [g1 g2]. destruct (feedX n (norm x') u) as [[v c1]|] eqn:e1.
    + destruct (feedH n (norm y) (zs (due x') v)) as [c2|] eqn:e2; [|discriminate]. injection h as <-. apply COut_app in k. destruct k as (U & k1 & k2).
      destruct (feedX_ok _ _ _ _ _ e1 R U k1) as (V1 & h3 & h4). cbn in h4. subst V1. apply (g2 (app u R) _ (norm_out _ _ _ h3)), norm_H.
      assert (q := IHn _ _ _ e2 U V k2). rewrite app_copies in q. exact q.
    + apply (g1 (app u R)), norm_H. exact (IHn _ _ _ h R V k).
Qed.
Lemma halt_ok R : XH x0 R -> HC (Start R).
Proof.
  intros h. specialize (h O O ltac:(split; reflexivity) O (const S0) ltac:(split; reflexivity)). cbn [ee x0 place ep app] in h.
  assert (e : blk (N.to_nat 0) 1 (blk 0 0 (const S0)) = app [t] (const S0)).
  { change (app [t] (app [f] (app [f] (app [f] (app [f] (const S0))))) = app [t] (const S0)). rewrite !blank. reflexivity. }
  unfold Sb in h. rewrite e in h. exact h.
Qed.
Lemma blank_halts : HC (Start (const S0)) -> halts tm TM.c0.
Proof.
  apply Rch_h. unfold Rch, Start, B', TM.c0. eapply evstep_step; [prove_step|cbn]. apply evstep_refl.
Qed.
