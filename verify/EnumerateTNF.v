From Coq Require Import List Lia NArith PeanoNat.
From BusyCoq Require Import Enumerate Eqb.
From BusyCoq Require Import EnumerateCorrectness EnumerateQueue.
Import ListNotations.
Set Default Goal Selector "!".

Module TNFSearch (C : Ctx).
Module Export P := TNFCore C.
Import P.E.

Section Search.
Context {X : Type} (machine : X -> TM) (rank used_states used_symbols : X -> nat).
Context (qs : list Q) (ss : list Sym).
Hypotheses (q_complete : forall q, In q qs) (s_complete : forall s, In s ss)
  (q_unique : NoDup qs) (s_unique : NoDup ss).
Context (expand : X -> Q*Sym -> list X) (decide : TM -> DecideResult).
Hypothesis decide_ok : forall tm, result_sound tm (decide tm).

Definition node_wf x := rank x = holes qs ss (machine x) /\
  support qs ss (machine x) (used_states x) (used_symbols x).
Definition node_good x := SubtreeDecided (machine x).

Hypotheses expand_info : forall x h y, In y (expand x h) ->
  exists o d p, In p (usedq qs (S (used_states x))) /\ In o (useds ss (S (used_symbols x))) /\
    (forall a, machine y a = update (machine x) h (o,d,p) a) /\
    rank y = Nat.pred (rank x) /\
    used_states y = promote eqb_q qs (used_states x) p /\
    used_symbols y = promote eqb_sym ss (used_symbols x) o.
Hypotheses expand_all : forall x h o d p,
  In p (usedq qs (S (used_states x))) -> In o (useds ss (S (used_symbols x))) ->
  exists y, In y (expand x h) /\ forall a, machine y a = update (machine x) h (o,d,p) a.
Hypothesis expand_len : forall x h, length (expand x h) <= 31.

Definition children x :=
  match decide (machine x) with Halt h => if Eqb.eqb (rank x) 1 then [] else expand x h | _ => [] end.
Definition hold x := match decide (machine x) with Unknown => [x] | _ => [] end.

Lemma children_len x : length (children x) <= 31.
Proof. unfold children. destruct (decide (machine x)), (Eqb.eqb (rank x) 1); cbn; auto with arith. Qed.
Lemma hold_kind x : hold x = [] \/ (children x = [] /\ hold x = [x]).
Proof. unfold children,hold. destruct (decide (machine x)); auto. Qed.

Lemma children_decrease x y : node_wf x -> In y (children x) -> rank y < rank x.
Proof.
  intros [N W]. unfold children. pose proof (decide_ok (machine x)) as V.
  destruct (decide (machine x)) as [h| |]; try contradiction.
  destruct (Eqb.eqb (rank x) 1); [contradiction|]. intro H.
  destruct (expand_info _ _ _ H) as (o&d&p&Qp&So&E&K&?&?).
  destruct (halt_head_supported _ _ _ _ _ _ W V) as [_ [_ U]].
  pose proof (hole_count_update _ _ q_complete s_complete q_unique s_unique _ _ (o,d,p) U). lia.
Qed.

Lemma children_wf x : node_wf x -> Forall node_wf (children x ++ hold x).
Proof.
  intros [N W]. unfold children,hold. pose proof (decide_ok (machine x)) as V.
  destruct (decide (machine x)) as [h| |].
  2:{ exact (Forall_nil _). }
  2:{ cbn. constructor; [split; assumption|constructor]. }
  destruct (Eqb.eqb (rank x) 1); [exact (Forall_nil _)|]. rewrite app_nil_r. apply Forall_forall.
  intros y H. destruct (expand_info _ _ _ H) as (o&d&p&Qp&So&E&K&M&S).
  destruct (halt_head_supported _ _ _ _ _ _ W V) as [_ [_ U]].
  split.
  - rewrite K, (holes_ext _ _ _ _ E).
    pose proof (hole_count_update _ _ q_complete s_complete q_unique s_unique _ _ (o,d,p) U). lia.
  - rewrite M,S. destruct (update_supported _ _ _ _ _ _ o d p W V Qp So) as [Q0 [S0 G]].
    split; [exact Q0|]. split; [exact S0|]. intros q s a e b J. rewrite E in J. eauto.
Qed.

Lemma children_good x : node_wf x -> Forall node_good (children x ++ hold x) -> node_good x.
Proof.
  intros [N W]. unfold children,hold. pose proof (decide_ok (machine x)) as V.
  destruct (decide (machine x)) as [h| |]; cycle 1.
  - intros _ tm H. right. eapply child_nonhalt; eassumption.
  - apply Forall_inv.
  - destruct (Eqb.eqb_spec (rank x) 1) as [K|K].
    + intros _. apply (expand_last qs ss q_complete s_complete q_unique s_unique (machine x) h); [lia|exact V].
    + rewrite app_nil_r. intro H. apply (expand_cover qs ss q_complete s_complete q_unique s_unique _ _ _ _ W V).
      intros o d p Qp So. destruct (expand_all x h o d p Qp So) as [y [Y Eq]].
      eapply (same_child _ _ Eq). apply Forall_forall with (x:=y) in H; assumption.
Qed.

Context (root : X) (breadth_fuel : @queue X -> N) (max_fuel : N).
Hypothesis root_wf : node_wf root.
Hypothesis root_mass : weight rank root <= N.to_nat max_fuel.
Hypothesis root_cover : forall tm, tm (q0,s0) = Some (s1,R,q1) -> is_child_of tm (machine root).

Definition frontier := Nat.iter 4 (fun r => breadth children hold r (breadth_fuel r)) ([root],[]).
Definition frontier_nodes := fst frontier.
Definition output := drained children hold frontier_nodes max_fuel.
Definition part l n := drained children hold (firstn n (skipn l frontier_nodes)) max_fuel.

Lemma frontier_acc : snd frontier = [].
Proof. reflexivity. Qed.

Lemma frontier_bounds : Forall node_wf frontier_nodes /\ mass rank frontier_nodes <= N.to_nat max_fuel.
Proof.
  assert (W : queue_wf node_wf ([root],[])) by (constructor; [exact root_wf|constructor]).
  pose proof (breadth_iter_sound children hold node_wf node_good children_wf children_good breadth_fuel 4 _ W) as [A _].
  pose proof (mass_breadth_iter children hold node_wf node_good children_wf children_good rank
    children_decrease children_len hold_kind breadth_fuel 4 _ W) as B.
  fold frontier in A,B. unfold queue_wf in A. rewrite frontier_acc,app_nil_r in A,B.
  split; [exact A|]. unfold frontier_nodes.
  change (mass rank (fst frontier) <= weight rank root + 0) in B.
  rewrite Nat.add_0_r in B. eapply Nat.le_trans; eassumption.
Qed.

Theorem output_chunks sizes : length frontier_nodes <= fold_right Nat.add 0 sizes ->
  output = concat (rev (map (fun '(l,n) => part l n) (intervals 0 sizes))).
Proof.
  intro H. destruct frontier_bounds as [W B].
  apply (drained_chunks children hold node_wf children_wf rank children_decrease children_len max_fuel
    frontier_nodes sizes 0 W B H).
Qed.

Theorem output_decides : Forall node_good output -> forall tm, Decided tm.
Proof.
  intro G. destruct frontier_bounds as [W B].
  assert (P0 : queue_wf node_wf (frontier_nodes,[])) by (unfold queue_wf; cbn; now rewrite app_nil_r).
  pose proof (steps_exhaust children hold node_wf children_wf rank children_decrease children_len
    frontier_nodes [] max_fuel W B) as F.
  pose proof (steps_sound children hold node_wf node_good children_wf children_good false
    (frontier_nodes,[]) max_fuel P0) as [_ H].
  assert (J : queue_good node_good frontier).
  { unfold queue_good in H |- *. specialize (H ltac:(rewrite F; exact G)).
    change (Forall node_good (frontier_nodes ++ [])) in H.
    rewrite frontier_acc,app_nil_r. now rewrite app_nil_r in H. }
  assert (W0 : queue_wf node_wf ([root],[])) by (constructor; [exact root_wf|constructor]).
  pose proof (breadth_iter_sound children hold node_wf node_good children_wf children_good breadth_fuel 4 _ W0) as [_ K].
  specialize (K J). apply Forall_inv in K.
  intro tm. destruct (root_reduction qs q_complete tm) as [D|[u [E S]]]; [exact D|].
  apply (decided_iff _ _ S), K, root_cover, E.
Qed.
End Search.
End TNFSearch.
