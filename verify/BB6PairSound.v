(* Soundness of the preperiod checker and composition of independent
   sections. The section data are proposed boundaries, never premises. *)
From BusyCoq Require Import Individual62 BB6PairLoop BB6PairEngine.
From Coq Require Import List Lia PeanoNat PrimInt63.
From Coq Require PArray.
Import PArray.PArrayNotations ListNotations Twins Tiles Evidence.
Close Scope sym.
Local Open Scope nat_scope.
Local Open Scope array_scope.

Module Sound.
Fixpoint pile (w:list block) t := match w with
 | [] => t
 | a::u => join (bits (index a)) (pile u t)
 end.
Definition home w n t k := visit (pile w t) (n+k).
Definition Safe w n := forall t k, ~ halts tm (home w n t k).

Lemma slow_ok d q a e p w (x y:side) :
 slow d q a = Exit e p w ->
 let l := match d with L => join (bits a) x | R => x end in
 let r := match d with R => join (bits a) y | L => y end in
 at_cut d q l r -[tm]->* finish e p w x y.
Proof. unfold slow; destruct d.
 - exact (cross_ok limit x y e p w L q (bits a) []).
 - exact (cross_ok limit x y e p w R q [] (bits a)). Qed.

Local Opaque limit slow result_eq.
Lemma tile_ok t (good:audit t = true) d q a (x y:side) :
 let l := match d with L => join (bits (index a)) x | R => x end in
 let r := match d with R => join (bits (index a)) y | L => y end in
 match t.[pos d q (index a)] with
 | Reject => True
 | ToL p b => at_cut d q l r -[tm]->* finish L p (bits (index b)) x y
 | ToR p b => at_cut d q l r -[tm]->* finish R p (bits (index b)) x y
 end.
Proof.
 pose proof (checked t good d q a) as H. unfold check in H.
 destruct t.[pos d q (index a)] as [p b|p b|]; [ | | exact I];
 destruct (result_eq _ _) as [E | ]; try discriminate;
 exact (slow_ok _ _ _ _ _ _ x y E).
Qed.

Lemma join_ones j n : join (repeat S1 j) (ones n) = ones (j+n).
Proof. induction j; cbn; congruence. Qed.
Lemma move_ones j x n :
 visit (join (repeat S1 j) x) n -[tm]->* visit x (j+n).
Proof.
 revert n. induction j as [|j IH]; intro n.
 - apply evstep_refl.
 - replace (S j + n) with (j + S n) by lia.
   eapply evstep_trans; [ | apply IH].
   apply evstep_one; apply step_c_spec; reflexivity.
Qed.
Lemma tidy_ok w n u m t k : tidy w n = Ok u m ->
 home w n t k -[tm]->* home u m t k.
Proof.
 revert n. induction w as [|b w IH]; [intros; discriminate | ].
 intro n; cbn [tidy]. destruct (full (index b)) eqn:H; intro J.
 - eapply evstep_trans; [ | exact (IH _ J)].
   unfold home. cbn [pile]. unfold bits at 1. rewrite H.
   rewrite <- Nat.add_assoc. apply move_ones.
 - inversion J; subst; apply evstep_refl.
Qed.

Definition current d q l r n t k :=
 at_cut d q (pile l t) (pile r (ones (n+k))).
Lemma unpack n k : width <= n ->
 ones (n+k) = pile [white] (ones (n-width+k)).
Proof.
 intro H. change (ones (n+k) = join (repeat S1 width) (ones (n-width+k))).
 rewrite join_ones. f_equal. lia.
Qed.

Local Opaque width bits index journey.
Lemma travel_ok t (good:audit t = true) fuel u m ext b :
 forall d q l r n, travel t fuel d q l r n = Ok u m ->
 current d q l r n ext b -[tm]->+ home u m ext b.
Proof.
 induction fuel as [|k IH]; [intros; discriminate|].
 intros [] q l r n.
 - destruct l as [|a l]; [discriminate|].
   pose proof (tile_ok t good L q a (pile l ext) (pile r (ones (n+b)))) as P.
   cbn [travel]. destruct t.[pos L q (index a)] as [p h|p h|];
     [ | |discriminate]; intro H;
     (eapply evstep_progress_trans; [exact P | exact (IH _ _ _ _ _ H)]).
 - destruct r as [|a r].
   + cbn [travel]. destruct q.
     { intro H. eapply progress_evstep_trans;
       [apply climb | exact (tidy_ok _ _ _ _ ext b H)]. }
     all: destruct (width <=? n) eqn:N; [ |discriminate];
        intro H; apply Nat.leb_le in N; specialize (IH _ _ _ _ _ H);
        unfold current in IH; rewrite <- (unpack _ _ N) in IH; exact IH.
   + pose proof (tile_ok t good R q a (pile l ext) (pile r (ones (n+b)))) as P.
     cbn [travel]. destruct t.[pos R q (index a)] as [p h|p h|];
       [ | |discriminate]; intro H;
       (eapply evstep_progress_trans; [exact P | exact (IH _ _ _ _ _ H)]).
Qed.

Definition sound (fn:list block -> nat -> answer) :=
 forall w n u m, fn w n = Ok u m -> Safe u m -> Safe w n.
Lemma advance_ok t : audit t = true -> sound (advance t).
Proof.
 intros good w n u m H U ext k.
 pose proof (travel_ok t good journey u m ext k L C w [] n H) as P.
 change (home w n ext k -[tm]->+ home u m ext k) in P.
 rewrite (halts_evstep_iff _ _ _ (progress_evstep _ _ _ P)). apply U.
Qed.
Lemma many_ok fn : sound fn -> forall j, sound (many fn j).
Proof.
 intros OK j; induction j as [|j IH]; intros w n u m.
 - intro H. inversion H. auto.
 - cbn [many]. destruct (fn w n) as [v p|] eqn:H; try discriminate.
   intros E U. exact (OK _ _ _ _ H (IH _ _ _ _ E U)).
Qed.

Lemma relax w n v p :
 p <= n ->
 (forall ext, exists extra, pile w ext = pile v extra) ->
 Safe v p -> Safe w n.
Proof.
 intros P S H t b. destruct (S t) as [z E].
 unfold home. rewrite E. replace (n+b) with (p+(n-p+b)) by lia.
 apply H.
Qed.
Lemma shorten w n j k :
 Safe (firstn j w) (Nat.min k n) -> Safe w n.
Proof.
 apply relax; [apply Nat.le_min_r | ]. revert w.
 induction j as [|j IH]; intros [|x w] ext; cbn [firstn pile].
 - eexists; reflexivity.
 - eexists; reflexivity.
 - eexists; reflexivity.
 - destruct (IH w ext) as [u E]. exists u. now rewrite E.
Qed.
Lemma batch_ok t : audit t = true -> sound (batch t).
Proof.
 intros good w n u m. unfold batch.
 destruct (many _ _ _ _) as [v p|] eqn:H; try discriminate.
 intro E. injection E as Eu Em. subst u m. intro S.
 exact (many_ok _ (advance_ok _ good) _ _ _ _ _ H (shorten v p keep credit S)).
Qed.
Lemma part_ok t : audit t = true -> forall k j, sound (run_part t k j).
Proof.
 intros good k j w n u m. unfold run_part.
 destruct (many _ _ _ _) as [v p|] eqn:H; try discriminate.
 intros E S. eapply (many_ok _ (batch_ok _ good)); [exact H | ].
 exact (many_ok _ (advance_ok _ good) _ _ _ _ _ E S).
Qed.
Lemma matches_ok v w : matches v w = true ->
 forall ext, exists extra, pile w ext = pile v extra.
Proof.
 revert w. induction v as [|x v IH].
 - intros w H ext. exists (pile w ext). reflexivity.
 - intros [|y w]; [discriminate | ]. cbn [matches].
   unfold same. destruct (list_eq_dec _ _ _) as [E|]; [|discriminate].
   intros J ext. destruct (IH _ J ext) as [u U]. exists u.
   cbn [pile]. now rewrite E,U.
Qed.
Lemma confirmed v w n : confirms v (Ok w n) = true ->
 Safe v credit -> Safe w n.
Proof.
 cbn [confirms]. destruct (credit <=? n) eqn:E; [ |discriminate].
 intro H. apply relax; [now apply Nat.leb_le | now apply matches_ok].
Qed.

Local Transparent limit bits index result_eq slow width.
Lemma audited : audit table = true.
Proof. vm_compute; reflexivity. Qed.

Theorem segment_ok k j u v :
 segment k j u v = true -> Safe v credit -> Safe u credit.
Proof.
 unfold segment. destruct (run_part _ _ _ _ _) as [w n|] eqn:E; [ |discriminate].
 intros H S. apply (part_ok _ audited _ _ _ _ _ _ E). now apply (confirmed _ _ _ H).
Qed.
Print Assumptions segment_ok.
End Sound.
