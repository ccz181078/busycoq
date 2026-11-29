From Coq Require Import List Lia NArith PeanoNat String.
From BusyCoq Require Import Enumerate62 Individual62 TC62 CTL62 Eqb.
From BusyCoq Require Import EnumerateTNF EnumerateInstance EnumerateQueue.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Close Scope sym_scope.
Set Default Goal Selector "!".

Module Enumerate62Proof.
Module N := Enumerate62.TNF_Node.
Module U := TNFSearch BB62.BB62.
Module G := U.P.E.Permute.Flip.Compute.TM.
Module T := TC62.TC62.TM.
Module K := CTL62.CTLDecider62.DHTMFromTM.TM.
Module I := Individual62.Individual62.Enumerate.Permute.Flip.Compute.TM.

Definition states := [A;B;C;D;E;F].
Definition symbols := [S0;S1].
Lemma states_complete q : In q states.
Proof. destruct q; cbn; tauto. Qed.
Lemma symbols_complete s : In s symbols.
Proof. destruct s; cbn; tauto. Qed.
Lemma states_nodup : NoDup states.
Proof. repeat constructor; cbn; intuition discriminate. Qed.
Lemma symbols_nodup : NoDup symbols.
Proof. repeat constructor; cbn; intuition discriminate. Qed.

Local Lemma run_TG tm n x y : T.multistep tm n x y -> G.multistep tm n x y.
Proof. revert tm n x y. cast_run G.multistep_0 G.multistep_S (@G.step_left) (@G.step_right). Qed.
Local Lemma run_GT tm n x y : G.multistep tm n x y -> T.multistep tm n x y.
Proof. revert tm n x y. cast_run T.multistep_0 T.multistep_S (@T.step_left) (@T.step_right). Qed.
Local Lemma run_GK tm n x y : G.multistep tm n x y -> K.multistep tm n x y.
Proof. revert tm n x y. cast_run K.multistep_0 K.multistep_S (@K.step_left) (@K.step_right). Qed.
Local Lemma run_GI tm n x y : G.multistep tm n x y -> I.multistep tm n x y.
Proof. revert tm n x y. cast_run I.multistep_0 I.multistep_S (@I.step_left) (@I.step_right). Qed.
Local Lemma run_IG tm n x y : I.multistep tm n x y -> G.multistep tm n x y.
Proof. revert tm n x y. cast_run G.multistep_0 G.multistep_S (@G.step_left) (@G.step_right). Qed.

Local Lemma halt_at_TG tm h : T.halts_at_trans tm T.c0 h -> G.halts_at_trans tm G.c0 h.
Proof. intros [n H]. inversion H; subst. exists n. econstructor; eauto using run_TG. Qed.
Local Lemma no_TG tm : ~ T.halts tm T.c0 -> ~ G.halts tm G.c0.
Proof. intros H (n&x&R&E). apply H. exists n,x. split; eauto using run_GT. Qed.
Local Lemma no_ctl tm p : decide_nonhalt tm p = true -> ~ G.halts tm G.c0.
Proof.
  intros H (n&x&R&E). apply (decide_nonhalt_spec tm p H), K.halts_halts'.
  exists n,x. split; eauto using run_GK.
Qed.

Definition answer tm := match N.decider tm with T.Halt h => G.Halt h | T.NonHalt => G.NonHalt | T.Unknown => G.Unknown end.
Lemma answer_ok tm : U.P.result_sound tm (answer tm).
Proof.
  unfold answer,N.decider.
  check_decider TC_state.decide TC_state_decide_spec decide_nonhalt no_ctl halt_at_TG no_TG.
Qed.

Definition sym_rank (_ : N.T) := List.length symbols.
Local Notation rank := N.num_undef_trans.
Local Notation qr := N.min_unused_state.

Local Lemma update_eq tm h y a : tm_upd tm h y a = U.P.update tm h y a.
Proof. unfold tm_upd,U.P.update. rewrite tm_simpl_spec'. reflexivity. Qed.

Local Lemma sym_promote o : U.P.promote BB62.BB62.eqb_sym symbols (List.length symbols) o = List.length symbols.
Proof. destruct o; reflexivity. Qed.

Lemma expansion_info x h y : In y (N.expand x h) ->
  exists o d p, In p (U.P.usedq states (S (qr x))) /\ In o (U.P.useds symbols (S (sym_rank x))) /\
    (forall a, N.tm y a = U.P.update (N.tm x) h (o,d,p) a) /\
    rank y = Nat.pred (rank x) /\ qr y = U.P.promote BB62.BB62.eqb_q states (qr x) p /\
    sym_rank y = U.P.promote BB62.BB62.eqb_sym symbols (sym_rank x) o.
Proof.
  destruct x as [tm n m]; unfold N.expand; cbn [qr]; rewrite in_app_iff. intros [J|J].
  - apply in_flat_map in J as (p&P&J). apply in_flat_map in J as (o&O&J).
    apply in_map_iff in J as (d&<-&_). exists o,d,p; cbn [N.tm rank qr sym_rank].
    split; [apply U.P.in_firstn_succ; exact P|].
    split; [exact O|]. split; [apply update_eq|]. split; [reflexivity|]. split.
    + symmetry. apply U.P.promote_seen. exact P.
    + symmetry; apply sym_promote.
  - destruct (skipn m BB62.BB62.all_qs) as [|p r] eqn:E; [contradiction|].
    apply in_flat_map in J as (o&O&J). apply in_map_iff in J as (d&<-&_).
    exists o,d,p; cbn [N.tm rank qr sym_rank].
    split; [|split; [exact O|split; [apply update_eq|split; [reflexivity|split]]]].
    + assert (J : In p (firstn m states ++ [p])) by (apply in_or_app; right; cbn; auto).
      exact (eq_ind_r (fun l => In p l) J (U.P.firstn_next m states p r E)).
    + symmetry. apply U.P.promote_fresh. intro J.
      assert (E' : skipn m states = p::r) by exact E.
      assert (ND : NoDup (firstn m states ++ p::r)) by (rewrite <- E',firstn_skipn; exact states_nodup).
      eapply NoDup_remove_2; [exact ND|apply in_or_app; now left].
    + symmetry; apply sym_promote.
Qed.

Local Ltac into_choices o d :=
  apply in_flat_map; exists o; split; [apply symbols_complete|];
  apply in_map_iff; exists d; split; [reflexivity|destruct d; cbn; auto].

Lemma expansion_all x h o d p : In p (U.P.usedq states (S (qr x))) ->
  In o (U.P.useds symbols (S (sym_rank x))) ->
  exists y, In y (N.expand x h) /\ forall a, N.tm y a = U.P.update (N.tm x) h (o,d,p) a.
Proof.
  destruct x as [tm n m]. cbn [qr]. unfold U.P.usedq. intros P _.
  destruct (in_dec BB62.BB62.eqb_q p (firstn m states)) as [Q|Q].
  - exists (N.Build_T (tm_upd tm h (o,d,p)) (Nat.pred n) m). split; [|apply update_eq].
    unfold N.expand. apply in_or_app; left. apply in_flat_map; exists p; split; [exact Q|]. into_choices o d.
  - destruct (skipn m BB62.BB62.all_qs) as [|a r] eqn:E.
    { assert (E' : skipn m states = []) by exact E.
      pose proof (firstn_skipn m states) as J. rewrite E',app_nil_r in J.
      rewrite J in Q. contradiction Q; apply states_complete. }
    pose proof (eq_ind (firstn (S m) states) (fun l => In p l) P _ (U.P.firstn_next m states a r E)) as P'.
    clear P. rename P' into P. rewrite in_app_iff in P. cbn in P.
    destruct P as [P|[<-|[]]]; [contradiction|].
    exists (N.Build_T (tm_upd tm h (o,d,a)) (Nat.pred n) (S m)). split; [|apply update_eq].
    unfold N.expand. apply in_or_app; right. rewrite E. into_choices o d.
Qed.

Lemma expansion_len x h : List.length (N.expand x h) <= 31.
Proof.
  destruct x as [tm n m]. unfold N.expand. rewrite app_length.
  assert (Bnd : List.length (firstn m BB62.BB62.all_qs) <= 6)
    by (rewrite length_firstn; cbn [BB62.BB62.all_qs List.length]; lia).
  assert (H : forall f : Sym -> dir -> N.T,
    List.length (flat_map (fun o => List.map (f o) [L;R]) symbols) <= 4).
  { intro f. cbn [symbols flat_map List.map app List.length]; lia. }
  eapply Nat.le_trans with (m := List.length (firstn m BB62.BB62.all_qs) * 4 + 4); [|lia].
  apply Nat.add_le_mono; [apply flat_map_length_bound; intros; apply H|].
  destruct (skipn m BB62.BB62.all_qs); [cbn; lia|apply H].
Qed.

Lemma init_wf : U.node_wf N.tm rank qr sym_rank states symbols N.node0.
Proof.
  split; [reflexivity|]. unfold U.P.support.
  split; [cbn; tauto|]. split; [cbn; tauto|].
  intros q s o d p H. destruct q,s; cbn in H; try discriminate;
    inversion H; subst; cbn; tauto.
Qed.

Lemma init_covers tm : tm (A,S0) = Some (S1,R,B) -> U.P.E.is_child_of tm (N.tm N.node0).
Proof. intros H [q s]. destruct q,s; cbn; auto. Qed.

Lemma init_budget : weight rank N.node0 <= N.to_nat MAXT.
Proof.
  assert ((32^11 <= MAXT)%N) as H by (vm_compute; discriminate).
  assert (J : N.to_nat (32^11) <= N.to_nat MAXT).
  { apply Nat.compare_le_iff. rewrite <- N2Nat.inj_compare. exact H. }
  rewrite N2Nat.inj_pow in J. exact J.
Qed.

Local Notation kids := (U.children N.tm rank N.expand answer).
Local Notation keep := (U.hold N.tm answer).
Local Notation fuel := (fun q : N.SearchQueue => N.length_tail (fst q)).

Lemma step_agrees (b : bool) (q : N.SearchQueue) :
  (if b then N.SearchQueue_upd_bfs N.decider q else N.SearchQueue_upd N.decider q) =
  EnumerateQueue.step kids keep b q.
Proof.
  destruct q as [[|x p] a]; [destruct b; reflexivity|].
  destruct b; cbn [N.SearchQueue_upd_bfs N.SearchQueue_upd EnumerateQueue.step];
    unfold U.children,U.hold,answer; destruct (N.decider (N.tm x)); try reflexivity;
    unfold N.expand'; destruct (Eqb.eqb (rank x) 1); reflexivity.
Qed.

Lemma queue_agrees (b : bool) q n :
  N.get_SQ (N_iter_until (if b then N.SearchQueue_upd_bfs N.decider else N.SearchQueue_upd N.decider) (inl q) n) =
  steps kids keep b q n.
Proof.
  destruct b; unfold steps;
    [rewrite (iter_until_ext _ _ _ _ (step_agrees true))|rewrite (iter_until_ext _ _ _ _ (step_agrees false))];
    reflexivity.
Qed.

Lemma frontier_agrees : q_0 = U.frontier N.tm rank N.expand answer N.node0 fuel.
Proof.
  unfold q_0,U.frontier. rewrite N2Nat.inj_iter.
  assert (B : forall q, N.SearchQueue_upds_bfs N.decider q = breadth kids keep q (fuel q)).
  { intro q. unfold N.SearchQueue_upds_bfs,breadth. rewrite <- queue_agrees with (b:=true).
    destruct (N.get_SQ (N_iter_until (N.SearchQueue_upd_bfs N.decider) (inl q) (fuel q))); reflexivity. }
  change (Nat.iter 4 (N.SearchQueue_upds_bfs N.decider) N.root_1RB =
    Nat.iter 4 (fun r => breadth kids keep r (fuel r)) N.root_1RB).
  generalize 4 as n. induction n; [reflexivity|].
  exact (eq_trans (B (Nat.iter n (N.SearchQueue_upds_bfs N.decider) N.root_1RB))
    (f_equal (fun r => breadth kids keep r (fuel r)) IHn)).
Qed.

Local Lemma parse_trans x tail : trans_from_str (String.append (Trans_to_str x) tail) = (tail,x).
Proof. destruct x as [[[a d] p]|]; [destruct a,d,p|]; reflexivity. Qed.

Local Lemma parse_row tm q tail :
  Q_from_str (String.append (TM_Q_to_str tm q) tail) = (skip_sep tail,tm (q,S0),tm (q,S1)).
Proof. unfold Q_from_str,TM_Q_to_str. now rewrite string_app_assoc,!parse_trans. Qed.

Lemma decode_encode tm h : TM_from_str (TM_to_str tm) h = tm h.
Proof.
  unfold TM_from_str,TM_to_str. rewrite <- (string_app_nil (TM_Q_to_str tm F)).
  repeat (rewrite parse_row; cbn [skip_sep String.append]). destruct h as [[] []]; reflexivity.
Qed.

Definition holdout_list := show_holdout (N.SearchQueue_upds N.decider q_0 MAXT).
Local Notation encode := (fun x : N.T => TM_to_str (N.tm x)).

Lemma output_agrees : holdout_list = List.map encode (U.output N.tm rank N.expand answer N.node0 fuel MAXT).
Proof.
  unfold holdout_list,show_holdout,N.SearchQueue_upds,U.output,drained,U.frontier_nodes.
  rewrite (queue_agrees false),frontier_agrees.
  generalize (U.frontier_acc N.tm rank N.expand answer N.node0 fuel).
  destruct (U.frontier N.tm rank N.expand answer N.node0 fuel) as [p a].
  cbn [fst snd]. now intros ->.
Qed.

Lemma part_agrees l n : holdout_i l n = List.map encode (U.part N.tm rank N.expand answer N.node0 fuel MAXT l n).
Proof.
  unfold holdout_i,show_holdout,N.SearchQueue_upds,q_i,U.part,drained,U.frontier_nodes.
  now rewrite (queue_agrees false),frontier_agrees,U.frontier_acc.
Qed.

Theorem holdout_chunks sizes : List.length (fst q_0) <= fold_right Nat.add 0 sizes ->
  holdout_list = List.concat (rev (List.map (fun '(l,n) => holdout_i l n) (intervals 0 sizes))).
Proof.
  rewrite frontier_agrees,output_agrees. intro B.
  rewrite (@U.output_chunks N.T N.tm rank qr sym_rank states symbols
    states_complete symbols_complete states_nodup symbols_nodup N.expand answer answer_ok
    expansion_info expansion_all expansion_len N.node0 fuel MAXT init_wf init_budget sizes B).
  rewrite map_blocks,map_map. f_equal. f_equal. apply map_ext. intros [l n]. symmetry. apply part_agrees.
Qed.

Lemma halts_agree tm : I.halts tm I.c0 <-> G.halts tm G.c0.
Proof. split; intros (n&x&R&E); exists n,x; split; eauto using run_IG,run_GI. Qed.

Definition subtree_known tm := forall u, (forall h, tm h = None \/ u h = tm h) ->
  I.halts u I.c0 \/ ~ I.halts u I.c0.

Theorem enumerate_correct :
  Forall (fun s => subtree_known (TM_from_str s)) holdout_list ->
  forall tm, I.halts tm I.c0 \/ ~ I.halts tm I.c0.
Proof.
  rewrite output_agrees. intro H.
  assert (Hout : Forall (U.node_good N.tm) (U.output N.tm rank N.expand answer N.node0 fuel MAXT)).
  { apply Forall_forall. intros x X u C.
    pose proof (@List.in_map N.T string encode _ x X) as Hin.
    pose proof ((proj1 (@Forall_forall string _ _)) H _ Hin) as V.
    unfold U.P.Decided. rewrite <- (halts_agree u). apply (V u).
    intro h. rewrite (decode_encode (N.tm x) h). exact (C h). }
  intro tm. rewrite (halts_agree tm).
  exact (@U.output_decides N.T N.tm rank qr sym_rank states symbols
    states_complete symbols_complete states_nodup symbols_nodup N.expand answer answer_ok
    expansion_info expansion_all expansion_len N.node0 fuel MAXT init_wf init_budget init_covers Hout tm).
Qed.

End Enumerate62Proof.
