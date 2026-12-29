(* Additional tape rules for the exact equalities. Configuration words and
   ordinary cases are those of WordRunW. Lists here are newest first. *)
From BusyCoq Require Import Individual62 WordRunBase WordRunW.
From Coq Require Import Lia List PeanoNat.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope sym_scope.

Module Edges.
Local Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).

(* Discharging an empty left block while the right side has a middle word. *)
Lemma turn_empty c h m l r :
  sEL1 (L01 *> L20 *> WQ^^(c+1) *> l)
       (R14 *> WP^^h *> R3 *> WP^^(m+1) *> R13 *> r) -->*
  sEL1 (WQ^^c *> l)
       (R14 *> R3 *> R13^^(h+2) *> R12 *> R13^^m *> R12 *> R3 *> r).
Proof.
  go el1_01_20.
  replace (WP *> WP *> WP^^h *> R3 *> WP^^(m+1) *> R13 *> r)
    with (enc [h+2] (WP^^(m+1) *> R13 *> r)).
  2: { cbn [enc]. replace (h+2) with (S (S h)) by lia. rewrite !pow_S. reflexivity. }
  go sweep_enc. go sweep_P. rewrite (Nat.add_1_r m),(pow_S WQ m).
  go r13_entry. go flush. rewrite (Nat.add_1_r c),(pow_S WQ c).
  go el1_10_00_Q. apply evstep_refl.
Qed.
Lemma grow_snoc c p a ms t : pos ms ->
  sEL1 0inf (R12 *> WP^^p *> R3 *> enc (ms ++ [a]) (R13^^c *> t)) -->*
  sEL1 0inf (R12 *> WP^^(p+c) *> R3 *> enc (ms ++ [a+c]) t).
Proof.
  intro P. go (hub_multi c p _ (vmids_snoc _ a P)).
  assert (EA : bA c p (ms ++ [a]) = p+c) by (unfold bA;destruct ms;reflexivity).
  assert (EM : bM c (ms ++ [a]) = ms ++ [a+c]).
  { unfold bM. destruct (ms ++ [a]) eqn:X; [destruct ms;discriminate|].
    rewrite <- X, addLast_snoc. reflexivity. }
  rewrite EA,EM. apply evstep_refl.
Qed.
Lemma join_enc ms a t : enc ms (WP^^a *> R3 *> t) = enc (ms ++ [a]) t.
Proof. rewrite enc_app. reflexivity. Qed.
Lemma empty_aux H a ms h m r : pos ms -> 1<=a ->
  sEL1 (L01 *> L20 *> WQ^^a *> revL ms (L20 *> WQ^^H *> 0inf))
       (R14 *> WP^^h *> R3 *> WP^^(m+1) *> R13 *> r) -->*
  sEL1 0inf (R12 *> WP^^(H+(h+2)) *> R3 *>
     enc (ms ++ [a+(h+2)]) (R12 *> R13^^m *> R12 *> R3 *> r)).
Proof.
  intros P L. replace a with (a-1+1) at 1 by lia.
  go turn_empty. go (chain_H ms P).
  replace (a-1+1) with a by lia. rewrite join_enc.
  apply grow_snoc,P.
Qed.
Lemma empty_join H a ms h m r : pos ms -> 1<=a ->
  sEL1 (L01 *> L20 *> WQ^^a *> revL ms (L20 *> WQ^^H *> 0inf))
       (R14 *> WP^^h *> R3 *> WP^^(S m+1) *> R13 *> r) -->*
  sEL1 0inf (R12 *> WP^^(H+(h+2)+1) *> R3 *>
    enc ms (WP^^(a+(h+2)+1) *> R12 *> R3 *> R13^^m *> R12 *> R3 *> r)).
Proof.
  intros P L. go (empty_aux H a ms h (S m) r P L). rewrite (pow_S R13 m).
  replace (a+(h+2)) with (a+(h+2)-1+1) at 1 by lia.
  go (hub12_step1 (H+(h+2)) (a+(h+2)-1) ms (R13^^m *> R12 *> R3 *> r) P). apply finish_eq.
  replace (a+(h+2)-1+2) with (a+(h+2)+1) by lia. reflexivity.
Qed.

Lemma x1_eq k ms w : pos ms -> 1<=w ->
  exists t, 1<=t /\
   st ((ms ++ [w]) ++ [bf (k+2)]) 1 (baseT (k+2)) -->*
   st (t :: ms ++ [w+bf (k+2)+1]) 2 (baseT (k+2)).
Proof.
  intros P V. set (p:=bf (k+2)). set (q:=bf (k+1)).
  pose proof (bfk2 k). fold p q in H.
  set (h:=list_sum (ms++[w])+p-1).
  exists (h+(p-1+2)+1+1+q+2). split;[lia|].
  eapply chain;[eapply (x1_climb k (ms++[w]) p); [apply pos_app;[exact P|repeat constructor;lia]|lia]|reflexivity|].
  fold p q h. rewrite Nat.sub_diag,revL_app. cbn [revL].
  change (WQ^^0 *> ?z) with z. replace (q+3) with (S (S q)+1) by lia.
  go (empty_join h w ms (p-1) (S q) (baseT (k+1)) P V).
  rewrite (pow_S R13 q).
  replace (w+(p-1+2)+1) with (w+p+2) by lia.
  eapply chain;[eapply (hub12_step2 _ (w+p) ms _ P)|reflexivity|].
  replace (enc (ms ++ [w+p+1;2]) (R13^^q *> R12 *> R3 *> baseT (k+1)))
    with (enc (ms ++ [w+p+1]) (WP^^2 *> R3 *> R13^^q *> R12 *> R3 *> baseT (k+1)))
      by (rewrite !enc_app;reflexivity).
  eapply chain; [eapply (finish_climb (k+1) q _ 2 (ms++[w+p+1]));
                 [apply pos_app;[exact P|repeat constructor;lia]|fold q;lia]|reflexivity|].
  apply finish_eq. fold q. replace (2+q-q) with 2 by lia. replace (S (k+1)) with (k+2) by lia.
  reflexivity.
Qed.
Lemma m1_eq k ms w : pos ms -> 1<=w ->
  exists t, 1<=t /\
   st (ms++[w]) (bf (k+3)+1) (tM1 k) -->*
   st (t :: ms ++ [w+bf (k+4)]) (bf (k+1)+5) (baseT (k+1)).
Proof.
  intros P V. set (p:=bf (k+2)). set (c:=bf (k+3)).
  pose proof (bfk4 k). fold p c in H.
  set (h:=list_sum (ms++[w])+(c+1)-2).
  exists (2*(h+(p+c+2)+1)+list_sum ms+(w+bf (k+4))+p+1). split;[lia|].
  eapply chain;[eapply (M1_climb k (ms++[w]) (c+1)); [apply pos_app;[exact P|repeat constructor;lia]|lia]|reflexivity|].
  fold p c h. replace (c+1-c-1) with O by lia. rewrite revL_app. cbn [revL].
  change (WQ^^0 *> ?z) with z.
  go (empty_join h w ms (p+c) 0 (baseT (k+2)) P V).
  change (R13^^0 *> ?z) with z. replace (w+(p+c+2)+1) with (w+bf (k+4)+1) by lia.
  eapply chain;[eapply (m2_finish k _ (w+bf (k+4)) ms P);lia|reflexivity|].
  apply evstep_refl.
Qed.

(* Two crossing turns with a nonempty middle. *)
Lemma first_one p m l r : 1<=m ->
  sARB l (WP^^(p+1) *> R3 *> WP^^m *> R3 *> R12 *> R13 *> r) -->*
  sEL1 l (R14 *> WP^^p *> R3 *> WP^^(m+1) *> R12 *> R3 *> r).
Proof.
  intro M. go sweep_P. go b_ARB_r3. go sweep_P.
  replace m with (S (m-1)) at 1 by lia. rewrite (pow_S WQ (m-1)). go r3_r12_r13_turn.
  eapply chain; [eapply (revL_step [] (Forall_nil _))|reflexivity|].
  cbn [enc]. go sweep_Q. apply finish_eq. replace (m-1+1) with m by lia.
  rewrite (Nat.add_1_r m), (pow_S' WP m). reflexivity.
Qed.
Lemma second_one p m l r :
  sARB l (WP^^(p+1) *> R3 *> WP^^(m+2) *> R12 *> R3 *> R13 *> r) -->*
  sEL1 l (R14 *> WP^^p *> R3 *> WP^^(m+1) *> R3 *> WP^^2 *> R3 *> r).
Proof.
  go sweep_P. go b_ARB_r3. go sweep_P. replace (m+2) with (S (S m)) by lia.
  rewrite (pow_S WQ (S m)), (pow_S WQ m). go r12_r3_r13_turn.
  eapply chain; [eapply (revL_step [] (Forall_nil _))|reflexivity|].
  cbn [enc]. go sweep_Q. apply evstep_refl.
Qed.
Lemma x1_advance ms w f r : pos ms -> 1<=f -> f<=w ->
  st (ms++[w]) 1 (R13^^f *> R12 *> R13 *> r) -->*
  sEL1 (L01 *> WQ^^(w-f) *> revL ms (L20 *> WQ^^(list_sum ms+w-1) *> 0inf))
       (R14 *> WP^^(f-1) *> R3 *> WP^^(f+1+1) *> R12 *> R3 *> r).
Proof.
  intros P F X. go enter_x1. eatt ms w.
  set (L:=revL ms (L20 *> WQ^^(list_sum ms+w-1) *> 0inf)).
  replace f with (S (f-1)) at 1 by lia. rewrite (pow_S R13 (f-1)).
  replace w with (S (w-1)) at 1 by lia. rewrite (pow_S WQ (w-1)).
  go x1_entry.
  replace (w-1) with (f-1+(w-f)) by lia.
  replace (R13^^(f-1)) with (R13^^(f-1+0)) by (rewrite Nat.add_0_r;reflexivity).
  change (WP *> R3 *> WP *> WP *> R3 *> ?t) with (WP^^1 *> R3 *> enc [2] t).
  eapply chain; [eapply (subhub_multi (f-1) 1 [2] ltac:(lia) I (w-f) 0)|reflexivity|].
  cbn [bA bM addLast enc]. change (R13^^0 *> ?t) with t.
  replace (1+(f-1)) with (f-1+1) by lia. replace (2+(f-1)) with (f+1) by lia.
  apply first_one;lia.
Qed.
Lemma reflect_p p l r :
  sEL1 (L01 *> WQ *> l) (R14 *> WP^^p *> r) -->*
  sARB (L01 *> l) (WP^^(p+2) *> r).
Proof. go subhub_reflect. apply finish_eq. replace (p+2) with (S (S p)) by lia.
  rewrite (pow_S WP (S p)),(pow_S WP p). reflexivity.
Qed.
Lemma m2_one_halt k ms w : pos ms -> bf (k+4)<=w ->
  halts tm (st (ms++[w]) 1 (tM2 k)).
Proof.
  intros P X. pose proof (bf_k4_ge k).
  set (d:=bf (k+4)) in *.
  assert (C : exists l r, st (ms++[w]) 1 (tM2 k) -->* sARA (L01 *> l) r).
  2:{ destruct C as (l&r&C). eapply halts_evstep;[apply halts_01|exact C]. }
  do 2 eexists. unfold tM2. fold d.
  eapply chain; [eapply (x1_advance ms w (d-1));[exact P|lia|lia]|reflexivity|].
  replace (w-(d-1)) with (S (w-d)) by lia. rewrite (pow_S WQ (w-d)).
  go reflect_p. replace (d-1-1+2) with d by lia. replace (d-1+1+1) with (d+1) by lia.
  rewrite baseT_split3.
  eapply chain;[eapply (halt_turn [d] d)|reflexivity|].
  cbn [revL]. go el1_00_r14. go sara_sweep_Q. go ara_20_r12. go sara_sweep_Q.
  apply evstep_refl.
Qed.

Lemma flush_exit r : sEL1 (L10 *> 0inf) r -->* sEL1 0inf (R12 *> r).
Proof.
  change (L10 *> 0inf) with (0 >> L00 *> 0inf).
  go b_EL1_0s. go b_ARA_00. go b_DL_nil. apply evstep_refl.
Qed.
Lemma second_flush ms a r : 1<=a ->
  sARA (L00 *> WQ^^a *> revL ms 0inf) r -->*
  sEL1 0inf (R12 *> encS ms (R13^^a *> r)).
Proof.
  intro A. destruct a as [|a];[lia|].
  rewrite (pow_S WQ a), (pow_S' R13 a). go b_ARA_00.
  change (WQ *> ?t) with (L00 *> 0 >> L00 *> t).
  go b_DL_00. go b_DL_0s.
  change (0 >> L00 *> ?t) with (L10 *> t).
  change ([0]^^3 *> 1 >> 0 >> ?t) with (R13 *> t).
  go flush. apply flush_exit.
Qed.

Lemma partial_step a c H ms r : 2<=a -> 1<=c -> pos ms ->
  sARB (L01 *> WQ^^c *> revL ms (L20 *> WQ^^H *> 0inf)) (WP *> R13^^a *> r) -->*
  sEL1 0inf (R12 *> WP^^(H+a-1) *> R3 *> enc ((ms++[c])++[a]) r).
Proof.
  intros A C P. destruct a as [|[|a]];[lia|lia|].
  rewrite (pow_S R13 (S a)).
  change (WP *> R13 *> ?t) with (WP^^(0+1) *> R13 *> t).
  go bounce01. change (R13^^0 *> ?t) with t.
  go (chain_H ms P). go hub_entry. rewrite <- (pow_S WP H).
  go sweep_P. go b_ARB_r3. go sweep_enc. go sweep_P.
  destruct c as [|c];[lia|]. rewrite (pow_S R13 a).
  replace (S c+1) with (S (S c)) by lia. rewrite (pow_S WQ (S c)),(pow_S WQ c).
  go r12_r3_r13_turn.
  eapply chain; [eapply (chain_H ms P (H+1) c)|rewrite (Nat.add_1_r H); reflexivity|].
  change (WP *> WP *> R3 *> ?t) with (WP^^2 *> R3 *> t). rewrite !join_enc.
  eapply chain; [eapply (grow_snoc a (H+1) 2 (ms++[c+1]));[apply pos_app;[assumption|repeat constructor;lia]]|reflexivity|].
  apply finish_eq. replace (H+S (S a)-1) with (H+1+a) by lia. rewrite (Nat.add_1_r c). reflexivity.
Qed.
Lemma partial_eat ms a r : pos ms -> ms <> [] -> 2<=a ->
  sEL1 0inf (R12 *> encS ms (R13^^a *> r)) -->*
  sEL1 0inf (R12 *> WP^^(list_sum ms+a-2) *> R3 *> enc (ms++[a]) r).
Proof.
  intros P N A. destruct ms as [|c ms _] using rev_ind;[contradiction|].
  apply Forall_app in P. destruct P as [P V]. inversion V as [|? ? C _];subst.
  go b_EL1_nil. eatt ms c.
  go (partial_step a c (list_sum ms+c-1) ms r A C P).
  apply finish_eq. rewrite list_sum_app. change (list_sum [c]) with (c+O).
  replace (list_sum ms+(c+O)+a-2) with (list_sum ms+c-1+a-1) by lia. reflexivity.
Qed.

Lemma m2_eq k ms w : pos ms -> 2<=w ->
  exists js, pos js /\ st (ms++[w]) (bf (k+4)) (tM2 k) -->*
   st (js++((ms++[w])++[2*bf (k+4)])) (bf (k+1)+5) (baseT (k+1)).
Proof.
  intros P W. pose proof (bf_k4_ge k) as K. pose proof (bfk2 k) as B.
  assert (T:3<=bf (k+2)) by (apply bf_ge3;lia).
  assert (Q:pos (ms++[w])) by (apply pos_app; [exact P|repeat constructor;lia]).
  set (d:=bf (k+4)) in *.
  set (H:=list_sum (ms++[w])+(d-1)-1). set (p:=list_sum (H::ms)+w-2).
  set (hs:=(p+1)::H::ms++[w]). set (z:=list_sum hs+2*d-2).
  assert (PH:pos (H::ms)) by (apply pos_cons;[unfold H;lia|exact P]).
  assert (Ps:pos hs) by (repeat apply pos_cons; [lia|unfold H;lia|exact Q]).
  exists [z+(bf (k+2)-3)+2;p+1;H]. split;[repeat constructor;unfold H;lia|].
  ent. eatt (ms++[w]) (d-1).
  fold H. rewrite revL_app. cbn [revL].
  change (revL ms (L20 *> WQ^^H *> 0inf)) with (revL (H::ms) 0inf).
  unfold tM2. fold d.
  change (WP *> R3 *> ?t) with (WP^^1 *> R3 *> enc [] t).
  replace (d-1) with (d-1+0) by lia.
  eapply chain; [eapply (subhub_multi (d-1) 1 [] ltac:(lia) I 0 0)|reflexivity|].
  cbn [bA bM enc]. change (WQ^^0 *> ?t) with t. change (R13^^0 *> ?t) with t.
  go r12_step1. go el1_01_20. rewrite baseT_split3.
  replace (WP *> WP *> WP^^(1+2*(d-1)) *> R12 *> R3 *> R12 *> R3 *> R13 *> R13 *> R13 *> tTk k)
    with (enc [] (WP^^(2*d+1) *> R12 *> R3 *> R12 *> R3 *> R13 *> R13 *> R13 *> tTk k)).
  2:{ cbn [enc]. replace (2*d+1) with (S (S (1+2*(d-1)))) by lia.
      rewrite (pow_S WP (S (1+2*(d-1)))), (pow_S WP (1+2*(d-1))). reflexivity. }
  go (halt_turn [] (2*d)). cbn [revL]. go el1_00_r14. go sara_sweep_Q.
  eapply chain;[eapply (second_flush (H::ms) w);lia|reflexivity|].
  eapply chain;[eapply (partial_eat (H::ms) w);[exact PH|discriminate|exact W]|reflexivity|].
  fold p. go sweep_to_arb. go r2_r12_flush.
  change (WP *> WP^^5 *> ?t) with (WP^^6 *> t).
  cbn [app]. fold hs.
  eapply chain;[eapply (flush hs (2*d) 0inf)|reflexivity|]. go flush_exit.
  eapply chain;[eapply (partial_eat hs (2*d));[exact Ps|unfold hs;discriminate|lia]|reflexivity|].
  unfold tTk. fold z.
  eapply chain; [eapply (finish_climb k (bf (k+2)-3) z 6 (hs++[2*d]));
           [apply pos_app;[exact Ps|repeat constructor;lia]|lia]|reflexivity|].
  apply finish_eq. replace (6+(bf (k+2)-3)-bf k) with (bf (k+1)+5) by lia.
  replace (S k) with (k+1) by lia. reflexivity.
Qed.

Lemma left_drain ms H n r : pos ms -> 1<=n ->
  sARB (L01 *> revL ms (L20 *> WQ^^H *> 0inf))
       (WP^^n *> R3 *> R13 *> R13 *> r) -->*
  sEL1 0inf (R12 *> WP^^(2*H+list_sum ms) *> R3 *> enc (ms++[n+3]) r).
Proof.
  intros P N. destruct (revL_split_head H ms) as (xs&c&E&F). unfold s0 in E. rewrite E.
  eapply chain; [eapply (step_00 n []);[lia|constructor]|reflexivity|].
  cbn [coreM enc]. eapply chain; [eapply (drain_00 (n+2) []);[lia|constructor]|reflexivity|].
  cbn [coreA coreM enc]. rewrite F. eapply chain;[eapply (hub_drain H ms _ P)|reflexivity|].
  apply finish_eq. replace (n+2+1) with (n+3) by lia. rewrite enc_app. reflexivity.
Qed.
Lemma left_drain_cons ms H n us b r : pos ms -> 1<=n -> pos us -> 1<=b ->
  sARB (L01 *> revL ms (L20 *> WQ^^H *> 0inf))
       (WP^^n *> R3 *> enc (us++[b]) (R13 *> R13 *> r)) -->*
  sEL1 0inf (R12 *> WP^^(2*H+list_sum ms) *> R3 *>
    enc (((ms++[n+1])++us)++[b+2]) r).
Proof.
  intros P N U B. destruct (revL_split_head H ms) as (xs&c&E&F). unfold s0 in E. rewrite E.
  assert (V:forall j,1<=j -> pos (us++[j])) by
    (intros; apply pos_app; [exact U|repeat constructor;lia]).
  assert (K:forall j,coreM (us++[j])=us++[j+1]).
  { intro j. unfold coreM. destruct (us++[j]) eqn:J;[destruct us;discriminate|].
    rewrite <- J,addLast_snoc. reflexivity. }
  assert (L: (match us++[b] with [] => 2 | _ => 1%nat end)=1%nat) by (destruct us;reflexivity).
  assert (L': coreA (n+1) (us++[b+1])=n) by (destruct us;cbn [coreA app];lia).
  eapply chain; [eapply (step_00 n (us++[b]));[lia|apply V;lia]|reflexivity|].
  rewrite K,L. eapply chain; [eapply (drain_00 (n+1) (us++[b+1]));[lia|apply V;lia]|reflexivity|].
  rewrite L',K,F. eapply chain;[eapply (hub_drain H ms _ P)|reflexivity|].
  apply finish_eq. replace (b+1+1) with (b+2) by lia. rewrite !enc_app. reflexivity.
Qed.

Lemma m1_one_start k ms w : pos ms -> bf (k+2)+2<=w ->
  st (ms++[w]) 1 (tM1 k) -->*
  sARB (L01 *> WQ^^(w-bf (k+2)-2) *> revL ms (L20 *> WQ^^(list_sum ms+w-1) *> 0inf))
       (WP^^(bf (k+2)+2) *> R3 *> enc [bf (k+2)+1;2]
        (R13^^(bf (k+1)) *> R12 *> R3 *> baseT (k+1))).
Proof.
  intros P X. assert (V:3<=bf (k+2)) by (apply bf_ge3;lia).
  unfold tM1. set (p:=bf (k+2)) in *. set (q:=bf (k+1)).
  replace (q+2) with (S (S q)) by lia.
  rewrite (pow_S R13 (S q)),(pow_S R13 q).
  eapply chain; [eapply (x1_advance ms w p); [exact P|lia|lia]|reflexivity|].
  replace (w-p) with (S (w-p-1)) at 1 by lia. rewrite (pow_S WQ (w-p-1)).
  go reflect_p. replace (p-1+2) with (p+1) by lia. replace (p+1+1) with (p+2) by lia.
  go second_one. replace (w-p-1) with (S (w-p-2)) by lia. rewrite (pow_S WQ (w-p-2)).
  go reflect_p. apply evstep_refl.
Qed.

Lemma m1_one_small k ms w : pos ms -> bf (k+2)+2<=w -> w+2<=bf (k+3) ->
  exists z, 1<=z /\ st (ms++[w]) 1 (tM1 k) -->*
  st (z :: ms++[w+1;bf (k+2)+1]) 2 (baseT (k+2)).
Proof.
  intros P X Y. pose proof (bfk3 k). set (p:=bf (k+2)) in *. set (q:=bf (k+1)) in *.
  set (n:=w-p-2). assert (N:n+2<=q) by (unfold n;lia).
  set (H0:=list_sum ms+w-1).
  exists (2*H0+list_sum ms+(q-n-2)+2). split; [lia|].
  eapply chain;[eapply (m1_one_start k ms w P X)|reflexivity|]. fold p q n H0.
  replace (R13^^q) with (R13^^(n+(q-n))) by (f_equal;lia).
  replace (WQ^^n) with (WQ^^(n+0)) by (rewrite Nat.add_0_r;reflexivity).
  eapply chain;[eapply (subhub_multi n (p+2) [p+1;2] ltac:(lia) ltac:(cbn [vmids];auto;lia) 0 (q-n));cbn [vmids];auto;lia|reflexivity|].
  cbn [bA bM addLast]. change (WQ^^0 *> ?t) with t.
  replace (p+2+n) with w by (unfold n;lia).
  replace (q-n) with (S (S (q-n-2))) at 1 by lia.
  rewrite (pow_S R13 (S (q-n-2))), (pow_S R13 (q-n-2)).
  eapply chain;[eapply (left_drain_cons ms H0 w [p+1] (2+n));[exact P|lia|repeat constructor;lia|lia]|reflexivity|].
  rewrite <- !app_assoc. cbn [app].
  replace (enc (ms++[w+1;p+1;2+n+2]) (R13^^(q-n-2) *> R12 *> R3 *> baseT (k+1)))
    with (enc (ms++[w+1;p+1]) (WP^^(2+n+2) *> R3 *> R13^^(q-n-2) *> R12 *> R3 *> baseT (k+1)))
    by (rewrite !enc_app;reflexivity).
  eapply chain;[eapply (finish_climb (k+1) (q-n-2) _ (2+n+2) (ms++[w+1;p+1]));
      [apply pos_app; [exact P|repeat constructor;lia]|fold q;lia]|reflexivity|].
  apply finish_eq. fold q. replace (2+n+2+(q-n-2)-q) with 2 by lia.
  replace (S (k+1)) with (k+2) by lia. reflexivity.
Qed.

Definition tM3 k :=
  R13^^(bf (k+3)) *> R12 *> R13^^(bf (k+2)+1) *> R12 *> R13 *> R12 *> R3 *> baseT (k+2).
Lemma m1_one_big k ms w : pos ms -> bf (k+3)+1<=w ->
  st (ms++[w]) 1 (tM1 k) -->*
  st ((list_sum ms+w)::ms) (w-bf (k+3)) (tM3 k).
Proof.
  intros P X. pose proof (bfk3 k).
  set (p:=bf (k+2)) in *. set (q:=bf (k+1)) in *. set (c:=bf (k+3)) in *.
  set (H0:=list_sum ms+w-1).
  eapply chain; [eapply (m1_one_start k ms w P);fold p;lia|reflexivity|]. fold p q H0.
  replace (w-p-2) with (q+(w-c)) by lia.
  replace (R13^^q) with (R13^^(q+0)) by (rewrite Nat.add_0_r;reflexivity).
  eapply chain; [eapply (subhub_multi q (p+2) [p+1;2] ltac:(lia) ltac:(cbn [vmids];auto;lia) (w-c) 0);cbn [vmids];auto;lia|reflexivity|].
  cbn [bA bM addLast enc]. change (R13^^0 *> ?t) with t.
  replace (p+2+q) with c by lia. set (L:=L01 *> WQ^^(w-c) *> revL ms (L20 *> WQ^^H0 *> 0inf)).
  go sweep_P. go b_ARB_r3. go sweep_P. go b_ARB_r3. go wrap.
  eapply chain;[eapply (climb_to (k+1) 1 (2+q));fold q;lia|reflexivity|].
  replace (k+1+1) with (k+2) by lia.
  replace (L20 *> WQ^^(p+1) *> L20 *> WQ^^c *> L)
    with (revL [p+1] (L20 *> WQ^^(c-1+1) *> L)) by (cbn [revL];replace (c-1+1) with c by lia;reflexivity).
  eapply chain;[eapply (revL_step [p+1]);repeat constructor;lia|reflexivity|].
  go sweep_Q. unfold L. replace (w-c) with (S (w-c-1)) at 1 by lia.
  rewrite (pow_S WQ (w-c-1)). go reflect_p.
  replace (c-1+2) with (c+1) by lia.
  eapply chain;[eapply (chain13 [c+1;p+1] 1)|reflexivity|]. cbn [encS].
  replace (R13^^(c+1) *> R12 *> R13^^(p+1) *> R12 *> R13^^1 *> R12 *> R3 *> baseT (k+2))
    with (R13 *> tM3 k)
    by (unfold tM3;fold p c;rewrite (Nat.add_1_r c),(pow_S R13 c);reflexivity).
  go (chain_arb ms P). apply finish_eq. unfold st;cbn [enc]. unfold H0.
  replace (list_sum ms+w-1+1) with (list_sum ms+w) by lia. replace (w-c-1+1) with (w-c) by lia.
  reflexivity.
Qed.

Lemma m3_finish k ms z p : pos ms -> 1<=z ->
  sEL1 0inf (R12 *> WP^^p *> R3 *> enc (ms++[z]) (R12 *> R13 *> R12 *> R3 *> baseT (k+2))) -->*
  st ((2*(p+1)+list_sum ms+z+bf (k+2)+1) :: ms++[z]) (bf (k+1)+5) (baseT (k+1)).
Proof.
  intros P Z. replace z with (z-1+1) at 1 by lia.
  eapply chain;[eapply (hub12_step1 p (z-1) ms _ P)|reflexivity|].
  replace (z-1+2) with (z+1) by lia.
  eapply chain;[eapply (m2_finish k (p+1) z ms P Z)|reflexivity|]. apply evstep_refl.
Qed.
Lemma m3_small k ms x : pos ms -> 2<=x -> x+1<=bf (k+3) ->
  exists z, 1<=z /\ st ms x (tM3 k) -->*
    st (z::ms++[bf (k+3)+1+x;bf (k+2)+1]) (bf (k+1)+5) (baseT (k+1)).
Proof.
  intros P X Y. pose proof (bfk3 k).
  assert (F:3<=bf (k+2)) by (apply bf_ge3;lia).
  set (p:=bf (k+2)) in *. set (c:=bf (k+3)) in *.
  set (h:=list_sum ms+(x-1)-1). set (u:=2*h+list_sum ms+(c-x-1)).
  set (v:=u+1+1+(p-1)). set (a:=c+1+x).
  exists (2*(v+1)+list_sum (ms++[a])+(p+1)+p+1). split;[lia|].
  ent. eatt ms (x-1). fold h. unfold tM3. fold p c.
  replace (R13^^c) with (R13^^((x-1)+(c-x+1))) by (f_equal;lia).
  replace (WQ^^(x-1)) with (WQ^^(x-1+0)) by (rewrite Nat.add_0_r;reflexivity).
  eapply chain; [eapply (subhub_multi (x-1) 1 [] ltac:(lia) I 0 (c-x+1))|reflexivity|].
  cbn [bA bM enc]. change (WQ^^0 *> ?t) with t.
  replace (c-x+1) with (S (S (c-x-1))) by lia.
  rewrite (pow_S R13 (S (c-x-1))), (pow_S R13 (c-x-1)).
  eapply chain; [eapply (left_drain ms h (1+2*(x-1)));[exact P|lia]|reflexivity|].
  eapply chain; [eapply (grow_snoc (c-x-1) _ _ ms);exact P|reflexivity|]. fold u.
  replace (1+2*(x-1)+3+(c-x-1)) with (a-1+1) by (unfold a;lia).
  replace (R13^^(p+1)) with (R13^^(S (S (p-1)))) by (f_equal;lia).
  rewrite (pow_S R13 (S (p-1))), (pow_S R13 (p-1)).
  eapply chain; [eapply (hub12_step1 u (a-1) ms _ P)|reflexivity|].
  eapply chain; [eapply (hub12_step2 (u+1) (a-1) ms _ P)|reflexivity|].
  replace (a-1+1) with a by (unfold a;lia).
  replace (ms++[a;2]) with ((ms++[a])++[2]) by (rewrite <- app_assoc;reflexivity).
  assert (A:pos (ms++[a])) by (apply pos_app;[exact P|repeat constructor;unfold a;lia]).
  eapply chain;[eapply (grow_snoc (p-1) _ 2 (ms++[a]));exact A|reflexivity|]. fold v.
  replace (2+(p-1)) with (p+1) by lia.
  eapply chain;[eapply (m3_finish k (ms++[a]) (p+1) v A);lia|reflexivity|].
  apply finish_eq. rewrite <- app_assoc. reflexivity.
Qed.

Lemma m3_cross k ms x : pos ms -> bf (k+3)+3<=x ->
  st ms x (tM3 k) -->*
  sARB (L01 *> WQ^^(x-bf (k+3)-3) *> revL ms (L20 *> WQ^^(list_sum ms+(x-1)-1) *> 0inf))
       (WP^^(2*bf (k+3)+3) *> R3 *> enc [2] (R13^^(bf (k+2)-1) *> R12 *> R13 *> R12 *> R3 *> baseT (k+2))).
Proof.
  intros P X. assert (F:3<=bf (k+2)) by (apply bf_ge3;lia).
  ent. eatt ms (x-1). unfold tM3.
  set (p:=bf (k+2)) in *. set (c:=bf (k+3)) in *.
  replace (WQ^^(x-1)) with (WQ^^(c+(x-c-1))) by (f_equal;lia).
  replace (R13^^c) with (R13^^(c+0)) by (rewrite Nat.add_0_r;reflexivity).
  eapply chain;[eapply (subhub_multi c 1 [] ltac:(lia) I (x-c-1) 0)|reflexivity|].
  cbn [bA bM enc]. change (R13^^0 *> ?t) with t.
  replace (R13^^(p+1)) with (R13^^(S (S (p-1)))) by (f_equal;lia).
  rewrite (pow_S R13 (S (p-1))), (pow_S R13 (p-1)).
  go r12_step1. replace (x-c-1) with (S (x-c-2)) by lia. rewrite (pow_S WQ (x-c-2)).
  go reflect_p. go r12_step2. replace (x-c-2) with (S (x-c-3)) by lia.
  rewrite (pow_S WQ (x-c-3)). go reflect_p.
  apply finish_eq. replace (1+2*c+2) with (2*c+3) by lia. reflexivity.
Qed.

Lemma m3_medium k ms x : pos ms -> bf (k+3)+3<=x -> x+2<=bf (k+4) ->
  exists z, 1<=z /\ st ms x (tM3 k) -->*
    st (z::ms++[bf (k+3)+1+x;bf (k+2)+1]) (bf (k+1)+5) (baseT (k+1)).
Proof.
  intros P X Y. pose proof (bfk4 k).
  set (p:=bf (k+2)) in *. set (c:=bf (k+3)) in *.
  set (h:=list_sum ms+(x-1)-1). set (n:=x-c-3).
  assert (N:n+2<=p-1) by (unfold n;lia).
  set (a:=c+1+x). set (v:=2*h+list_sum ms+(p-1-n-2)).
  exists (2*(v+1)+list_sum (ms++[a])+(p+1)+p+1). split;[lia|].
  go (m3_cross k ms x P X). fold p c h n.
  replace (WQ^^n) with (WQ^^(n+0)) by (rewrite Nat.add_0_r;reflexivity).
  replace (R13^^(p-1)) with (R13^^(n+(p-1-n))) by (f_equal;lia).
  eapply chain; [eapply (subhub_multi n (2*c+3) [2] ltac:(lia) I 0 (p-1-n))|reflexivity|].
  cbn [bA bM addLast]. change (WQ^^0 *> ?t) with t.
  replace (p-1-n) with (S (S (p-1-n-2))) at 1 by lia.
  rewrite (pow_S R13 (S (p-1-n-2))), (pow_S R13 (p-1-n-2)).
  eapply chain;[eapply (left_drain_cons ms h (2*c+3+n) [] (2+n));[exact P|lia|constructor|lia]|reflexivity|].
  rewrite app_nil_r. replace (2*c+3+n+1) with a by (unfold a,n;lia).
  assert (A:pos (ms++[a])) by (apply pos_app;[exact P|repeat constructor;unfold a;lia]).
  eapply chain; [eapply (grow_snoc (p-1-n-2) _ _ (ms++[a])); exact A|reflexivity|]. fold v.
  replace (2+n+2+(p-1-n-2)) with (p+1) by lia.
  eapply chain;[eapply (m3_finish k (ms++[a]) (p+1) v A);lia|reflexivity|].
  apply finish_eq. rewrite <- app_assoc. reflexivity.
Qed.
Lemma m3_halt k ms x : pos ms -> bf (k+4)+1<=x ->
  halts tm (st ms x (tM3 k)).
Proof.
  intros P X. pose proof (bfk4 k). assert (F:3<=bf (k+2)) by (apply bf_ge3;lia).
  set (p:=bf (k+2)) in *. set (c:=bf (k+3)) in *. set (d:=bf (k+4)) in *.
  assert (C : exists l r, st ms x (tM3 k) -->* sARA (L01 *> l) r).
  2:{ destruct C as (l&r&C). eapply halts_evstep;[apply halts_01|exact C]. }
  do 2 eexists.
  eapply chain;[eapply (m3_cross k ms x P);fold c;lia|reflexivity|]. fold p c.
  replace (x-c-3) with (p-1+(x-d)) by lia.
  replace (R13^^(p-1)) with (R13^^(p-1+0)) by (rewrite Nat.add_0_r;reflexivity).
  eapply chain; [eapply (subhub_multi (p-1) (2*c+3) [2] ltac:(lia) I (x-d) 0)|reflexivity|].
  cbn [bA bM addLast enc]. change (R13^^0 *> ?t) with t.
  replace (2*c+3+(p-1)) with (c+d-1+1) by lia. replace (2+(p-1)) with (p+1) by lia.
  eapply chain;[eapply (first_one (c+d-1) (p+1));lia|reflexivity|].
  replace (x-d) with (S (x-d-1)) by lia. rewrite (pow_S WQ (x-d-1)).
  go reflect_p. replace (c+d-1+2) with (c+d+1) by lia.
  rewrite baseT_split3.
  eapply chain;[eapply (halt_turn [c+d+1] (p+1))|reflexivity|].
  cbn [revL]. go el1_00_r14. go sara_sweep_Q. go ara_20_r12. go sara_sweep_Q.
  apply evstep_refl.
Qed.
End Edges.

(* Include all equalities, even if a comparison passes part of a block
   to the following queue element. *)
Local Close Scope sym_scope.
Import Edges.
Local Open Scope nat_scope.
Module Cases.
Local Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Definition land k t ys := halts tm t \/
  exists js x, pos js /\ (x=2 \/ x=4) /\ t -->* st (js++ys) x (baseT (k+2)).
Lemma pre k t t' ys : t -->* t' -> land k t' ys -> land k t ys.
Proof.
  intros M [H|(js&x&P&X&H)].
  - left. eapply halts_evstep; eauto.
  - right. exists js,x; split;[exact P|]. split; [exact X|eapply evstep_trans;eassumption].
Qed.
Lemma drop k t xs ys : pos xs -> land k t (xs++ys) -> land k t ys.
Proof.
  intros A [H|(js&x&P&X&H)];[left;assumption|]. right. exists (js++xs),x.
  split; [apply pos_app;assumption|]. split;[assumption|rewrite <- app_assoc;exact H].
Qed.
Lemma drop1 k t a ys : 1<=a -> land k t (a::ys) -> land k t ys.
Proof. intro A. apply (drop k t [a] ys). repeat constructor;lia. Qed.
Lemma ready k ys x : x=2 \/ x=4 -> land k (st ys x (baseT (k+2))) ys.
Proof. intro X. right. exists (@nil nat),x. split;[constructor|]. split; [exact X|apply evstep_refl]. Qed.
Lemma rise k ys x : pos ys -> x=bf (k+1)+3 \/ x=bf (k+1)+5 ->
  land k (st ys x (baseT (k+1))) ys.
Proof.
  intros P X. eapply pre;[apply b_up;[exact P|lia]|].
  apply (drop1 _ _ (list_sum ys+x-1));[lia|]. replace (S (k+1)) with (k+2) by lia. apply ready;lia.
Qed.
Definition fork k w :=
  let p:=bf (k+2) in let c:=bf (k+3) in let d:=bf (k+4) in
    (p+2<=w /\ w+2<=c) \/ (c+2<=w /\ w+1<=2*c) \/
    (2*c+3<=w /\ w+2<=c+d) \/ c+d+1<=w.
Lemma m1_case k ms w : pos ms -> fork k w ->
  land k (st (ms++[w]) 1 (tM1 k)) (ms++[w+1;bf (k+2)+1]).
Proof.
  intros P F. unfold fork in F. cbv zeta in F. pose proof (bfk3 k). pose proof (bfk4 k).
  destruct F as [[X Y]|F].
  - destruct (m1_one_small k ms w P X Y) as (z&Z&L).
    eapply pre;[exact L|]. apply (drop1 _ _ z); [lia|apply ready;lia].
  - assert (A:bf (k+3)+1<=w) by lia.
    eapply pre;[exact (m1_one_big k ms w P A)|].
    set (q:=list_sum ms+w). set (x:=w-bf (k+3)).
    assert (Q:pos (q::ms)) by (apply pos_cons; [unfold q;lia|exact P]).
    destruct F as [F|[F|F]].
    + destruct (m3_small k (q::ms) x Q ltac:(unfold x;lia) ltac:(unfold x;lia)) as (z&Z&L).
      eapply pre;[exact L|]. replace (bf (k+3)+1+x) with (w+1) by (unfold x;lia).
      apply (drop1 _ _ q);[unfold q;lia|]. apply (drop1 _ _ z);[lia|]. apply rise;[|lia].
      apply pos_cons;[lia|]. apply pos_cons;[unfold q;lia|]. apply pos_app;[exact P|repeat constructor;lia].
    + destruct (m3_medium k (q::ms) x Q ltac:(unfold x;lia) ltac:(unfold x;lia)) as (z&Z&L).
      eapply pre;[exact L|]. replace (bf (k+3)+1+x) with (w+1) by (unfold x;lia).
      apply (drop1 _ _ q);[unfold q;lia|]. apply (drop1 _ _ z);[lia|]. apply rise;[|lia].
      apply pos_cons;[lia|]. apply pos_cons;[unfold q;lia|]. apply pos_app;[exact P|repeat constructor;lia].
    + left. apply m3_halt;[exact Q|unfold x;lia].
Qed.

Lemma back k z ys : pos ys -> 1<=z ->
  land k (st (z::ys) (bf (k+1)+5) (baseT (k+1))) ys.
Proof. intros P Z. apply (drop1 _ _ z);[lia|]. apply rise;[apply pos_cons;assumption|lia]. Qed.
Lemma relay k ms w a : pos ms -> 2<=w -> a=bf (k+2) \/ a+1=bf (k+4) ->
  land k (G (k+2) 1 ((ms++[w])++[a])) (ms++[w+(a+1)]).
Proof.
  intros P W A. pose proof (bfk4 k). unfold G.
  destruct A as [->|A].
  - destruct (x1_eq k ms w P ltac:(lia)) as (t&T&L).
    eapply pre; [exact L|]. rewrite Nat.add_assoc.
    apply (drop1 _ _ t);[lia|apply ready;lia].
  - assert (P':pos (ms++[w])) by (apply pos_app;[exact P|repeat constructor;lia]).
    eapply pre; [apply b_x1_gt;[exact P'|lia]|].
    set (z:=list_sum (ms++[w])+a).
    assert (Q:pos (z::ms)) by (apply pos_cons;[unfold z;lia|exact P]).
    replace (a-bf (k+2)) with (bf (k+3)+1) by lia.
    destruct (m1_eq k (z::ms) w Q ltac:(lia)) as (t&T&L).
    eapply pre; [exact L|]. rewrite A.
    apply (drop1 _ _ z);[unfold z;lia|]. apply back; [|exact T].
    apply pos_cons; [unfold z;lia|]. apply pos_app; [exact P|repeat constructor;lia].
Qed.
Lemma keep k ms w : pos ms -> 2<=w -> fork k w ->
  land k (G (k+2) 1 ((ms++[w])++[bf (k+2)+1])) (ms++[w+1;bf (k+2)+1]).
Proof.
  intros P W F. unfold G. assert (P':pos (ms++[w])) by (apply pos_app;[exact P|repeat constructor;lia]).
  eapply pre;[apply b_x1_gt;[exact P'|lia]|].
  replace (bf (k+2)+1-bf (k+2)) with 1 by lia.
  set (z:=list_sum (ms++[w])+(bf (k+2)+1)).
  apply (drop1 _ _ z); [unfold z;lia|].
  apply (m1_case k (z::ms)); [apply pos_cons;[unfold z;lia|exact P]|exact F].
Qed.
Lemma m2_all k ms w a : pos ms -> 2<=w -> bf (k+4)<=a ->
  (a=bf (k+4) -> bf (k+4)<=w) ->
  land k (G (k+2) 1 ((ms++[w])++[a])) ((ms++[w])++[a+1]).
Proof.
  intros P W X Y. pose proof (bfk4 k). pose proof (bf_k4_ge k).
  unfold G. assert (P':pos (ms++[w])) by (apply pos_app;[exact P|repeat constructor;lia]).
  eapply pre;[apply b_x1_gt;[exact P'|lia]|].
  set (z:=list_sum (ms++[w])+a). assert (Z:1<=z) by (unfold z;lia).
  eapply pre;[apply b_M1_gt; [apply pos_cons;assumption|lia]|].
  set (u:=list_sum (z::ms++[w])+(a-bf (k+2))-1).
  assert (U:1<=u) by (unfold u;lia). set (xs:=u::z::ms).
  assert (V:pos xs) by (repeat apply pos_cons;assumption).
  assert (Vs:pos (xs++[w])) by (apply pos_app;[exact V|repeat constructor;lia]).
  replace (a-bf (k+2)-bf (k+3)-1) with (a-bf (k+4)+1) by lia.
  change (u::z::ms++[w]) with (xs++[w]).
  destruct (Nat.eq_dec a (bf (k+4))) as [->|N].
  - left. replace (bf (k+4)-bf (k+4)+1) with 1 by lia. apply m2_one_halt; [exact V|apply Y;lia].
  - destruct (Compare_dec.le_dec (2*bf (k+4)) a) as [L|L].
    + left. apply b_M2_halt;[exact Vs|lia].
    + apply (drop1 _ _ z); [exact Z|]. apply (drop1 _ _ u); [exact U|].
      change (u::z::(ms++[w])++[a+1]) with ((xs++[w])++[a+1]).
      assert (J:pos ((xs++[w])++[a+1])) by (apply pos_app; [exact Vs|repeat constructor;lia]).
      destruct (Nat.eq_dec (a+1) (2*bf (k+4))) as [E|E].
      * replace (a-bf (k+4)+1) with (bf (k+4)) by lia.
        destruct (m2_eq k xs w V W) as (js&Q&M). eapply pre;[exact M|].
        rewrite <- E. apply (drop _ _ js); [exact Q|apply rise; [apply pos_app;assumption|lia]].
      * eapply pre;[apply b_M2_mid;[exact Vs|lia|lia]|].
        replace (bf (k+4)+(a-bf (k+4)+1)) with (a+1) by lia.
        apply back;[exact J|lia].
Qed.

Lemma plain k ms w a : pos ms -> 2<=w -> 1<=a ->
  a<>bf (k+2) -> a<>bf (k+2)+1 -> a+1<>bf (k+4) ->
  (a=bf (k+4) -> bf (k+4)<=w) ->
  land k (G (k+2) 1 ((ms++[w])++[a])) ((ms++[w])++[a+1]).
Proof.
  intros P W A N U T Y.
  destruct (Compare_dec.le_dec (bf (k+4)) a) as [X|X];[apply m2_all;assumption|].
  pose proof (bfk4 k). pose proof (bfk3 k).
  assert (F:3<=bf (k+2)) by (apply bf_ge3;lia).
  assert (P':pos (ms++[w])) by (apply pos_app;[exact P|repeat constructor;lia]).
  assert (V:pos ((ms++[w])++[a+1])) by (apply pos_app;[exact P'|repeat constructor;lia]).
  unfold G. destruct (Compare_dec.lt_dec a (bf (k+2))) as [L|L].
  - eapply pre; [apply b_x1_lt; [exact P'|lia|lia]|].
    apply (drop1 _ _ (3*list_sum (ms++[w])+bf (k+2)+a-2)); [lia|].
    apply rise;[apply pos_cons;[lia|exact V]|lia].
  - eapply pre; [apply b_x1_gt;[exact P'|lia]|].
    set (z:=list_sum (ms++[w])+a).
    assert (Z:1<=z) by (unfold z;lia).
    eapply pre;[apply b_M1_mid;[apply pos_cons;assumption|lia|lia]|].
    replace (a-bf (k+2)+bf (k+2)+1) with (a+1) by lia.
    apply (drop1 _ _ z);[lia|].
    apply (drop1 _ _ (3*list_sum (z::ms++[w])+bf (k+3)+(a-bf (k+2))-3));[lia|].
    apply ready;lia.
Qed.
Definition guard k a w :=
  (a=bf (k+2)+1 -> fork k w) /\ (a=bf (k+4) -> bf (k+4)<=w).
Definition after k a w :=
  if (Nat.eqb a (bf (k+2)) || Nat.eqb (a+1) (bf (k+4)))%bool then [w+(a+1)]
  else if Nat.eqb a (bf (k+2)+1) then [w+1;a] else [w;a+1].
Theorem compare_all k ms w a : pos ms -> 2<=w -> 1<=a -> guard k a w ->
  land k (G (k+2) 1 ((ms++[w])++[a])) (ms++after k a w).
Proof.
  intros P W A [U V]. unfold after.
  destruct (Nat.eqb_spec a (bf (k+2))) as [L|L];[apply relay;auto|].
  destruct (Nat.eqb_spec (a+1) (bf (k+4))) as [M|M];[apply relay;auto|].
  cbn. destruct (Nat.eqb_spec a (bf (k+2)+1)) as [->|N].
  - apply keep; [exact P|exact W|apply U;reflexivity].
  - change [w;a+1] with ([w]++[a+1]). rewrite app_assoc. apply plain;assumption.
Qed.

End Cases.
