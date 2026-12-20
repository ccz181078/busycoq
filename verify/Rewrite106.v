From BusyCoq Require Import Individual62 Longitudinal LongitudinalHalt.
Require Import NArith ZArith PeanoNat ZifyNat Lia List String Morphisms RelationClasses.
Open Scope list.
(* Two right-going signals share the return head <D0.  Work at the cut
   between signals and tape.  The 11 local rules below suffice, including
   the final failure at 0111; no intermediate configurations are supplied.
   On long stretches, pass a whole stream through one column at a time.
   The only middle words that need packing are periodic. *)
Module TM106.
Definition tm := Eval compute in (TM_from_str "1RB0LD_0RC0LE_1RD1RA_0RE1RF_1LF0RC_0LA---").

Notation left0 := (0inf <* <[1;0;1;0]).
Notation w := [0;0;1].
Notation hL := (D,[0]).
Notation hR := (A,<[1]).
Notation atR := (C,[]).
Notation h := [(hR,hL)].
Notation g := [(atR,hL)].

Definition start (r:side) := left0 {{C}}> r.

Lemma init : c0 -[tm]->* start (w *> 0inf).
Proof. unfold start. esx. Qed.

Lemma reset r : left0 {{{ (hL,L) }}} r -[tm]->* start (w *> r).
Proof. unfold start, to_DH_config. esx. Qed.

Lemma step r r' : sideRLs tm g r r' -> start r -[tm]->* start (w *> r').
Proof.
  intro H. unfold start. eapply evstep_trans; [apply progress_evstep; exact (sideRLs_1 _ _ _ _ _ H left0)|apply reset].
Qed.

Ltac seg := apply BoundedConfig.segRLs_c_spec with (T:=50); reflexivity.

Lemma hash1 : segRLs tm h [] [1] [0].
Proof. seg. Qed.
Lemma hash00 : segRLs tm h g [0;0] w.
Proof. seg. Qed.
Lemma hash0101 : segRLs tm h (g++h) [0;1;0;1] [0;1;0;0;1].
Proof. seg. Qed.
Lemma hash0111 r : sideRLs_halt tm h ([0;1;1;1] *> r).
Proof. constructor. intros l. unfold to_DH_config. esx. Qed.

Lemma at1 : segRLs tm g h [1] [].
Proof. seg. Qed.
Lemma at001 : segRLs tm g (g++h) w w.
Proof. seg. Qed.
Lemma at010 : segRLs tm g [] [0;1;0] [0;0].
Proof. seg. Qed.
Lemma at011 r : sideRLs_halt tm g ([0;1;1] *> r).
Proof. constructor. intros l. unfold to_DH_config. esx. Qed.

(* A tape expression denotes the possible results of reducing it.  None
   means that an inner call halted.  Reduction is backwards implication:
   exhibiting a result on the right is sufficient for the left. *)
Definition tape := option side -> Prop.
Definition red (u v:tape) := forall z, v z -> u z.
Infix "~~>" := red (at level 70).
Definition cons (x:Sym) (u:tape) : tape :=
  fun z => match z with
  | None => u None
  | Some r => exists t, r = x >> t /\ u (Some t)
  end.
Fixpoint pre (xs:list Sym) (u:tape) : tape :=
  match xs with [] => u | x::xs => cons x (pre xs u) end.
Definition act hs (u:tape) : tape :=
  fun z => match z with
  | None => u None \/ exists r, u (Some r) /\ sideRLs_halt tm hs r
  | Some t => exists r, u (Some r) /\ sideRLs tm hs r t
  end.
Definition stop : tape := fun z => z=None.
Definition lit (r:side) : tape := fun z => z=Some r.

Lemma pre_none xs s : pre xs s None <-> s None.
Proof. induction xs; cbn[pre cons]; tauto. Qed.
Lemma pre_some xs s t : pre xs s (Some t) <-> exists r, t=xs *> r /\ s (Some r).
Proof.
  gen t. induction xs as [|x xs IH]; intro t; cbn[pre cons Str_app].
  - split; [eauto|intros [? [-> H]]; auto].
  - split.
    + intros [? [-> H]]. apply IH in H as [? [-> H]]. eauto.
    + intros [r [-> H]]. eexists; split; [reflexivity|]. apply IH; eauto.
Qed.

Lemma seg_red i j a b u : segRLs tm i j a b ->
  act i (pre a u) ~~> pre b (act j u).
Proof.
  intros H [t|] E.
  - apply pre_some in E as [r [-> [v [U V]]]].
    exists (a *> v); split; [apply pre_some; eauto|].
    eapply segRLs_sideRLs_concat; eauto.
  - apply pre_none in E as [E|[r [U V]]].
    + left. apply pre_none; auto.
    + right. exists (a *> r); split; [apply pre_some; eauto|].
      eapply segRLs_sideRLs_halt_concat; eauto.
Qed.

Lemma act_nil u : act [] u ~~> u.
Proof. intros [r|] E; [exists r; split; auto; constructor|left; auto]. Qed.

Lemma act_cat i j u : act (i++j) u ~~> act j (act i u).
Proof.
  intros [t|] E.
  - destruct E as [r [[v [U V]] W]].
    exists v; split; [assumption|eapply sideRLs_trans; eauto].
  - destruct E as [[E|[v [U V]]]|[r [[v [U V]] W]]].
    + left; auto.
    + right; exists v; split; [auto|apply sideRLs_halt_app_left; auto].
    + right; exists v; split; [auto|eapply sideRLs_halt_app_right; eauto].
Qed.

#[local] Instance red_order : PreOrder red.
Proof. split; unfold Reflexive, Transitive, red; firstorder. Qed.
#[local] Instance pre_map xs : Proper (respectful red red) (pre xs).
Proof.
  intros u v H [t|] E.
  - apply pre_some in E as [r [-> V]]. apply pre_some. exists r; split; auto.
  - apply pre_none in E. apply pre_none. auto.
Qed.
#[local] Instance act_map hs : Proper (respectful red red) (act hs).
Proof. intros u v H [t|]; cbn[act]; firstorder. Qed.

Lemma act_join i j u : act j (act i u) ~~> act (i++j) u.
Proof.
  intros [t|] E.
  - destruct E as [v [U V]]. apply sideRLs_split in V as [r [V W]]. cbn[act]; eauto 7.
  - destruct E as [E|[v [U V]]]; [left; left; auto|].
    apply sideRLs_halt_split in V as [V|[r [V W]]]; cbn[act]; eauto 7.
Qed.

Notation hash := (act h).
Notation amp := (act g).
Notation pairH := (act (h++h)).
Notation a := (pre w).
Notation b := (pre [0;1;1]).
Notation x := (pre [0;1]).
Notation z := (pre [0]).
Notation hh := (pre [0;1;0;0;1]).
Notation bb := (pre [0;1;0;1;1]).

Lemma hash_a u : hash (a u) ~~> a (hash u).
Proof. apply seg_red. seg. Qed.
Lemma hash_h u : hash (hh u) ~~> bb u.
Proof. etransitivity; [eapply seg_red with (b:=[0;1;0;1;1]) (j:=[]); seg|apply pre_map,act_nil]. Qed.
Lemma hash_b u : hash (bb u) ~~> hh (pairH u).
Proof. apply seg_red. seg. Qed.
Lemma pair_a u : pairH (a u) ~~> a (pairH u).
Proof. apply seg_red. seg. Qed.
Lemma pair_h u : pairH (hh u) ~~> hh (pairH u).
Proof. apply seg_red. seg. Qed.
Lemma pair_b u : pairH (bb u) ~~> bb (pairH u).
Proof. apply seg_red. seg. Qed.

Fixpoint pow (f:tape -> tape) (n:nat) (u:tape) :=
  match n with O => u | S m => f (pow f m u) end.
Notation pairs := (pow pairH).
Notation aa := (pow a).
Notation bars := (pow bb).
Notation fifo k s := (pow hash k (amp s)).
Notation debt k s := (pow hash k (z s)).

#[local] Instance pow_map f n (H : Proper (respectful red red) f) :
  Proper (respectful red red) (pow f n).
Proof. induction n; intros u v R; cbn[pow]; auto. Qed.

Lemma pow_add f n m u : pow f (n+m) u = pow f n (pow f m u).
Proof. induction n; cbn[Nat.add pow]; congruence. Qed.

Lemma commute f j (F : Proper (respectful red red) f)
  (J : Proper (respectful red red) j)
  (H: forall u, f (j u) ~~> j (f u)) n m u :
  pow f n (pow j m u) ~~> pow j m (pow f n u).
Proof.
  induction n; [reflexivity|]. cbn[pow].
  etransitivity; [apply F, IHn|].
  clear IHn. generalize (pow f n u) as v.
  induction m; intro v; [reflexivity|]. cbn[pow].
  etransitivity; [apply H|apply J, IHm].
Qed.

Lemma hash_aa m n u : pow hash m (aa n u) ~~> aa n (pow hash m u).
Proof. apply commute; [typeclasses eauto|typeclasses eauto|apply hash_a]. Qed.

Lemma hash_1a m u : pow hash m (a u) ~~> a (pow hash m u).
Proof. apply (hash_aa m 1). Qed.

Lemma amp_aa n u : amp (aa n u) ~~> aa n (fifo n u).
Proof.
  induction n; [reflexivity|]. cbn[pow].
  etransitivity; [apply seg_red, at001|]. apply pre_map.
  etransitivity; [apply (act_cat g h)|].
  setoid_rewrite IHn. apply (hash_aa 1 n).
Qed.

Lemma pp n u : pow hash (n*2) u ~~> pairs n u.
Proof.
  induction n; [reflexivity|]. cbn[Nat.mul Nat.add pow].
  etransitivity; [apply (act_join h h)|]. apply act_map, IHn.
Qed.

Lemma pb1 u : hash (b (bb u)) ~~> hh (b u).
Proof.
  change (hash (pre [0;1;1;0;1] (b u)) ~~> hh (b u)).
  etransitivity; [eapply seg_red with (b:=[0;1;0;0;1]) (j:=[]); seg|apply pre_map,act_nil].
Qed.

Lemma pb2 u : pairH (b (bb u)) ~~> bb (b u).
Proof.
  etransitivity; [apply (act_cat h h)|]. setoid_rewrite pb1. apply hash_h.
Qed.

Lemma pb_run n k u :
  pairs (n+k) (b (bars n u)) ~~> bars n (pairs k (b u)).
Proof.
  induction n; [reflexivity|].
  replace (S n+k) with (n+k+1) by lia. rewrite pow_add.
  cbn[pow]. setoid_rewrite pb2.
  etransitivity; [apply (commute pairH bb (act_map _) (pre_map _) pair_b (n+k) 1)|].
  apply pre_map, IHn.
Qed.

Definition mark (p:bool) := if p then hh else bb.
Lemma local_end i xs ys u : segRLs tm i [] xs ys ->
  act i (pre xs u) ~~> pre ys u.
Proof. intro H. etransitivity; [apply seg_red, H|apply pre_map, act_nil]. Qed.

Lemma open_mark p u :
  hash (amp (mark p (z u))) ~~> a (z (z u)).
Proof.
  etransitivity; [apply (act_join g h)|].
  destruct p.
  - apply (local_end _ [0;1;0;0;1;0] [0;0;1;0;0] u). seg.
  - apply (local_end _ [0;1;0;1;1;0] [0;0;1;0;0] u). seg.
Qed.

Lemma fifo_mark n p u :
  fifo (1+n) (mark p (bb u)) ~~> a (a (pow hash n (b u))).
Proof.
  replace (1+n) with (n+1) by lia. rewrite pow_add.
  etransitivity; [apply (pow_map _ _ (act_map _)), (open_mark p (pre [1;0;1;1] u))|].
  apply (hash_aa n 2 (b u)).
Qed.

Definition round u := a (amp u).
Lemma source0 n d p u :
  round (aa (1+n) (mark p (bars (1+d) u))) ~~>
  aa (3+(1+n)) (pow hash n (b (bars d u))).
Proof.
  unfold round. setoid_rewrite amp_aa.
  replace (3+(1+n)) with (1+(1+n+2)) by lia.
  apply pre_map. rewrite (pow_add a (1+n) 2).
  apply (pow_map _ _ (pre_map _)), fifo_mark.
Qed.

Definition cut (t:tape) : tape := fun z =>
  t (option_map (fun r => [0;1;0;1;1] *> r) z).
Definition job e u := cut (pairs (1+e) (b u)).

Lemma pay e u : pairs (1+e) (b u) ~~> bb (job e u).
Proof.
  intros [r|] V; [|assumption].
  apply pre_some in V as [? [-> V]]. assumption.
Qed.
Lemma job_intro e u v : pairs (1+e) (b u) ~~> bb v -> job e u ~~> v.
Proof.
  intros E [r|] V; unfold job, cut; apply E; [apply pre_some; eauto|assumption].
Qed.

Lemma pb_run' n k u : pairs (n+1+k) (b (bars n u)) ~~> bars (1+n) (job k u).
Proof.
  rewrite <- Nat.add_assoc.
  etransitivity; [apply pb_run|].
  rewrite (Nat.add_comm 1 n), (pow_add bb). apply (pow_map _ _ (pre_map _)), pay.
Qed.

Lemma source_odd d e p u :
  let n := 1+(d+1+e)*2 in
  round (aa n (mark p (bars (1+d) u))) ~~>
  aa (3+n) (bars (1+d) (job e u)).
Proof.
  cbv zeta. etransitivity; [apply source0|]. apply (pow_map _ _ (pre_map _)).
  etransitivity; [apply pp|apply pb_run'].
Qed.

Lemma source_even d e p u :
  let n := 2+(d+1+e)*2 in
  round (aa n (mark p (bars (2+d) u))) ~~>
  aa (3+n) (hh (bars (1+d) (job e u))).
Proof.
  cbv zeta. etransitivity; [apply source0|]. apply (pow_map _ _ (pre_map _)).
  replace (S ((d+1+e)*2)) with ((d+1+e)*2+1) by lia.
  rewrite (pow_add hash). etransitivity; [apply pp|].
  cbn[Nat.add pow]. setoid_rewrite pb1.
  etransitivity; [apply (commute pairH hh (act_map _) (pre_map _) pair_h _ 1)|].
  apply pre_map, pb_run'.
Qed.

Lemma unpp n u : pairs n u ~~> pow hash (n*2) u.
Proof.
  induction n; [reflexivity|]. cbn[Nat.mul Nat.add pow].
  etransitivity; [apply (act_cat h h)|]. apply act_map,act_map, IHn.
Qed.
Lemma pair_ba u : pairH (b (a u)) ~~> x (x (x u)).
Proof. apply (local_end _ [0;1;1;0;0;1] [0;1;0;1;0;1] u). seg. Qed.

Lemma pair_xx u : pairH (x (x u)) ~~> bb (hash (amp u)).
Proof.
  etransitivity; [apply (seg_red _ (g++h) [0;1;0;1] [0;1;0;1;1] u); seg|].
  apply pre_map, act_cat.
Qed.

Lemma job_open e u :
  job (1+e) (a (z u)) ~~> debt (1+e*2) (z u).
Proof.
  apply job_intro.
  replace (1+(1+e)) with (e+2) by lia.
  rewrite (pow_add pairH). cbn[pow].
  setoid_rewrite pair_ba. setoid_rewrite pair_xx.
  etransitivity; [apply (commute pairH bb (act_map _) (pre_map _) pair_b e 1)|].
  apply pre_map. replace (1+e*2) with (e*2+1) by lia. rewrite pow_add.
  etransitivity; [apply unpp|]. apply (pow_map _ _ (act_map _)), act_map.
  apply (local_end _ [0;1;0] [0;0] u),at010.
Qed.

Lemma qa k u : debt (1+k) (a (z u)) ~~> a (debt k (z u)).
Proof.
  replace (1+k) with (k+1) by lia. rewrite pow_add.
  etransitivity; [apply (pow_map _ _ (act_map _)), (local_end h [0;0;0;1;0] [0;0;1;0;0] u); seg|].
  apply hash_1a.
Qed.

Lemma aa0 n u : exists v, aa n (z u) = z v.
Proof. destruct n; [exists u|exists (pre [0;1] (aa n (z u)))]; reflexivity. Qed.

Lemma qaa n k u : debt (n+k) (aa n (z u)) ~~> aa n (debt k (z u)).
Proof.
  induction n; [reflexivity|].
  cbn[Nat.add pow].
  etransitivity; [|apply pre_map, IHn].
  destruct (aa0 n u) as [v E]. rewrite E. apply qa.
Qed.

Lemma send e n k u : n+k = 1+e*2 ->
  job (1+e) (aa (1+n) (z u)) ~~> aa n (debt k (z u)).
Proof.
  intro E. etransitivity; [|apply qaa].
  destruct (aa0 n u) as [v V].
  change (job (1+e) (a (aa n (z u))) ~~> debt (n+k) (aa n (z u))).
  rewrite E,V. apply job_open.
Qed.

Definition tail (p:bool) := if p then a else b.
Lemma job_zero e p u :
  job e (mark p u) ~~> pow hash (e*2) (tail p u).
Proof.
  apply job_intro. rewrite (Nat.add_comm 1 e), pow_add.
  etransitivity; [apply (pow_map _ _ (act_map _)) with (y:=bb (tail p u))|].
  - destruct p; [apply (local_end _ [0;1;1;0;1;0;0;1] [0;1;0;1;1;0;0;1] u); seg|apply pb2].
  - etransitivity; [apply (commute pairH bb (act_map _) (pre_map _) pair_b e 1)|].
    apply pre_map, unpp.
Qed.

Lemma hit e n k p u : n+k=e*2 ->
  job e (aa n (mark p u)) ~~> aa n (pow hash k (tail p u)).
Proof.
  intro E. destruct n as [|n].
  - replace k with (e*2) by lia. apply job_zero.
  - destruct e as [|e]; [lia|].
    replace (mark p u) with (z (if p then pre [1;0;0;1] u else pre [1;0;1;1] u)) by (destruct p; reflexivity).
    etransitivity; [apply (send e n k (if p then pre [1;0;0;1] u else pre [1;0;1;1] u)); lia|].
    replace (S n) with (n+1) by lia. rewrite (pow_add a).
    apply (pow_map _ _ (pre_map _)).
    destruct p; apply hash_1a.
Qed.

#[local] Instance job_map e : Proper (respectful red red) (job e).
Proof. intros u v R s. apply (pow_map _ _ (act_map _) _ _ (pre_map _ _ _ R)). Qed.

Lemma hit_bb c e u :
  job (2+c+e) (aa (1+c*2) (bb (bb u))) ~~>
  aa (1+c*2) (hh (pairs (1+e) (b u))).
Proof.
  etransitivity; [apply (hit _ _ (1+(1+e)*2) false); lia|].
  apply (pow_map _ _ (pre_map _)).
  rewrite (Nat.add_comm 1), pow_add.
  etransitivity; [apply pp|]. cbn[pow tail mark]. setoid_rewrite pb1.
  etransitivity; [apply (commute pairH hh (act_map _) (pre_map _) pair_h (1+e) 1)|].
  reflexivity.
Qed.
Lemma hit_b c e u :
  job (2+c+e) (aa (1+c*2) (bb (bb (bb u)))) ~~>
  aa (1+c*2) (hh (bb (pairs e (b u)))).
Proof.
  etransitivity; [apply hit_bb|]. apply (pow_map _ _ (pre_map _)), pre_map.
  change (pairs (1+e) (b (bars 1 u)) ~~> bb (pairs e (b u))).
  apply (pb_run 1).
Qed.
Lemma hit_h n k e u : n+k=e*2 ->
  job e (aa n (hh u)) ~~> aa (1+n) (pow hash k u).
Proof.
  intro E. etransitivity; [apply (hit _ _ k true), E|].
  rewrite Nat.add_comm, pow_add. apply (pow_map _ _ (pre_map _)), hash_1a.
Qed.

Lemma hit_h_odd c f u :
  job (1+c+f) (aa (1+c*2) (hh (bb u))) ~~>
  aa (2+c*2) (hh (pairs (1+f) u)).
Proof.
  etransitivity; [apply (hit_h _ (f*2+1)); lia|].
  apply (pow_map _ _ (pre_map _)).
  rewrite pow_add. etransitivity; [apply pp|].
  cbn[pow]. setoid_rewrite hash_b.
  replace (1+f) with (f+1) by lia. rewrite (pow_add pairH).
  apply (commute pairH hh (act_map _) (pre_map _) pair_h f 1).
Qed.
Lemma hit_h_even c g0 u :
  job (1+c+g0) (aa (2+c*2) (hh u)) ~~>
  aa (3+c*2) (pairs g0 u).
Proof.
  etransitivity; [apply (hit_h _ (g0*2)); lia|].
  apply (pow_map _ _ (pre_map _)), pp.
Qed.

(* The final job of a column can be short. If it has not escaped,
   keep b in the column instead of sending an underfunded job. *)
Lemma two_raw c d e f u :
  job (1+c+f) (job (2+c+e) (aa (1+c*2) (bars (3+d) u))) ~~>
  aa (2+c*2) (hh (pairs (1+f+e) (b (bars d u)))).
Proof.
  etransitivity; [apply job_map, (hit_b c e (bars d u))|].
  rewrite (pow_add pairH (1+f)). apply hit_h_odd.
Qed.
(* Grouping three inputs consumes two bars, and sends a single job.
   e,f,g0 are the credits remaining after the local admission thresholds. *)
Lemma triple c d e f g0 k u : e+f+g0=d+k ->
  job (1+c+g0) (job (1+c+f) (job (2+c+e) (aa (1+c*2) (bars (3+d) u)))) ~~>
  aa (3+c*2) (bars (1+d) (job k u)).
Proof.
  intro E. etransitivity; [apply job_map, two_raw|].
  etransitivity; [apply hit_h_even|]. apply (pow_map _ _ (pre_map _)).
  rewrite <- pow_add. replace (g0+(1+f+e)) with (d+1+k) by lia. apply pb_run'.
Qed.

Lemma split_low e n u :
  job (1+e) (aa (2+e*2+n) (z u)) ~~>
  aa (1+e*2) (z (aa n (z u))).
Proof.
  rewrite (pow_add a (2+e*2)).
  destruct (aa0 n u) as [v ->]. apply (send e (1+e*2) 0 v). lia.
Qed.

Lemma fifo_aas k n u :
  fifo k (aa n u) ~~> aa n (fifo (k+n) u).
Proof.
  setoid_rewrite amp_aa. rewrite (pow_add hash). apply hash_aa.
Qed.

Lemma fifo_short k p u :
  fifo (1+k) (mark p (z u)) ~~> a (debt k (z u)).
Proof.
  replace (1+k) with (k+1) by lia. rewrite pow_add.
  etransitivity; [apply (pow_map _ _ (act_map _)), open_mark|].
  apply hash_1a.
Qed.

Lemma debt_zero k u : debt (1+k) (z u) ~~> a (fifo k u).
Proof.
  replace (1+k) with (k+1) by lia. rewrite pow_add.
  etransitivity; [apply (pow_map _ _ (act_map _)), (seg_red h g [0;0] w u),hash00|].
  apply hash_1a.
Qed.

Lemma low_pair e f n k p u : f*2+n=1+k ->
  job (1+e+f) (job (1+e) (aa (2+e*2+n) (mark p (z u)))) ~~>
  aa (2+e*2+n) (debt k (z u)).
Proof.
  intro E.
  assert (S1: job (1+e) (aa (2+e*2+n) (mark p (z u))) ~~>
         aa (1+e*2) (z (aa n (mark p (z u))))) by
    (destruct p; [apply (split_low e n (pre [1;0;0;1] (z u)))|
                   apply (split_low e n (pre [1;0;1;1] (z u)))]).
  setoid_rewrite S1.
  etransitivity; [apply (send (e+f) (e*2) (1+f*2)); lia|].
  setoid_rewrite debt_zero. setoid_rewrite fifo_aas.
  rewrite E. setoid_rewrite fifo_short.
  replace (2+e*2+n) with (e*2+(1+(n+1))) by lia.
  rewrite (pow_add a (e*2)), (pow_add a 1), (pow_add a n 1).
  reflexivity.
Qed.

Definition done (u:tape) :=
  u None \/ exists r, u (Some r) /\ halts tm (start r).

Lemma done_round u : done (round u) -> done u.
Proof.
  unfold done,round. intros [H|[r [H K]]].
  - apply pre_none in H as [H|[r [U V]]]; [auto|].
    right. exists r. split; [auto|exact (sideRLs_halt_single _ _ _ _ V left0)].
  - apply pre_some in H as [v [-> [t [U V]]]].
    right. exists t. split; [auto|eapply halts_evstep; [apply K|apply step,V]].
Qed.

Lemma sound n : pow round n (lit (w *> 0inf)) ~~> stop -> halts tm c0.
Proof.
  intro H.
  assert (D0:forall m s, done (pow round m s) -> done s).
  { induction m; intros; [auto|]. apply IHm,done_round; assumption. }
  destruct (D0 n (lit (w *> 0inf))) as [V|[r [E K]]].
  - left. apply H; reflexivity.
  - discriminate V.
  - unfold lit in E. injection E as ->. eapply halts_evstep; eauto using init.
Qed.

(* Streams are chronological.  Neither the list of jobs nor the list of
   intermediate tapes has to be constructed by the evaluator. *)
Fixpoint feed (f:nat -> nat) n u :=
  match n with O => u | S i => job (f i) (feed f i u) end.
#[local] Instance round_map : Proper (respectful red red) round.
Proof. intros u v H. unfold round. apply pre_map, act_map, H. Qed.
#[local] Instance feed_map f n : Proper (respectful red red) (feed f n).
Proof. induction n; intros u v H; cbn[feed]; auto; apply job_map,IHn,H. Qed.
Definition front m d p u := aa m (mark p (bars d u)).
Definition incoming m d i := (m+i*3)/2+i-d.

Lemma source m d p u : 2<=d -> d<=m/2 ->
  round (front m d p u) ~~> front (m+3) (d-1) (Nat.even m) (job (m/2-d) u).
Proof.
  intros. unfold front.
  pose proof (Nat.div_mod m 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound m 2 ltac:(lia)).
  destruct (Nat.even m) eqn:E.
  - apply Nat.even_spec in E. destruct E.
    applys_eq (source_even (d-2) (m/2-d) p u); cbn[mark]; flia.
  - assert (Nat.odd m = true) as O1 by (rewrite <- Nat.negb_even,E; auto).
    apply Nat.odd_spec in O1. destruct O1.
    applys_eq (source_odd (d-1) (m/2-d) p u); cbn[mark]; flia.
Qed.

Lemma source_many n m d p u : n<d -> d<=m/2 ->
  pow round n (front m d p u) ~~>
  front (m+n*3) (d-n) (match n with O=>p | S i=>Nat.even (m+i*3) end)
    (feed (incoming m d) n u).
Proof.
  induction n; intros; cbn[pow feed Nat.mul].
  - rewrite Nat.add_0_r, Nat.sub_0_r; reflexivity.
  - etransitivity; [apply round_map, IHn; lia|].
    replace (m+(3+n*3)) with (m+n*3+3) by lia.
    replace (d-S n) with (d-n-1) by lia.
    replace (incoming m d n) with ((m+n*3)/2-(d-n)) by (unfold incoming; lia).
    apply source; lia.
Qed.

Definition triple_credit (f:nat->nat) c d i :=
  f (i*3) + f (1+i*3) + f (2+i*3) - (c*3+d+1+i).
Definition odd_cell c d u := aa (1+c*2) (bars d u).

Lemma triples (f:nat -> nat) c d n u :
  n*2<d ->
  (forall i, i<n ->
    c+i+2<=f (i*3) /\ c+i+1<=f (1+i*3) /\ c+i+1<=f (2+i*3) /\
    c*3+d+1+i<=f (i*3)+f (1+i*3)+f (2+i*3)) ->
  feed f (n*3) (odd_cell c d u) ~~>
  odd_cell (c+n) (d-n*2) (feed (triple_credit f c d) n u).
Proof.
  induction n; intros D0 H0.
  - cbn[Nat.mul feed]. rewrite Nat.add_0_r, Nat.sub_0_r. reflexivity.
  - cbn[Nat.mul Nat.add feed].
    etransitivity; [apply job_map, job_map, job_map, IHn; [lia|intros; apply H0; lia]|].
    destruct (H0 n ltac:(lia)) as (F1&F2&F3&F4).
    unfold odd_cell.
    applys_eq (triple (c+n) (d-n*2-3) (f (n*3)-(2+c+n)) (f (1+n*3)-(1+c+n))
      (f (2+n*3)-(1+c+n)) (triple_credit f c d n)
      (feed (triple_credit f c d) n u)); unfold triple_credit; cbn[Nat.add] in *; flia.
Qed.

Definition cell c d u := aa (c*2) (bars d u).
Lemma transparent c d e u : 0<d -> c+d<=e ->
  job e (cell c d u) ~~> cell c d (job (e-(c+d)) u).
Proof.
  intros. unfold cell.
  destruct d as [|d]; [lia|].
  etransitivity; [apply (hit _ _ ((e-c)*2) false); lia|].
  apply (pow_map _ _ (pre_map _)).
  etransitivity; [apply pp|].
  replace (e-c) with (d+1+(e-(c+S d))) by lia.
  apply pb_run'.
Qed.

Lemma transparent_many (f:nat -> nat) c d n u :
  0<d -> (forall i, i<n -> c+d<=f i) ->
  feed f n (cell c d u) ~~> cell c d (feed (fun i=>f i-(c+d)) n u).
Proof.
  induction n; intros D0 H0; [reflexivity|]. cbn[feed].
  etransitivity; [apply job_map, IHn; [auto|intros; apply H0; lia]|apply transparent; [auto|apply H0; lia]].
Qed.

(* Normal prefixes, ending at a marker.  true is H, false is B.
   During a run of jobs it suffices to transform the prefix through the
   first H and its successor. The rest receives only transparent pairs. *)
Definition letters := list (nat*bool).
Fixpoint line (l:letters) u :=
  match l with [] => u | (m,p)::t => aa m (mark p (line t u)) end.
#[local] Instance mark_map p : Proper (respectful red red) (mark p).
Proof. destruct p; apply pre_map. Qed.
#[local] Instance line_map l : Proper (respectful red red) (line l).
Proof.
  induction l as [|[m p] l IH]; intros u v H0; [auto|].
  apply (pow_map _ _ (pre_map _)), mark_map, IH, H0.
Qed.
Lemma pair_line n l u : pairs n (line l u) ~~> line l (pairs n u).
Proof.
  induction l as [|[m p] l IH]; [reflexivity|]. cbn[line].
  etransitivity; [apply (commute pairH a (act_map _) (pre_map _) pair_a)|].
  apply (pow_map _ _ (pre_map _)).
  etransitivity; [|apply mark_map, IH].
  refine (commute pairH (mark p) (act_map _) (mark_map _) _ n 1 _).
  destruct p; [apply pair_h|apply pair_b].
Qed.

Fixpoint walk (l:letters) : option (nat * letters) :=
  match l with
  | [] => None
  | (m,false)::t =>
    match walk t with
    | None => None
    | Some (fee,v) => Some (m/2+1+fee, (m,Nat.odd m)::v)
    end
  | (m,true)::(n,p)::t =>
    if Nat.odd m then Some (m/2 + (if p then 1 else 0), (m+1+n,negb p)::t)
    else Some (m/2,(m+1+n,p)::t)
  | _ => None
  end.

Lemma half_odd n : Nat.odd n = true -> n = 1+n/2*2.
Proof. rewrite Nat.odd_spec. intros [m E]; lia. Qed.
Lemma half_even n : Nat.odd n = false -> n = n/2*2.
Proof.
  rewrite <- Nat.negb_even, Bool.negb_false_iff, Nat.even_spec.
  intros [m E]; lia.
Qed.

Lemma hash_mark n p l k u :
  pow hash (1+k*2) (line ((n,p)::l) u) ~~>
  line ((n,negb p)::l) (pairs (if p then k else S k) u).
Proof.
  cbn[line]. setoid_rewrite hash_aa. apply (pow_map _ _ (pre_map _)).
  rewrite (Nat.add_comm 1), pow_add. etransitivity; [apply pp|].
  destruct p; cbn[negb mark pow].
  - setoid_rewrite hash_h. apply (pair_line _ ((O,false)::l)).
  - setoid_rewrite hash_b.
    etransitivity; [apply (commute pairH hh (act_map _) (pre_map _) pair_h k 1)|].
    apply pre_map. change (pairs k (pairs 1 (line l u)) ~~> line l (pairs (S k) u)).
    rewrite <- pow_add,Nat.add_1_r. apply pair_line.
Qed.

Definition entry (e:nat) (l:letters) (s u:tape) := forall m p t k,
  l=(m,p)::t -> m+k=e*2 -> s ~~> aa m (pow hash k (tail p (line t u))).

Lemma enter_job e l u : entry e l (job e (line l u)) u.
Proof. intros m p t k -> E. apply hit, E. Qed.

Lemma enter_h m p t s e u k : entry e ((m,p)::t) s u ->
  p=true -> m+k=e*2 -> s ~~> aa (1+m) (pow hash k (line t u)).
Proof.
  intros J -> E. etransitivity; [apply (J m true t k); auto|].
  rewrite Nat.add_comm, pow_add. apply (pow_map _ _ (pre_map _)), hash_1a.
Qed.

Lemma walk_h m n p l fee v k u s : 0<k ->
  walk ((m,true)::(n,p)::l) = Some (fee,v) ->
  entry (fee+k) ((m,true)::(n,p)::l) s u -> s ~~> line v (pairs k u).
Proof.
  intros K. cbn[walk]. destruct (Nat.odd m) eqn:E; intros W J; injection W as W1 W2; subst fee v; fold (m/2) in *; cbn[line mark].
  - apply half_odd in E. destruct k; [lia|].
    destruct p.
    + etransitivity; [apply (enter_h _ _ _ _ _ _ (1+S k*2) J); [auto|lia]|].
      replace (m+1+n) with (1+m+n) by lia. rewrite (pow_add a (1+m) n).
      apply (pow_map _ _ (pre_map _)), (hash_mark n true).
    + etransitivity; [apply (enter_h _ _ _ _ _ _ (1+k*2) J); [auto|lia]|].
      replace (m+1+n) with (1+m+n) by lia. rewrite (pow_add a (1+m) n).
      apply (pow_map _ _ (pre_map _)), (hash_mark n false).
  - apply half_even in E.
    etransitivity; [apply (enter_h _ _ _ _ _ _ (k*2) J); [auto|lia]|].
    replace (m+1+n) with (1+m+n) by lia. rewrite (pow_add a (1+m) n).
    apply (pow_map _ _ (pre_map _)). etransitivity; [apply pp|apply (pair_line _ ((n,p)::l))].
Qed.

Lemma walk_spec l fee v k u s :
  walk l = Some (fee,v) -> List.length l <= k ->
  entry (fee+k) l s u -> s ~~> line v (pairs k u).
Proof.
  gen s fee v k. induction l as [|[m p] l IH]; intros s fee v k W K J; [discriminate|].
  cbn[List.length] in K.
  destruct p.
  - destruct l as [|[n p] l]; [discriminate|]. eapply walk_h; [lia|apply W|apply J].
  - cbn[walk] in W. destruct (walk l) as [[c t]|] eqn:R; [|discriminate].
    injection W as W1 W2; subst fee v; fold (m/2) in *. cbn[line mark].
    destruct (Nat.odd m) eqn:E.
    + apply half_odd in E. destruct k; [lia|].
      etransitivity; [apply (J m false l (1+(1+(c+k))*2)); [reflexivity|lia]|].
      apply (pow_map _ _ (pre_map _)).
      cbn[Nat.add pow tail]. etransitivity; [apply act_map, pp|].
      setoid_rewrite pay. setoid_rewrite hash_b.
      apply pre_map. etransitivity; [apply act_map, (IH _ c t k); [reflexivity|lia|apply enter_job]|].
      apply (pair_line 1).
    + apply half_even in E.
      etransitivity; [apply (J m false l ((1+(c+k))*2)); [reflexivity|lia]|].
      apply (pow_map _ _ (pre_map _)).
      etransitivity; [apply pp|]. etransitivity; [apply pay|].
      apply pre_map, (IH _ c t k); [reflexivity|lia|apply enter_job].
Qed.

Lemma mark0 p u : exists r, mark p u = z r.
Proof. destruct p; [exists (pre [1;0;0;1] u)|exists (pre [1;0;1;1] u)]; reflexivity. Qed.

Lemma enter_zero x0 n p l k e u : k+x0+1=e*2 ->
  entry e ((x0+1+n,p)::l) (aa x0 (debt k (line ((n,p)::l) u))) u.
Proof.
  intros E m q t j W K. injection W as W1 W2 W3. subst m q t.
  replace k with (n+j) by lia.
  replace (x0+1+n) with (x0+(n+1)) by lia.
  rewrite (pow_add a x0), (pow_add a n 1).
  apply (pow_map _ _ (pre_map _)).
  cbn[line]. transitivity (aa n (debt j (mark p (line l u)))).
  - destruct (mark0 p (line l u)) as [r R]. rewrite R. apply qaa.
  - apply (pow_map _ _ (pre_map _)).
    destruct p; apply hash_1a.
Qed.

Lemma walk_low h0 x0 e f p n q l fee v k u :
  0<e -> e<=h0 -> e+fee+k=h0+x0+f ->
  walk ((x0+1+n,q)::l) = Some (fee,v) -> S (List.length l)<=k ->
  job (e+f) (job e (aa (h0*2+x0) (mark p (line ((n,q)::l) u)))) ~~>
  aa (h0*2) (line v (pairs k u)).
Proof.
  intros E D0 C0 W K.
  set (j:=f*2+(h0*2+x0-e*2)-1).
  transitivity (aa (h0*2+x0) (debt j (line ((n,q)::l) u))).
  - cbn[line]. destruct (mark0 q (line l u)) as [v0 V]. rewrite V.
    destruct (aa0 n v0) as [w0 R0]. rewrite R0.
    applys_eq (low_pair (e-1) f (h0*2+x0-e*2) j p w0); unfold j; flia.
  - rewrite pow_add. apply (pow_map _ _ (pre_map _)).
    eapply walk_spec; [exact W|exact K|apply enter_zero; unfold j; lia].
Qed.

Fixpoint lap n (l:letters) :=
  match n with
  | O => Some (O,O,l)
  | S i =>
    match lap i l with
    | None => None
    | Some (c,d,w0) =>
      match walk w0 with
      | None => None
      | Some (cost,v) => Some (c+cost, Nat.max d (cost+List.length w0), v)
      end
    end
  end.
Fixpoint total (f:nat -> nat) n :=
  match n with O => O | S i => total f i + f i end.

Lemma lap_spec n l c d v u f :
  lap n l = Some (c,d,v) ->
  (forall i, i<n -> d<=f i) ->
  c<=total f n /\
  feed f n (line l u) ~~> line v (pairs (total f n - c) u).
Proof.
  gen c d v. induction n; intros c d v R H0; cbn[lap] in R.
  - injection R as <- <- <-. split; reflexivity.
  - destruct (lap n l) as [[[t r] l1]|]; [|discriminate].
    destruct (walk l1) as [[e l2]|] eqn:W; [|discriminate].
    injection R as <- <- <-.
    destruct (IHn t r l1 eq_refl) as [T0 I]; [intros; specialize (H0 i ltac:(lia)); lia|].
    specialize (H0 n ltac:(lia)). cbn[total feed]. split; [lia|].
    etransitivity; [apply job_map, I|].
    replace (total f n + f n - (t+e)) with (f n-e+(total f n-t)) by lia.
    rewrite pow_add. applys_eq (walk_spec _ _ _ (f n-e) (pairs (total f n-t) u) _ W ltac:(lia) (enter_job _ _ _)); flia.
Qed.

Definition bars0 n := repeat (O,false) n.
Definition section0 m n := (m,false)::bars0 (n-1).
Definition section1 m n := (m,true)::bars0 n.
Definition block81 := section1 1 40 ++ section1 1 39.
Definition root134 := section0 67 16 ++ section0 9 32 ++ section1 3 38 ++ section1 2 38.
Lemma cycle134 :
  lap 134 (root134 ++ block81 ++ block81) = Some ((12*1000+494)%nat,409%nat,section0 138 28 ++ root134).
Proof. vm_compute. reflexivity. Qed.

Lemma line_app l r u : line (l++r) u = line l (line r u).
Proof. induction l as [|[m p] l IH]; cbn[line app]; congruence. Qed.

Lemma line_bars n u : line (bars0 n) u = bars n u.
Proof. unfold bars0. induction n; cbn[repeat line mark pow]; congruence. Qed.

Lemma line_section c d u : 0<d -> line (section0 (c*2) d) u = cell c d u.
Proof.
  destruct d; [lia|]. cbn[section0 Nat.sub line mark]. rewrite line_bars,Nat.sub_0_r.
  reflexivity.
Qed.

Definition debit (f:nat->nat) n p i := f (n+i)-p.
Lemma total_split f n m p :
  (forall i, i<m -> p<=f (n+i)) ->
  total f (n+m) = total f n + total (debit f n p) m + m*p.
Proof.
  induction m; intro H0.
  - rewrite Nat.add_0_r. cbn[total Nat.mul]. lia.
  - rewrite Nat.add_succ_r. cbn[total Nat.mul].
    rewrite IHm by (intros; apply H0; lia). specialize (H0 m ltac:(lia)).
    unfold debit. lia.
Qed.

Lemma feed_split f n m u :
  feed f (n+m) u = feed (fun i=>f (n+i)) m (feed f n u).
Proof.
  induction m; [rewrite Nat.add_0_r; reflexivity|].
  rewrite Nat.add_succ_r. cbn[feed]. rewrite IHm. reflexivity.
Qed.

Fixpoint tri t := match t with O=>O | S i=>tri i+i end.
Definition bill n c p t := t*c+tri t*(n*p).
Definition funded (f:nat->nat) n d p t :=
  forall i j, i*n <= j -> j<t*n -> d+i*p<=f j.

Lemma relay n l r c d b0 b1 t u f :
  0<b1 ->
  lap n (l++r) = Some (c,d,section0 (b0*2) b1 ++ l) ->
  funded f n d (b0+b1) t ->
  bill n c (b0+b1) t <= total f (t*n) /\
  feed f (t*n) (line l (pow (line r) t u)) ~~>
  pow (cell b0 b1) t (line l (pairs (total f (t*n)-bill n c (b0+b1) t) u)).
Proof.
  intros B1 R. gen u f. induction t; intros u f F0.
  - split; reflexivity.
  - set (p:=b0+b1) in *.
    assert (A0:forall i, i<n -> d<=f i).
    { intros. specialize (F0 O i). cbn[Nat.mul] in F0. lia. }
    assert (A1:forall i, i<t*n -> p<=f (n+i)).
    { intros. specialize (F0 1%nat (n+i)). cbn[Nat.mul] in F0. lia. }
    assert (A2:funded (debit f n p) n d p t).
    { intros i j X Y. specialize (F0 (S i) (n+j)).
      unfold debit. cbn[Nat.mul] in F0. lia. }
    destruct (lap_spec _ _ _ _ _ (pow (line r) t u) _ R A0) as [C0 L0].
    rewrite !line_app, line_section in L0 by auto.
    destruct (IHt (pairs (total f n-c) u) _ A2) as [C1 L1].
    cbn[Nat.mul]. rewrite total_split with (p:=p) by auto.
    replace (bill n c p (S t)) with (c+bill n c p t+t*n*p)
      by (unfold bill; cbn[tri Nat.mul]; nia).
    split; [lia|].
    rewrite feed_split. cbn[pow].
    etransitivity; [apply feed_map, L0|].
    etransitivity; [apply transparent_many; [auto|exact A1]|].
    unfold cell at 1 2. apply (pow_map _ _ (pre_map _)), (pow_map _ _ (pre_map _)).
    etransitivity; [apply feed_map, line_map|].
    + apply (commute pairH (line r) (act_map _) (line_map _) (pair_line 1 r)).
    + rewrite <- pow_add in L1.
      replace (total f n + total (debit f n p) (t*n) + t*n*p -
          (c+bill n c p t+t*n*p)) with
        (total (debit f n p) (t*n)-bill n c p t+(total f n-c)) by lia.
      exact L1.
Qed.

Definition repeat134 t u f := relay 134 root134 (block81++block81)
  _ _ 69 28 t u f ltac:(lia) cycle134.

(* Low-input version: advance by two jobs at a time, leaving the long
   initial string of a's outside the finite prefix. *)
Fixpoint fold_lap i (l:letters) :=
  match i with
  | O => Some (O,O,O,l)
  | S j =>
    match fold_lap j l with
    | Some (h0,c,d,(x0,p)::(n,q)::t) =>
      match walk ((x0+1+n,q)::t) with
      | Some (fee,(m,r)::v) =>
        let g0 := j*5+fee in
        let k := g0-(h0+x0) in
        if Nat.leb (h0+x0) g0 then
          Some (h0+m/2,c+k,Nat.max d (Nat.max (j*5-h0) (k+S (List.length t))),
            (m mod 2,r)::v)
        else None
      | _ => None end
    | _ => None end
  end.

Definition root81 := bars0 14 ++ section0 13 28 ++ section0 5 37 ++ section1 2 38.
Lemma cycle81 : fold_lap 81 (root81 ++ block81 ++ block81)
  = Some (83%nat,(15*1000+563)%nat,534%nat,root81).
Proof. vm_compute. reflexivity. Qed.

Fixpoint lowfeed e f n u :=
  match n with
  | O => u
  | S i => job (e+i*5+f) (job (e+i*5) (lowfeed e f i u))
  end.

Lemma fold_lap_spec i l j c d v h0 e f u :
  fold_lap i l = Some (j,c,d,v) -> 0<e -> e+d<=h0 ->
  c<=i*(h0+f-e) /\
  lowfeed e f i (aa (h0*2) (line l u)) ~~>
  aa ((h0+j)*2) (line v (pairs (i*(h0+f-e)-c) u)).
Proof.
  gen j c d v. induction i; intros j c d v R E D0; cbn[fold_lap] in R.
  - injection R as <- <- <- <-. rewrite Nat.add_0_r. split; reflexivity.
  - destruct (fold_lap i l) as [[[[y t] b0] s]|]; [|discriminate].
    destruct s as [|[x0 p] [|[n q] r]]; try discriminate.
    destruct (walk ((x0+1+n,q)::r)) as [[fee [|[m b1] w0]]|] eqn:W; try discriminate.
    destruct (Nat.leb (y+x0) (i*5+fee)) eqn:Y; [apply Nat.leb_le in Y|discriminate].
    injection R as <- <- <- <-.
    destruct (IHi _ _ _ _ eq_refl E ltac:(lia)) as [C0 I].
    cbn[lowfeed Nat.mul]. split; [lia|].
    etransitivity; [apply job_map,job_map,I|].
    cbn[line]. rewrite <- (pow_add a).
    set (k:=h0+f-e-(i*5+fee-(y+x0))).
    etransitivity; [apply (walk_low (h0+y) x0 (e+i*5) f p n q r fee ((m,b1)::w0) k _); [lia|lia|lia|exact W|lia]|].
    cbn[line]. rewrite <- !pow_add.
    pose proof (Nat.div_mod m 2 ltac:(lia)).
    replace ((h0+y)*2+m) with ((h0+(y+m/2))*2+m mod 2) by lia.
    replace (k+(i*(h0+f-e)-t)) with
      (h0+f-e+i*(h0+f-e)-(t+(i*5+fee-(y+x0)))) by lia. reflexivity.
Qed.

#[local] Instance low_map e f n : Proper (respectful red red) (lowfeed e f n).
Proof. induction n; intros u v R; [auto|apply job_map,job_map,IHn,R]. Qed.
Lemma low_split e f n m u :
  lowfeed e f (n+m) u = lowfeed (e+n*5) f m (lowfeed e f n u).
Proof.
  induction m; [rewrite Nat.add_0_r; reflexivity|].
  rewrite Nat.add_succ_r. cbn[lowfeed]. rewrite IHm.
  replace (e+(n+m)*5) with (e+n*5+m*5) by lia. reflexivity.
Qed.

Lemma low_relay n l r j c d t h0 e f u :
  j<=n*5 -> fold_lap n (l++r) = Some (j,c,d,l) ->
  0<e -> e+d+(t-1)*(n*5-j)<=h0 ->
  bill n c (n*5-j) t <= t*n*(h0+f-e) /\
  lowfeed e f (t*n) (aa (h0*2) (line l (pow (line r) t u))) ~~>
  aa ((h0+t*j)*2) (line l (pairs (t*n*(h0+f-e)-bill n c (n*5-j) t) u)).
Proof.
  intros G R E. gen u. induction t; intros u D0.
  - cbn[Nat.mul]. rewrite Nat.add_0_r. split; reflexivity.
  - destruct (IHt (line r u) ltac:(nia)) as [T0 I].
    assert (D1:e+t*n*5+d<=h0+t*j) by nia.
    set (a0:=t*n*(h0+f-e)-bill n c (n*5-j) t).
    destruct (fold_lap_spec _ _ _ _ _ _ (h0+t*j) (e+t*n*5) f (pairs a0 u) R ltac:(lia) D1) as [T1 M].
    rewrite line_app in M.

    replace (bill n c (n*5-j) (S t)) with (bill n c (n*5-j) t+c+t*n*(n*5-j))
      by (unfold bill; cbn[tri Nat.mul]; nia).
    rewrite (Nat.mul_succ_l t n). split; [nia|].
    rewrite low_split.
    rewrite (Nat.mul_succ_l t j).
    replace (h0+(t*j+j)) with (h0+t*j+j) by lia.
    replace ((t*n+n)*(h0+f-e)-(bill n c (n*5-j) t+c+t*n*(n*5-j)))
      with (n*(h0+t*j+f-(e+t*n*5))-c + a0) by (unfold a0; nia).
    rewrite (pow_add pairH). etransitivity; [|exact M].
    apply low_map.
    change (lowfeed e f (t*n) (aa (h0*2) (line l (pow (line r) (S t) u))) ~~>
            aa ((h0+t*j)*2) (line l (line r (pairs a0 u)))).
    replace (S t) with (t+1) by lia. rewrite (pow_add (line r)).
    etransitivity; [apply I|].
    apply (pow_map _ _ (pre_map _)), line_map, pair_line.
Qed.

Definition repeat81 t h0 e f u := low_relay 81 root81 (block81++block81)
  83 _ _ t h0 e f u ltac:(lia) cycle81.

(* When the last two B's disappear, the remaining pairs are still in
   flight. Charge them to the next transparent cell before passing it. *)
Lemma push_cell c d e k u : 0<d -> c+d<=e ->
  pairs k (job e (cell c d u)) ~~> cell c d (job (k+e-(c+d)) u).
Proof.
  intros. destruct d as [|d]; [lia|]. unfold cell.
  etransitivity; [apply (pow_map _ _ (act_map _))|].
  - apply (hit _ _ ((e-c)*2) false). lia.
  - etransitivity; [apply (commute pairH a (act_map _) (pre_map _) pair_a)|].
    apply (pow_map _ _ (pre_map _)).
    etransitivity; [apply (pow_map _ _ (act_map _)), pp|].
    rewrite <- (pow_add pairH).
    replace (k+(e-c)) with (d+1+(k+e-(c+S d))) by lia.
    apply pb_run'.
Qed.

Lemma last_two c e f g0 u :
  job (1+c+g0) (job (1+c+f) (job (2+c+e) (odd_cell c 2 u))) ~~>
  aa (3+c*2) (pairs (g0+(1+f)) (job e u)).
Proof.
  unfold odd_cell.
  assert (C0:job (2+c+e) (aa (1+c*2) (bb (bb u))) ~~>
    aa (1+c*2) (hh (bb (job e u)))).
  { etransitivity; [apply hit_bb|]. apply (pow_map _ _ (pre_map _)), pre_map, pay. }
  cbn[pow]. setoid_rewrite C0. setoid_rewrite hit_h_odd.
  rewrite (pow_add pairH g0). apply hit_h_even.
Qed.

Notation stock := (pow (cell 69 28)).
Lemma stock_pass r e u : r*97<=e ->
  job e (stock r u) ~~> stock r (job (e-r*97) u).
Proof.
  gen e. induction r; intros e E; cbn[Nat.mul pow] in *.
  - rewrite Nat.sub_0_r. reflexivity.
  - etransitivity; [apply transparent; lia|]. unfold cell at 1 2.
    apply (pow_map _ _ (pre_map _)), (pow_map _ _ (pre_map _)).
    applys_eq (IHr (e-(69+28))); flia.
Qed.

Lemma stock_push r e k u : 0<r -> r*97<=e ->
  pairs k (job e (stock r u)) ~~> stock r (job (k+e-r*97) u).
Proof.
  destruct r; [lia|]. intros. etransitivity; [apply push_cell; lia|].
  cbn[Nat.mul pow] in *. unfold cell at 1 2.
  apply (pow_map _ _ (pre_map _)), (pow_map _ _ (pre_map _)).
  applys_eq (stock_pass r (k+e-(69+28)) u); flia.
Qed.

Lemma stock_triple c d r e f g0 k u :
  0<r -> r*97<=e -> e+f+g0+1=d+r*97+k ->
  job (1+c+g0) (job (1+c+f) (job (2+c+e) (odd_cell c (2+d) (stock r u)))) ~~>
  odd_cell (1+c) d (stock r (job k u)).
Proof.
  intros R E K. destruct d.
  - etransitivity; [apply last_two|].
    apply (pow_map _ _ (pre_map _)).
    replace k with (g0+(1+f)+e-r*97) by lia. apply stock_push; auto.
  - etransitivity; [apply (triple c d e f g0 (k+r*97)); lia|].
    unfold odd_cell. replace (1+(1+c)*2) with (3+c*2) by lia.
    apply (pow_map _ _ (pre_map _)), (pow_map _ _ (pre_map _)).
    applys_eq (stock_pass r (k+r*97) u); flia.
Qed.

(* The current column absorbs a transparent cell exactly when the
   remaining pair of B's is used. d counts pairs of B's initially. *)
Definition moved d i := (i+14-d)/14.
Definition belt c d r i u :=
  let j := moved d i in
  odd_cell (c+i+j*69) ((d+j*14-i)*2) (stock (r-j) u).

Lemma belt_next c d r i u :
  0<d -> d<=14 -> moved d i < r ->
  odd_cell (1+(c+i+moved d i*69)) ((d+moved d i*14-i)*2-2)
    (stock (r-moved d i) u) = belt c d r (S i) u.
Proof.
  intros. unfold belt, moved in *.
  destruct (Nat.eq_dec ((i+14-d)/14) ((S i+14-d)/14)).
  - rewrite e. f_equal; lia.
  - replace ((d+(i+14-d)/14*14-i)*2-2) with O by lia.
    replace (r-(i+14-d)/14) with (1+(r-(S i+14-d)/14)) by lia.
    unfold odd_cell.
    rewrite (pow_add (cell 69 28) 1). cbn[pow].
    unfold cell. rewrite <- (pow_add a). f_equal; [lia|f_equal; lia].
Qed.

Definition belt_out (f:nat->nat) c d r i :=
  f (i*3) + f (S (i*3)) + f (S (S (i*3))) -
  (3*c+d*2+1+r*97+i+moved d i*138).

Lemma belt_spec (f:nat->nat) c d r n u :
  0<d -> d<=14 -> moved d n < r ->
  (forall i, i<n*3 -> c+n+r*97+2<=f i) ->
  feed f (n*3) (odd_cell c (d*2) (stock r u)) ~~>
  belt c d r n (feed (belt_out f c d r) n u).
Proof.
  intros D0 D1. induction n; intros R H0.
  - cbn[feed Nat.mul]. unfold belt.
    replace (moved d 0) with O by (unfold moved; lia).
    rewrite Nat.sub_0_r. applys_eq (reflexivity (R:=red) (odd_cell c (d*2) (stock r u))); flia.
  - assert (B0: moved d n<r) by (unfold moved in *; lia).
    cbn[Nat.mul Nat.add feed].
    etransitivity; [apply job_map,job_map,job_map,IHn; [auto|intros; specialize (H0 i ltac:(lia)); lia]|].
    rewrite <- belt_next by auto.
    pose proof (H0 (n*3) ltac:(lia)).
    pose proof (H0 (S (n*3)) ltac:(lia)).
    pose proof (H0 (S (S (n*3))) ltac:(lia)).
    unfold belt, belt_out. unfold moved in *.
    set (a0:=c+n+(n+14-d)/14*69).
    applys_eq (stock_triple a0 ((d+(n+14-d)/14*14-n)*2-2) (r-(n+14-d)/14)
      (f (n*3)-(2+a0)) (f (S (n*3))-(1+a0)) (f (S (S (n*3)))-(1+a0))
      (belt_out f c d r n) (feed (belt_out f c d r) n u)); unfold belt_out,moved; flia.
Qed.

Lemma push_odd k d e u : 0<d -> k+1=(d+1+e)*2 ->
  pow hash k (b (bars d u)) ~~> hh (bars d (job e u)).
Proof.
  destruct d as [|d]; [lia|]. intros.
  replace k with ((d+1+e)*2+1) by lia.
  rewrite (pow_add hash). etransitivity; [apply pp|].
  cbn[pow]. setoid_rewrite pb1.
  etransitivity; [apply (commute pairH hh (act_map _) (pre_map _) pair_h _ 1)|].
  apply pre_map, pb_run'.
Qed.

Lemma qbars m d k e u : 0<d -> m mod 2 = d mod 2 ->
  k+1=m mod 2+(d+e)*2 ->
  aa m (debt k (bars d u)) ~~> front (m+1) (d-1) (Nat.even m) (job e u).
Proof.
  destruct d as [|d]; [lia|]. intros D0 P0 E0.
  change (aa m (pow hash k (a (b (bars d u)))) ~~>
    aa (m+1) (mark (Nat.even m) (bars (S d-1) (job e u)))).
  rewrite (pow_add a). setoid_rewrite hash_1a.
  apply (pow_map _ _ (pre_map _)), pre_map.
  replace (S d-1) with d by lia.
  destruct (Nat.even m) eqn:E.
  - apply Nat.even_spec in E as [v V]. apply push_odd; lia.
  - assert (Nat.odd m=true) as O1 by (rewrite <- Nat.negb_even,E; auto).
    apply half_odd in O1. replace k with ((d+1+e)*2) by lia.
    etransitivity; [apply pp|apply pb_run'].
Qed.

Lemma stock_pair m d r p e f k u :
  0<e -> e*2<=m -> m mod 2=d mod 2 -> 0<r ->
  m/2+f=e+d+r*97+k ->
  job (e+f) (job e (front m d p (stock r u))) ~~>
  (match d with
   | O => front (m+139) 27 true (stock (r-1) (job k u))
   | S t => front (m+1) t (Nat.even m) (stock r (job k u))
   end).
Proof.
  intros E M P0 R V. set (j:=m+f*2-e*2-1).
  transitivity (aa m (debt j (bars d (stock r u)))).
  - assert (Z:exists v, bars d (stock r u)=z v).
    { destruct d; [|apply (mark0 false)].
      destruct r; [lia|].
      change (exists v, aa 138 (bb (bars 27 (stock r u))) = z v).
      apply (aa0 _ (pre [1;0;1;1] _)). }
    unfold front. destruct Z as [v ->].
    applys_eq (low_pair (e-1) f (m-e*2) j p v); unfold j; flia.
  - destruct d as [|d].
    + destruct r as [|r]; [lia|].
      replace (S r-1) with r by lia.
      change (aa m (debt j (aa 138 (bars 28 (stock r u)))) ~~>
        front (m+139) 27 true (stock r (job k u))).
      assert (J:j=138+(j-138)) by (unfold j; lia).
      rewrite J.
      etransitivity; [apply (pow_map _ _ (pre_map _)),
        (qaa 138 (j-138) (pre [1;0;1;1] (bars 27 (stock r u))))|].
      rewrite <- (pow_add a).
      etransitivity; [apply (qbars (m+138) 28 (j-138) (k+r*97) (stock r u)); unfold j; lia|].
      assert (B0:Nat.even (m+138)=true) by (apply Nat.even_spec; exists (m/2+69); lia).
      rewrite B0. replace (m+138+1) with (m+139) by lia.
      unfold front. apply (pow_map _ _ (pre_map _)), mark_map, (pow_map _ _ (pre_map _)).
      applys_eq (stock_pass r (k+r*97) u); flia.
    + etransitivity; [apply (qbars m (S d) j (k+r*97)); unfold j; lia|].
      replace (S d-1) with d by lia. unfold front.
      apply (pow_map _ _ (pre_map _)), mark_map, (pow_map _ _ (pre_map _)).
      applys_eq (stock_pass r (k+r*97) u); flia.
Qed.

Definition take28 d i := (i+27-d)/28.
Definition blocks_a m d i := m+i+138*take28 d i.
Definition blocks_b d i := d+28*take28 d i-i.
Definition stacked m d r p i u :=
  front (blocks_a m d i) (blocks_b d i)
    (match i with O=>p | S j=>Nat.even (m+j) end) (stock (r-take28 d i) u).
Definition out28 m d r e f i :=
  (m+i)/2+f+138*take28 d i-(e+d+97*r+4*i).

Lemma even_mod m n : m mod 2=n mod 2 -> Nat.even m=Nat.even n.
Proof.
  intro E. destruct (Nat.even m) eqn:M, (Nat.even n) eqn:N; auto.
  - apply Nat.even_spec in M as [i I]. exfalso.
    assert (Nat.even n=true) by (apply Nat.even_spec; exists (n/2); lia). congruence.
  - apply Nat.even_spec in N as [i I]. exfalso.
    assert (Nat.even m=true) by (apply Nat.even_spec; exists (m/2); lia). congruence.
Qed.

Lemma stack_next m d r p i u :
  d<28 -> m mod 2=d mod 2 ->
  match blocks_b d i with
  | O => front (blocks_a m d i+139) 27 true (stock (r-take28 d i-1) u)
  | S t => front (blocks_a m d i+1) t (Nat.even (blocks_a m d i)) (stock (r-take28 d i) u)
  end = stacked m d r p (S i) u.
Proof.
  intros. unfold stacked.
  destruct (blocks_b d i) as [|t] eqn:Z; unfold blocks_a, blocks_b, take28 in *.
  - assert (Nat.even (m+i)=true) as E by (apply Nat.even_spec; exists ((m+i)/2); lia).
    rewrite E. f_equal; [lia|lia|f_equal; lia].
  - rewrite (even_mod _ (m+i)) by lia. f_equal; [lia|lia|f_equal; lia].
Qed.

Lemma stack_many m d r p e f n u :
  d<28 -> m mod 2=d mod 2 -> 0<e -> take28 d n < r ->
  (forall i, i<n -> (e+i*5)*2<=blocks_a m d i /\
    e+d+97*r+4*i <= (m+i)/2+f+138*take28 d i) ->
  lowfeed e f n (front m d p (stock r u)) ~~>
  stacked m d r p n (feed (out28 m d r e f) n u).
Proof.
  intros D0 P0 E. induction n; intros R C0.
  - unfold stacked, blocks_a, blocks_b.
    replace (take28 d 0) with O by (unfold take28; lia).
    rewrite !Nat.mul_0_r, !Nat.add_0_r, !Nat.sub_0_r. reflexivity.
  - cbn[lowfeed feed].
    assert (B0:take28 d n < r) by (unfold take28 in *; lia).
    etransitivity; [apply job_map, job_map, IHn; [auto|intros; apply C0; lia]|].
    rewrite <- stack_next by auto. unfold stacked.
    destruct (C0 n ltac:(lia)) as [I J].
    assert (L:n<=d+28*take28 d n) by (unfold take28; lia).
    apply stock_pair; try lia.
    all: unfold blocks_a, blocks_b, out28 in *; lia.
Qed.

Definition blank := lit 0inf.
Lemma blank0 : blank ~~> z blank.
Proof.
  intros [r|] H0; [|assumption]. apply pre_some in H0 as [v [-> V]].
  unfold blank,lit in *. injection V as ->. solve_const0_eq.
Qed.
Lemma zero_blank : z blank ~~> blank.
Proof. intros s ->. apply pre_some. exists 0inf; split; solve_const0_eq. Qed.

Lemma edge hs a0 b0 : sideRLs tm hs (a0 *> 0inf) (b0 *> 0inf) ->
  act hs (pre a0 blank) ~~> pre b0 blank.
Proof.
  intros H0 [r|] W0.
  - apply pre_some in W0 as [s [-> S0]]. unfold blank,lit in S0.
    injection S0 as ->. exists (a0 *> 0inf). split; [apply pre_some; exists 0inf; split; reflexivity|auto].
  - apply pre_none in W0. discriminate W0.
Qed.
Ltac wall106 := apply BoundedConfig.sideRLs_c_spec with (T:=120); reflexivity.
Lemma edge_a : amp blank ~~> x blank.
Proof. apply (edge _ [] [0;1]). wall106. Qed.
Lemma edge_b : hash blank ~~> a (x blank).
Proof. apply (edge _ [] [0;0;1;0;1]). wall106. Qed.
Lemma edge_x : hash (x blank) ~~> x (x blank).
Proof. apply (edge _ [0;1] [0;1;0;1]). wall106. Qed.
Lemma edge_xx : hash (x (x blank)) ~~> hh (x (x blank)).
Proof. apply (edge _ [0;1;0;1] [0;1;0;0;1;0;1;0;1]). wall106. Qed.

Lemma edge_pair n :
  pairs n (x (x blank)) ~~> bars n (x (x blank)).
Proof.
  induction n; [reflexivity|].
  replace (S n) with (n+1) by lia. rewrite (pow_add pairH), (pow_add bb).
  change (pairs n (pairH (x (x blank))) ~~> bars n (bb (x (x blank)))).
  etransitivity; [apply (pow_map _ _ (act_map _)), (act_cat h h)|].
  setoid_rewrite edge_xx. setoid_rewrite hash_h.
  etransitivity; [apply (commute pairH bb (act_map _) (pre_map _) pair_b n 1)|].
  change (bb (pairs n (x (x blank))) ~~> bars n (bars 1 (x (x blank)))).
  rewrite <- (pow_add bb n 1),Nat.add_1_r. apply pre_map, IHn.
Qed.
Definition trail k u := if Nat.odd k then hh (bars (k/2) u) else bars (k/2) u.
Lemma edge_many k : pow hash k (x (x blank)) ~~> trail k (x (x blank)).
Proof.
  unfold trail. destruct (Nat.odd k) eqn:E.
  - apply half_odd in E. rewrite E at 1. rewrite (Nat.add_comm 1), pow_add.
    etransitivity; [apply pp|].
    cbn[pow]. setoid_rewrite edge_xx.
    etransitivity; [apply (commute pairH hh (act_map _) (pre_map _) pair_h _ 1)|].
    apply pre_map,edge_pair.
  - apply half_even in E. rewrite E at 1. etransitivity; [apply pp|apply edge_pair].
Qed.

Local Notation unit1 := (pre [1]).
Lemma through_mark n p u :
  pairs n (mark p u) ~~> mark p (pairs n u).
Proof. apply (pair_line n [(O,p)]). Qed.
Lemma cross_even k p u :
  pow hash (k*2) (mark p u) ~~> mark p (pow hash (k*2) u).
Proof.
  etransitivity; [apply pp|].
  etransitivity; [apply through_mark|apply mark_map,unpp].
Qed.

Lemma cross_odd k p u :
  pow hash (k*2+1) (mark p u) ~~>
  mark (negb p) (pow hash ((if p then k else S k)*2) u).
Proof.
  rewrite Nat.add_comm. etransitivity; [apply (hash_mark O p [] k)|].
  apply mark_map. destruct p; apply unpp.
Qed.

Definition turns (p:bool) := if p then 1%nat else 2%nat.
Lemma cross_bx k p u :
  pow hash (k*2+turns p) (b (x u)) ~~> mark p (pow hash (k*2) u).
Proof.
  rewrite pow_add. etransitivity; [|apply cross_even].
  apply (pow_map _ _ (act_map _)).
  destruct p.
  - apply (local_end h [0;1;1;0;1] [0;1;0;0;1] u). seg.
  - etransitivity; [apply (act_join h h)|].
    apply (local_end _ [0;1;1;0;1] [0;1;0;1;1] u). seg.
Qed.

Lemma cross_ba k p u :
  pow hash (k*2+turns p+2) (b (a (z u))) ~~>
  mark p (debt (k*2+1) (z u)).
Proof.
  rewrite pow_add, (pow_add hash (k*2)), (pow_add hash (k*2) 1).
  etransitivity; [|apply cross_even].
  apply (pow_map _ _ (act_map _)).
  etransitivity; [apply (pow_map _ _ (act_map _)), (act_join h h)|].
  setoid_rewrite pair_ba.
  transitivity (mark p (hash (amp (x (z u))))).
  - destruct p.
    + etransitivity; [apply (seg_red h (g++h) _ _ _ hash0101)|].
      apply pre_map, act_cat.
    + etransitivity; [apply (act_join h h)|]. apply pair_xx.
  - apply mark_map, act_map, (local_end _ [0;1;0] [0;0] u), at010.
Qed.

(* Move a pending b across a whole repeated word, retaining k pairs.
   The same induction works for alternating spacings and for stock cells. *)
Definition clearP (f:tape->tape) :=
  forall k u, pairs k (f u) ~~> f (pairs k u).
Definition slide r cost (src dst:tape->tape) :=
  forall k u, r<=k -> pairs (cost+k) (b (src u)) ~~> dst (pairs k (b u)).

Lemma slide_seq r c d s t i j :
  Proper (respectful red red) i ->
  slide r c s i -> slide r d t j ->
  slide r (c+d) (fun u=>s (t u)) (fun u=>i (j u)).
Proof.
  intros I X Y k u K.
  rewrite <- Nat.add_assoc.
  etransitivity; [apply X; lia|]. apply I,Y,K.
Qed.

Lemma slide_iter r d s t :
  Proper (respectful red red) t ->
  slide r d s t -> forall n, slide r (n*d) (pow s n) (pow t n).
Proof.
  intros T0 X n. induction n; intros k u K; [reflexivity|].
  cbn[Nat.mul pow]. rewrite <- Nat.add_assoc.
  etransitivity; [apply X; lia|apply T0, IHn,K].
Qed.

Definition loose d u := b (bars (2+d) u).
Definition tight d u := bb (a (hh (bars d u))).
Definition rolled c d u := bb (aa (c*2) (bars d u)).

Lemma slide_gap d : slide 0 (2+d) (loose d) (tight d).
Proof.
  intros k u K. unfold loose,tight.
  replace (2+d+k) with (d+k+2) by lia. rewrite (pow_add pairH).
  etransitivity; [apply (pow_map _ _ (act_map _))|].
  - etransitivity; [apply (act_join (h++h) (h++h))|].
    apply (local_end (h++h++h++h) [0;1;1;0;1;1;0;1;0;1;1;0;1;0;1;1]
         [0;1;0;1;1;0;0;1;0;1;0;0;1;0;1;1] (bars d u)).
    apply BoundedConfig.segRLs_c_spec with (T:=500); reflexivity.
  - etransitivity; [apply (pair_line _ [(O,false);(1%nat,true)])|].
    apply pre_map, pre_map, pre_map, pb_run.
Qed.

Lemma slide_cell c d : slide 1 (c+1+d) (cell c (1+d)) (rolled c d).
Proof.
  intros k u K. unfold cell,rolled.
  replace (c+1+d+k) with (1+(c+d+k)) by lia.
  etransitivity; [apply pay|]. apply pre_map.
  etransitivity; [apply (hit _ _ ((d+k)*2) false); lia|].
  apply (pow_map _ _ (pre_map _)).
  etransitivity; [apply pp|apply pb_run].
Qed.

Definition both (f g0:tape->tape) u := f (g0 u).
Lemma slide_gaps x0 y n :
  slide 0 (n*((2+x0)+(2+y)))
    (pow (both (loose x0) (loose y)) n)
    (pow (both (tight x0) (tight y)) n).
Proof.
  apply slide_iter.
  - intros s t U. unfold both,tight. repeat (apply pre_map || apply (pow_map _ _ (pre_map _))).
    assumption.
  - unfold both. eapply slide_seq; [|apply slide_gap|apply slide_gap].
    intros s t U. unfold tight. repeat (apply pre_map || apply (pow_map _ _ (pre_map _))). assumption.
Qed.

(* Runs a^n, B^n and all repeated packets are binary. Single cells
   remain ordinary constructors; they need no length field. *)
Inductive packet :=
| Cover (c d:nat)
| Tiles
| Gaps (d e:nat)
| Tight (d e:nat).
Definition emit p := match p with
  | Cover c d => cell c (1+d)
  | Tiles => line block81
  | Gaps d e => both (loose d) (loose e)
  | Tight d e => both (tight d) (tight e)
  end.
Inductive tok :=
| RunA (n:N) | RunB (n:N)
| Upper | Small | Bit0 | Bit1 | EndX
| Rep (p:packet) (n:N).
Definition denote t := match t with
  | RunA n => aa (N.to_nat n)
  | RunB n => bars (N.to_nat n)
  | Upper => hh | Small => b | Bit0 => z | Bit1 => unit1 | EndX => x
  | Rep p n => pow (emit p) (N.to_nat n)
  end.
Fixpoint prefix (l:list tok) u :=
  match l with [] => u | r::t => denote r (prefix t u) end.
Definition read_tape l := prefix l blank.
#[local] Instance emit_map p : Proper (respectful red red) (emit p).
Proof.
  destruct p; cbn[emit]; [|apply line_map| |]; intros s t H0;
  unfold cell,both,loose,tight; repeat (apply pre_map || apply (pow_map _ _ (pre_map _))); auto.
Qed.
#[local] Instance denote_map t : Proper (respectful red red) (denote t).
Proof. destruct t; cbn[denote]; typeclasses eauto. Qed.
#[local] Instance prefix_map l : Proper (respectful red red) (prefix l).
Proof. induction l; intros s t V; [auto|apply denote_map,IHl,V]. Qed.
Lemma prefix_app l r u : prefix (l++r) u = prefix l (prefix r u).
Proof. induction l; cbn[prefix app]; congruence. Qed.

Definition alive (u:tape) := exists r, u (Some r).
Lemma alive_pre l u : alive u -> alive (pre l u).
Proof. intros [r V]. exists (l *> r). apply pre_some; eauto. Qed.
Lemma alive_pow (f:tape->tape) n u :
  (forall v, alive v -> alive (f v)) -> alive u -> alive (pow f n u).
Proof. induction n; intros F0 H0; [auto|apply F0,IHn; auto]. Qed.
Lemma alive_line l u : alive u -> alive (line l u).
Proof.
  induction l as [|[m p] t IH]; intro R0; [auto|].
  apply alive_pow; [intros; apply alive_pre; auto|].
  destruct p; apply alive_pre,IH,R0.
Qed.
Ltac live := repeat first [apply alive_pre|apply alive_line|
  apply alive_pow; [intros|]|assumption].
Lemma alive_emit p u : alive u -> alive (emit p u).
Proof. intros V. destruct p; cbn[emit]; unfold cell,both,loose,tight; live. Qed.
Lemma read_alive l : alive (read_tape l).
Proof.
  unfold read_tape. induction l as [|t l IH]; [exists 0inf; reflexivity|].
  cbn[prefix]. destruct t; cbn[denote]; try (apply alive_pow; [apply alive_emit|assumption]); live.
Qed.

Lemma none_pow (f:tape->tape) n (u:tape) :
  (forall v:tape, v None -> f v None) -> u None -> pow f n u None.
Proof. induction n; intros F0 V; [auto|apply F0,IHn; auto]. Qed.
Ltac onone := repeat first [apply pre_none|apply none_pow; [intros|]|assumption].
Lemma none_line l (u:tape) : u None -> line l u None.
Proof.
  induction l as [|[m p] t IH]; intro V; [auto|].
  apply none_pow; [intros; onone|]. destruct p; apply pre_none,IH,V.
Qed.
Lemma none_emit p (u:tape) : u None -> emit p u None.
Proof. intros V. destruct p; cbn[emit]; unfold cell,both,loose,tight; try apply none_line; onone. Qed.
Lemma none_prefix l (u:tape) : u None -> prefix l u None.
Proof.
  induction l as [|t l IH]; intro R0; [auto|]. specialize (IH R0).
  destruct t; cbn[prefix denote]; try (apply none_pow; [apply none_emit|assumption]); onone.
Qed.

Inductive answer := Miss | Halt | Ret (l:list tok).
Definition valid u o := match o with
  | Miss => True | Halt => u ~~> stop | Ret l => u ~~> read_tape l end.
Definition attach l o := match o with Ret r => Ret (l++r) | _ => o end.
Lemma attach_spec u l v o :
  u ~~> prefix l v -> valid v o -> valid u (attach l o).
Proof.
  intros E H0. destruct o; cbn[valid attach] in *; [auto| |].
  - intros s ->. apply E,none_prefix,H0. reflexivity.
  - unfold read_tape. rewrite prefix_app. etransitivity; [apply E|apply prefix_map,H0].
Qed.

Definition invoke (k:N) (at0:bool) u :=
  pow hash (N.to_nat k) (if at0 then amp u else u).
Definition scanner := N -> bool -> list tok -> answer.
Definition correct (f:scanner) :=
  forall k t l, valid (invoke k t (read_tape l)) (f k t l).
Lemma resume_scan (f:scanner) u l k t r :
  correct f -> u ~~> prefix l (invoke k t (read_tape r)) ->
  valid u (attach l (f k t r)).
Proof. intros V E. eapply attach_spec; [apply E|apply V]. Qed.
Lemma valid_pre u v r : u ~~> v -> valid v r -> valid u r.
Proof. intros I J. destruct r; cbn[valid] in *; [auto| |]; etransitivity; eassumption. Qed.

Definition trail_out (k:N) :=
  (if N.odd k then [Upper] else []) ++ [RunB (k/2);EndX;EndX].
Lemma halfN k : N.to_nat (k/2) = N.to_nat k / 2.
Proof. rewrite N2Nat.inj_div. reflexivity. Qed.
Lemma oddN k : N.odd k = Nat.odd (N.to_nat k).
Proof.
  apply Bool.eq_true_iff_eq. rewrite N.odd_spec,Nat.odd_spec.
  split; intros [v V]; [exists (N.to_nat v)|exists (N.of_nat v)]; lia.
Qed.
Lemma trail_out_spec k :
  valid (invoke k false (x (x blank))) (Ret (trail_out k)).
Proof.
  cbn[valid]. unfold trail_out,read_tape,invoke.
  rewrite oddN. etransitivity; [apply edge_many|].
  unfold trail. destruct (Nat.odd (N.to_nat k)); cbn[app prefix denote]; rewrite halfN; reflexivity.
Qed.

Lemma again f u k t r :
  correct f -> u ~~> invoke k t (read_tape r) -> valid u (f k t r).
Proof. intros I E. eapply valid_pre; [apply E|apply I]. Qed.
Ltac next106 :=
  first [apply resume_scan; [assumption|] | apply again; [assumption|]];
  unfold invoke,read_tape; cbn[prefix denote].
Ltac last106 k :=
  replace (N.to_nat k) with (N.to_nat (k-1)+1) by lia; rewrite (pow_add hash).

Definition on_blank (f:scanner) (k:N) (t:bool) :=
  if t then f k false [EndX]
  else if N.eqb k 0 then Ret []
  else attach [RunA 1] (f (k-1)%N false [EndX]).
Lemma on_blank_ok f k t : correct f ->
  valid (invoke k t blank) (on_blank f k t).
Proof.
  intro V. unfold on_blank. destruct t.
  - next106. apply (pow_map _ _ (act_map _)), edge_a.
  - destruct (N.eqb_spec k 0); [subst; cbn[valid]; reflexivity|].
    next106. last106 k. etransitivity; [apply (pow_map _ _ (act_map _)), edge_b|].
    apply hash_1a.
Qed.

Definition on_end (k:N) (more:bool) :=
  if more then Ret (trail_out k) else
  if N.eqb k 0 then Ret [EndX] else Ret (trail_out (k-1)).
Lemma on_end_ok k (t:bool) :
  valid (invoke k false (if t then x (x blank) else x blank)) (on_end k t).
Proof.
  destruct t; [apply trail_out_spec|]. cbn[on_end].
  destruct (N.eqb_spec k 0); [subst; cbn[valid]; reflexivity|].
  eapply valid_pre; [|apply trail_out_spec]. unfold invoke.
  last106 k. apply (pow_map _ _ (act_map _)), edge_x.
Qed.

Definition putB (n:N) t := if N.eqb n 0 then t else RunB n::t.
Lemma putB_ok n t : read_tape (putB n t)=bars (N.to_nat n) (read_tape t).
Proof. unfold putB. destruct (N.eqb_spec n 0); [subst|]; reflexivity. Qed.
Definition putA (n:N) t := if N.eqb n 0 then t else RunA n::t.
Lemma putA_ok n t : read_tape (putA n t)=aa (N.to_nat n) (read_tape t).
Proof. unfold putA. destruct (N.eqb_spec n 0); [subst|]; reflexivity. Qed.

Definition on_a (f:scanner) (k:N) (t:bool) n r :=
  attach [RunA n] (f (if t then k+n else k)%N t r).
Lemma on_a_ok f k t n r : correct f ->
  valid (invoke k t (read_tape (RunA n::r))) (on_a f k t n r).
Proof.
  intros. unfold on_a. next106. destruct t; [rewrite N2Nat.inj_add; apply fifo_aas|apply hash_aa].
Qed.

Lemma even_pow k (f0:tape->tape) u :
  Proper (respectful red red) f0 -> clearP f0 -> N.odd k=false ->
  invoke k false (f0 u) ~~> f0 (invoke k false u).
Proof.
  intros P0 CP E. unfold invoke. rewrite oddN in E. apply half_even in E.
  rewrite E. etransitivity; [apply pp|].
  etransitivity; [apply CP|].
  apply P0,unpp.
Qed.

Definition on_bar (f:scanner) (k n:N) r :=
  if N.odd k then
    if N.eqb n 0 then Miss
    else attach [Upper] (f (N.succ k) false (putB (n-1) r))
  else attach [RunB n] (f k false r).
Lemma on_bar_ok f k n r : correct f ->
  valid (invoke k false (read_tape (RunB n::r))) (on_bar f k n r).
Proof.
  intro V. unfold on_bar. destruct (N.odd k) eqn:E.
  - destruct (N.eqb_spec n 0); [exact I|].
    apply resume_scan; [auto|]. rewrite putB_ok. unfold read_tape,invoke. cbn[prefix denote].
    rewrite oddN in E. apply half_odd in E.
    replace (N.to_nat n) with (1+N.to_nat (n-1)) by lia.
    replace (N.to_nat k) with (N.to_nat k/2*2+1) at 1 by lia.
    replace (N.to_nat (N.succ k)) with (S (N.to_nat k/2)*2) by lia.
    apply (cross_odd _ false).
  - apply resume_scan; [auto|]. unfold read_tape; cbn[prefix denote].
    apply even_pow; [typeclasses eauto| |auto].
    intros i v. apply (commute pairH bb (act_map _) (pre_map _) pair_b).
Qed.

(* b followed by a run of B. An odd signal consumes only the first
   letter here; its even remainder then uses the long-run case. *)
Definition on_bbar (f:scanner) (k n:N) r :=
  if N.odd k then
    if N.eqb n 0 then Miss else
    attach [Upper] (f (k-1)%N false (Small::putB (n-1) r))
  else
    let t := N.min n (k/2) in
    attach [RunB t] (f (k-t*2)%N false (Small::putB (n-t) r)).

Lemma on_bbar_ok f k n r : correct f ->
  valid (invoke k false (read_tape (Small::RunB n::r))) (on_bbar f k n r).
Proof.
  intro V. unfold on_bbar. destruct (N.odd k) eqn:E; rewrite oddN in E.
  - destruct (N.eqb_spec n 0); [exact I|].
    apply resume_scan; [auto|].
    change (invoke k false (b (bars (N.to_nat n) (read_tape r))) ~~>
      hh (invoke (k-1) false (b (read_tape (putB (n-1) r))))).
    rewrite putB_ok. unfold invoke. apply half_odd in E.
    replace (N.to_nat n) with (1+N.to_nat (n-1)) by lia.
    replace (N.to_nat (k-1)) with (N.to_nat k/2*2) by lia.
    rewrite E at 1. rewrite (Nat.add_comm 1).
    apply (cross_bx _ true).
  - apply resume_scan; [auto|].
    set (t:=N.min n (k/2)).
    change (invoke k false (b (bars (N.to_nat n) (read_tape r))) ~~>
      bars (N.to_nat t) (invoke (k-t*2) false (b (read_tape (putB (n-t) r))))).
    rewrite putB_ok. unfold invoke. apply half_even in E.
    set (j:=N.to_nat k/2-N.to_nat t).
    assert (A0:N.to_nat k=(N.to_nat t+j)*2) by (unfold j,t; rewrite N2Nat.inj_min, halfN; lia).
    assert (B0:N.to_nat t<=N.to_nat n) by (unfold t; rewrite N2Nat.inj_min; lia).
    replace (N.to_nat (k-t*2)) with (j*2) by lia.
    replace (N.to_nat n) with (N.to_nat t+N.to_nat (n-t)) at 1 by lia.
    rewrite (pow_add bb), A0 at 1.
    etransitivity; [apply pp|]. etransitivity; [apply pb_run|].
    apply (pow_map _ _ (pre_map _)),unpp.
Qed.

(* Only two rules need to inspect a bit just beyond their input word.
   The blank suffix counts as a zero, including at the very end. *)
Definition begins (t:tape) := exists u, t ~~> z u /\ z u ~~> t.
Definition zero_head l := match l with
  | [] => true | Bit1::_ => false
  | RunA n::_ | RunB n::_ | Rep _ n::_ => negb (N.eqb n 0)
  | _ => true end.
Lemma starts0 u : begins (z u).
Proof. exists u; split; reflexivity. Qed.
Lemma starts_emit p u : begins (emit p u).
Proof.
  destruct p; cbn[emit]; unfold cell,both,loose,tight; try destruct (c*2); cbn[pow];
    apply starts0.
Qed.
Lemma zero_head_ok l : zero_head l=true -> begins (read_tape l).
Proof.
  destruct l as [|t l]; [intro; exists blank; auto using blank0,zero_blank|].
  destruct t; cbn[zero_head]; intros V; try discriminate; unfold read_tape; cbn[prefix denote];
    try (apply starts0);
    apply Bool.negb_true_iff,N.eqb_neq in V; destruct (N.to_nat n) eqn:E; try lia;
    try apply starts_emit; apply starts0.
Qed.
Lemma lift0 (i j:tape->tape) t :
  Proper (respectful red red) i -> Proper (respectful red red) j ->
  (forall u, i (z u) ~~> j (z u)) -> begins t -> i t ~~> j t.
Proof.
  intros I J R [u [P Q]]. etransitivity; [apply I,P|].
  etransitivity; [apply R|apply J,Q].
Qed.
Lemma hash_fatal l k :
  pow hash (1+k) (b (unit1 (read_tape l))) ~~> stop.
Proof.
  intros s ->. replace (1+k) with (k+1) by lia. rewrite pow_add.
  apply none_pow; [intros; left; assumption|].
  destruct (read_alive l) as [r R]. right. exists ([0;1;1;1] *> r).
  split; [apply (pre_some [0;1;1;1]); eauto|apply hash0111].
Qed.
Lemma amp_fatal l k :
  fifo k (b (read_tape l)) ~~> stop.
Proof.
  intros s ->. apply none_pow; [intros; left; assumption|].
  destruct (read_alive l) as [r R]. right. exists ([0;1;1] *> r).
  split; [apply pre_some; eauto|apply at011].
Qed.

Definition on_gmark (f:scanner) (k:N) (p:bool) r :=
  if N.eqb k 0 then f 0%N false (if p then Bit0::RunA 1::r else RunA 1::Bit1::r)
  else if andb p (negb (zero_head r)) then Miss
  else attach [RunA 1] (f (k-1)%N false (Bit0::r)).
Lemma on_gmark_ok f k p r : correct f ->
  valid (invoke k true (mark p (read_tape r))) (on_gmark f k p r).
Proof.
  intro V. unfold on_gmark. destruct (N.eqb_spec k 0).
  - subst. apply again; [auto|]. destruct p.
    + apply (local_end g [0;1;0;0;1] [0;0;0;1] (read_tape r)). seg.
    + apply (local_end g [0;1;0;1;1] [0;0;1;1] (read_tape r)). seg.
  - destruct p.
    + destruct (zero_head r) eqn:E; [|exact I]. next106.
      replace (N.to_nat k) with (1+N.to_nat (k-1)) by lia.
      apply (lift0 (fun u=> fifo (1+N.to_nat (k-1)) (hh u))
         (fun u=> a (debt (N.to_nat (k-1)) u))).
      * intros i j R. apply (pow_map _ _ (act_map _)),act_map,pre_map,R.
      * intros i j R. apply pre_map,(pow_map _ _ (act_map _)),pre_map,R.
      * apply (fifo_short _ true).
      * apply zero_head_ok,E.
    + next106. last106 k. etransitivity; [|apply hash_1a].
      apply (pow_map _ _ (act_map _)).
      etransitivity; [apply (act_join g h)|].
      apply (local_end _ [0;1;0;1;1] [0;0;1;0] (prefix r blank)). seg.
Qed.

Lemma qb k u : debt (1+k) (b u) ~~> a (debt k u).
Proof.
  rewrite Nat.add_comm,pow_add. etransitivity; [|apply hash_1a].
  apply (pow_map _ _ (act_map _)),(local_end h [0;0;1;1] [0;0;1;0] u). seg.
Qed.
Definition on_za (f:scanner) (k n:N) r :=
  let t:=N.min n k in let s:=putA (n-t) r in
  if zero_head s then attach [RunA t] (f (k-t)%N false (Bit0::s)) else Miss.
Lemma on_za_ok f k n r : correct f ->
  valid (invoke k false (read_tape (Bit0::RunA n::r))) (on_za f k n r).
Proof.
  intro V. unfold on_za. set (t:=N.min n k).
  destruct (zero_head (putA (n-t) r)) eqn:E; [|exact I].
  next106.
  assert (U:(t<=n /\ t<=k)%N) by (unfold t; lia).
  replace (N.to_nat k) with (N.to_nat t+N.to_nat (k-t)) by lia.
  replace (N.to_nat n) with (N.to_nat t+N.to_nat (n-t)) by lia.
  rewrite pow_add with (f:=a).
  change (debt (N.to_nat t+N.to_nat (k-t)) (aa (N.to_nat t) (aa (N.to_nat (n-t)) (read_tape r))) ~~>
    aa (N.to_nat t) (debt (N.to_nat (k-t)) (read_tape (putA (n-t) r)))).
  rewrite <- putA_ok. apply zero_head_ok in E as [u [P Q]].
  etransitivity; [apply (pow_map _ _ (act_map _)),pre_map,(pow_map _ _ (pre_map _)),P|].
  etransitivity; [apply qaa|apply (pow_map _ _ (pre_map _)),(pow_map _ _ (act_map _)),pre_map,Q].
Qed.

Definition pieces p := match p with
  | Cover c d => [RunA (N.of_nat (c*2));RunB (N.of_nat (1+d))]
  | Tiles => [RunA 1;Upper;RunB 40;RunA 1;Upper;RunB 39]
  | Gaps d e => [Small;RunB (N.of_nat (2+d));Small;RunB (N.of_nat (2+e))]
  | Tight d e => [RunB 1;RunA 1;Upper;RunB (N.of_nat d);RunB 1;RunA 1;Upper;RunB (N.of_nat e)]
  end.
Lemma pieces_ok p u : prefix (pieces p) u=emit p u.
Proof.
  destruct p; cbn[pieces prefix denote]; rewrite ?Nat2N.id.
  - reflexivity.
  - change (a (hh (bars 40 (a (hh (bars 39 u))))) = line block81 u).
    unfold block81,section1. rewrite line_app. cbn[line]. rewrite !line_bars. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
Definition putP p (n:N) t := if N.eqb n 0 then t else Rep p n::t.
Lemma putP_ok p n t : read_tape (putP p n t)=pow (emit p) (N.to_nat n) (read_tape t).
Proof. unfold putP. destruct (N.eqb_spec n 0); [subst|]; reflexivity. Qed.
Definition open1 p (n:N) t :=
  if N.eqb n 0 then t else pieces p ++ putP p (n-1) t.
Lemma open1_ok p n t : read_tape (open1 p n t) = read_tape (Rep p n::t).
Proof.
  unfold open1. destruct (N.eqb_spec n 0); [subst; reflexivity|].
  unfold read_tape. rewrite prefix_app,pieces_ok. fold (read_tape (putP p (n-1) t)).
  rewrite putP_ok. cbn[prefix denote].
  replace (N.to_nat n) with (1+N.to_nat (n-1)) by lia. reflexivity.
Qed.
Definition porous p := match p with Gaps _ _ => false | _ => true end.
Lemma clear_iter f :
  Proper (respectful red red) f -> clearP f -> forall n, clearP (pow f n).
Proof.
  intros P R n k u. induction n; [reflexivity|].
  cbn[pow]. etransitivity; [apply R|apply P,IHn].
Qed.
Definition trailT d := (O,false)::section1 1 d.
Lemma trailT_ok d u : tight d u = line (trailT d) u.
Proof. unfold trailT,section1. cbn[line]. rewrite line_bars. reflexivity. Qed.
Lemma porous_ok p : porous p=true -> clearP (emit p).
Proof.
  destruct p; try discriminate; intros E k u.
  - unfold emit. rewrite <- (line_section c (1+d) u), <- (line_section c (1+d) (pairs k u)) by lia.
    apply pair_line.
  - apply pair_line.
  - cbn[emit]. unfold both. rewrite !trailT_ok, <- !line_app. apply pair_line.
Qed.
Definition on_rep (f:scanner) (k:N) t p n r :=
  if andb (negb t) (andb (negb (N.odd k)) (porous p))
  then attach [Rep p n] (f k false r) else f k t (open1 p n r).
Lemma on_rep_ok f k t p n r : correct f ->
  valid (invoke k t (read_tape (Rep p n::r))) (on_rep f k t p n r).
Proof.
  intro V. unfold on_rep. destruct (andb _ _) eqn:E.
  - apply Bool.andb_true_iff in E as [T E]. apply Bool.andb_true_iff in E as [K P].
    apply Bool.negb_true_iff in T,K. subst. next106.
    apply even_pow; [typeclasses eauto|apply clear_iter; [typeclasses eauto|apply porous_ok,P]|auto].
  - apply again; [auto|rewrite open1_ok; reflexivity].
Qed.

Definition on_z (f:scanner) (k:N) l := match l with
  | [] => f k false []
  | RunA n::r => on_za f k n r
  | RunB n::r => if N.eqb n 0 then Miss else
      attach [RunA 1] (f k false (Small::putB (n-1) r))
  | Upper::r => attach [RunA 2] (f k false r)
  | Small::r => attach [RunA 1] (f (k-1)%N false (Bit0::r))
  | Bit0::r => attach [RunA 1] (f (k-1)%N true r)
  | Bit1::_ => Miss
  | EndX::r => attach [RunA 1] (f k false r)
  | Rep p n::r => f k false (Bit0::open1 p n r)
  end.
Lemma on_z_ok f k l : correct f -> (0<k)%N ->
  valid (invoke k false (read_tape (Bit0::l))) (on_z f k l).
Proof.
  intros V K. destruct l as [|t r]; [next106; apply (pow_map _ _ (act_map _)),zero_blank|].
  destruct t; cbn[on_z].
  - apply on_za_ok,V.
  - destruct (N.eqb_spec n 0); [exact I|].
    apply resume_scan; [auto|].
    change (invoke k false (z (bars (N.to_nat n) (read_tape r))) ~~>
      a (invoke k false (b (read_tape (putB (n-1) r))))).
    rewrite putB_ok. replace (N.to_nat n) with (1+N.to_nat (n-1)) by lia.
    apply hash_1a.
  - next106. apply (hash_aa _ 2).
  - next106. replace (N.to_nat k) with (1+N.to_nat (k-1)) by lia. apply qb.
  - next106. replace (N.to_nat k) with (1+N.to_nat (k-1)) by lia. apply debt_zero.
  - exact I.
  - next106. apply hash_1a.
  - apply again; [auto|].
    change (invoke k false (z (read_tape (Rep p n::r))) ~~> invoke k false (z (read_tape (open1 p n r)))).
    rewrite open1_ok; reflexivity.
Qed.

Definition on_g (f:scanner) (k:N) l := match l with
  | [] => on_blank f k true
  | RunA n::r => on_a f k true n r
  | RunB n::r => if N.eqb n 0 then Miss else on_gmark f k false (putB (n-1) r)
  | Upper::r => on_gmark f k true r
  | Small::_ => Halt
  | Bit0::RunA n::r => if N.eqb n 0 then Miss else f k false (Small::putA (n-1) r)
  | Bit1::r => f (N.succ k) false r
  | [EndX] => f k false []
  | [EndX;EndX] => attach [RunA 1] (f k false [])
  | Rep p n::r => on_rep f k true p n r
  | _ => Miss end.
Lemma on_g_ok f k l : correct f ->
  valid (invoke k true (read_tape l)) (on_g f k l).
Proof.
  intro V. destruct l as [|t r]; [apply on_blank_ok,V|].
  destruct t; cbn[on_g].
  - apply on_a_ok,V.
  - destruct (N.eqb_spec n 0); [exact I|].
    eapply valid_pre; [|apply on_gmark_ok,V]. rewrite putB_ok.
    unfold read_tape. cbn[prefix denote]. replace (N.to_nat n) with (1+N.to_nat (n-1)) by lia. reflexivity.
  - apply on_gmark_ok,V.
  - apply amp_fatal.
  - destruct r as [|t r]; [exact I|]. destruct t; try exact I.
    destruct (N.eqb_spec n 0); [exact I|]. apply again; [auto|].
    change (invoke k true (z (aa (N.to_nat n) (read_tape r))) ~~>
      invoke k false (b (read_tape (putA (n-1) r)))).
    rewrite putA_ok. replace (N.to_nat n) with (1+N.to_nat (n-1)) by lia.
    apply (pow_map _ _ (act_map _)),(local_end g [0;0;0;1] [0;1;1] _). seg.
  - next106. rewrite N2Nat.inj_succ.
    replace (S (N.to_nat k)) with (N.to_nat k+1) by lia. rewrite pow_add.
    apply (pow_map _ _ (act_map _)),(seg_red g h [1] [] _),at1.
  - destruct r as [|t r].
    + next106. apply (pow_map _ _ (act_map _)),(edge _ [0;1] []). wall106.
    + destruct t; try exact I. destruct r; [|exact I].
      next106. etransitivity; [|apply hash_1a].
      apply (pow_map _ _ (act_map _)),(edge _ [0;1;0;1] w). wall106.
  - apply on_rep_ok,V.
Qed.

Definition badge (p:bool) := if p then Upper else RunB 1.
Lemma badge_ok p : denote (badge p) = mark p.
Proof. destruct p; reflexivity. Qed.
Definition costN k := (if N.odd k then 1 else 2)%N.
Lemma costN_ok k : (0<k)%N ->
  exists i, N.to_nat k=i*2+turns (N.odd k) /\ N.to_nat (k-costN k)=i*2.
Proof.
  intro K. unfold costN. rewrite oddN. destruct (Nat.odd (N.to_nat k)) eqn:E.
  - apply half_odd in E. exists (N.to_nat k/2). cbn[turns]. lia.
  - apply half_even in E. exists (N.to_nat k/2-1). cbn[turns]. lia.
Qed.

Definition bite (f:scanner) k r :=
  attach [badge (N.odd k)] (f (k-costN k)%N false r).
Lemma bite_ok f k r : correct f -> (0<k)%N ->
  valid (invoke k false (b (x (read_tape r)))) (bite f k r).
Proof.
  intros V K. unfold bite. next106. rewrite badge_ok.
  destruct (costN_ok k K) as [i [E R]]. rewrite R,E. apply cross_bx.
Qed.

Definition on_ba (f:scanner) (k n:N) r :=
  let l:=putA (n-1) r in
  if andb (andb (N.ltb 2 k) (N.ltb 0 n)) (zero_head l)
  then attach [badge (N.odd k)] (f (k-costN k-1)%N false (Bit0::l)) else Miss.
Lemma on_ba_ok f k n r : correct f ->
  valid (invoke k false (read_tape (Small::RunA n::r))) (on_ba f k n r).
Proof.
  intro V. unfold on_ba. destruct (andb _ _) eqn:E; [|exact I].
  repeat rewrite Bool.andb_true_iff in E. destruct E as [[K L] E].
  apply N.ltb_lt in K,L. apply resume_scan; [auto|]. cbn[prefix]. rewrite badge_ok.
  change (invoke k false (b (aa (N.to_nat n) (read_tape r))) ~~>
    mark (N.odd k) (invoke (k-costN k-1) false (z (read_tape (putA (n-1) r))))).
  replace (N.to_nat n) with (1+N.to_nat (n-1)) by lia. rewrite (pow_add a), <- putA_ok. cbn[pow].
  apply zero_head_ok in E as [u [P Q]].
  destruct (costN_ok k ltac:(lia)) as [i [E R]].
  assert (A0: turns (N.odd k)<=2) by (unfold turns; destruct (N.odd k); lia).
  unfold invoke. replace (N.to_nat k) with ((i-1)*2+turns (N.odd k)+2) by lia.
  replace (N.to_nat (k-costN k-1)) with ((i-1)*2+1) by lia.
  etransitivity; [apply (pow_map _ _ (act_map _)),pre_map,pre_map,P|].
  etransitivity; [apply cross_ba|apply mark_map,(pow_map _ _ (act_map _)),pre_map,Q].
Qed.

Definition roll_out c d (n:N) :=
  [RunB 1;Rep (Cover c d) (n-1);RunA (N.of_nat (c*2));RunB (N.of_nat d)].
Lemma rotate c d n u :
  pow (rolled c d) (1+n) u = bb (pow (cell c (1+d)) n (aa (c*2) (bars d u))).
Proof.
  induction n; [reflexivity|].
  change (pow (rolled c d) (1+S n) u) with (rolled c d (pow (rolled c d) (1+n) u)).
  rewrite IHn. cbn[pow]. unfold rolled,cell. replace (1+d) with (d+1) by lia.
  rewrite (pow_add bb). reflexivity.
Qed.
Lemma roll_out_ok c d n u : (0<n)%N ->
  prefix (roll_out c d n) u = pow (rolled c d) (N.to_nat n) u.
Proof.
  intro H0. unfold roll_out. cbn[prefix denote emit]. rewrite !Nat2N.id.
  replace (N.to_nat n) with (1+N.to_nat (n-1)) by lia. symmetry; apply rotate.
Qed.

Definition fee p := match p with
  | Cover c d => c+1+d
  | Gaps d e => 2+d+(2+e)
  | _ => O end.
Definition margin p := match p with Cover _ _ => 1%nat | _ => O end.
Definition swept p n := match p with
  | Cover c d => roll_out c d n
  | Gaps d e => [Rep (Tight d e) n]
  | _ => [] end.
Lemma sweep_ok p n : 0<fee p -> (0<n)%N ->
  slide (margin p) (N.to_nat n*fee p)
    (pow (emit p) (N.to_nat n)) (prefix (swept p n)).
Proof.
  destruct p; intros F0 V; try solve [inversion F0]; cbn[emit margin swept fee] in *.
  - intros j u K. rewrite roll_out_ok by auto.
    eapply slide_iter; [|apply slide_cell|assumption].
    intros s t U. unfold rolled. apply pre_map,(pow_map _ _ (pre_map _)),(pow_map _ _ (pre_map _)),U.
  - apply slide_gaps.
Qed.

Definition quota (k n:N) p :=
  if N.odd k then 0%N else
  N.min n ((k/2-N.of_nat (margin p))/N.of_nat (fee p)).
Lemma quota_ok k n p : (0<quota k n p)%N ->
  let t := quota k n p in
  0<fee p /\ (t<=n)%N /\ N.odd k=false /\
  N.to_nat t*fee p+margin p<=N.to_nat k/2.
Proof.
  unfold quota. destruct (N.odd k); [lia|].
  set (m:=(k/2-N.of_nat (margin p))%N).
  set (d:=N.of_nat (fee p)).
  intro V. assert (F:(0<d)%N).
  { destruct d; [rewrite N.div_0_r in V|]; lia. }
  assert (B: (N.min n (m/d)*d<=m)%N).
  { transitivity (m/d*d)%N; [apply N.mul_le_mono_r; lia|rewrite N.mul_comm; apply N.Div0.mul_div_le]. }
  set (t:=N.min n (m/d)) in *.
  assert (X:(0<t*d)%N) by (apply N.mul_pos_pos; auto).
  assert (Y:0<N.to_nat (t*d)<=N.to_nat m) by lia.
  unfold m in Y. rewrite N2Nat.inj_sub,halfN,Nat2N.id,N2Nat.inj_mul in Y.
  unfold d in Y,F. rewrite Nat2N.id in Y.
  repeat split; [lia|unfold t; lia|lia].
Qed.

Definition on_brep (f:scanner) k p n r :=
  let t := quota k n p in
  if N.eqb t 0 then f k false (Small::open1 p n r)
  else attach (swept p t) (f (k-t*N.of_nat (fee p)*2)%N false (Small::putP p (n-t) r)).
Lemma on_brep_ok f k p n r : correct f ->
  valid (invoke k false (read_tape (Small::Rep p n::r))) (on_brep f k p n r).
Proof.
  intro V. unfold on_brep. destruct (N.eqb_spec (quota k n p) 0).
  - apply again; [auto|]. change (invoke k false (b (read_tape (Rep p n::r))) ~~>
      invoke k false (b (read_tape (open1 p n r)))). rewrite open1_ok. reflexivity.
  - pose proof (quota_ok k n p ltac:(lia)) as [F [T [E U]]].
    rewrite oddN in E. apply half_even in E.
    apply resume_scan; [auto|]. set (t:=quota k n p) in *.
    change (invoke k false (b (pow (emit p) (N.to_nat n) (read_tape r))) ~~>
      prefix (swept p t) (invoke (k-t*N.of_nat (fee p)*2) false (b (read_tape (putP p (n-t) r))))).
    rewrite putP_ok. unfold invoke.
    set (i:=N.to_nat k/2-N.to_nat t*fee p).
    replace (N.to_nat n) with (N.to_nat t+N.to_nat (n-t)) by lia.
    rewrite (pow_add (emit p)).
    replace (N.to_nat (k-t*N.of_nat (fee p)*2)) with (i*2)
      by (rewrite N2Nat.inj_sub,!N2Nat.inj_mul,Nat2N.id; unfold i; lia).
    replace (N.to_nat k) with ((N.to_nat t*fee p+i)*2) at 1 by (unfold i; lia).
    etransitivity; [apply pp|]. etransitivity; [apply sweep_ok; unfold i; lia|].
    apply prefix_map,unpp.
Qed.

Definition on_b (f:scanner) k l := match l with
  | RunA n::r => on_ba f k n r
  | RunB n::r => on_bbar f k n r
  | Upper::r => bite f k (RunA 1::r)
  | Small::r => bite f k (Bit1::r)
  | Bit1::_ => Halt
  | EndX::r => bite f k r
  | Rep p n::r => on_brep f k p n r
  | _ => Miss end.
Lemma on_b_ok f k l : correct f -> (0<k)%N ->
  valid (invoke k false (read_tape (Small::l))) (on_b f k l).
Proof.
  intros V K. destruct l as [|t r]; [exact I|].
  destruct t; cbn[on_b]; try exact I;
    try apply on_ba_ok; try apply on_bbar_ok; try apply on_brep_ok; try apply bite_ok; auto.
  change (pow hash (N.to_nat k) (b (unit1 (read_tape r))) ~~> stop).
  replace (N.to_nat k) with (1+N.to_nat (k-1)) by lia. apply hash_fatal.
Qed.

Definition on_hash (f:scanner) k l := match l with
  | [] => on_blank f k false
  | RunA n::r => on_a f k false n r
  | RunB n::r => on_bar f k n r
  | Upper::r => if N.odd k then attach [RunB 1] (f (k-1)%N false r)
                else attach [Upper] (f k false r)
  | Small::r => on_b f k r
  | Bit0::r => on_z f k r
  | Bit1::r => f (k-1)%N false (Bit0::r)
  | [EndX] => on_end k false
  | [EndX;EndX] => on_end k true
  | Rep p n::r => on_rep f k false p n r
  | _ => Miss end.
Lemma on_hash_ok f k l : correct f -> (0<k)%N ->
  valid (invoke k false (read_tape l)) (on_hash f k l).
Proof.
  intros V K. destruct l as [|t r]; [apply on_blank_ok,V|].
  destruct t; cbn[on_hash].
  - apply on_a_ok,V.
  - apply on_bar_ok,V.
  - destruct (N.odd k) eqn:E; next106; rewrite oddN in E.
    + apply half_odd in E.
      replace (N.to_nat (k-1)) with (N.to_nat k/2*2) by lia.
      rewrite E at 1. rewrite (Nat.add_comm 1). apply (cross_odd _ true).
    + apply half_even in E. rewrite E. apply (cross_even _ true).
  - apply on_b_ok; auto.
  - apply on_z_ok; auto.
  - next106. last106 k. apply (pow_map _ _ (act_map _)),(local_end h [1] [0] _),hash1.
  - destruct r as [|t r]; [apply (on_end_ok k false)|].
    destruct t; try exact I. destruct r; [apply (on_end_ok k true)|exact I].
  - apply on_rep_ok,V.
Qed.

Fixpoint scan fuel : scanner := match fuel with
  | O => fun _ _ _ => Miss
  | S m => fun k t l => if t then on_g (scan m) k l
    else if N.eqb k 0 then Ret l else on_hash (scan m) k l
  end.
Lemma scan_ok fuel : correct (scan fuel).
Proof.
  induction fuel; intros k t l; [exact I|].
  cbn[scan]. destruct t; [apply on_g_ok,IHfuel|].
  destruct (N.eqb_spec k 0); [subst; cbn[valid]; reflexivity|apply on_hash_ok; auto; lia].
Qed.

(* Canonicalise the spine only. No word from inside Rep is copied. *)
Definition same_packet (p q:packet) : {p=q}+{p<>q}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition joinA n l :=
  if N.eqb n 0 then l else match l with
  | RunA m::r => RunA (n+m)::r | _ => RunA n::l end.
Definition joinB n l :=
  if N.eqb n 0 then l else match l with
  | RunB m::r => RunB (n+m)::r | _ => RunB n::l end.
Definition joinP p n l :=
  if N.eqb n 0 then l else match l with
  | Rep q m::r => if same_packet p q then Rep p (n+m)::r else Rep p n::l
  | _ => Rep p n::l end.
Lemma joinA_ok n l : read_tape (joinA n l)=aa (N.to_nat n) (read_tape l).
Proof.
  unfold joinA. destruct (N.eqb_spec n 0); [subst; reflexivity|].
  destruct l as [|t r]; [reflexivity|destruct t; try reflexivity].
  unfold read_tape; cbn[prefix denote]. rewrite N2Nat.inj_add,pow_add. reflexivity.
Qed.
Lemma joinB_ok n l : read_tape (joinB n l)=bars (N.to_nat n) (read_tape l).
Proof.
  unfold joinB. destruct (N.eqb_spec n 0); [subst; reflexivity|].
  destruct l as [|t r]; [reflexivity|destruct t; try reflexivity].
  unfold read_tape; cbn[prefix denote]. rewrite N2Nat.inj_add,pow_add. reflexivity.
Qed.
Lemma joinP_ok p n l : read_tape (joinP p n l)=pow (emit p) (N.to_nat n) (read_tape l).
Proof.
  unfold joinP. destruct (N.eqb_spec n 0); [subst; reflexivity|].
  destruct l as [|t r]; [reflexivity|destruct t; try reflexivity].
  destruct (same_packet p p0); [subst|reflexivity].
  unfold read_tape; cbn[prefix denote]. rewrite N2Nat.inj_add,pow_add. reflexivity.
Qed.

Definition prepend t l := match t with
  | RunA n => joinA n l
  | RunB n => joinB n l
  | Rep p n => joinP p n l
  | Bit0 => match l with [] => [] | _ => Bit0::l end
  | _ => t::l end.
Lemma prepend_ok t l : denote t (read_tape l) ~~> read_tape (prepend t l).
Proof.
  destruct t; cbn[prepend]; try reflexivity;
  try (rewrite joinA_ok || rewrite joinB_ok || rewrite joinP_ok; reflexivity).
  destruct l; [apply zero_blank|reflexivity].
Qed.
Definition splice l r := fold_right prepend r l.
Lemma splice_ok l r : prefix l (read_tape r) ~~> read_tape (splice l r).
Proof.
  unfold splice. induction l; [reflexivity|].
  etransitivity; [apply denote_map, IHl|apply prepend_ok].
Qed.
Definition squash l := splice l [].
Lemma squash_ok l : read_tape l ~~> read_tape (squash l).
Proof. apply (splice_ok l []). Qed.

Definition then_ret (o:answer) (f:list tok -> answer) :=
  match o with Ret l => f l | _ => o end.
Lemma then_ret_ok (p:tape->tape) u o f :
  Proper (respectful red red) p -> p stop ~~> stop ->
  valid u o -> (forall l, valid (p (read_tape l)) (f l)) -> valid (p u) (then_ret o f).
Proof.
  intros P H0 R F0. destruct o; cbn[then_ret valid] in *; [auto| |].
  - etransitivity; [apply P,R|auto].
  - eapply valid_pre; [apply P,R|apply F0].
Qed.
Definition clean o := then_ret o (fun l=> Ret (squash l)).
Lemma clean_ok u o : valid u o -> valid u (clean o).
Proof.
  intro V. destruct o; try exact V. cbn[valid clean then_ret] in *. etransitivity; [exact V|apply squash_ok].
Qed.

Definition once fuel l := clean (attach [RunA 1] (scan fuel 0%N true l)).
Lemma once_ok fuel l : valid (round (read_tape l)) (once fuel l).
Proof.
  apply clean_ok. eapply attach_spec; [|apply scan_ok]. reflexivity.
Qed.

Definition refund l := match l with
  | RunB n::r => if N.eqb n 0 then Miss else Ret (putB (n-1) r)
  | _ => Miss end.
Definition single fuel (e:N) l :=
  then_ret (clean (scan fuel ((1+e)*2)%N false (Small::l))) refund.
Lemma single_ok fuel e l :
  valid (job (N.to_nat e) (read_tape l)) (single fuel e l).
Proof.
  unfold single.
  pose proof (clean_ok _ _ (scan_ok fuel ((1+e)*2)%N false (Small::l))) as V.
  unfold invoke in V. rewrite N2Nat.inj_mul,N2Nat.inj_add in V.
  destruct (clean _) as [| |r]; [exact I| |].
  - intros s ->. unfold job,cut. apply unpp,V. reflexivity.
  - destruct r as [|t r]; [exact I|]. destruct t; try exact I.
    cbn[then_ret refund]. destruct (N.eqb_spec n 0); [exact I|].
    cbn[valid]. rewrite putB_ok. apply job_intro. etransitivity; [apply unpp|].
    etransitivity; [apply V|]. unfold read_tape. cbn[prefix denote].
    replace (N.to_nat n) with (1+N.to_nat (n-1)) by lia. reflexivity.
Qed.

Definition begin106 := [RunA 1].
Definition advances (stepper:list tok->answer) :=
  forall l, exists n, valid (pow round n (read_tape l)) (stepper l).
Fixpoint run106 (stepper:list tok->answer) fuel l :=
  match fuel with
  | O => Ret l
  | S n => then_ret (stepper l) (run106 stepper n) end.
Lemma run106_ok f n : advances f -> advances (run106 f n).
Proof.
  intro H0. induction n; intro l; [exists O; cbn[run106 valid]; reflexivity|].
  cbn[run106]. destruct (H0 l) as [m U].
  destruct (f l) as [| |r]; [exists m; exact U|exists m; exact U|].
  destruct (IHn r) as [k V]. exists (k+m). rewrite pow_add.
  eapply valid_pre; [apply (pow_map _ _ round_map),U|exact V].
Qed.
Lemma once_advances fuel : advances (once fuel).
Proof. intro l. exists 1%nat. apply once_ok. Qed.
Lemma run106_sound f n : advances f -> run106 f n begin106=Halt -> halts tm c0.
Proof.
  intros H0 E. destruct (run106_ok f n H0 begin106) as [i P].
  rewrite E in P. apply (sound i). etransitivity; [|apply P].
  apply (pow_map _ _ round_map).
  intros [r|] H; [|discriminate H].
  apply (pre_some w) in H as [s [-> U]]. unfold blank,lit in U. injection U as ->. reflexivity.
Qed.

(* A port consumes a block of jobs, oldest first. The count and all
   credits are binary; the proof-side expansion is never evaluated. *)
Definition port := N -> (N->N) -> list tok -> answer.
Definition serial (j:N->N) i := N.to_nat (j (N.of_nat i)).
Definition passes (f:port) := forall n j l,
  valid (feed (serial j) (N.to_nat n) (read_tape l)) (f n j l).

Lemma job_stop e : job e stop ~~> stop.
Proof.
  intros s ->. unfold job,cut. apply none_pow; [intros; left; auto|].
  apply pre_none; reflexivity.
Qed.
Lemma feed_stop j n : feed j n stop ~~> stop.
Proof.
  induction n; [reflexivity|].
  etransitivity; [apply job_map,IHn|apply job_stop].
Qed.

Fixpoint finish fuel t (j:N->N) l :=
  match t with
  | O => Ret l
  | S i => then_ret (finish fuel i j l) (single fuel (j (N.of_nat i)))
  end.
Lemma finish_ok fuel t j l :
  valid (feed (serial j) t (read_tape l)) (finish fuel t j l).
Proof.
  induction t; [cbn[feed finish valid]; reflexivity|].
  cbn[feed finish]. apply then_ret_ok; [apply job_map|apply job_stop|assumption|apply single_ok].
Qed.
Definition few fuel (bound:N) : port :=
  fun n j l => if N.leb n bound then finish fuel (N.to_nat n) j l else Miss.
Lemma few_ok fuel bound : passes (few fuel bound).
Proof. intros n j l. unfold few. destruct (N.leb n bound); [apply finish_ok|exact I]. Qed.

Definition rises (f:nat->nat) := forall i k, f i + k <= f (i+k).
Definition rhythm (f:nat->nat) := exists d, forall i, f (i+2)=f i+d.
Definition columns (f:port) := forall n j l, rises (serial j) -> rhythm (serial j) ->
  valid (feed (serial j) (N.to_nat n) (read_tape l)) (f n j l).

Definition sourceN (m d i:N) := ((m+i*3)/2+i-d)%N.
Lemma sourceN_ok m d i : serial (sourceN m d) i = incoming (N.to_nat m) (N.to_nat d) i.
Proof.
  unfold serial,sourceN,incoming.
  rewrite N2Nat.inj_sub,N2Nat.inj_add,halfN,N2Nat.inj_add,N2Nat.inj_mul,Nat2N.id. reflexivity.
Qed.
Lemma source_feed m d n u :
  feed (serial (sourceN m d)) n u=feed (incoming (N.to_nat m) (N.to_nat d)) n u.
Proof. induction n; [auto|]. cbn[feed]. rewrite sourceN_ok,IHn. reflexivity. Qed.

Definition outlet m p d := [RunA m;badge p;RunB d].
Lemma outlet_ok m p d u :
  prefix (outlet m p d) u=front (N.to_nat m) (N.to_nat d) p u.
Proof. unfold outlet. cbn[prefix]. rewrite badge_ok. reflexivity. Qed.
Definition pushN (f:port) (m d n:N) l :=
  if andb (N.ltb n d) (N.leb d (m/2)) then
    clean (attach (outlet (m+n*3) (negb (N.odd (m+(n-1)*3))) (d-n)) (f n (sourceN m d) l))
  else Miss.
Lemma pushN_ok f m d n p l : columns f -> (0<n)%N ->
  valid (pow round (N.to_nat n) (front (N.to_nat m) (N.to_nat d) p (read_tape l)))
    (pushN f m d n l).
Proof.
  intros V K. unfold pushN. destruct (andb _ _) eqn:E; [|exact I].
  apply Bool.andb_true_iff in E as [U R]. apply N.ltb_lt in U. apply N.leb_le in R.
  assert (T0:N.to_nat d<=N.to_nat m/2) by (rewrite <- halfN; lia).
  apply clean_ok. eapply attach_spec; [|apply V].
  2: { intros i k. rewrite !sourceN_ok. unfold incoming; lia. }
  2: { exists 5%nat. intro i. rewrite !sourceN_ok. unfold incoming; lia. }
  rewrite outlet_ok,source_feed,oddN,!N2Nat.inj_add,!N2Nat.inj_sub,!N2Nat.inj_mul.
  etransitivity; [apply source_many; rewrite <- ?halfN; lia|].
  destruct (N.to_nat n) eqn:W; [lia|]. replace (N.to_nat (n-1)) with n0 by lia.
  rewrite <- Nat.negb_even,Bool.negb_involutive. reflexivity.
Qed.

Definition batchN f (n:N) l :=
  if N.eqb n 0 then Miss else
  match l with
  | RunA m::RunB t::r =>
    if N.eqb t 0 then Miss else pushN f m (t-1) n r
  | RunA m::Upper::RunB d::r => pushN f m d n r
  | _ => Miss end.
Lemma batchN_ok f n l : columns f ->
  valid (pow round (N.to_nat n) (read_tape l)) (batchN f n l).
Proof.
  intro V. unfold batchN. destruct (N.eqb_spec n 0); [exact I|].
  destruct l as [|u l]; [exact I|]. destruct u as [a0|t| | | | | |p v]; try exact I.
  destruct l as [|u r]; [exact I|]. destruct u as [m|t| | | | | |p v]; try exact I.
  - destruct (N.eqb_spec t 0); [exact I|].
    eapply valid_pre; [|apply (pushN_ok _ _ _ _ false); [auto|lia]].
    unfold read_tape. cbn[prefix denote]. replace (N.to_nat t) with (1+N.to_nat (t-1)) by lia. reflexivity.
  - destruct r as [|u r]; [exact I|]. destruct u as [m|t| | | | | |p v]; try exact I.
    apply (pushN_ok _ _ _ _ true); [auto|lia].
Qed.
Definition advance_from (j:N->N) (t i:N) := j (t+i)%N.
Lemma serial_skip j t i : serial (advance_from j t) i = serial j (N.to_nat t+i).
Proof. unfold serial,advance_from. rewrite Nat2N.inj_add,N2Nat.id. reflexivity. Qed.
Lemma skip_rises j t : rises (serial j) -> rises (serial (advance_from j t)).
Proof. intros V i k. rewrite !serial_skip,Nat.add_assoc. apply V. Qed.
Lemma skip_feed j t m u :
  feed (serial j) (N.to_nat t+m) u =
  feed (serial (advance_from j t)) m (feed (serial j) (N.to_nat t) u).
Proof.
  rewrite feed_split. induction m; [reflexivity|]. cbn[feed]. rewrite serial_skip,IHm. reflexivity.
Qed.
Lemma chain_jobs j n t l o f :
  (t<=n)%N -> valid (feed (serial j) (N.to_nat t) (read_tape l)) o ->
  (forall r, valid (feed (serial (advance_from j t)) (N.to_nat (n-t)) (read_tape r)) (f r)) ->
  valid (feed (serial j) (N.to_nat n) (read_tape l)) (then_ret o f).
Proof.
  intros K X Y. replace (N.to_nat n) with (N.to_nat t+N.to_nat (n-t)) by lia.
  rewrite skip_feed. apply then_ret_ok; [apply feed_map|apply feed_stop|auto|auto].
Qed.
Definition first_job (f:port) fuel (n:N) j l :=
  then_ret (single fuel (j 0%N) l) (f (n-1)%N (advance_from j 1)).
Lemma first_job_ok f fuel n j l : columns f -> (0<n)%N -> rises (serial j) -> rhythm (serial j) ->
  valid (feed (serial j) (N.to_nat n) (read_tape l)) (first_job f fuel n j l).
Proof.
  intros V K R [d H0]. unfold first_job. apply (chain_jobs _ _ 1); [lia|apply single_ok|].
  intro r. apply V; [apply skip_rises,R|]. exists d. intro i. rewrite !serial_skip,Nat.add_assoc. apply H0.
Qed.

Definition charges c w0 := forall e u, c<=e -> job e (prefix w0 u) ~~> prefix w0 (job (e-c) u).
Definition reduceN (j:N->N) (c i:N) := (j i-c)%N.
Lemma reduceN_ok j c i : serial (reduceN j c) i=serial j i-N.to_nat c.
Proof. apply N2Nat.inj_sub. Qed.
Lemma pass_fee w0 c j n u :
  charges (N.to_nat c) w0 -> rises (serial j) -> (c<=j 0%N)%N ->
  feed (serial j) n (prefix w0 u) ~~> prefix w0 (feed (serial (reduceN j c)) n u).
Proof.
  intros P R K. change (c<=j (N.of_nat 0))%N in K.
  induction n; [reflexivity|]. cbn[feed]. rewrite reduceN_ok.
  etransitivity; [apply job_map,IHn|apply P].
  specialize (R O n). cbn[Nat.add] in R. unfold serial in R|-*. lia.
Qed.
Definition toll (f:port) n j c w0 l :=
  if N.leb c (j 0%N) then clean (attach w0 (f n (reduceN j c) l)) else Miss.
Lemma toll_ok f n j c w0 l : columns f -> rises (serial j) -> rhythm (serial j) -> charges (N.to_nat c) w0 ->
  valid (feed (serial j) (N.to_nat n) (prefix w0 (read_tape l))) (toll f n j c w0 l).
Proof.
  intros V R [d G] P. unfold toll. destruct (N.leb_spec c (j 0%N)); [|exact I].
  assert (X:forall i, N.to_nat c<=serial j i).
  { intro i. specialize (R O i). cbn[Nat.add] in R. change (serial j O) with (N.to_nat (j 0%N)) in R. lia. }
  apply clean_ok. eapply attach_spec; [apply (pass_fee w0 c j); auto|apply V].
  - intros i k. rewrite !reduceN_ok. specialize (R i k). specialize (X i). lia.
  - exists d. intro i. rewrite !reduceN_ok,G. specialize (X i). lia.
Qed.

Definition tripleN (j:N->N) (c d i:N) :=
  (j (i*3)+j (1+i*3)+j (2+i*3)-(c*3+d+1+i))%N.
Lemma tripleN_ok j c d i :
  serial (tripleN j c d) i = triple_credit (serial j) (N.to_nat c) (N.to_nat d) i.
Proof.
  unfold serial,tripleN,triple_credit.
  rewrite !Nat2N.inj_add,!Nat2N.inj_mul,N2Nat.inj_sub,!N2Nat.inj_add,N2Nat.inj_mul,Nat2N.id.
  reflexivity.
Qed.
Definition supplied (f:nat->nat) c d :=
  c+2<=f O /\ c*3+d+1<=f O+f 1%nat+f 2%nat.
Lemma triple_rises j c d : rises j -> supplied j c d -> rises (triple_credit j c d).
Proof.
  intros R [X Y] i k. unfold triple_credit.
  pose proof (R O (i*3)) as U.
  pose proof (R 1%nat (i*3)) as V.
  pose proof (R 2%nat (i*3)) as W0.
  pose proof (R (i*3) (k*3)) as A0.
  pose proof (R (1+i*3) (k*3)) as B0.
  pose proof (R (2+i*3) (k*3)) as C0.
  rewrite Nat.mul_add_distr_r, !(Nat.add_assoc _ (i*3) (k*3)). cbn[Nat.add] in U. lia.
Qed.
Lemma triple_feed j c d n u :
  feed (triple_credit (serial j) (N.to_nat c) (N.to_nat d)) n u =
  feed (serial (tripleN j c d)) n u.
Proof. induction n; [auto|]. cbn[feed]. rewrite tripleN_ok, IHn. reflexivity. Qed.
Lemma full_triples j c d n u :
  n*2<d -> rises j -> supplied j c d ->
  feed j (n*3) (odd_cell c d u) ~~>
  odd_cell (c+n) (d-n*2) (feed (triple_credit j c d) n u).
Proof.
  intros D0 R [X Y]. apply triples; [auto|]. intros i _.
  pose proof (R O (i*3)) as U. cbn[Nat.add] in U.
  pose proof (R 1%nat (i*3)). pose proof (R 2%nat (i*3)).
  pose proof (R O (1+i*3)) as F1. pose proof (R O (2+i*3)) as F2.
  rewrite Nat.add_0_l in F1,F2. repeat split; lia.
Qed.

Lemma triple_rhythm j c d : rises j -> rhythm j -> supplied j c d ->
  rhythm (triple_credit j c d).
Proof.
  intros R [t G] [X Y]. exists (9*t-2). intro i.
  assert (Q:forall m, j (m+6)=j m+3*t).
  { intro m. replace (m+6) with (m+2+2+2) by lia. rewrite !G. lia. }
  pose proof (R O (i*3)) as U. cbn[Nat.add] in U.
  pose proof (R 1%nat (i*3)). pose proof (R 2%nat (i*3)).
  specialize (R O 2%nat). rewrite G in R.
  unfold triple_credit. replace ((i+2)*3) with (i*3+6) by lia.
  rewrite !(Nat.add_assoc _ (i*3) 6),!Q. lia.
Qed.

Definition by_three (f:port) (q:N) (j:N->N) m d l :=
  let c:=(m/2)%N in
  if andb (N.ltb (q*2) d)
    (andb (N.leb (c+2) (j 0%N)) (N.leb (c*3+d+1) (j 0%N+j 1%N+j 2%N)))
  then clean (attach [RunA (m+q*2);RunB (d-q*2)] (f q (tripleN j c d) l)) else Miss.
Lemma by_three_ok f q j m d l : columns f -> rises (serial j) -> rhythm (serial j) -> N.odd m=true ->
  valid (feed (serial j) (N.to_nat (q*3)) (read_tape (RunA m::RunB d::l)))
    (by_three f q j m d l).
Proof.
  intros V R H0 K. unfold by_three. destruct (andb _ _) eqn:E; [|exact I].
  rewrite !Bool.andb_true_iff,N.ltb_lt,!N.leb_le in E.
  rewrite oddN in K. apply half_odd in K.
  set (c:=(m/2)%N) in *.
  assert (A0:N.to_nat m=1+N.to_nat c*2) by (unfold c; rewrite halfN; auto).
  assert (P:supplied (serial j) (N.to_nat c) (N.to_nat d)).
  { change (N.to_nat c+2<=N.to_nat (j 0%N) /\
      N.to_nat c*3+N.to_nat d+1<=N.to_nat (j 0%N)+N.to_nat (j 1%N)+N.to_nat (j 2%N)). lia. }
  apply clean_ok. eapply attach_spec; [|apply V].
  - change (read_tape (RunA m::RunB d::l)) with (aa (N.to_nat m) (bars (N.to_nat d) (read_tape l))).
    rewrite N2Nat.inj_mul,A0 at 1.
    etransitivity; [apply (full_triples _ _ _ (N.to_nat q)); [lia|auto|auto]|].
    rewrite triple_feed. cbn[prefix denote]. unfold odd_cell.
    replace (N.to_nat (m+q*2)) with (1+(N.to_nat c+N.to_nat q)*2) by lia.
    replace (N.to_nat (d-q*2)) with (N.to_nat d-N.to_nat q*2) by lia. reflexivity.
  - intros i t. rewrite !tripleN_ok. apply triple_rises; auto.
  - destruct (triple_rhythm _ _ _ R H0 P) as [t G]. exists t. intro i. rewrite !tripleN_ok. apply G.
Qed.

Definition at_digit (f:port) fuel n j m d l :=
  if N.odd m then
    let q := ((n-1)/3)%N in
    then_ret (by_three f q j m d l)
      (few fuel 3 (n-q*3)%N (advance_from j (q*3)))
  else if N.eqb d 0 then Miss
    else toll f n j (m/2+d) [RunA m;RunB d] l.
Lemma at_digit_ok f fuel n j m d l : columns f -> rises (serial j) -> rhythm (serial j) ->
  valid (feed (serial j) (N.to_nat n) (read_tape (RunA m::RunB d::l)))
    (at_digit f fuel n j m d l).
Proof.
  intros V R H0. unfold at_digit. destruct (N.odd m) eqn:E.
  - apply (chain_jobs _ _ (((n-1)/3)*3)%N); [lia|apply by_three_ok; auto|intro; apply few_ok].
  - destruct (N.eqb_spec d 0); [exact I|].
    apply toll_ok; [auto|auto|auto|].
    intros e u K. rewrite N2Nat.inj_add,halfN in *. cbn[prefix denote].
    rewrite oddN in E. apply half_even in E.
    replace (N.to_nat m) with (N.to_nat m/2*2) at 1 2 by lia.
    apply transparent; lia.
Qed.
Definition regular (f:port) fuel : port :=
  fun n j l => if N.leb n 6 then finish fuel (N.to_nat n) j l else
  match l with
  | RunA m::RunB d::r => at_digit f fuel n j m d r
  | _ => first_job f fuel n j l end.
Lemma regular_ok f fuel : columns f -> columns (regular f fuel).
Proof.
  intros V n j l R G. unfold regular. destruct (N.leb_spec n 6); [apply finish_ok|].
  assert (P:forall r, valid (feed (serial j) (N.to_nat n) (read_tape r)) (first_job f fuel n j r)).
  { intro. apply first_job_ok; auto; lia. }
  destruct l as [|t l]; [apply P|]. destruct t; try apply P.
  destruct l as [|t l]; [apply P|]. destruct t; try apply P. apply at_digit_ok; auto.
Qed.

(* Materialise two terms and the two-step increment before descending.
   Otherwise the nested triple sums would cause exponentially many calls. *)
Definition rates (c d e i:N) := ((if N.odd i then d else c)+(i/2)*e)%N.
Definition cache (j:N->N) := rates (j 0%N) (j 1%N) (j 2%N-j 0%N).
Lemma rates_spec c d e i :
  serial (rates c d e) (i+2) = serial (rates c d e) i + N.to_nat e.
Proof.
  unfold serial,rates. rewrite !N2Nat.inj_add,!N2Nat.inj_mul,!halfN,!oddN,!Nat2N.id.
  replace (i+2) with (S (S i)) by lia. replace (Nat.odd (S (S i))) with (Nat.odd i) by reflexivity.
  replace (S (S i)/2) with (S (i/2)) by lia. rewrite Nat.mul_succ_l. lia.
Qed.
Lemma cache_ok j : rhythm (serial j) -> forall i, serial (cache j) i=serial j i.
Proof.
  intros [t G]. assert (D0:N.to_nat (j 2%N-j 0%N)=t).
  { specialize (G O). change (N.to_nat (j 2%N)=N.to_nat (j 0%N)+t) in G. lia. }
  fix IH 1. intros [|[|i]].
  - change (N.to_nat (j 0%N+0) = N.to_nat (j 0%N)). rewrite N.add_0_r. reflexivity.
  - change (N.to_nat (j 1%N+0) = N.to_nat (j 1%N)). rewrite N.add_0_r. reflexivity.
  - replace (S (S i)) with (i+2) by lia.
    unfold cache. rewrite rates_spec,D0,G,<- (IH i). reflexivity.
Qed.

Definition cached (f:port) : port := fun n j l => f n (cache j) l.
Lemma cached_ok f : columns f -> columns (cached f).
Proof.
  intros V n j l R G. unfold cached.
  assert (P:forall i,feed (serial j) i (read_tape l)=feed (serial (cache j)) i (read_tape l)).
  { induction i; [auto|]. cbn[feed]. rewrite IHi, (cache_ok _ G). reflexivity. }
  rewrite P. apply V.
  - intros i k. rewrite !(cache_ok _ G). apply R.
  - destruct G as [t G]. exists t. intro i.
    rewrite !(cache_ok j (ex_intro _ t G)). apply G.
Qed.
(* Low input, leaving another b inside this column rather than
   sending a job onwards.  r counts the bars reached in this pair. *)
Lemma inside_mark m r u : 0<r ->
  pow hash (m mod 2+r*2-1) (b (bars r u)) ~~>
  mark (Nat.even m) (bars (r-1) (b u)).
Proof.
  intro H0. destruct (Nat.even m) eqn:E.
  - apply Nat.even_spec in E as [i I].
    replace (m mod 2+r*2-1) with ((r-1)*2+1) by lia.
    rewrite (pow_add hash). etransitivity; [apply pp|].
    replace r with (1+(r-1)) at 2 by lia. cbn[Nat.add pow].
    setoid_rewrite pb1. etransitivity; [apply (through_mark _ true)|].
    apply mark_map. applys_eq (pb_run (r-1) O u); flia.
  - assert (O1:Nat.odd m=true) by (rewrite <- Nat.negb_even,E;auto).
    apply half_odd in O1. replace (m mod 2+r*2-1) with (r*2) by lia.
    etransitivity; [apply pp|].
    etransitivity; [applys_eq (pb_run r O u); flia|].
    change (bars r (b u) ~~> bars (1+(r-1)) (b u)).
    replace (1+(r-1)) with r by lia. reflexivity.
Qed.

Lemma inside_pair m d p e f r u : 0<e -> e*2<=m ->
  0<r -> r<d -> m/2+f=e+r ->
  job (e+f) (job e (front m d p u)) ~~>
  front (m+1) (r-1) (Nat.even m) (b (bars (d-1-r) u)).
Proof.
  intros E K R D0 T. unfold front.
  replace d with (1+(r+(d-1-r))) at 1 by lia. rewrite (pow_add bb 1),(pow_add bb r).
  set (w0:=bars (d-1-r) u).
  transitivity (aa m (debt (m mod 2+r*2-1) (bb (bars r w0)))).
  - applys_eq (low_pair (e-1) f (m-e*2) (m mod 2+r*2-1) p (pre [1;0;1;1] (bars r w0))); flia.
  - rewrite pow_add. apply (pow_map _ _ (pre_map _)).
    etransitivity; [apply hash_1a|apply pre_map,inside_mark,R].
Qed.

Definition hole m t := t-5+m mod 2.
Definition chainP m t := Gaps (hole m t) (hole (m+1) t).
Definition chainB m t n u :=
  let v:=pow (emit (chainP m t)) (n/2) u in
  if Nat.odd n then loose (hole (m+1) t) v else v.

Lemma chainB_next m t n u :
  loose (hole (m+n+1) t) (chainB m t n u) = chainB m t (S n) u.
Proof.
  unfold chainB,chainP. rewrite <- Nat.negb_even, <- Nat.negb_even, Nat.even_succ, <- Nat.negb_even.
  destruct (Nat.even n) eqn:E; cbn[negb].
  - apply Nat.even_spec in E as [i I].
    replace (hole (m+n+1) t) with (hole (m+1) t) by (unfold hole;lia).
    replace (S n/2) with (n/2) by lia. reflexivity.
  - assert (O1:Nat.odd n=true) by (rewrite <- Nat.negb_even,E;auto).
    apply half_odd in O1.
    replace (hole (m+n+1) t) with (hole m t) by (unfold hole;lia).
    replace (S n/2) with (S (n/2)) by lia. reflexivity.
Qed.

Definition reach m e f t i := (m+i)/2+f-(e+i*t).
Definition interior m d e f t i u :=
  front (m+i+1) (reach m e f t i-1) (Nat.even (m+i))
    (chainB m t i (b (bars (d-1-reach m e f t 0) u))).
Lemma inside_many j m d p e f t n u :
  (forall i, j (i*2)=e+i*t) -> (forall i, j (1+i*2)=e+i*t+f) ->
  5<=t -> 0<e -> 0<f -> reach m e f t 0<d -> (e+n*t)*2<=m+n ->
  feed j ((1+n)*2) (front m d p u) ~~> interior m d e f t n u.
Proof.
  intros X Y T E F D0. induction n; intro K.
  - change (job (j (1+O*2)) (job (j (O*2)) (front m d p u)) ~~> interior m d e f t 0 u).
    rewrite X,Y. unfold interior. rewrite !Nat.add_0_r. cbn[Nat.mul].
    apply inside_pair; unfold reach in *; cbn[Nat.mul] in *; lia.
  - change (job (j (1+(1+n)*2)) (job (j ((1+n)*2))
        (feed j ((1+n)*2) (front m d p u))) ~~> interior m d e f t (S n) u).
    rewrite X,Y.
    etransitivity; [apply job_map,job_map,IHn; cbn[Nat.mul] in K; lia|].
    unfold interior. rewrite <- chainB_next. unfold loose.
    replace (m+S n) with (m+n+1) by lia.
    replace (2+hole (m+n+1) t) with (reach m e f t n-1-1-reach m e f t (S n))
      by (unfold hole,reach; rewrite Nat.mul_succ_l in *; lia).
    apply inside_pair; unfold reach in *; rewrite Nat.mul_succ_l in *; lia.
Qed.

Definition reachN (m e f t i:N) := ((m+i)/2+f-(e+i*t))%N.
Lemma reachN_ok m e f t i :
  N.to_nat (reachN m e f t i) =
  reach (N.to_nat m) (N.to_nat e) (N.to_nat f) (N.to_nat t) (N.to_nat i).
Proof.
  unfold reachN,reach. rewrite N2Nat.inj_sub,!N2Nat.inj_add,N2Nat.inj_mul,halfN,N2Nat.inj_add. reflexivity.
Qed.
Definition gapsN (m t n:N) :=
  let l:=[Rep (Gaps (N.to_nat (t-5+m mod 2)) (N.to_nat (t-5+(m+1) mod 2))) (n/2)] in
  if N.odd n then Small::RunB (2+(t-5+(m+1) mod 2))::l else l.
Lemma gapsN_ok m t n u : prefix (gapsN m t n) u = chainB (N.to_nat m) (N.to_nat t) (N.to_nat n) u.
Proof.
  unfold gapsN,chainB,chainP,hole. rewrite oddN.
  destruct (Nat.odd (N.to_nat n)); cbn[prefix denote];
  rewrite !halfN,!N2Nat.inj_add,!N2Nat.inj_sub,!N2Nat.inj_mod,!N2Nat.inj_add; reflexivity.
Qed.
Definition insideN (m d e f t n:N) l :=
  outlet (m+n+1) (negb (N.odd (m+n))) (reachN m e f t n-1) ++
  gapsN m t n ++ Small::RunB (d-1-reachN m e f t 0)::l.
Lemma insideN_ok m d e f t n l :
  read_tape (insideN m d e f t n l) = interior (N.to_nat m) (N.to_nat d)
     (N.to_nat e) (N.to_nat f) (N.to_nat t) (N.to_nat n) (read_tape l).
Proof.
  unfold read_tape,insideN,interior. rewrite !prefix_app,outlet_ok,gapsN_ok. cbn[prefix denote].
  rewrite oddN, <- Nat.negb_even, Bool.negb_involutive,!N2Nat.inj_add,!N2Nat.inj_sub,!reachN_ok.
  reflexivity.
Qed.

Definition bump (j:N->N) := (j 1%N-j 0%N)%N.
Definition pitch (j:N->N) := (j 2%N-j 0%N)%N.
Lemma rate_pairs j : rises (serial j) -> rhythm (serial j) ->
  (0<bump j)%N /\
  (forall i, serial j (i*2) = N.to_nat (j 0%N)+i*N.to_nat (pitch j)) /\
  (forall i, serial j (1+i*2) = N.to_nat (j 0%N)+i*N.to_nat (pitch j)+N.to_nat (bump j)).
Proof.
  intros R [t H0]. specialize (R O 1%nat).
  change (N.to_nat (j 0%N)+1<=N.to_nat (j 1%N)) in R.
  assert (D0:N.to_nat (pitch j)=t).
  { specialize (H0 O). change (N.to_nat (j 2%N)=N.to_nat (j 0%N)+t) in H0. unfold pitch. lia. }
  rewrite D0. unfold bump. split; [lia|]. split; induction i.
  - rewrite Nat.mul_0_l,Nat.add_0_r. reflexivity.
  - replace (S i*2) with (i*2+2) by lia. rewrite H0,IHi; lia.
  - change (N.to_nat (j 1%N)=N.to_nat (j 0%N)+0*t+N.to_nat (j 1%N-j 0%N)). lia.
  - replace (1+S i*2) with (1+i*2+2) by lia. rewrite H0,IHi; lia.
Qed.
Definition partial_low (j:N->N) m d n l :=
  let e:=j 0%N in let f:=bump j in let t:=pitch j in
  if andb (andb (N.leb 5 t) (N.leb t 128))
    (andb (N.ltb 0 e) (andb (N.ltb (reachN m e f t 0) d) (N.leb ((e+n*t)*2) (m+n))))
  then Ret (squash (insideN m d e f t n l)) else Miss.
Lemma partial_low_ok j m d n l p : rises (serial j) -> rhythm (serial j) ->
  valid (feed (serial j) (N.to_nat ((1+n)*2)) (front (N.to_nat m) (N.to_nat d) p (read_tape l)))
    (partial_low j m d n l).
Proof.
  intros R G. unfold partial_low. destruct (andb _ _) eqn:E; [|exact I].
  rewrite !Bool.andb_true_iff,!N.leb_le,!N.ltb_lt in E.
  destruct E as [[T _] [J [K D0]]]. destruct (rate_pairs j R G) as [B0 [X Y]].
  cbn[valid]. etransitivity; [|apply squash_ok].
  rewrite insideN_ok,N2Nat.inj_mul,N2Nat.inj_add.
  apply inside_many; try assumption; try lia.
  - rewrite <- (reachN_ok _ _ _ _ 0%N); lia.
Qed.

Definition lowN fuel (n:N) j m d l :=
  let i:=((n-3)/2)%N in
  then_ret (partial_low j m d i l)
    (few fuel 2 (n-(1+i)*2)%N (advance_from j ((1+i)*2))).
Lemma lowN_ok fuel n j m d l p : (3<=n)%N -> rises (serial j) -> rhythm (serial j) ->
  valid (feed (serial j) (N.to_nat n) (front (N.to_nat m) (N.to_nat d) p (read_tape l)))
    (lowN fuel n j m d l).
Proof.
  intros K R G. unfold lowN.
  set (t:=((1+(n-3)/2)*2)%N).
  assert (K0:(t<=n)%N) by (unfold t; lia).
  replace (N.to_nat n) with (N.to_nat t+N.to_nat (n-t)) by lia.
  rewrite skip_feed. apply then_ret_ok; [apply feed_map|apply feed_stop|apply partial_low_ok; auto|intro; apply few_ok].
Qed.

Definition try_low fuel : port := fun n j l =>
  if N.ltb n 7 then Miss else match l with
  | RunA m::RunB d::r =>
    if N.eqb d 0 then Miss else lowN fuel n j m (d-1) r
  | RunA m::Upper::RunB d::r => lowN fuel n j m d r
  | _ => Miss end.
Lemma try_low_ok fuel : columns (try_low fuel).
Proof.
  intros n j l R G. unfold try_low. destruct (N.ltb_spec n 7); [exact I|].
  destruct l as [|u l]; [exact I|]. destruct u as [m| | | | | | |]; try exact I.
  destruct l as [|u l]; [exact I|]. destruct u as [|d| | | | | |]; try exact I.
  - destruct (N.eqb_spec d 0); [exact I|].
    eapply valid_pre; [|apply (lowN_ok _ _ _ _ _ _ false); auto; lia].
    unfold read_tape. cbn[prefix denote]. replace (N.to_nat d) with (1+N.to_nat (d-1)) by lia. reflexivity.
  - destruct l as [|u r]; [exact I|]. destruct u; try exact I.
    apply (lowN_ok _ _ _ _ _ _ true); auto; lia.
Qed.
Definition prefer (f g0:port) : port :=
  fun n j l => match f n j l with Miss => g0 n j l | o => o end.
Lemma prefer_ok f g0 : columns f -> columns g0 -> columns (prefer f g0).
Proof.
  intros V W n j l R G. unfold prefer. specialize (V n j l R G).
  destruct (f n j l); [apply W; auto|exact V|exact V].
Qed.

(* Move the cut inside a power. In both phases the word at the
   shifted cut is exactly a H B^40 a H B^39. *)
Lemma shift_cut (i j:tape->tape) l r :
  (forall u, i u=prefix l (prefix r u)) -> (forall u, j u=prefix r (prefix l u)) ->
  forall n u, pow i (1+n) u=prefix l (pow j n (prefix r u)).
Proof.
  intros I J n u. induction n; [apply I|].
  change (i (pow i (1+n) u)=prefix l (j (pow j n (prefix r u)))).
  rewrite I,J,IHn. reflexivity.
Qed.
Definition tu (d:N) := [RunA 1;Upper;RunB d].
Definition capL (s:bool) := if s then [RunB 1] else RunB 1::tu 39.
Definition capR (s:bool) := if s then tu 40++tu 38 else tu 39.
Definition phase (s:bool) := if s then Tight 39 38 else Tight 38 39.
Lemma spin_ok s n u :
  pow (emit (phase s)) (1+n) u =
  prefix (capL s) (pow (emit Tiles) n (prefix (capR s) u)).
Proof.
  apply shift_cut; intro v.
  - destruct s; cbn[phase emit capL capR tu app prefix denote]; reflexivity.
  - rewrite <- pieces_ok. destruct s; cbn[pieces capL capR tu app prefix denote]; reflexivity.
Qed.

Definition spin s (n:N) l :=
  if N.eqb n 0 then l else capL s ++ Rep Tiles (n-1)::(capR s++l).
Lemma spin_spec s n l :
  read_tape (spin s n l)=denote (Rep (phase s) n) (read_tape l).
Proof.
  unfold spin. destruct (N.eqb_spec n 0); [subst; reflexivity|].
  unfold read_tape. rewrite prefix_app. cbn[prefix denote]. rewrite prefix_app.
  replace (N.to_nat n) with (1+N.to_nat (n-1)) by lia. symmetry. apply spin_ok.
Qed.
Definition realign t l := match t with
  | Rep p n => if same_packet p (phase true) then spin true n l
               else if same_packet p (phase false) then spin false n l else t::l
  | _ => t::l end.
Lemma realign_ok l : read_tape (fold_right realign [] l)=read_tape l.
Proof.
  induction l as [|t l IH]; [auto|].
  change (read_tape (realign t (fold_right realign [] l))=denote t (read_tape l)).
  rewrite <- IH. destruct t; try reflexivity. unfold realign.
  destruct (same_packet _ _) as [->|]; [apply spin_spec|].
  destruct (same_packet _ _) as [->|]; [apply spin_spec|reflexivity].
Qed.
Definition tok_eq (t u:tok) : {t=u}+{t<>u}.
Proof. decide equality; auto using same_packet,N.eq_dec. Defined.
Fixpoint strip (w0 l:list tok) := match w0,l with
  | [],_ => Some l
  | t::ts,z0::r => if tok_eq t z0 then strip ts r else None
  | _,_ => None end.
Lemma strip_ok w0 l r : strip w0 l=Some r -> l=w0++r.
Proof.
  gen l. induction w0; intros [|t l] V; cbn[strip] in V; try discriminate; try (injection V as <-; auto).
  destruct (tok_eq _ _) as [->|]; [rewrite (IHw0 _ V);auto|discriminate].
Qed.

Definition bundle p l := match strip (pieces p) l with
  | Some r => joinP p 1 r | None => l end.
Lemma bundle_ok p l : read_tape (bundle p l) = read_tape l.
Proof.
  unfold bundle. destruct (strip (pieces p) l) as [r|] eqn:E; [|auto].
  apply strip_ok in E. subst l. rewrite joinP_ok.
  unfold read_tape. rewrite prefix_app,pieces_ok. reflexivity.
Qed.
Definition pack_one t l := match t with
  | RunA n => bundle (Cover 69 27) (bundle Tiles (t::l))
  | Rep p n => joinP p n l
  | _ => t::l end.
Lemma pack_one_ok t l : read_tape (pack_one t l)=denote t (read_tape l).
Proof. destruct t; try reflexivity; [cbn[pack_one]; rewrite !bundle_ok; reflexivity|apply joinP_ok]. Qed.
Definition pack106 l := fold_right pack_one [] (squash (fold_right realign [] l)).
Lemma pack106_ok l : read_tape l ~~> read_tape (pack106 l).
Proof.
  assert (P:forall r, read_tape (fold_right pack_one [] r)=read_tape r).
  { induction r; [auto|]. cbn[fold_right]. rewrite pack_one_ok,IHr. reflexivity. }
  unfold pack106. rewrite P. rewrite <- (realign_ok l) at 1. apply squash_ok.
Qed.
Definition repack o := then_ret o (fun l=> Ret (pack106 l)).
Lemma repack_ok u o : valid u o -> valid u (repack o).
Proof.
  intro V. destruct o; try exact V. cbn[valid repack then_ret] in *. etransitivity; [apply V|apply pack106_ok].
Qed.

Notation plain106 := (Cover 69 27).
Definition stock_col (f:port) : port := fun n j l => match l with
  | Rep p m::r => if same_packet p plain106 then
      toll f n j (m*97) [Rep p m] r else Miss
  | _ => Miss end.
Lemma stock_col_ok f : columns f -> columns (stock_col f).
Proof.
  intros V n j [|t r] R G; [exact I|]. destruct t; try exact I. cbn[stock_col].
  destruct (same_packet _ _) as [->|]; [|exact I].
  apply toll_ok; [auto|auto|auto|].
  rewrite N2Nat.inj_mul. intros e u K. apply stock_pass, K.
Qed.

Definition triN (t:N) := (t*(t-1)/2)%N.
Definition billN (n c p t:N) := (t*c+triN t*(n*p))%N.
Lemma tri_twice n : tri n*2=n*(n-1).
Proof. induction n; cbn[tri]; [auto|nia]. Qed.
Lemma triN_ok n : N.to_nat (triN n) = tri (N.to_nat n).
Proof.
  unfold triN. rewrite halfN,N2Nat.inj_mul,N2Nat.inj_sub.
  change (N.to_nat 1) with 1%nat. rewrite <- tri_twice. lia.
Qed.
Lemma billN_ok n c p t :
  N.to_nat (billN n c p t)=bill (N.to_nat n) (N.to_nat c) (N.to_nat p) (N.to_nat t).
Proof. unfold billN,bill. rewrite N2Nat.inj_add,!N2Nat.inj_mul,triN_ok. reflexivity. Qed.

Definition paired_sum (j:N->N) (m:N) :=
  (m*(j 0%N*2+bump j)+triN m*(pitch j*2))%N.
Lemma paired_sum_ok j m : rises (serial j) -> rhythm (serial j) ->
  N.to_nat (paired_sum j m) = total (serial j) (N.to_nat m*2).
Proof.
  intros R G. destruct (rate_pairs j R G) as [_ [X Y]].
  unfold paired_sum. rewrite !N2Nat.inj_add,!N2Nat.inj_mul,N2Nat.inj_add,!N2Nat.inj_mul,triN_ok.
  induction (N.to_nat m) as [|i IH]; [reflexivity|].
  rewrite (Nat.mul_succ_l i 2),(Nat.add_comm (i*2)).
  change (total (serial j) (2+i*2)) with
    (total (serial j) (i*2)+serial j (i*2)+serial j (1+i*2)).
  rewrite X,Y,<- IH. cbn[tri]. change (N.to_nat 2) with 2%nat. nia.
Qed.

Definition gate81 := [RunB 14;RunA 13;RunB 28;RunA 5;RunB 37;RunA 2;Upper;RunB 38].
Lemma gate81_ok u : prefix gate81 u = line root81 u.
Proof.
  unfold root81,section0,section1. rewrite !line_app.
  cbn[line]. rewrite !line_bars. reflexivity.
Qed.
Lemma double_tile t u :
  pow (emit Tiles) (t*2) u=pow (line (block81++block81)) t u.
Proof.
  induction t; [auto|]. cbn[Nat.mul pow].
  rewrite line_app,<-IHt. reflexivity.
Qed.

Definition deliver (w0:list tok) (k:N) r :=
  clean (attach w0 (scan 2048 (k*2)%N false r)).
Lemma deliver_ok u w0 k r : u ~~> prefix w0 (pairs (N.to_nat k) (read_tape r)) ->
  valid u (deliver w0 k r).
Proof.
  intro V. apply clean_ok. apply resume_scan; [apply scan_ok|].
  unfold invoke. rewrite N2Nat.inj_mul. etransitivity; [apply V|apply prefix_map,unpp].
Qed.
Definition cycle_input (gate:list tok) t r := gate ++ Rep Tiles t::r.
Lemma cycle_in gate r m t : (t*2<=m)%N ->
  read_tape (cycle_input gate m r) = prefix gate
    (pow (line (block81++block81)) (N.to_nat t) (read_tape (putP Tiles (m-t*2) r))).
Proof.
  intro K. rewrite putP_ok, <- double_tile, <- pow_add.
  replace (N.to_nat t*2 + N.to_nat (m-t*2)) with (N.to_nat m) by lia.
  unfold cycle_input,read_tape. rewrite prefix_app. reflexivity.
Qed.

Lemma low_feed_eq j n u : rises (serial j) -> rhythm (serial j) -> pitch j=5%N ->
  feed (serial j) (n*2) u=lowfeed (N.to_nat (j 0%N)) (N.to_nat (bump j)) n u.
Proof.
  intros R G K. destruct (rate_pairs j R G) as [_ [X Y]]. rewrite K in X,Y.
  induction n; [reflexivity|].
  rewrite (Nat.mul_succ_l n 2),(Nat.add_comm (n*2)).
  change (feed (serial j) (2+n*2) u) with
    (job (serial j (1+n*2)) (job (serial j (n*2)) (feed (serial j) (n*2) u))).
  rewrite X,Y,IHn. reflexivity.
Qed.
Definition jump81 j (a0 t m:N) r :=
  deliver (RunA ((a0/2+t*83)*2)::gate81)
    (t*81*(a0/2+bump j-j 0%N)-billN 81 15563 322 t)%N (putP Tiles (m-t*2) r).
Lemma jump81_ok j a0 t m r : rises (serial j) -> rhythm (serial j) ->
  pitch j=5%N -> N.odd a0=false -> (0<j 0%N)%N ->
  (j 0%N+534+(t-1)*322<=a0/2)%N -> (t*2<=m)%N ->
  valid (feed (serial j) (N.to_nat (t*162)) (read_tape (cycle_input (RunA a0::gate81) m r)))
      (jump81 j a0 t m r).
Proof.
  intros R G K A0 E D0 T. unfold jump81. apply deliver_ok.
  rewrite (cycle_in _ _ _ _ T),N2Nat.inj_mul.
  change (N.to_nat t * N.to_nat 162) with (N.to_nat t * (81*2)).
  rewrite Nat.mul_assoc,low_feed_eq by auto.
  change (prefix (RunA a0::gate81)) with (fun u=> aa (N.to_nat a0) (prefix gate81 u)).
  change (prefix (RunA ((a0/2+t*83)*2)::gate81)) with
    (fun u=> aa (N.to_nat ((a0/2+t*83)*2)) (prefix gate81 u)).
  cbv beta. rewrite !gate81_ok,N2Nat.inj_sub,!N2Nat.inj_mul,N2Nat.inj_sub,
      !N2Nat.inj_add,N2Nat.inj_mul,billN_ok.
  assert (A1:N.to_nat a0=N.to_nat (a0/2)*2) by (rewrite halfN;apply half_even;rewrite <-oddN;auto).
  rewrite A1 at 1.
  refine (proj2 (repeat81 (N.to_nat t) (N.to_nat (a0/2)) (N.to_nat (j 0%N))
     (N.to_nat (bump j)) (read_tape (putP Tiles (m-t*2) r)) _ _)); lia.
Qed.

Definition blockrun := (N->N) -> N -> N -> list tok -> answer.
Definition covers (w0:list tok) (d:N) (b0:blockrun) := forall j t m r,
  rises (serial j) -> rhythm (serial j) -> (t*2<=m)%N ->
  valid (feed (serial j) (N.to_nat (t*d)) (read_tape (cycle_input w0 m r))) (b0 j t m r).
Definition take_cycles (f:port) w0 d (b0:blockrun) : port := fun n j l =>
  match strip w0 l with
  | Some (Rep Tiles m::r) =>
    let t:=N.min (n/d) (m/2) in
    if N.eqb t 0 then Miss else
    then_ret (b0 j t m r) (f (n-t*d)%N (advance_from j (t*d)))
  | _ => Miss end.
Lemma take_cycles_ok f w0 d b0 : columns f -> covers w0 d b0 ->
  columns (take_cycles f w0 d b0).
Proof.
  intros V C0 n j l R G. unfold take_cycles.
  destruct (strip w0 l) as [[|t r]|] eqn:X; try exact I. destruct t; try exact I.
  destruct p; try exact I. apply strip_ok in X. subst l.
  set (q:=N.min (n/d) (n0/2)). destruct (N.eqb_spec q 0); [exact I|].
  apply (chain_jobs _ _ (q*d)).
  - transitivity (n/d*d)%N; [apply N.mul_le_mono_r;unfold q;lia|rewrite N.mul_comm;apply N.Div0.mul_div_le].
  - apply C0; auto. unfold q; lia.
  - intro u. apply V; [apply skip_rises; auto|].
    destruct G as [v W]. exists v. intro i. rewrite !serial_skip,Nat.add_assoc. apply W.
Qed.

Definition low81 (a0:N) : blockrun := fun j t m r =>
  if andb (N.eqb (pitch j) 5) (andb (negb (N.odd a0))
    (andb (N.ltb 0 (j 0%N)) (N.leb (j 0%N+534+(t-1)*322) (a0/2))))
  then jump81 j a0 t m r else Miss.
Lemma low81_ok a0 : covers (RunA a0::gate81) 162 (low81 a0).
Proof.
  intros j t m r R G T. unfold low81. destruct (andb _ _) eqn:E; [|exact I].
  rewrite !Bool.andb_true_iff,N.eqb_eq,Bool.negb_true_iff,N.ltb_lt,N.leb_le in E.
  apply jump81_ok; tauto.
Qed.
(* While a short prefix changes, do not sweep the suffix.  The bank
   contains all pairs already sent plus the remaining input credits. *)
Definition crest w0 m k u := line w0 (pow (emit Tiles) m (pairs k u)).
Definition wave := N -> N -> N -> letters -> N -> list tok -> answer.
Definition wave_ok (next:wave) :=
  forall n lo bank w0 m r f k,
    (forall i, i<N.to_nat n -> N.to_nat lo+i<=f i) ->
    N.to_nat bank=total f (N.to_nat n)+k ->
    valid (feed f (N.to_nat n) (crest w0 (N.to_nat m) k (read_tape r)))
      (next n lo bank w0 m r).
Fixpoint quote_line (l:letters) := match l with
  | [] => [] | (m,p)::t => RunA (N.of_nat m)::badge p::quote_line t end.
Lemma quote_ok l u : prefix (quote_line l) u=line l u.
Proof.
  induction l as [|[m p] t IH]; [reflexivity|].
  cbn[quote_line prefix]. rewrite badge_ok,IH. cbn[denote]. rewrite Nat2N.id. reflexivity.
Qed.
Definition unroll (next:wave) : wave := fun n lo bank w0 m r =>
  if N.eqb m 0 then Miss else next n lo bank (w0++block81) (m-1)%N r.
Lemma unroll_ok next : wave_ok next -> wave_ok (unroll next).
Proof.
  intros V n lo bank w0 m r f k R J. unfold unroll.
  destruct (N.eqb_spec m 0); [exact I|]. unfold crest.
  replace (N.to_nat m) with (1+N.to_nat (m-1)) by lia.
  specialize (V n lo bank (w0++block81) (m-1)%N r f k R J).
  unfold crest in V. rewrite line_app in V. exact V.
Qed.

Definition wave_pay : wave := fun n _ bank w0 m r =>
  if N.eqb n 0 then deliver (quote_line w0 ++ [Rep Tiles m]) bank r else Miss.
Lemma wave_pay_ok : wave_ok wave_pay.
Proof.
  intros n lo bank w0 m r f k R J. unfold wave_pay.
  destruct (N.eqb_spec n 0); [subst n|exact I].
  change (N.to_nat bank=k) in J. apply deliver_ok.
  rewrite prefix_app,quote_ok,J. reflexivity.
Qed.
Lemma crest_walk w0 c v m i u e : walk w0=Some (c,v) -> c+List.length w0<=e ->
  job e (crest w0 m i u) ~~> crest v m (e-c+i) u.
Proof.
  intros W E. replace e with (c+(e-c)) at 1 by lia.
  unfold crest. etransitivity; [apply (walk_spec _ _ _ (e-c) (pow (emit Tiles) m (pairs i u)) _ W); [lia|apply enter_job]|].
  apply line_map. rewrite pow_add. apply clear_iter; [apply emit_map|apply porous_ok;reflexivity].
Qed.
Definition walk_next (next:wave) : wave := fun n lo bank w0 m r =>
  if N.eqb n 0 then wave_pay n lo bank w0 m r else
  match walk w0 with
  | None => unroll next n lo bank w0 m r
  | Some (c,v) => if N.leb (N.of_nat (c+List.length w0)) lo
    then next (n-1)%N (lo+1)%N (bank-N.of_nat c)%N v m r else Miss end.
Lemma first_sum f n : total f (1+n) = f O + total (fun i=>f (1+i)) n.
Proof.
  induction n; [change (0+f O=f O+0)%nat; lia|].
  change (total f (1+n)+f (1+n)=f O+(total (fun i=>f (1+i)) n+f (1+n))). lia.
Qed.

Lemma walk_next_ok next : wave_ok next -> wave_ok (walk_next next).
Proof.
  intros V n lo bank w0 m r f k R J. unfold walk_next.
  destruct (N.eqb_spec n 0); [apply (wave_pay_ok _ _ _ _ _ _ f k R J)|].
  destruct (walk w0) as [[c v]|] eqn:W; [|apply (unroll_ok _ V _ _ _ _ _ _ f k R J)].
  destruct (N.leb_spec (N.of_nat (c+List.length w0)) lo); [|exact I].
  assert (K:c+List.length w0<=f O) by (specialize (R O ltac:(lia));lia).
  assert (E:N.to_nat n=1+N.to_nat (n-1)) by lia.
  rewrite E,first_sum in J. rewrite E,feed_split.
  eapply valid_pre; [apply feed_map,(crest_walk _ _ _ _ _ _ _ W K)|].
  apply V.
  - intros i I. specialize (R (1+i) ltac:(lia)); lia.
  - rewrite N2Nat.inj_sub,Nat2N.id. lia.
Qed.

Lemma charge_sum f n c : (forall i, i<n -> c<=f i) ->
  total f n=total (fun i=>f i-c) n+n*c.
Proof.
  intro H0. pose proof (total_split f 0 n c H0) as P.
  unfold debit in P. exact P.
Qed.
Definition peel_w (next:wave) : wave := fun n lo bank w0 m r =>
  match w0 with
  | (a0,false)::v =>
    let c:=N.of_nat (a0/2+1) in
    if andb (Nat.even a0) (N.leb c lo) then
      attach [RunA (N.of_nat a0);RunB 1] (next n (lo-c)%N (bank-n*c)%N v m r)
    else walk_next next n lo bank w0 m r
  | _ => walk_next next n lo bank w0 m r end.
Lemma peel_w_ok next : wave_ok next -> wave_ok (peel_w next).
Proof.
  intros V n lo bank w0 m r f k R J. unfold peel_w.
  pose proof (walk_next_ok _ V _ _ _ w0 m r f k R J) as F0.
  destruct w0 as [|[a0 []] v]; try exact F0.
  destruct (andb _ _) eqn:E; [|exact F0].
  apply Bool.andb_true_iff in E as [E L0]. apply N.leb_le in L0.
  assert (K:forall i, i<N.to_nat n -> a0/2+1<=f i) by (intros i I; specialize (R i I); lia).
  rewrite (charge_sum _ _ _ K) in J.
  apply Nat.even_spec in E as [c C0].
  eapply attach_spec.
  - unfold crest. cbn[line prefix denote mark]. rewrite Nat2N.id.
    replace a0 with (a0/2*2) at 1 2 by lia.
    apply (transparent_many f (a0/2) 1); auto.
  - apply V.
    + intros i I. specialize (R i I). rewrite N2Nat.inj_sub,Nat2N.id. lia.
    + rewrite N2Nat.inj_sub,N2Nat.inj_mul,Nat2N.id. lia.
Qed.

Lemma stock_jobs f n t u : (forall i, i<n -> t*97<=f i) ->
  feed f n (stock t u) ~~> stock t (feed (fun i=>f i-t*97) n u).
Proof.
  induction n; intro F0; [reflexivity|]. cbn[feed].
  etransitivity; [apply job_map, IHn; intros; apply F0; lia|apply stock_pass, F0; lia].
Qed.
Lemma crest134 t m k f u : funded f 134 409 97 t ->
  bill 134 (12*1000+494) 97 t <= total f (t*134) /\
  feed f (t*134) (crest root134 (t*2+m) k u) ~~>
  stock t (crest root134 m (total f (t*134)-bill 134 (12*1000+494) 97 t+k) u).
Proof.
  intro U. unfold crest. rewrite pow_add,double_tile.
  destruct (repeat134 t (pow (emit Tiles) m (pairs k u)) f U) as [B0 X]. split; [exact B0|].
  etransitivity; [apply X|]. apply (pow_map _ _ (emit_map plain106)),line_map.
  rewrite pow_add. apply clear_iter; [apply emit_map|apply porous_ok; reflexivity].
Qed.

Definition boost (next:wave) (n lo bank t m:N) r :=
  let q:=(n-t*134)%N in
  attach [Rep plain106 t] (next q (lo+t*134-t*97)%N
    (bank-billN 134 12494 97 t-q*(t*97))%N root134 (m-t*2)%N r).
Lemma boost_ok next n lo bank t m r f k : wave_ok next ->
  (409<=lo)%N -> (t*134<=n)%N -> (t*2<=m)%N ->
  (forall i, i<N.to_nat n -> N.to_nat lo+i<=f i) ->
  N.to_nat bank=total f (N.to_nat n)+k ->
  valid (feed f (N.to_nat n) (crest root134 (N.to_nat m) k (read_tape r)))
    (boost next n lo bank t m r).
Proof.
  intros V K T M R J. unfold boost.
  set (v:=N.to_nat t). set (q:=N.to_nat (n-t*134)).
  assert (A0:N.to_nat n=v*134+q) by (unfold v,q;lia).
  assert (G:funded f 134 409 97 v).
  { intros i j I L0. specialize (R j ltac:(lia));lia. }
  assert (L0:forall i, i<q -> v*97<=f (v*134+i)).
  { intros i I. specialize (R (v*134+i) ltac:(lia));lia. }
  destruct (crest134 _ (N.to_nat (m-t*2)) k _ (read_tape r) G) as [B0 X].
  rewrite A0, (total_split _ _ _ _ L0) in J.
  rewrite A0, feed_split.
  replace (N.to_nat m) with (v*2+N.to_nat (m-t*2)) by (unfold v; lia).
  eapply attach_spec.
  - etransitivity; [apply feed_map,X|apply stock_jobs,L0].
  - apply V.
    + intros i I. specialize (R (v*134+i) ltac:(lia)).
      rewrite N2Nat.inj_sub,N2Nat.inj_add,!N2Nat.inj_mul. unfold v in *. lia.
    + rewrite !N2Nat.inj_sub,billN_ok,!N2Nat.inj_mul.
      change (N.to_nat 12494) with (12*1000+494)%nat.
      change (N.to_nat 134) with 134%nat. change (N.to_nat 97) with 97%nat.
      fold v q. unfold debit in J. replace (N.to_nat n-v*134) with q by lia. lia.
Qed.

Definition letter_eq (i j:nat*bool) : {i=j}+{i<>j}.
Proof. decide equality; [apply Bool.bool_dec|apply Nat.eq_dec]. Defined.
Definition cycle_w (next:wave) : wave := fun n lo bank w0 m r =>
  let t:=N.min (n/134) ((m-1)/2) in
  if andb (N.leb 409 lo) (N.ltb 0 t) then
    if list_eq_dec letter_eq w0 root134 then boost next n lo bank t m r
    else peel_w next n lo bank w0 m r
  else peel_w next n lo bank w0 m r.
Lemma cycle_w_ok next : wave_ok next -> wave_ok (cycle_w next).
Proof.
  intros V n lo bank w0 m r f k R J. unfold cycle_w.
  pose proof (peel_w_ok _ V _ _ _ w0 m r f k R J) as P.
  destruct (andb _ _) eqn:E; [|exact P].
  destruct (list_eq_dec _ _ _) as [->|]; [|exact P].
  rewrite Bool.andb_true_iff,N.leb_le,N.ltb_lt in E.
  eapply boost_ok; [apply V| | | |apply R|apply J]; lia.
Qed.
Fixpoint wave134 fuel : wave := match fuel with
  | O => wave_pay | S n => cycle_w (wave134 n) end.
Lemma wave134_ok fuel : wave_ok (wave134 fuel).
Proof. induction fuel; [apply wave_pay_ok|apply cycle_w_ok,IHfuel]. Qed.

(* Only the short window up to the first tile is decoded as letters. *)
Fixpoint locate (k:nat) (l:list tok) : option (letters*N*list tok) :=
  match k,l with
  | S _,Rep Tiles m::r => Some ([],m,r)
  | S i,t::ts => match locate i ts with
      | Some (w0,m,r) =>
        match t with
        | Upper => Some ((O,true)::w0,m,r)
        | RunB d => if N.leb d 200 then Some (bars0 (N.to_nat d)++w0,m,r) else None
        | RunA c => match w0 with
           | (a0,p)::v => if N.leb c 200 then Some ((N.to_nat c+a0,p)::v,m,r) else None
           | _ => None end
        | _ => None end
      | _ => None end
  | _,_ => None end.
Lemma locate_ok k l w0 m r : locate k l=Some (w0,m,r) ->
  read_tape l = line w0 (pow (emit Tiles) (N.to_nat m) (read_tape r)).
Proof.
  gen l w0. induction k; intros [|t l] w0 E; try discriminate.
  destruct t; cbn[locate] in E; try discriminate.
  8: { destruct p; [|injection E as <- <- <-; reflexivity| |];
       destruct (locate k l) as [[[v i] s]|]; discriminate. }
  all: destruct (locate k l) as [[[v i] s]|] eqn:P; try discriminate.
  - destruct v as [|[x0 y] v]; [discriminate|]. destruct (N.leb _ _) eqn:L; try discriminate.
    injection E as <- -> ->. specialize (IHk _ _ P). cbn[line] in IHk.
    change (read_tape (RunA n::l)) with (aa (N.to_nat n) (read_tape l)). rewrite IHk. cbn[line]. rewrite pow_add. reflexivity.
  - destruct (N.leb _ _) eqn:L; try discriminate. injection E as <- -> ->.
    rewrite line_app,line_bars, <- (IHk _ _ P). reflexivity.
  - injection E as <- -> ->. cbn[line]. rewrite <- (IHk _ _ P). reflexivity.
Qed.

Definition normal_window q j l := match locate 28 l with
  | Some (w0,m,r) => if N.ltb 2 m then
      repack (wave134 1500 (q*2)%N (j 0%N) (paired_sum j q) w0 m r)
    else Miss
  | _ => Miss end.
Lemma normal_window_ok q j l : rises (serial j) -> rhythm (serial j) ->
  valid (feed (serial j) (N.to_nat (q*2)) (read_tape l)) (normal_window q j l).
Proof.
  intros R G. unfold normal_window. destruct (locate 28 l) as [[[w0 m] r]|] eqn:P; [|exact I].
  destruct (N.ltb _ _); [|exact I]. apply repack_ok. rewrite (locate_ok _ _ _ _ _ P).
  apply (wave134_ok _ _ _ _ _ _ _ (serial j) O).
  - intros i _. apply (R O i).
  - rewrite paired_sum_ok,N2Nat.inj_mul,Nat.add_0_r; auto.
Qed.
Definition try_window : port := fun n j l =>
  if N.ltb n 100 then Miss else
  let q:=((n-1)/2)%N in
  then_ret (normal_window q j l) (few 2048 2 (n-q*2)%N (advance_from j (q*2))).
Lemma try_window_ok : columns try_window.
Proof.
  intros n j l R G. unfold try_window. destruct (N.ltb_spec n 100); [exact I|].
  apply (chain_jobs _ _ (((n-1)/2)*2)%N); [lia|apply normal_window_ok;auto|intro; apply few_ok].
Qed.

(* Commit to a transparent block before recurring. Otherwise failure at
   a deep suffix would re-explore it with the same block expanded. *)
Definition choose_col (test:list tok -> bool) (u v:port) : port := fun n j l =>
  if test l then u n j l else v n j l.
Lemma choose_ok test u v : columns u -> columns v -> columns (choose_col test u v).
Proof. intros U V n j l R G. unfold choose_col. destruct (test l); auto. Qed.
Definition at_stock l := match l with
  | Rep p _::_ => if same_packet p plain106 then true else false
  | _ => false end.

(* After a moving boundary the signal lengths need not be monotone.
   Keep only prefix sums and a lower bound, instead of an array of jobs. *)
Definition sums_to (s:N->N) f n := forall i, i<=n -> serial s i=total f i.
Definition amount (s:N->N) (i:N) := (s (1+i)-s i)%N.
Lemma amount_ok s f n : sums_to s f n -> forall i, i<n -> serial (amount s) i=f i.
Proof.
  intros V i L. unfold serial,amount. rewrite N2Nat.inj_sub.
  replace (1+N.of_nat i)%N with (N.of_nat (1+i)) by lia. change (serial s (1+i)-serial s i=f i). rewrite !V by lia. cbn[total Nat.add]. lia.
Qed.
Lemma sum_feed s f n u : sums_to s f n -> feed f n u=feed (serial (amount s)) n u.
Proof.
  induction n; [auto|]. intro V. cbn[feed].
  rewrite (amount_ok _ _ _ V n) by lia. rewrite <-IHn; [auto|intros i K; apply V; lia].
Qed.
Definition sum_jobs (j:N->N) (i:N) :=
  (paired_sum j (i/2)+if N.odd i then j (i-1) else 0)%N.
Lemma sum_jobs_ok j n : rises (serial j) -> rhythm (serial j) -> sums_to (sum_jobs j) (serial j) n.
Proof.
  intros R G i _. unfold serial at 1. unfold sum_jobs.
  rewrite N2Nat.inj_add,paired_sum_ok,halfN,oddN,!Nat2N.id by auto.
  destruct (Nat.odd i) eqn:E.
  - apply half_odd in E. replace (N.of_nat i-1)%N with (N.of_nat (i/2*2)) by lia.
    change (total (serial j) (1+(i/2*2)) = total (serial j) i). f_equal. lia.
  - apply half_even in E. rewrite Nat.add_0_r. f_equal. lia.
Qed.

Definition stairs (p i:N) := (triN (i/p)*p+(i/p)*(i mod p))%N.
Lemma stairs_next p i : 0<p ->
  serial (stairs (N.of_nat p)) (S i)=serial (stairs (N.of_nat p)) i+i/p.
Proof.
  intro K. unfold serial,stairs.
  rewrite !N2Nat.inj_add,!N2Nat.inj_mul,!triN_ok,!N2Nat.inj_div,!N2Nat.inj_mod,!Nat2N.id.
  pose proof (Nat.div_mod i p ltac:(lia)).
  pose proof (Nat.div_mod (S i) p ltac:(lia)).
  pose proof (Nat.mod_upper_bound i p ltac:(lia)).
  pose proof (Nat.mod_upper_bound (S i) p ltac:(lia)).
  destruct (Nat.eq_dec (S i/p) (i/p)) as [E|E].
  - rewrite E. replace (S i mod p) with (S (i mod p)) by nia. nia.
  - assert (J:S i/p=S (i/p)) by nia. rewrite J. cbn[tri]. nia.
Qed.

Definition bundle_sum (s:N->N) (cost extra:N) (i:N) :=
  (s (i*3)-(cost*i+triN i+if N.eqb extra 0 then 0 else stairs 14 (i+14-extra)*138))%N.
Definition fee14 d i := if Nat.eqb d 0 then 0%nat else moved d i*138.
Lemma sums_three s f n q cost extra g0 : sums_to s f n -> q*3<=n ->
  N.to_nat extra<=14 ->
  (forall i, i<q -> f (i*3)+f (1+i*3)+f (2+i*3)=g0 i+N.to_nat cost+i+fee14 (N.to_nat extra) i) ->
  sums_to (bundle_sum s cost extra) g0 q.
Proof.
  intros V Q D E i K.
  set (tax:=fun i=>if N.eqb extra 0 then 0%N else (stairs 14 (i+14-extra)*138)%N).
  assert (T:total f (i*3)=total g0 i+N.to_nat cost*i+tri i+serial tax i).
  { induction i.
    - unfold serial,tax. destruct (N.eqb extra 0) eqn:F; [rewrite Nat.mul_0_r;reflexivity|].
      assert (L:((N.of_nat 0+14-extra)/14=0)%N) by (destruct (N.eqb_spec extra 0); [congruence|lia]).
      unfold stairs. rewrite L. cbn. lia.
    - assert (A:serial tax (S i)=serial tax i+fee14 (N.to_nat extra) i).
      { unfold fee14,tax. destruct (N.eqb_spec extra 0); [subst; cbn; lia|].
        destruct (Nat.eqb_spec (N.to_nat extra) 0); [lia|].
        unfold serial. rewrite !N2Nat.inj_mul.
        replace (N.of_nat (S i)+14-extra)%N with (N.of_nat (S (i+14-N.to_nat extra))) by lia.
        replace (N.of_nat i+14-extra)%N with (N.of_nat (i+14-N.to_nat extra)) by lia.
        pose proof (stairs_next 14 (i+14-N.to_nat extra) ltac:(lia)) as H0.
        unfold serial in H0. change (N.of_nat 14) with 14%N in H0. unfold moved. rewrite H0. lia. }
      specialize (IHi ltac:(lia)). specialize (E i ltac:(lia)).
      cbn[Nat.mul Nat.add total tri] in *. nia. }
  unfold serial,bundle_sum. rewrite N2Nat.inj_sub,!N2Nat.inj_add,N2Nat.inj_mul,triN_ok,Nat2N.id.
  replace (N.of_nat i*3)%N with (N.of_nat (i*3)) by lia.
  specialize (V (i*3) ltac:(lia)). unfold serial in V,T. unfold tax in T. lia.
Qed.

Definition sums_port := N -> N -> (N->N) -> list tok -> answer.
Definition sums_ok (p:sums_port) := forall n lo s l f,
  sums_to s f (N.to_nat n) -> (forall i,i<N.to_nat n -> N.to_nat lo<=f i) ->
  valid (feed f (N.to_nat n) (read_tape l)) (p n lo s l).

Definition sum_first (p:sums_port) : sums_port := fun n lo s l =>
  let v:=s 1%N in then_ret (single 512 v l) (p (n-1)%N lo (fun i=>(s (1+i)%N-v)%N)).
Lemma sum_first_ok p n lo s l f : sums_ok p -> (0<n)%N ->
  sums_to s f (N.to_nat n) -> (forall i,i<N.to_nat n -> N.to_nat lo<=f i) ->
  valid (feed f (N.to_nat n) (read_tape l)) (sum_first p n lo s l).
Proof.
  intros V K E L. unfold sum_first. cbv zeta.
  replace (N.to_nat n) with (1+N.to_nat (n-1)) by lia. rewrite feed_split.
  apply then_ret_ok; [apply feed_map|apply feed_stop| |].
  - specialize (E 1%nat ltac:(lia)). change (N.to_nat (s 1%N)=f O) in E.
    cbn[feed]. rewrite <-E. apply single_ok.
  - intro r. apply V; [|intros;apply L;lia].
    intros i I. unfold serial. rewrite N2Nat.inj_sub.
    replace (1+N.of_nat i)%N with (N.of_nat (1+i)) by lia.
    change (serial s (1+i)-serial s 1%nat=total (fun k=>f (1+k)) i). rewrite !E by lia.
    assert (Y:forall j, total f (1+j)=total f 1%nat+total (fun k=>f (1+k)) j).
    { intro j. induction j; [cbn[total Nat.add]; lia|].
      rewrite Nat.add_succ_r. change (total f (1+j)+f (1+j)=total f 1%nat+(total (fun k=>f (1+k)) j+f (1+j))).
      rewrite IHj. lia. }
    rewrite Y. lia.
Qed.

Definition sum_pass (p:sums_port) n lo (s:N->N) m d l :=
  let c:=(m/2+d)%N in
  if andb (N.ltb 0 d) (N.leb c lo)
  then attach [RunA m;RunB d] (p n (lo-c)%N (fun i=>(s i-i*c)%N) l)
  else Miss.
Lemma sum_pass_ok p n lo s m d l f : sums_ok p -> N.odd m=false ->
  sums_to s f (N.to_nat n) -> (forall i,i<N.to_nat n -> N.to_nat lo<=f i) ->
  valid (feed f (N.to_nat n) (read_tape (RunA m::RunB d::l))) (sum_pass p n lo s m d l).
Proof.
  intros V K E L. unfold sum_pass. destruct (andb _ _) eqn:A0; [|exact I].
  rewrite Bool.andb_true_iff,N.ltb_lt,N.leb_le in A0.
  rewrite oddN in K. apply half_even in K.
  set (c:=N.to_nat m/2). assert (P:forall i,i<N.to_nat n -> c+N.to_nat d<=f i).
  { intros i I. specialize (L i I). unfold c. lia. }
  eapply attach_spec; [|apply (V _ _ _ _ (fun i=>f i-(c+N.to_nat d)))].
  - cbn[read_tape prefix denote]. replace (N.to_nat m) with (c*2) by (unfold c;lia).
    apply transparent_many; [lia|auto].
  - intros i I. unfold serial. rewrite N2Nat.inj_sub,N2Nat.inj_mul,N2Nat.inj_add,halfN,Nat2N.id.
    specialize (E i I). unfold serial in E. rewrite E,(charge_sum _ i (c+N.to_nat d)) by (intros; apply P;lia).
    unfold c. lia.
  - intros i I. specialize (L i I). unfold c. lia.
Qed.

Definition tail_sum n t s o :=
  then_ret o (few 512 3 (n-t)%N (advance_from (amount s) t)).
Lemma tail_sum_ok n t s f l o : sums_to s f (N.to_nat n) -> (t<=n)%N ->
  valid (feed f (N.to_nat t) (read_tape l)) o ->
  valid (feed f (N.to_nat n) (read_tape l)) (tail_sum n t s o).
Proof.
  intros E T R. rewrite (sum_feed _ _ _ _ E).
  rewrite (sum_feed s) in R by (intros i K;apply E;lia).
  apply (chain_jobs _ _ t); [lia|auto|intro;apply few_ok].
Qed.
Definition sum_down (p:sums_port) n lo s m d l :=
  let q:=(n/3)%N in let c:=(m/2)%N in let k:=(c*3+d+1)%N in
  if andb (N.ltb (q*2) d) (andb (N.leb (c+q+2) lo) (N.leb (k+q) (lo*3)))
  then tail_sum n (q*3) s (attach [RunA (m+q*2);RunB (d-q*2)]
    (p q (lo*3-(k+q))%N (bundle_sum s k 0) l))
  else Miss.

Lemma sum_down_ok p n lo s m d l f : sums_ok p -> N.odd m=true ->
  sums_to s f (N.to_nat n) -> (forall i,i<N.to_nat n -> N.to_nat lo<=f i) ->
  valid (feed f (N.to_nat n) (read_tape (RunA m::RunB d::l))) (sum_down p n lo s m d l).
Proof.
  intros V K E L. unfold sum_down. destruct (andb _ _) eqn:A0; [|exact I].
  rewrite !Bool.andb_true_iff,N.ltb_lt,!N.leb_le in A0.
  rewrite oddN in K. apply half_odd in K.
  set (q:=(n/3)%N) in *. set (c:=(m/2)%N) in *.
  assert (Q:(q*3<=n)%N) by (unfold q;lia).
  assert (M:N.to_nat m=1+N.to_nat c*2) by (unfold c;rewrite halfN;lia).
  assert (P:forall i,i<N.to_nat q ->
    N.to_nat lo<=f (i*3) /\ N.to_nat lo<=f (1+i*3) /\ N.to_nat lo<=f (2+i*3))
    by (intros; repeat split; apply L;lia).
  apply (tail_sum_ok _ _ _ _ _ _ E Q).
  eapply attach_spec; [|apply (V _ _ _ _ (triple_credit f (N.to_nat c) (N.to_nat d)))].
  - cbn[read_tape prefix denote]. rewrite N2Nat.inj_mul,M.
    replace (N.to_nat (m+q*2)) with (1+(N.to_nat c+N.to_nat q)*2) by lia.
    replace (N.to_nat (d-q*2)) with (N.to_nat d-N.to_nat q*2) by lia.
    apply triples; [lia|]. intros i I. specialize (P i I). repeat split;lia.
  - eapply sums_three; [exact E|lia|lia|].
    intros i I. specialize (P i I). unfold triple_credit. change (fee14 (N.to_nat 0) i) with O. lia.
  - intros i I. specialize (P i I). unfold triple_credit. lia.
Qed.

Fixpoint propagate fuel : sums_port := match fuel with
  | O => fun _ _ _ _ => Miss
  | S k => let p:=propagate k in fun n lo s l =>
    if N.leb n 6 then finish 512 (N.to_nat n) (amount s) l else
    match l with
    | RunA m::RunB d::r => if N.odd m then sum_down p n lo s m d r else sum_pass p n lo s m d r
    | _ => sum_first p n lo s l end end.
Lemma propagate_ok k : sums_ok (propagate k).
Proof.
  induction k; intros n lo s l f E L; [exact I|].
  cbn[propagate]. destruct (N.leb_spec n 6); [rewrite (sum_feed _ _ _ _ E);apply finish_ok|].
  assert (P:forall r, valid (feed f (N.to_nat n) (read_tape r))
    (sum_first (propagate k) n lo s r)) by (intro;apply sum_first_ok; auto;lia).
  destruct l as [|t l]; [apply P|]. destruct t as [m| | | | | | |]; [|apply P..].
  destruct l as [|t l]; [apply P|]. destruct t as [|d| | | | | |]; [apply P| |apply P..].
  destruct (N.odd m) eqn:X; [apply sum_down_ok|apply sum_pass_ok]; auto.
Qed.

Definition cross14 (n:N) (j:N->N) m d r l :=
  let c:=(m/2)%N in let q:=((n-1)/3)%N in let lo:=j 0%N in
  let t:=((q+14-d/2)/14)%N in
  let k:=(c*3+d+1+r*97)%N in
  if andb (N.odd m) (andb (negb (N.odd d))
    (andb (N.ltb 0 d) (andb (N.leb d 28) (andb (N.ltb t r)
    (andb (N.leb (c+q+r*97+2) lo) (N.leb (k+q+t*138) (lo*3))))))) then
    then_ret (attach [RunA (m+q*2+t*138);RunB (d+t*28-q*2);Rep plain106 (r-t)]
      (propagate 64 q (lo*3-(k+q+t*138))%N (bundle_sum (sum_jobs j) k (d/2)) l))
      (few 512 3 (n-q*3)%N (advance_from j (q*3)))
  else Miss.

Local Ltac check14 i R j t v :=
  pose proof (R O (i*3)) as X; pose proof (R O (1+i*3)) as Y; pose proof (R O (2+i*3)) as W0;
  cbn[Nat.add] in X,Y,W0 |- *; change (serial j O) with (N.to_nat (j 0%N)) in X,Y,W0;
  assert (P:moved (N.to_nat v) i<=N.to_nat t) by (unfold moved in *;lia); lia.
Lemma cross14_ok n j m d r l : rises (serial j) -> rhythm (serial j) ->
  valid (feed (serial j) (N.to_nat n) (read_tape (RunA m::RunB d::Rep plain106 r::l)))
    (cross14 n j m d r l).
Proof.
  intros R G. unfold cross14. destruct (andb _ _) eqn:E; [|exact I].
  rewrite !Bool.andb_true_iff,Bool.negb_true_iff,!oddN,!N.ltb_lt,!N.leb_le in E.
  destruct E as [K [B E]]. apply half_odd in K. apply half_even in B.
  set (q:=((n-1)/3)%N) in *. set (c:=(m/2)%N) in *.
  set (v:=(d/2)%N) in *. set (t:=((q+14-v)/14)%N) in *.
  assert (Q:(q*3<=n)%N) by (unfold q;lia).
  assert (M:N.to_nat m=1+N.to_nat c*2) by (unfold c;rewrite halfN;lia).
  assert (D:N.to_nat d=N.to_nat v*2) by (unfold v;rewrite halfN;lia).
  assert (T:moved (N.to_nat v) (N.to_nat q)=N.to_nat t) by (unfold moved,t;lia).
  set (g0:=belt_out (serial j) (N.to_nat c) (N.to_nat v) (N.to_nat r)).
  apply (chain_jobs _ _ (q*3)); [lia| |intro;apply few_ok].
  eapply attach_spec; [|apply (propagate_ok _ _ _ _ _ g0)].
  - rewrite N2Nat.inj_mul.
    change (feed (serial j) (N.to_nat q*3) (aa (N.to_nat m) (bars (N.to_nat d) (stock (N.to_nat r) (read_tape l)))) ~~>
      aa (N.to_nat (m+q*2+t*138)) (bars (N.to_nat (d+t*28-q*2))
        (stock (N.to_nat (r-t)) (feed g0 (N.to_nat q) (read_tape l))))).
    rewrite M,D. replace (N.to_nat (m+q*2+t*138)) with (1+(N.to_nat c+N.to_nat q+moved (N.to_nat v) (N.to_nat q)*69)*2) by lia.
    replace (N.to_nat (d+t*28-q*2)) with ((N.to_nat v+moved (N.to_nat v) (N.to_nat q)*14-N.to_nat q)*2) by lia.
    replace (N.to_nat (r-t)) with (N.to_nat r-moved (N.to_nat v) (N.to_nat q)) by lia.
    apply belt_spec; try lia. intros i I. specialize (R O i). cbn[Nat.add] in R. change (serial j O) with (N.to_nat (j 0%N)) in R. lia.
  - eapply sums_three; [apply (sum_jobs_ok j (N.to_nat n) R G)|lia|lia|].
    intros i I. unfold fee14. destruct (Nat.eqb_spec (N.to_nat v) 0); [lia|].
    unfold g0,belt_out. check14 i R j t v.
  - intros i I. unfold g0,belt_out. check14 i R j t v.
Qed.

Definition try_cross : port := fun n j l =>
  if N.leb 42 n then match l with
  | RunA m::RunB d::Rep p r::t =>
    if same_packet p plain106 then cross14 n j m d r t else Miss
  | _ => Miss end else Miss.
Lemma try_cross_ok : columns try_cross.
Proof.
  intros n j l R G. unfold try_cross. destruct (N.leb 42 n); [|exact I].
  destruct l as [|t l]; [exact I|]. destruct t; try exact I.
  destruct l as [|t l]; [exact I|]. destruct t; try exact I.
  destruct l as [|t l]; [exact I|]. destruct t; try exact I.
  destruct (same_packet _ _) as [->|]; [apply cross14_ok;auto|exact I].
Qed.

(* At the other boundary two small inputs eat one B. A fresh stock
   cell is used every 28 pairs. Only the sum reaches the tile window. *)
Definition pair_bank (m d r e f n:N) :=
  (stairs 2 (m+n)+f*n+138*stairs 28 (n+27-d)
    -(stairs 2 m+(e+d+97*r)*n+4*triN n))%N.
Lemma pair_bank_ok m d r e f n : (d<28)%N ->
  (forall i, i<N.to_nat n ->
    N.to_nat e+N.to_nat d+97*N.to_nat r+4*i <=
    (N.to_nat m+i)/2+N.to_nat f+138*take28 (N.to_nat d) i) ->
  N.to_nat (pair_bank m d r e f n)=total
    (out28 (N.to_nat m) (N.to_nat d) (N.to_nat r) (N.to_nat e) (N.to_nat f)) (N.to_nat n).
Proof.
  intros D0 H0. unfold pair_bank.
  rewrite N2Nat.inj_sub,!N2Nat.inj_add,!N2Nat.inj_mul,!N2Nat.inj_add,N2Nat.inj_mul,triN_ok.
  replace (m+n)%N with (N.of_nat (N.to_nat m+N.to_nat n)) by lia.
  replace (n+27-d)%N with (N.of_nat (N.to_nat n+27-N.to_nat d)) by lia.
  set (F0:=out28 (N.to_nat m) (N.to_nat d) (N.to_nat r) (N.to_nat e) (N.to_nat f)).
  enough (X:serial (stairs 2) (N.to_nat m+N.to_nat n)+N.to_nat f*N.to_nat n+
    138*serial (stairs 28) (N.to_nat n+27-N.to_nat d)=
    total F0 (N.to_nat n)+N.to_nat (stairs 2 m)+(N.to_nat e+N.to_nat d+97*N.to_nat r)*N.to_nat n+
    4*tri (N.to_nat n)) by (unfold serial in X;lia).
  induction (N.to_nat n) as [|i IH].
  - unfold serial. rewrite Nat.add_0_r,N2Nat.id.
    assert (T:serial (stairs 28) (0+27-N.to_nat d)=0%nat).
    { unfold serial,stairs. replace (N.of_nat (0+27-N.to_nat d)/28)%N with 0%N by lia. reflexivity. }
    unfold serial in T. rewrite T. cbn[total tri]. lia.
  - specialize (IH ltac:(intros;apply H0;lia)). specialize (H0 i ltac:(lia)).
    replace (S i+27-N.to_nat d) with (S (i+27-N.to_nat d)) by lia.
    rewrite Nat.add_succ_r,(stairs_next 2),(stairs_next 28) by lia.
    cbn[tri total]. unfold F0 at 2. unfold out28. unfold take28 in *. rewrite !Nat.mul_succ_r.
    change (N.of_nat 2) with 2%N. change (N.of_nat 28) with 28%N. lia.
Qed.

Definition accept_wave n lo bank l :=
  match locate 28 l with
  | Some (w0,m,r) => repack (wave134 2000 n lo bank w0 m r)
  | _ => Miss end.
Lemma accept_wave_ok n lo bank l f :
  (forall i,i<N.to_nat n -> N.to_nat lo+i<=f i) -> N.to_nat bank=total f (N.to_nat n) ->
  valid (feed f (N.to_nat n) (read_tape l)) (accept_wave n lo bank l).
Proof.
  intros L E. unfold accept_wave. destruct (locate 28 l) as [[[w0 m] r]|] eqn:P; [|exact I].
  apply repack_ok. rewrite (locate_ok _ _ _ _ _ P).
  apply (wave134_ok _ _ _ _ _ _ _ f O); [auto|lia].
Qed.

Definition pass28 q (j:N->N) m d r l :=
  let t:=((q+27-d)/28)%N in let e:=j 0%N in let y:=bump j in let h0:=(e+6*d+97*r+1)%N in
  if andb (N.eqb (pitch j) 5) (andb (N.ltb 0 q) (andb (N.ltb 0 e)
    (andb (N.ltb d 28) (andb (N.eqb (m mod 2) (d mod 2)) (andb (N.ltb t r)
    (andb (N.leb (56*e+114*q+138*d) (28*m)) (N.leb h0 (m/2+y)))))))) then
    clean (attach (outlet (m+q+138*t) (negb (N.odd (m+(q-1)))) (d+28*t-q)++[Rep plain106 (r-t)])
      (accept_wave q (m/2+y-h0)%N (pair_bank m d r e y q) l))
  else Miss.
Lemma pass28_ok q j m d r l p : rises (serial j) -> rhythm (serial j) ->
  valid (feed (serial j) (N.to_nat (q*2)) (front (N.to_nat m) (N.to_nat d) p
    (stock (N.to_nat r) (read_tape l)))) (pass28 q j m d r l).
Proof.
  intros R G. unfold pass28. destruct (andb _ _) eqn:E; [|exact I].
  rewrite !Bool.andb_true_iff,!N.eqb_eq,!N.ltb_lt,!N.leb_le in E.
  destruct E as [P E]. rewrite N2Nat.inj_mul,low_feed_eq by auto.
  set (e:=j 0%N) in *. set (y:=bump j) in *. set (t:=((q+27-d)/28)%N) in *.
  set (lo:=(m/2+y-(e+6*d+97*r+1))%N).
  assert (T:take28 (N.to_nat d) (N.to_nat q)=N.to_nat t) by (unfold take28,t;lia).
  assert (C:forall i,i<N.to_nat q ->
    (N.to_nat e+i*5)*2<=blocks_a (N.to_nat m) (N.to_nat d) i /\
    N.to_nat lo+i+(N.to_nat e+N.to_nat d+97*N.to_nat r+4*i)<=
      (N.to_nat m+i)/2+N.to_nat y+138*take28 (N.to_nat d) i).
  { intros i K. unfold blocks_a,take28,lo. split; lia. }
  apply clean_ok. eapply attach_spec; [|apply (accept_wave_ok _ _ _ _
    (out28 (N.to_nat m) (N.to_nat d) (N.to_nat r) (N.to_nat e) (N.to_nat y)))].
  - etransitivity; [apply stack_many; try lia;intros i K;specialize (C i K);lia|].
    unfold stacked,blocks_a,blocks_b. rewrite T,prefix_app,outlet_ok,oddN.
    replace (N.to_nat (m+q+138*t)) with (N.to_nat m+N.to_nat q+138*N.to_nat t) by lia.
    replace (N.to_nat (d+28*t-q)) with (N.to_nat d+28*N.to_nat t-N.to_nat q) by lia.
    cbn[prefix denote]. rewrite N2Nat.inj_sub,<-Nat.negb_even,Bool.negb_involutive.
    destruct (N.to_nat q) eqn:J; [lia|]. replace (N.to_nat (m+(q-1))) with (N.to_nat m+n) by lia.
    reflexivity.
  - intros i K. specialize (C i K). unfold out28. lia.
  - apply pair_bank_ok; [lia|]. intros i K. specialize (C i K). lia.
Qed.

Definition stackN n j m d l :=
  match l with
  | Rep p r::s => if same_packet p plain106 then
    let q:=((n-1)/2)%N in
    then_ret (pass28 q j m d r s)
      (few 2048 2 (n-q*2)%N (advance_from j (q*2))) else Miss
  | _ => Miss end.
Lemma stackN_ok n j m d l p : rises (serial j) -> rhythm (serial j) ->
  valid (feed (serial j) (N.to_nat n) (front (N.to_nat m) (N.to_nat d) p (read_tape l)))
    (stackN n j m d l).
Proof.
  intros R G. destruct l as [|u l]; [exact I|]. destruct u; try exact I.
  cbn[stackN]. destruct (same_packet _ _) as [->|]; [|exact I].
  set (q:=((n-1)/2)%N).
  replace (N.to_nat n) with (N.to_nat (q*2)+N.to_nat (n-q*2)) by (unfold q;lia).
  rewrite skip_feed. apply then_ret_ok; [apply feed_map|apply feed_stop|apply pass28_ok;auto|intro;apply few_ok].
Qed.
Definition try_stack : port := fun n j l =>
  if N.ltb n 20 then Miss else match l with
  | RunA m::RunB d::r =>
    if N.eqb d 0 then Miss else stackN n j m (d-1) r
  | RunA m::Upper::RunB d::r => stackN n j m d r
  | _ => Miss end.
Lemma try_stack_ok : columns try_stack.
Proof.
  intros n j l R G. unfold try_stack. destruct (N.ltb_spec n 20); [exact I|].
  destruct l as [|u l]; [exact I|]. destruct u as [m| | | | | | |]; try exact I.
  destruct l as [|u l]; [exact I|]. destruct u as [|d| | | | | |]; try exact I.
  - destruct (N.eqb_spec d 0); [exact I|].
    eapply valid_pre; [|apply (stackN_ok _ _ _ _ _ false); auto; lia].
    unfold read_tape. cbn[prefix denote]. replace (N.to_nat d) with (1+N.to_nat (d-1)) by lia. reflexivity.
  - destruct l as [|u r]; [exact I|]. destruct u; try exact I.
    apply (stackN_ok _ _ _ _ _ true); auto; lia.
Qed.

(* Do not constrain the scheduler to start at a cycle boundary. *)
Definition low_gate : port := fun n j l =>
  let m:=match l with RunA m::_=>m|_=>0%N end in
  take_cycles (few 512 161) (RunA m::gate81) 162 (low81 m) n j l.
Lemma low_gate_ok : columns low_gate.
Proof.
  intros n j l R G. unfold low_gate. apply take_cycles_ok; auto using low81_ok.
  intros k u r _ _. apply few_ok.
Qed.
Fixpoint align81 k : port := match k with
  | O => low_gate
  | S i => fun n j l =>
    if N.leb n 161 then finish 512 (N.to_nat n) j l
    else prefer low_gate (first_job (cached (align81 i)) 512) n j l
  end.
Lemma align81_ok k : columns (align81 k).
Proof.
  induction k; [apply low_gate_ok|]. intros n j l R G.
  cbn[align81]. destruct (N.leb_spec n 161); [apply finish_ok|].
  unfold prefer. specialize (low_gate_ok n j l R G) as E.
  destruct (low_gate n j l); [apply first_job_ok; auto using cached_ok;lia|exact E|exact E].
Qed.
Definition try_align : port := fun n j l => match l with
  | RunA m::r =>
    if andb (N.eqb (pitch j) 5) (andb (N.leb 8 n) (N.ltb (j 0%N) (m/2))) then
      match locate 26 r with
      | Some (_,t,_) => if andb (N.leb n (t*81)) (N.leb (j 0%N+2*n) (m/2))
        then align81 162 n j l else Miss
      | _ => Miss end else Miss
  | _ => Miss end.
Lemma try_align_ok : columns try_align.
Proof.
  intros n j [|u l] R G; [exact I|]. destruct u; try exact I. unfold try_align.
  destruct (andb _ _); [|exact I]. destruct (locate 26 l) as [[[w0 t] r]|]; [|exact I].
  destruct (andb _ _); [apply align81_ok;auto|exact I].
Qed.
Fixpoint transmit fuel : port := match fuel with
  | O => fun _ _ _ => Miss
  | S n => let f:=transmit n in
    cached (choose_col at_stock (stock_col f)
      (prefer try_stack (prefer (try_low 512) (prefer try_align
        (prefer try_window (prefer try_cross (regular f 512))))))) end.
Lemma transmit_ok fuel : columns (transmit fuel).
Proof.
  induction fuel; [intros n j l _ _; exact I|].
  apply cached_ok. apply choose_ok; [apply stock_col_ok;auto|].
  apply prefer_ok; [apply try_stack_ok|].
  apply prefer_ok; [apply try_low_ok|]. apply prefer_ok; [apply try_align_ok|].
  apply prefer_ok; [apply try_window_ok|apply prefer_ok; [apply try_cross_ok|apply regular_ok]]; auto.
Qed.

Definition bound106 l := match l with
  | RunA _::RunB n::_ => (n-2)%N
  | RunA _::Upper::RunB n::_ => (n-1)%N
  | _ => 0%N end.
Fixpoint attempt (f:port) k n l :=
  match k with
  | O => once 2048 l
  | S i => if N.ltb n 4 then once 2048 l else
    match batchN f n l with
    | Miss => attempt f i (n/2)%N l
    | o => o end end.
Lemma attempt_ok f k n l : columns f ->
  exists t, valid (pow round t (read_tape l)) (attempt f k n l).
Proof.
  intro V. gen n. induction k; intro n; cbn[attempt]; [apply once_advances|].
  destruct (N.ltb n 4); [apply once_advances|].
  pose proof (batchN_ok f n l V) as P. destruct (batchN f n l); [apply IHk| |]; eauto.
Qed.
Definition jump106 f l := repack (attempt f 48 (bound106 l) l).
Lemma jump106_ok f : columns f -> advances (jump106 f).
Proof.
  intros H0 l. destruct (attempt_ok f 48 (bound106 l) l H0) as [t R].
  exists t. apply repack_ok,R.
Qed.

Theorem halt: halts tm c0.
Proof.
  eapply run106_sound with (f:=jump106 (transmit 64)) (n:=4000).
  - apply jump106_ok, transmit_ok.
  - vm_check_eq.
Qed.
End TM106.
