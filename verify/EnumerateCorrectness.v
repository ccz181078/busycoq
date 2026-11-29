From Coq Require Import List Lia PeanoNat NArith Streams Wellfounded.
From BusyCoq Require Import Enumerate Pigeonhole Eqb.
Import ListNotations.
Set Default Goal Selector "!".

Module TNFCore (C : Ctx).
Module E := Enumerate C.
Import E.

Definition Decided tm := halts tm c0 \/ ~ halts tm c0.
Definition SubtreeDecided tm := forall u, is_child_of u tm -> Decided u.
Definition result_sound tm r :=
  match r with
  | Halt h => halts_at_trans tm c0 h
  | NonHalt => ~ halts tm c0
  | Unknown => True
  end.

Lemma decided_iff tm u : (halts tm c0 <-> halts u c0) -> Decided u -> Decided tm.
Proof. unfold Decided; tauto. Qed.

Lemma halts_ext tm u c : (forall h, tm h = u h) -> (halts tm c <-> halts u c).
Proof.
  intros H. destruct c as [q t].
  assert (P : Perm tm u (fun q => q)) by (split; intros; cbn; rewrite <- H; assumption).
  split; [apply (perm_halts _ _ _ _ _ P)|apply (perm_halts' _ _ _ _ _ P)].
Qed.

Lemma decided_ext tm u : (forall h, tm h = u h) -> Decided u -> Decided tm.
Proof. intro H. apply decided_iff, halts_ext, H. Qed.

Definition swap {A} (eqd : forall x y : A, {x = y} + {x <> y}) a b x :=
  if eqd x a then b else if eqd x b then a else x.

Section Swap.
Context {A} (eqd : forall x y : A, {x = y} + {x <> y}).

Lemma swap_l a b : swap eqd a b a = b.
Proof. unfold swap; destruct (eqd a a); congruence. Qed.
Lemma swap_r a b : swap eqd a b b = a.
Proof. unfold swap; destruct (eqd b a), (eqd b b); congruence. Qed.
Lemma swap_other a b x : x <> a -> x <> b -> swap eqd a b x = x.
Proof. unfold swap; destruct (eqd x a), (eqd x b); congruence. Qed.
Lemma swap_inv a b x : swap eqd a b (swap eqd a b x) = x.
Proof.
  destruct (eqd x a) as [->|H]; [now rewrite swap_l, swap_r|].
  destruct (eqd x b) as [->|H']; [now rewrite swap_r, swap_l|].
  pose proof (swap_other a b x H H') as E. now rewrite E.
Qed.
End Swap.

Definition relabel (fq : Q -> Q) (fs : Sym -> Sym) (tm : TM) : TM :=
  fun '(q,s) => option_map (fun '(o,d,p) => (fs o,d,fq p)) (tm (fq q,fs s)).

Section Relabel.
Variables (fq : Q -> Q) (fs : Sym -> Sym).
Hypotheses (Hq : forall q, fq (fq q) = q) (Hs : forall s, fs (fs s) = s)
  (Hblank : fs s0 = s0).

Inductive rel_side : side -> side -> Prop :=
| rel_blank : rel_side (const s0) (const s0)
| rel_cons s t t' : rel_side t t' -> rel_side (s >> t) (fs s >> t').

Inductive rel_conf : Q*tape -> Q*tape -> Prop :=
| rel_tape q l s r l' r' : rel_side l l' -> rel_side r r' ->
    rel_conf (q,(l,s,r)) (fq q,(l',fs s,r')).

Lemma rel_pop l l' : rel_side l l' -> hd l' = fs (hd l) /\ rel_side (tl l) (tl l').
Proof. destruct 1; cbn; auto using rel_blank. Qed.

Lemma relabel_step tm c b c' : rel_conf c c' -> c -[ tm ]-> b ->
  exists b', rel_conf b b' /\ c' -[ relabel fq fs tm ]-> b'.
Proof.
  intros H Hstep. destruct H as [q l s r l' r' Lr Rr].
  inversion Hstep as [qa qb sa sb la ra T|qa qb sa sb la ra T]; subst; cbn.
  - destruct (rel_pop _ _ Lr) as [E Tleft].
    exists (fq qb,(tl l',fs (hd l),fs sb >> r')). split.
    + constructor; auto using rel_cons.
    + rewrite <- E. apply step_left. unfold relabel. now rewrite Hq,Hs,T.
  - destruct (rel_pop _ _ Rr) as [E Tright].
    exists (fq qb,(fs sb >> l',fs (hd r),tl r')). split.
    + constructor; auto using rel_cons.
    + rewrite <- E. apply step_right. unfold relabel. now rewrite Hq,Hs,T.
Qed.

Lemma relabel_run tm n c b : c -[ tm ]->> n / b -> forall c', rel_conf c c' ->
  exists b', rel_conf b b' /\ c' -[ relabel fq fs tm ]->> n / b'.
Proof.
  induction 1; intros e R.
  - exists e. split; [assumption|constructor].
  - destruct (relabel_step _ _ _ _ R H) as [e' [R' S]].
    destruct (IHmultistep _ R') as [z [Rz T]]. eexists. split; [exact Rz|econstructor; eauto].
Qed.

Lemma relabel_halts_one tm q : halts tm (fq q,tape0) -> halts (relabel fq fs tm) (q,tape0).
Proof.
  intros [n [c [Hrun Hhalt]]].
  assert (G : rel_conf (fq q,tape0) (q,tape0)).
  { replace (q,tape0) with (fq (fq q),(const s0,fs s0,const s0)) by (now rewrite Hq,Hblank).
    constructor; constructor. }
  destruct (relabel_run _ _ _ _ Hrun _ G) as [c' [Hmap Hrun']].
  exists n,c'. split; [exact Hrun'|].
  destruct Hmap. cbn in *. unfold relabel. now rewrite Hq,Hs,Hhalt.
Qed.

Lemma relabel_inv tm h : relabel fq fs (relabel fq fs tm) h = tm h.
Proof.
  destruct h as [q s]. unfold relabel. rewrite Hq,Hs.
  destruct (tm _) as [[[o d] p]|]; cbn; now rewrite ?Hq, ?Hs.
Qed.

Lemma relabel_halts tm q : halts tm (fq q,tape0) <-> halts (relabel fq fs tm) (q,tape0).
Proof.
  split; [apply relabel_halts_one|].
  intro H. assert (H' : halts (relabel fq fs (relabel fq fs tm)) (fq q,tape0)).
  { apply relabel_halts_one. now rewrite Hq. }
  eapply (halts_ext _ _ _ (relabel_inv tm)), H'.
Qed.
End Relabel.

Lemma find_zvisits_sound tm q k vs : find_zvisits tm q k = Some vs -> zvisits tm q vs.
Proof.
  revert q vs; induction k; intros q vs H; cbn in H; try discriminate.
  destruct (tm (q,s0)) as [[[s d] p]|] eqn:E.
  - destruct (eqb_sym s s0) as [->|Hne].
    + destruct (find_zvisits tm p k) eqn:F; inversion H; subst. econstructor; eauto.
    + inversion H; subst. apply zvisits_done. exact (reached_nz _ _ _ _ _ E Hne).
  - inversion H; subst. constructor. now constructor.
Qed.

Lemma self_right_nonhalt tm q o : tm (q,s0) = Some (o,R,q) -> ~ halts tm (q,tape0).
Proof.
  intro H. eapply (progress_nonhalt tm (fun c => exists l, c = (q,(l,s0,const s0)))).
  - intros c [l ->]. exists (q,(o >> l,s0,const s0)). split; [eauto|].
    apply progress_base. exact (@step_right tm q q s0 o l (const s0) H).
  - exists (const s0). reflexivity.
Qed.

Lemma flip_blank_iff tm q : halts tm (q,tape0) <-> halts (flip tm) (q,tape0).
Proof.
  split; intro H; [exact (flip_halts _ _ H)|].
  apply (halts_ext (flip (flip tm)) tm (q,tape0)).
  - intros [p s]. unfold flip. destruct (tm (p,s)) as [[[o []] r]|]; reflexivity.
  - exact (flip_halts _ _ H).
Qed.

Lemma root_reduction (states : list Q) (Hstates : forall q, In q states) tm :
  Decided tm \/ exists u, u (q0,s0) = Some (s1,R,q1) /\ (halts tm c0 <-> halts u c0).
Proof.
  destruct (find_zvisits tm q0 (length states)) as [vs|] eqn:F.
  2:{ left; right; intro H. destruct (halts_zvisits _ _ H) as [vs V].
      assert (length vs < length states) as B.
      { apply Nat.lt_nge. intro B. apply (zvisits_not_repeats' _ _ _ V).
        apply (pigeonhole_principle _ _ states); [now apply Forall_forall|cbn; lia]. }
      rewrite (find_zvisits_some _ _ _ _ V B) in F. discriminate. }
  apply find_zvisits_sound in F.
  destruct (zvisits_steps _ _ _ F) as [p [Hp Hstop]].
  pose proof (halts_evstep_iff _ _ _ (without_counter _ _ _ _ Hp)) as Hshift.
  inversion Hstop as [q Hhalt|q o d r Hwrite Hnz]; subst q.
  - left; left. apply Hshift. exists 0%nat,(p,tape0). split; [constructor|exact Hhalt].
  - set (v := match d with L => flip tm | R => tm end).
    assert (Hdir : halts tm (p,tape0) <-> halts v (p,tape0)).
    { destruct d; [apply flip_blank_iff|reflexivity]. }
    assert (Hv : v (p,s0) = Some (o,R,r)) by (destruct d; [unfold v,flip; rewrite Hwrite|]; exact Hwrite || reflexivity).
    destruct (eqb_q r p) as [->|Hne].
    { left; right. rewrite Hshift,Hdir. eauto using self_right_nonhalt. }
    set (f := swap eqb_q q0 p).
    set (g := swap eqb_q q1 (f r)).
    set (s := swap eqb_sym s1 o).
    assert (Fs : s s0 = s0) by (apply swap_other; [exact s0_neq_s1|congruence]).
    assert (G0 : g q0 = q0).
    { apply swap_other; [exact q0_neq_q1|]. intro H.
      apply (f_equal f) in H. unfold f in H. rewrite swap_inv,swap_l in H. congruence. }
    assert (F0 : f q0 = p) by apply swap_l.
    assert (Fg : f (g q1) = r) by (unfold g; rewrite swap_l; apply swap_inv).
    right. exists (relabel g s (relabel f (fun x => x) v)). split.
    + unfold relabel. rewrite G0,F0,Fs,Hv. cbn [option_map]. unfold g,s.
      now rewrite swap_r,swap_r.
    + rewrite Hshift,Hdir. unfold c0.
      rewrite <- (relabel_halts g s (swap_inv _ _ _) (swap_inv _ _ _) Fs),G0.
      rewrite <- (relabel_halts f (fun x => x) (swap_inv _ _ _) (fun _ => eq_refl) eq_refl v q0),F0. reflexivity.
Qed.

Lemma in_firstn_succ {A} k (xs : list A) x : In x (firstn k xs) -> In x (firstn (S k) xs).
Proof.
  revert xs. induction k; intros xs H; [contradiction|].
  destruct xs as [|a xs]; [contradiction|]. cbn in H |- *.
  destruct H as [H|H]; [now left|right; now apply IHk].
Qed.

Lemma firstn_next {A} k (xs : list A) a r : skipn k xs = a::r ->
  firstn (S k) xs = firstn k xs ++ [a].
Proof. revert xs; induction k; intros [|x xs] E; cbn in *; try discriminate; [now inversion E|now rewrite IHk]. Qed.

Lemma prefix_choice {A} (eqd : forall x y : A, {x = y} + {x <> y})
  (xs : list A) (Hnd : NoDup xs) (Hcover : forall a, In a xs) k x :
  exists f : A -> A, (forall a, f (f a) = a) /\
    (forall a, In a (firstn k xs) -> f a = a) /\ In (f x) (firstn (S k) xs).
Proof.
  destruct (in_dec eqd x (firstn k xs)) as [H|H].
  - exists (fun a : A => a). cbn. eauto using in_firstn_succ.
  - destruct (skipn k xs) as [|a r] eqn:K.
    { pose proof (firstn_skipn k xs) as E. rewrite K,app_nil_r in E. contradiction H. now rewrite E. }
    assert (Hnd' : NoDup (firstn k xs ++ a::r)) by (rewrite <- K,firstn_skipn; exact Hnd).
    exists (swap eqd x a). split; [apply swap_inv|]. split.
    + intros b Hb. apply swap_other.
      * congruence.
      * intros ->. apply (NoDup_remove_2 _ _ _ Hnd'). apply in_or_app; auto.
    + rewrite swap_l, (firstn_next _ _ _ _ K). apply in_or_app; cbn; auto.
Qed.

Section Finite.
Variables (qs : list Q) (ss : list Sym).
Hypotheses (q_complete : forall q, In q qs) (s_complete : forall s, In s ss)
  (q_unique : NoDup qs) (s_unique : NoDup ss).

Definition usedq := fun m => firstn m qs.
Definition useds := fun k => firstn k ss.
Definition support (tm : TM) m k :=
  In q0 (usedq m) /\ In s0 (useds k) /\
  forall q s o d p, tm (q,s) = Some (o,d,p) ->
    In q (usedq m) /\ In s (useds k) /\ In o (useds k) /\ In p (usedq m).

Inductive side_uses (k : nat) : side -> Prop :=
| uses_blank : side_uses k (const s0)
| uses_cons s r : In s (useds k) -> side_uses k r -> side_uses k (s >> r).

Lemma side_uses_pop k r : In s0 (useds k) -> side_uses k r -> In (hd r) (useds k) /\ side_uses k (tl r).
Proof. intros H Hr. destruct Hr; cbn; eauto using side_uses. Qed.

Lemma halt_head_supported tm m k h : support tm m k -> halts_at_trans tm c0 h ->
  In (fst h) (usedq m) /\ In (snd h) (useds k) /\ tm h = None.
Proof.
  intros [Q0 [S0 H]] [t V]. inversion V as [x c n q l s r Hr Hh]; subst.
  set (P := fun '(q,(l,s,r)) => In q (usedq m) /\ In s (useds k) /\ side_uses k l /\ side_uses k r).
  assert (ST : forall a b, P a -> a -[ tm ]-> b -> P b).
  { intros a b Pa S. destruct S; cbn in *; destruct Pa as [_ [_ [Hl Hrr]]];
      apply H in H0; destruct H0 as [_ [_ [O T]]].
    - destruct (side_uses_pop _ _ S0 Hl); auto using side_uses.
    - destruct (side_uses_pop _ _ S0 Hrr); auto using side_uses. }
  assert (HP : P (q,(l,s,r))).
  { assert (H0 : P c0) by (cbn; auto using side_uses).
    assert (I : forall n a b, a -[ tm ]->> n / b -> P a -> P b).
    { intros n a b G. induction G; eauto. }
    eapply I; eassumption. }
  change (tm (q,s) = None) in Hh. unfold P in HP. cbn in HP |- *. tauto.
Qed.

Definition update (tm : TM) (h : Q*Sym) (y : Sym*dir*Q) : TM := fun a => if Eqb.eqb a h then Some y else tm a.

Lemma update_here tm h y : update tm h y h = Some y.
Proof. unfold update; destruct (Eqb.eqb_spec h h); congruence. Qed.
Lemma update_other tm h y a : a <> h -> update tm h y a = tm a.
Proof. intro H. unfold update; destruct (Eqb.eqb_spec a h); congruence. Qed.

Definition slots := list_prod qs ss.
Definition hole (tm : TM) (h : Q*Sym) := if tm h then false else true.
Definition holes tm := length (filter (hole tm) slots).

Lemma slots_complete h : In h slots.
Proof. destruct h; apply in_prod; auto. Qed.

Lemma nodup_prod {A B} (xs : list A) (ys : list B) :
  NoDup xs -> NoDup ys -> NoDup (list_prod xs ys).
Proof.
  intros H H'. induction H as [|a p Na D IH]; cbn; [constructor|].
  apply NoDup_app; [|exact IH|].
  - clear - H' a. induction H' as [|b ys J D IH]; cbn; constructor; [|exact IH].
    rewrite in_map_iff. intros [c [E K]]. inversion E; subst; tauto.
  - intros [a' b] J K. apply in_map_iff in J. destruct J as [c [E J]]. inversion E; subst.
    apply in_prod_iff in K. tauto.
Qed.

Lemma holes_ext tm u : (forall h, tm h = u h) -> holes tm = holes u.
Proof. intro H. unfold holes. f_equal. apply filter_ext; intros; unfold hole; now rewrite H. Qed.

Lemma hole_count_update tm h y : tm h = None -> holes tm = S (holes (update tm h y)).
Proof.
  intro H. unfold holes.
  pose proof (slots_complete h) as J. apply in_split in J as [a [b E]].
  pose proof (nodup_prod qs ss q_unique s_unique) as ND. fold slots in ND.
  rewrite E in ND. apply NoDup_remove_2 in ND.
  assert (Ha : ~ In h a) by (intro I; apply ND,in_or_app; now left).
  assert (Hb : ~ In h b) by (intro I; apply ND,in_or_app; now right).
  assert (K : forall p, ~ In h p -> filter (hole (update tm h y)) p = filter (hole tm) p).
  { intros p Hn. apply filter_ext_in. intros j Hj. unfold hole. rewrite update_other; congruence. }
  assert (A : hole tm h = true) by (unfold hole; now rewrite H).
  assert (B : hole (update tm h y) h = false) by (unfold hole; now rewrite update_here).
  rewrite E, !filter_app. cbn [filter].
  rewrite A,B, (K a Ha),(K b Hb), !length_app. cbn. lia.
Qed.

Lemma no_holes tm : holes tm = 0 -> forall h, tm h <> None.
Proof.
  intros H h E. unfold holes in H. apply length_zero_iff_nil in H.
  assert (I : In h (filter (hole tm) slots)) by (apply filter_In; split; [apply slots_complete|unfold hole; now rewrite E]).
  now rewrite H in I.
Qed.

Lemma full_nonhalt tm : holes tm = 0 -> ~ halts tm c0.
Proof. intros H [n [[q [[l s] r]] [Hr Hh]]]. eapply (no_holes tm H); exact Hh. Qed.

Lemma keep_halt tm u h : is_child_of u tm -> halts_at_trans tm c0 h -> u h = None -> halts u c0.
Proof.
  intros C [n V] E. inversion V; subst. eexists n,_. split; [eapply child_multistep; eauto|exact E].
Qed.

Lemma child_update_count tm u h y : is_child_of u tm -> u h = Some y ->
  is_child_of u (update tm h y).
Proof.
  intros H E a. destruct (Eqb.eqb_spec a h) as [->|D].
  - rewrite update_here. now right.
  - rewrite update_other by exact D. apply H.
Qed.

Lemma expand_last tm h : holes tm = 1 -> halts_at_trans tm c0 h -> SubtreeDecided tm.
Proof.
  intros N H u C. destruct (u h) as [y|] eqn:E.
  - right. assert (tm h = None) by (destruct H as [n H]; inversion H; assumption).
    pose proof (hole_count_update tm h y H0) as N'.
    apply (child_nonhalt u (update tm h y) c0);
      [now apply child_update_count|apply full_nonhalt; lia].
  - left. eauto using keep_halt.
Qed.

Definition promote {A} eqd (xs : list A) m a :=
  if in_dec eqd a (firstn m xs) then m else S m.

Lemma promote_seen {A} eqd (xs : list A) m a : In a (firstn m xs) -> promote eqd xs m a = m.
Proof. unfold promote. intro H. destruct (in_dec eqd a (firstn m xs)); [reflexivity|contradiction]. Qed.

Lemma promote_fresh {A} eqd (xs : list A) m a : ~ In a (firstn m xs) -> promote eqd xs m a = S m.
Proof. unfold promote. intro H. destruct (in_dec eqd a (firstn m xs)); [contradiction|reflexivity]. Qed.

Lemma promoted {A} eqd (xs : list A) m a : In a (firstn (S m) xs) ->
  In a (firstn (promote eqd xs m a) xs) /\ incl (firstn m xs) (firstn (promote eqd xs m a) xs).
Proof.
  intro H. unfold promote. destruct (in_dec eqd a (firstn m xs)); split;
    auto using incl_refl. intros x X. now apply in_firstn_succ.
Qed.

Lemma update_supported tm m k h o d p : support tm m k -> halts_at_trans tm c0 h ->
  In p (usedq (S m)) -> In o (useds (S k)) ->
  support (update tm h (o,d,p)) (promote eqb_q qs m p) (promote eqb_sym ss k o).
Proof.
  intros H V P O. pose proof (halt_head_supported _ _ _ _ H V) as [Hq [Hs _]].
  apply (promoted eqb_q) in P as [P Qup]. apply (promoted eqb_sym) in O as [O Sup].
  destruct H as [Q0 [S0 H]]. split; [now apply Qup|]. split; [now apply Sup|].
  intros q s a e b E; destruct (Eqb.eqb_spec (q,s) h) as [J|J].
  - subst h. rewrite update_here in E. inversion E; subst. cbn in Hq,Hs. auto.
  - rewrite update_other in E by exact J. apply H in E; intuition.
Qed.

Lemma expand_cover tm m k h : support tm m k -> halts_at_trans tm c0 h ->
  (forall o d p, In p (usedq (S m)) -> In o (useds (S k)) -> SubtreeDecided (update tm h (o,d,p))) ->
  SubtreeDecided tm.
Proof.
  intros W V H u U. destruct (u h) as [[[o d] p]|] eqn:E.
  2:{ left; eauto using keep_halt. }
  destruct (prefix_choice eqb_q qs q_unique q_complete m p) as [fq [Fq [Qfix Hp]]].
  destruct (prefix_choice eqb_sym ss s_unique s_complete k o) as [fs [Fs [Sfix Ho]]].
  destruct (halt_head_supported _ _ _ _ W V) as [Hq [Hs _]].
  destruct W as [Q0 [S0 W]].
  apply (decided_iff u (relabel fq fs u)).
  - unfold c0. rewrite <- (Qfix q0 Q0) at 1. apply relabel_halts; auto.
  - apply (H (fs o) d (fq p) Hp Ho), child_update_count.
    + intros [q s]. destruct (tm (q,s)) as [[[a e] b]|] eqn:J; [right|now left].
      pose proof (W q s a e b J) as [A [B [C' D]]].
      destruct (U (q,s)) as [K|K]; [congruence|].
      unfold relabel. rewrite (Qfix _ A),(Sfix _ B),K, ?J. cbn.
      now rewrite (Sfix _ C'),(Qfix _ D).
    + destruct h as [q s]. cbn in Hq,Hs. unfold relabel. now rewrite (Qfix _ Hq),(Sfix _ Hs),E.
Qed.

Lemma same_child tm u : (forall h, tm h = u h) -> SubtreeDecided tm -> SubtreeDecided u.
Proof. intros E H w C'. apply H. intro h. rewrite E. apply C'. Qed.
End Finite.
End TNFCore.
