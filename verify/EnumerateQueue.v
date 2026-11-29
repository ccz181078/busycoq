From Coq Require Import List Lia PeanoNat NArith Wellfounded Arith.Wf_nat.
From BusyCoq Require Import Eqb.
Import ListNotations.
Set Default Goal Selector "!".

Section Iteration.
Context {A B : Type} (step : A -> A + B).
Definition advance (x : A + B) := match x with inl a => step a | inr _ => x end.

Lemma iter_until_nat x n : N_iter_until step x n = Nat.iter (N.to_nat n) advance x.
Proof.
  assert (STOP : forall k b, Nat.iter k advance (inr b) = inr b).
  { induction k; intro b; [reflexivity|]. change (advance (Nat.iter k advance (inr b)) = inr b).
    now rewrite IHk. }
  assert (H : forall p x, Pos_iter_until step x p = Nat.iter (Pos.to_nat p) advance x).
  { intro p. induction p as [p IH|p IH|]; intros [a|b]; cbn [Pos_iter_until]; try now rewrite STOP.
    - replace (Pos.to_nat (p~1)) with (Pos.to_nat p + Pos.to_nat p + 1) by lia.
      now rewrite !IH, !Nat.iter_add.
    - replace (Pos.to_nat (p~0)) with (Pos.to_nat p + Pos.to_nat p) by lia.
      now rewrite !IH, Nat.iter_add.
    - reflexivity. }
  destruct n; [reflexivity|apply H].
Qed.
End Iteration.

Lemma iter_succ_r {A} n (f : A -> A) x : Nat.iter (S n) f x = Nat.iter n f (f x).
Proof. induction n; [reflexivity|]. change (f (Nat.iter (S n) f x) = f (Nat.iter n f (f x))). now rewrite IHn. Qed.

Lemma iter_until_ext {A B} (f g : A -> A+B) x n :
  (forall a, f a = g a) -> N_iter_until f x n = N_iter_until g x n.
Proof.
  intro E. rewrite !iter_until_nat. induction (N.to_nat n); [reflexivity|].
  change (advance f (Nat.iter n0 (advance f) x) = advance g (Nat.iter n0 (advance g) x)). rewrite IHn0.
  destruct (Nat.iter n0 (advance g) x); cbn; auto.
Qed.

Fixpoint intervals (start : nat) (sizes : list nat) : list (nat * nat) :=
  match sizes with [] => [] | n::r => (start,n)::intervals (start+n) r end.

Lemma skipn_add' {A} a b (p : list A) : skipn (a+b) p = skipn b (skipn a p).
Proof. revert p; induction a; intros [|x p]; cbn; auto; now destruct b. Qed.

Section Queue.
Context {X : Type} (next out : X -> list X).
Definition queue := (list X * list X)%type.
Definition get (x : queue + queue) := match x with inl q | inr q => q end.
Definition reset (q : queue) : queue := (fst q ++ snd q, []).
Definition step (bfs : bool) (q : queue) : queue + queue :=
  let '(p,a) := q in
  match p with
  | [] => inr q
  | x::p' => if bfs then inl (p',next x ++ out x ++ a)
             else inl (next x ++ p',out x ++ a)
  end.
Definition steps bfs q n := get (N_iter_until (step bfs) (inl q) n).

Lemma steps_ind bfs (P : queue -> Prop) q n :
  (forall q0, P q0 -> P (get (step bfs q0))) -> P q -> P (steps bfs q n).
Proof.
  intros H Hq. unfold steps.
  assert (HS : forall r, P r -> match step bfs r with inl u | inr u => P u end).
  { intro r. specialize (H r). destruct (step bfs r); exact H. }
  pose proof (@N_iter_until_spec _ _ (step bfs) (inl q) n P P HS Hq) as G.
  destruct (N_iter_until (step bfs) (inl q) n); exact G.
Qed.

Variables (wf good : X -> Prop).
Hypotheses (next_wf : forall x, wf x -> Forall wf (next x ++ out x))
  (next_good : forall x, wf x -> Forall good (next x ++ out x) -> good x).
Definition queue_wf (q : queue) := Forall wf (fst q ++ snd q).
Definition queue_good (q : queue) := Forall good (fst q ++ snd q).

Lemma step_wf bfs q : queue_wf q -> queue_wf (get (step bfs q)).
Proof.
  destruct q as [[|x p] a]; [trivial|]. intro H.
  assert (W := next_wf x (Forall_inv H)).
  apply Forall_inv_tail in H. unfold queue_wf in *.
  destruct bfs; cbn; rewrite !Forall_app in *; tauto.
Qed.

Lemma step_good bfs q : queue_wf q -> queue_good (get (step bfs q)) -> queue_good q.
Proof.
  destruct q as [[|x p] a]; [trivial|]. intros H G.
  apply Forall_inv in H. constructor.
  - apply next_good; [exact H|].
    destruct bfs; unfold queue_good in G; cbn in G; rewrite !Forall_app in *; tauto.
  - destruct bfs; unfold queue_good in G; cbn in G; rewrite !Forall_app in *; tauto.
Qed.

Lemma steps_sound bfs q n : queue_wf q ->
  queue_wf (steps bfs q n) /\ (queue_good (steps bfs q n) -> queue_good q).
Proof.
  intro H. apply (steps_ind bfs (fun r => queue_wf r /\ (queue_good r -> queue_good q))).
  - intros r [W G]; split; eauto using step_wf, step_good.
  - tauto.
Qed.

Definition breadth q n := reset (steps true q n).

Lemma breadth_sound q n : queue_wf q ->
  queue_wf (breadth q n) /\ (queue_good (breadth q n) -> queue_good q).
Proof. intro H. pose proof (steps_sound true q n H). unfold breadth,reset,queue_good,queue_wf in *. cbn. now rewrite app_nil_r. Qed.

Lemma breadth_iter_sound (fuel : queue -> N) k q : queue_wf q ->
  let r := Nat.iter k (fun r => breadth r (fuel r)) q in
  queue_wf r /\ (queue_good r -> queue_good q).
Proof.
  induction k; cbn; [tauto|]. intro H. specialize (IHk H) as [W G].
  destruct (breadth_sound _ (fuel (Nat.iter k (fun r => breadth r (fuel r)) q)) W); eauto.
Qed.

Variable rank : X -> nat.
Hypotheses (next_rank : forall x y, wf x -> In y (next x) -> rank y < rank x)
  (next_len : forall x, length (next x) <= 31)
  (out_kind : forall x, out x = [] \/ (next x = [] /\ out x = [x])).
Definition weight x := 32 ^ rank x.
Fixpoint mass (p : list X) : nat :=
  match p with [] => 0 | x::p' => weight x + mass p' end.

Lemma mass_app p r : mass (p ++ r) = mass p + mass r.
Proof. induction p; cbn; lia. Qed.

Lemma mass_bound p m : (forall x, In x p -> weight x <= m) -> mass p <= length p * m.
Proof.
  induction p as [|x p IH]; cbn; [lia|]. intro H.
  pose proof (H x (or_introl eq_refl)). specialize (IH ltac:(intros y Hy; apply H; now right)). lia.
Qed.

Lemma mass_next x : wf x -> mass (next x) < weight x.
Proof.
  intro H. unfold weight at 1. destruct (rank x) as [|r] eqn:E.
  - destruct (next x) as [|y p] eqn:F; [cbn; lia|].
    pose proof (next_rank x y H ltac:(rewrite F; now left)). lia.
  - assert (A : mass (next x) <= length (next x) * 32^r).
    { apply mass_bound. intros y Hy. unfold weight.
      apply Nat.pow_le_mono_r; [lia|]. pose proof (next_rank x y H Hy). lia. }
    pose proof (next_len x). pose proof (Nat.pow_nonzero 32 r ltac:(lia)).
    simpl Nat.pow. nia.
Qed.

Lemma mass_step_bfs q : queue_wf q ->
  let q' := get (step true q) in mass (fst q' ++ snd q') <= mass (fst q ++ snd q).
Proof.
  destruct q as [[|x p] a]; [cbn; lia|]. intro H.
  pose proof (mass_next x (Forall_inv H)).
  cbn [step get fst snd]. rewrite !mass_app. cbn [mass].
  destruct (out_kind x) as [E|[F E]]; rewrite E; cbn; try lia.
  rewrite F. cbn. lia.
Qed.

Lemma mass_breadth q n : queue_wf q ->
  mass (fst (breadth q n)) <= mass (fst q ++ snd q).
Proof.
  intro H. unfold breadth,reset; cbn.
  assert (G : queue_wf (steps true q n) /\
    mass (fst (steps true q n) ++ snd (steps true q n)) <= mass (fst q ++ snd q)).
  { apply (steps_ind true (fun r => queue_wf r /\ mass (fst r ++ snd r) <= mass (fst q ++ snd q))).
    - intros r [W B]. split; eauto using step_wf.
      eapply Nat.le_trans; [exact (mass_step_bfs r W)|exact B].
    - auto. }
  tauto.
Qed.

Lemma mass_breadth_iter (fuel : queue -> N) k q : queue_wf q ->
  mass (fst (Nat.iter k (fun r => breadth r (fuel r)) q) ++
        snd (Nat.iter k (fun r => breadth r (fuel r)) q)) <= mass (fst q ++ snd q).
Proof.
  induction k; cbn; [lia|]. intro W.
  pose proof (proj1 (breadth_iter_sound fuel k q W)) as H.
  specialize (IHk W). rewrite app_nil_r. eapply Nat.le_trans; [apply mass_breadth, H|exact IHk].
Qed.

Inductive drains : list X -> nat -> list X -> Prop :=
| drains_nil : drains [] 0 []
| drains_cons x p n a : drains (next x ++ p) n a -> drains (x::p) (S n) (a ++ out x).

Lemma drains_exists p : Forall wf p -> exists n a, drains p n a /\ n <= mass p.
Proof.
  remember (mass p) as m eqn:E. revert p E.
  induction m as [m IH] using lt_wf_ind. intros [|x p] E W.
  - exists 0,[]. split; [constructor|lia].
  - pose proof (mass_next x (Forall_inv W)).
    assert (B : mass (next x ++ p) < m) by (rewrite mass_app; cbn in E; lia).
    assert (W' : Forall wf (next x ++ p)).
    { apply Forall_app. pose proof (next_wf x (Forall_inv W)). rewrite Forall_app in H0.
      split; [tauto|now apply Forall_inv_tail in W]. }
    destruct (IH _ B _ eq_refl W') as [k [a [D L]]].
    exists (S k),(a ++ out x). split; [now constructor|lia].
Qed.

Lemma drains_app p r n k a b : drains p n a -> drains r k b ->
  drains (p ++ r) (n + k) (b ++ a).
Proof.
  intros D E. induction D; cbn.
  - now rewrite app_nil_r.
  - rewrite (app_assoc b a (out x)). apply drains_cons. now rewrite app_assoc.
Qed.

Lemma drains_steps p n a : drains p n a -> forall f acc,
  n <= N.to_nat f -> steps false (p,acc) f = ([],a ++ acc).
Proof.
  intros D f acc. unfold steps. rewrite iter_until_nat. generalize (N.to_nat f) as k. clear f. revert acc.
  induction D; intros acc k B.
  - destruct k; [reflexivity|]. rewrite iter_succ_r.
    change (get (Nat.iter k (advance (step false)) (inr ([],acc))) = ([],acc)).
    assert (forall i, Nat.iter i (advance (step false)) (inr ([],acc)) = inr ([],acc)) as A.
    { induction i; [reflexivity|]. change (advance (step false) (Nat.iter i (advance (step false)) (inr ([],acc))) = inr ([],acc)). now rewrite IHi. }
    now rewrite A.
  - destruct k; [lia|]. rewrite iter_succ_r. cbn [advance step].
    rewrite IHD by lia. now rewrite app_assoc.
Qed.

Lemma mass_firstn p n : mass (firstn n p) <= mass p.
Proof. rewrite <- (firstn_skipn n p) at 2. rewrite mass_app. lia. Qed.
Lemma mass_skipn p n : mass (skipn n p) <= mass p.
Proof. rewrite <- (firstn_skipn n p) at 2. rewrite mass_app. lia. Qed.

Lemma steps_exhaust p acc f : Forall wf p -> mass p <= N.to_nat f -> fst (steps false (p,acc) f) = [].
Proof.
  intros W B. destruct (drains_exists p W) as [n [a [D L]]].
  now rewrite (drains_steps _ _ _ D f acc) by lia.
Qed.

Definition drained p f := snd (steps false (p,[]) f).

Lemma drained_app p r f : Forall wf (p++r) -> mass (p++r) <= N.to_nat f ->
  drained (p++r) f = drained r f ++ drained p f.
Proof.
  rewrite Forall_app,mass_app. intros [WP WR] B.
  destruct (drains_exists p WP) as [n [a [D L]]], (drains_exists r WR) as [k [b [E R]]].
  unfold drained. rewrite (drains_steps _ _ _ (drains_app _ _ _ _ _ _ D E)),
    (drains_steps _ _ _ D), (drains_steps _ _ _ E) by lia.
  cbn. now rewrite !app_nil_r.
Qed.

Lemma wf_firstn p n : Forall wf p -> Forall wf (firstn n p).
Proof. rewrite <- (firstn_skipn n p) at 1. rewrite Forall_app; tauto. Qed.
Lemma wf_skipn p n : Forall wf p -> Forall wf (skipn n p).
Proof. rewrite <- (firstn_skipn n p) at 1. rewrite Forall_app; tauto. Qed.

Lemma drained_nil f : drained [] f = [].
Proof. unfold drained. rewrite (drains_steps _ _ _ drains_nil) by lia. reflexivity. Qed.

Lemma drained_chunks f p sizes start : Forall wf p -> mass p <= N.to_nat f ->
  length (skipn start p) <= fold_right Nat.add 0 sizes ->
  drained (skipn start p) f =
  concat (rev (map (fun '(l,n) => drained (firstn n (skipn l p)) f) (intervals start sizes))).
Proof.
  revert start. induction sizes as [|n sizes IH]; intros start W B L.
  - destruct (skipn start p); [apply drained_nil|cbn in L; lia].
  - cbn [intervals map rev]. rewrite concat_app. cbn [concat]. rewrite app_nil_r.
    rewrite <- IH; [|exact W|exact B|rewrite skipn_add',skipn_length; cbn in L; lia].
    rewrite skipn_add'. rewrite <- drained_app.
    + now rewrite firstn_skipn.
    + rewrite firstn_skipn. now apply wf_skipn.
    + rewrite firstn_skipn. eapply Nat.le_trans; [apply mass_skipn|exact B].
Qed.
End Queue.
