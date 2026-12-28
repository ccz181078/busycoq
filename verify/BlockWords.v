(* Nonhalting of BB(6) machine 133770 and its relative.
   The second table is the first started in B, up to renaming.

   The word to the left of the head acts as a binary counter. A
   normal tick works before any 1, but an overflow ("hit") needs
   three consecutive 1s after 1010 (10)^i on the right. We have
   to prove that these cells are available whenever a hit occurs.

   The first two hits determine whether a frame closes or starts
   a fresh counter. The timetable bounds the new digits so that
   the same argument applies again. We induct on remaining TM
   steps, without assuming that any tick, hit or return occurs. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List Streams PeanoNat String Lia.
Import ListNotations.
Local Close Scope sym_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Set Default Goal Selector "!".
Local Unset Lia Cache.
Local Unset Nia Cache.

Module M133770.

Definition tm := Eval compute in
  (TM_from_str "1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA").

(* Fuel counts individual TM steps, not counter ticks. A link pulls
   safety back from the exit to the entrance, even if we reserve n
   steps at both ends. At zero fuel it relates any configurations. *)
Definition safe m c := exists d, multistep tm m c d.

Definition link m c k d :=
  k <= m /\ forall n, safe (k - n) d -> safe (m - n) c.

Definition family := side -> Q * tape.
Definition goes m (f : family) k (g : family) :=
  forall r, link m (f r) k (g r).

Lemma safe_down m k c : k <= m -> safe m c -> safe k c.
Proof.
  induction 1 as [|m H IH]; [exact (fun h => h)|].
  intros [d h]. apply IH. destruct (multistep_last _ _ _ _ h) as [e [He _]].
  now exists e.
Qed.

Lemma link_refl m c : link m c m c.
Proof. split; auto. Qed.

Lemma link_zero c d : link 0 c 0 d.
Proof. split; [lia|]. intros n _. exists c. constructor. Qed.

Lemma link_trans {m k j c d e} :
  link m c k d -> link k d j e -> link m c j e.
Proof. intros [a h] [b g]. split; [lia | intros n H; exact (h n (g n H))]. Qed.

Lemma link_progress {c d} m k :
  progress tm c d -> k <= m -> m <= S k -> link m c k d.
Proof.
  intros p a b. split; [exact a|]. intros n [e he].
  destruct (progress_multistep _ _ _ p) as [j hj].
  apply (safe_down (S j + (k - n))); [lia|].
  exists e. eapply multistep_trans; eassumption.
Qed.

Lemma link_keep {m c d} : progress tm c d -> link m c m d.
Proof. intros h. exact (link_progress m m h (le_n _) (le_S _ _ (le_n _))). Qed.

Lemma link_spend {m c d} : progress tm c d -> link m c (m - 1) d.
Proof. intros h. apply link_progress; [exact h|lia|lia]. Qed.

Lemma link_low {m k c d} j :
  link m c k d -> j <= m -> link j c (k - (m - j)) d.
Proof.
  intros [a h] b. split; [lia|]. intros n H.
  replace (j - n) with (m - (m - j + n)) by lia.
  apply h. now rewrite Nat.sub_add_distr.
Qed.

Lemma goes_trans {m k j f g h} :
  goes m f k g -> goes k g j h -> goes m f j h.
Proof. intros p q r. exact (link_trans (p r) (q r)). Qed.

Lemma goes_bound {m k f g} : goes m f k g -> k <= m.
Proof. intro h. exact (proj1 (h (const S0))). Qed.

(* Left words omit the 1 under A. The nearest cells come first.
   sep adds a block of length one. X0 and X1 add one binary digit. *)
Definition blank : side := const S0.
Definition sep (p : side) := S0 >> S1 >> p.
Definition X0 p := sep (sep p).
Definition X1 (p : side) := S1 >> S1 >> S1 >> S1 >> p.
Definition pop (r : side) := S1 >> S1 >> S1 >> S0 >> r.
Definition clock (r : side) := S1 >> S0 >> S1 >> S0 >> r.
Definition root := clock blank.
Definition x1n n := Nat.iter n X1.
Definition x0n n := Nat.iter n X0.
Definition pairs (a b : Sym) n := Nat.iter n (fun r : side => a >> b >> r).

Lemma x1n_one n p : x1n n (S1 >> p) = S1 >> x1n n p.
Proof. induction n; [reflexivity|]. unfold x1n in *. now rewrite !Nat.iter_succ, IHn. Qed.

Lemma x1n_rot n p : x1n (S n) p = x1n n (X1 p).
Proof. apply Nat.iter_succ_r. Qed.

Lemma x0n_rot n p : x0n (S n) p = x0n n (X0 p).
Proof. apply Nat.iter_succ_r. Qed.

Lemma pairs_rot a b n p :
  b >> pairs a b n p = pairs b a n (b >> p).
Proof.
  induction n; [reflexivity|].
  unfold pairs in *. now rewrite !Nat.iter_succ, IHn.
Qed.

Lemma pairs_end a b n p :
  pairs a b (S n) p = pairs a b n (a >> b >> p).
Proof. apply Nat.iter_succ_r. Qed.

Lemma pairs_add a b n k p :
  pairs a b (n + k) p = pairs a b n (pairs a b k p).
Proof. apply Nat.iter_add. Qed.

Lemma pairs_ones n p : pairs S1 S1 (2 * n) p = x1n n p.
Proof.
  induction n; [reflexivity|]. replace (2 * S n) with (S (S (2 * n))) by lia.
  unfold pairs, x1n in *. now rewrite !Nat.iter_succ, IHn.
Qed.

Definition atA (p r : side) : Q * tape := A ;; p {{S1}} r.
Definition atB (p r : side) : Q * tape := (S1 >> p) {{B}}> r.
Definition atC (p r : side) : Q * tape := (S1 >> p) {{C}}> r.

(* Three phases of a frame over v, with middle block length
   4b+1, 4b+2 or 4b+3. *)
Definition Fb b v := sep (x1n b (sep v)).
Definition Gb b v := sep (S1 >> x1n b (sep v)).
Definition Hb b v := sep (S1 >> S1 >> x1n b (sep v)).

(* Concrete machine laws. Use the framework evaluator only for the
   fixed pieces; the four walks below handle unbounded block sizes. *)
Ltac advance n :=
  apply (multistep_progress tm n); apply multistep_c_spec; reflexivity.

Definition scan (q : Q) (l r : side) : Q * tape := l {{q}}> r.

Lemma walkA n l r :
  evstep tm (atA (pairs S1 S1 n l) r) (atA l (pairs S1 S0 n r)).
Proof.
  revert r. induction n; intro r; [constructor|].
  rewrite (pairs_end S1 S0).
  eapply evstep_trans; [|exact (IHn (S1 >> S0 >> r))].
  apply progress_evstep. advance 1.
Qed.

Lemma walkB n l r :
  evstep tm (scan B l (pairs S1 S0 n r)) (scan B (pairs S1 S0 n l) r).
Proof.
  revert l. induction n; intro l; [constructor|].
  rewrite (pairs_end S1 S0 n l).
  eapply evstep_trans; [|exact (IHn (S1 >> S0 >> l))].
  apply progress_evstep. advance 1.
Qed.

Lemma walkF n l r :
  evstep tm (scan F (S1 >> l) (pairs S0 S1 n r))
            (scan F (pairs S1 S1 n (S1 >> l)) r).
Proof.
  revert l. induction n; intro l; [constructor|].
  rewrite (pairs_end S1 S1).
  eapply evstep_trans; [|exact (IHn (S1 >> S1 >> l))].
  apply progress_evstep. advance 3.
Qed.

Lemma walkD n l r :
  evstep tm (D ;; x1n n l {{S1}} r) (D ;; l {{S1}} x1n n r).
Proof.
  revert r. induction n; intro r; [constructor|].
  rewrite (x1n_rot n r).
  eapply evstep_trans; [|exact (IHn (X1 r))].
  apply progress_evstep. advance 3.
Qed.

Lemma descend_f b v r :
  progress tm (atA (Fb (S b) v) r) (atA v (clock (x1n b (pop r)))).
Proof.
  eapply progress_trans with (c':=D ;; x1n (S b) (sep v) {{S1}} S1 >> S0 >> r).
  - advance 1.
  - rewrite x1n_rot. eapply evstep_progress_trans; [apply walkD|].
    unfold pop. rewrite !x1n_one. advance 11.
Qed.

Lemma descend_g b v r :
  progress tm (atA (Gb b v) r) (atA v (clock (x1n b (S0 >> r)))).
Proof.
  eapply progress_trans with (c':=D ;; x1n b (S1 >> sep v) {{S1}} S1 >> S0 >> r).
  - rewrite x1n_one. advance 1.
  - eapply evstep_progress_trans; [apply walkD|]. rewrite x1n_one. advance 8.
Qed.

Lemma descend_h b v r :
  progress tm (atA (Hb b v) r) (atA v (clock (x1n b (S1 >> S0 >> r)))).
Proof.
  eapply progress_trans with (c':=D ;; x1n b (S1 >> S1 >> sep v) {{S1}} S1 >> S0 >> r).
  - rewrite !x1n_one. advance 1.
  - eapply evstep_progress_trans; [apply walkD|]. advance 9.
Qed.

Lemma step_tick v r : progress tm (atB v (clock r)) (atB (X0 v) r).
Proof. advance 3. Qed.

Lemma step_group p r : progress tm (atB (sep p) (X1 r)) (atA (sep (X1 p)) r).
Proof. advance 8. Qed.

Lemma pop_group p r : progress tm (atB (sep p) (pop r)) (atB (sep (X1 p)) r).
Proof. advance 9. Qed.

Lemma step_b0 p r : progress tm (atB p (S0 >> r)) (atC (S1 >> p) r).
Proof. advance 0. Qed.

Lemma step_c1 p r :
  progress tm (atC (S1 >> sep p) (S1 >> r)) (atB (sep (S1 >> p)) (S1 >> r)).
Proof. advance 5. Qed.

Lemma step_c0 p r : progress tm (atC (S1 >> sep p) (S0 >> r)) (atA (X1 p) r).
Proof. advance 5. Qed.

Lemma step_b10 p r : progress tm (atB p (S1 >> S0 >> r)) (atB (sep p) r).
Proof. advance 1. Qed.

Lemma step_d0 v r : progress tm (atA (X0 v) r) (atB (X1 v) r).
Proof. advance 6. Qed.

Lemma step_d1 v r : progress tm (atA (X1 v) r) (atA v (clock r)).
Proof. advance 3. Qed.

(* On a blank suffix the same group can be read indefinitely. *)
Lemma step_root p : progress tm (atB (sep p) root) (atA (sep (X1 p)) root).
Proof.
  apply (multistep_progress tm 36). apply multistep_c_spec.
  vm_compute. repeat rewrite <- const_unfold. reflexivity.
Qed.

Lemma step_small r :
  progress tm (atA (sep blank) (S1 >> r)) (atB (S1 >> S1 >> S1 >> blank) (S1 >> r)).
Proof. advance 6. Qed.

Lemma step_four r :
  progress tm (atA (S1 >> S1 >> S1 >> blank) (S1 >> r)) (atB (X0 blank) (S1 >> r)).
Proof. advance 8. Qed.

(* Overflow consumes three 1s after the clock and i more pairs. *)
Lemma hit_back n j l l' r :
  j <= S n ->
  (forall x, progress tm (atA l x) (scan B l' (S1 >> S0 >> x))) ->
  progress tm (atA (pairs S1 S1 n l) r)
    (scan B (pairs S1 S0 j l') (pairs S1 S0 (S n - j) r)).
Proof.
  intros a h. eapply evstep_progress_trans; [apply walkA|].
  eapply progress_evstep_trans; [apply h|].
  pose proof (walkB j l' (pairs S1 S0 (S n - j) r)) as w.
  rewrite <- pairs_add in w. replace (j + (S n - j)) with (S n) in w by lia.
  exact w.
Qed.

Lemma hit_mid n l r :
  progress tm (scan F (S1 >> S1 >> l) (pairs S0 S1 n (S0 >> S1 >> S1 >> S1 >> r)))
    (atA (pairs S1 S1 (S (S n)) (S1 >> l)) r).
Proof.
  eapply evstep_progress_trans; [apply walkF|].
  rewrite <- pairs_rot. advance 4.
Qed.

Lemma hit_open n r :
  progress tm (atA blank (pairs S1 S0 n r))
    (scan F (S1 >> S1 >> blank) (pairs S0 S1 n (S0 >> r))).
Proof. rewrite <- pairs_rot. advance 3. Qed.

Definition hit_in i (r : side) := clock (pairs S1 S0 i (S1 >> S1 >> S1 >> r)).
Definition hit_out i (r : side) := clock (pairs S1 S0 i r).

Lemma hit_one k i r :
  progress tm (atA (pairs S1 S1 k blank) (hit_in i r))
    (atB (pairs S0 S1 (S (S (S k))) blank) (hit_out i r)).
Proof.
  pose proof (walkA k blank (pairs S1 S0 (S (S i)) (S1 >> S1 >> S1 >> r))) as h.
  rewrite <- pairs_add in h.
  eapply evstep_progress_trans; [exact h|].
  eapply progress_trans; [apply hit_open|].
  eapply progress_trans; [apply hit_mid|].
  pose proof (hit_back (S (S (k + S (S i)))) (S (S (S k))) (S1 >> blank)
    (S1 >> blank) r ltac:(lia) ltac:(intro x; advance 2)) as b.
  replace (S (S (S (k + S (S i)))) - S (S (S k))) with (S (S i)) in b by lia.
  rewrite <- (pairs_rot S0 S1) in b. exact b.
Qed.

Lemma hit_two k i r :
  progress tm (atA (Gb 0 (pairs S1 S1 k blank)) (hit_in i r))
    (atB (X0 (pairs S1 S1 (S (S (S k))) blank)) (hit_out i r)).
Proof.
  pose proof (walkA k blank (pairs S1 S0 2 (S0 >> hit_in i r))) as h.
  rewrite <- pairs_add in h.
  eapply progress_trans; [|eapply evstep_progress_trans; [exact h|]].
  - advance 10.
  - eapply progress_trans; [apply hit_open|].
    eapply evstep_progress_trans; [apply walkF|].
    eapply progress_trans with
      (c':=scan F (S1 >> S1 >> S0 >> pairs S1 S1 (S (S (S k))) blank)
        (pairs S0 S1 (S i) (S0 >> S1 >> S1 >> S1 >> r))).
    + replace (k + 2) with (S (S k)) by lia.
      rewrite <- (pairs_rot S1 S0), (pairs_end S1 S1 (S (S k)) blank).
      advance 2.
    + eapply progress_trans; [apply hit_mid|].
      exact (hit_back (S (S (S i))) 2 (S1 >> S0 >> pairs S1 S1 (S (S (S k))) blank)
        (S1 >> pairs S1 S1 (S (S (S k))) blank) r ltac:(lia) ltac:(intro x; advance 2)).
Qed.

(* A tick works in front of any 1; a hit needs the longer context
   above. In either case the fuel drops unless it is already zero. *)
Definition tick p m p' k :=
  k <= m - 1 /\ forall r, link m (atA p (S1 >> r)) k (atB p' (S1 >> r)).
Definition hit p m p' k :=
  k <= m - 1 /\ forall i r, link m (atA p (hit_in i r)) k (atB p' (hit_out i r)).

Definition normal (v : nat -> side) (mu : nat -> nat) t :=
  tick (v t) (mu t) (v (S t)) (mu (S t)).
Definition overflow (v : nat -> side) (mu : nat -> nat) t :=
  hit (v t) (mu t) (v (S t)) (mu (S t)).
Definition plain v mu t u :=
  forall j, t <= j -> j < u -> normal v mu j.
Definition single v mu t u h :=
  overflow v mu h /\ forall j, t <= j -> j < u -> j <> h -> normal v mu j.

Lemma pow_pos i : 0 < 2 ^ i.
Proof. pose proof (Nat.pow_nonzero 2 i ltac:(lia)). lia. Qed.

Lemma pow_le i j : i <= j -> 2 ^ i <= 2 ^ j.
Proof. apply Nat.pow_le_mono_r. lia. Qed.

Local Ltac chain h := refine (link_trans h _).
Local Ltac via h := refine (link_trans (link_keep h) _).

Section Frames.
Variables (v : nat -> side) (mu : nat -> nat).

Lemma enter t c r :
  normal v mu t -> progress tm c (atA (v t) (clock r)) ->
  link (mu t) c (mu (S t)) (atB (X0 (v (S t))) r).
Proof.
  intros [_ h] d. via d. chain (h (S0 >> S1 >> S0 >> r)).
  exact (link_keep (step_tick _ _)).
Qed.

Lemma enter_hit t c r :
  overflow v mu t -> progress tm c (atA (v t) (hit_in 0 r)) ->
  link (mu t) c (mu (S t)) (atB (X0 (v (S t))) r).
Proof.
  intros [_ h] d. via d. chain (h 0 r). exact (link_keep (step_tick _ _)).
Qed.

Lemma enter_f t b : normal v mu t -> forall r,
  link (mu t) (atA (Fb (S b) (v t)) r)
       (mu (S t)) (atB (X0 (v (S t))) (x1n b (pop r))).
Proof. intros h r. apply enter; [exact h|apply descend_f]. Qed.

Lemma enter_f_hit t b : overflow v mu t -> forall r,
  link (mu t) (atA (Fb (S b) (v t)) r)
       (mu (S t)) (atB (X0 (v (S t))) (x1n b (S0 >> r))).
Proof.
  intros h r. apply enter_hit; [exact h|].
  pose proof (descend_f b (v t) r) as d. unfold pop in d.
  rewrite !x1n_one in d. exact d.
Qed.

Lemma enter_g t b : normal v mu t -> forall r,
  link (mu t) (atA (Gb b (v t)) r)
       (mu (S t)) (atB (X0 (v (S t))) (x1n b (S0 >> r))).
Proof. intros h r. apply enter; [exact h|apply descend_g]. Qed.

(* Crossing i groups without a hit takes 2^i - 1 ticks of v.
   The last group opens a frame whose interior has the same size
   as the prefix. *)
Lemma run_plain i t u :
  S u = t + 2 ^ i -> plain v mu t u -> forall r,
  link (mu t) (atB (X0 (v t)) (x1n i r)) (mu u) (atB (Fb i (v u)) r).
Proof.
  revert t u. induction i as [|i IH]; intros t u hu H r.
  - cbn in hu. replace u with t by lia. apply link_refl.
  - rewrite Nat.pow_succ_r' in hu. pose proof (pow_pos i).
    set (j := t + 2 ^ i - 1).
    rewrite x1n_rot.
    chain (IH t j ltac:(lia) ltac:(intros a b c; apply H; lia) (X1 r)).
    via (step_group (x1n i (sep (v j))) r).
    chain (enter_f j i (H j ltac:(lia) ltac:(lia)) r).
    chain (IH (S j) u ltac:(lia) ltac:(intros a b c; apply H; lia) (pop r)).
    exact (link_keep (pop_group _ _)).
Qed.

Lemma frame_f b t u :
  u = t + 2 ^ b -> plain v mu t u -> forall r,
  link (mu t) (atA (Fb (S b) (v t)) r) (mu u) (atB (Fb (S b) (v u)) r).
Proof.
  intros hu H r. pose proof (pow_pos b).
  chain (enter_f t b (H t (le_n _) ltac:(lia)) r).
  chain (run_plain b (S t) u ltac:(lia) ltac:(intros j a c; apply H; lia) (pop r)).
  exact (link_keep (pop_group _ _)).
Qed.

Lemma frame_g b t u :
  u = t + 2 ^ b -> plain v mu t u -> forall r,
  link (mu t) (atA (Gb b (v t)) r) (mu u) (atC (S1 >> Fb b (v u)) r).
Proof.
  intros hu H r. pose proof (pow_pos b).
  chain (enter_g t b (H t (le_n _) ltac:(lia)) r).
  chain (run_plain b (S t) u ltac:(lia) ltac:(intros j a c; apply H; lia) (S0 >> r)).
  exact (link_keep (step_b0 _ _)).
Qed.

Lemma frame_h b t u :
  u = t + 2 ^ b -> plain v mu t u -> forall r,
  link (mu t) (atA (Hb b (v t)) r) (mu u) (atB (sep (Fb b (v u))) r).
Proof.
  intros hu H r. pose proof (pow_pos b).
  chain (enter t _ _ (H t (le_n _) ltac:(lia)) (descend_h b (v t) r)).
  chain (run_plain b (S t) u ltac:(lia) ltac:(intros j a c; apply H; lia)
    (S1 >> S0 >> r)).
  exact (link_keep (step_b10 _ _)).
Qed.

Lemma frame_f_first b t u :
  u = t + 2 ^ b -> single v mu t u t -> forall r,
  link (mu t) (atA (Fb (S b) (v t)) r) (mu u) (atC (S1 >> Fb b (v u)) r).
Proof.
  intros hu [hit0 H] r. chain (enter_f_hit t b hit0 r).
  chain (run_plain b (S t) u ltac:(lia) ltac:(intros j a c; apply H; lia) (S0 >> r)).
  exact (link_keep (step_b0 _ _)).
Qed.

Lemma frame_g_first b t u :
  u = t + 2 ^ b -> single v mu t u t -> forall r,
  link (mu t) (atA (Gb (S b) (v t)) r) (mu u) (atB (sep (Fb b (v u))) r).
Proof.
  intros hu [hit0 H] r.
  pose proof (descend_g (S b) (v t) r) as d.
  rewrite x1n_rot in d. unfold X1 in d. rewrite !x1n_one in d.
  chain (enter_hit t _ (x1n b (S1 >> S0 >> r)) hit0 ltac:(rewrite x1n_one; exact d)).
  chain (run_plain b (S t) u ltac:(lia) ltac:(intros j a c; apply H; lia)
    (S1 >> S0 >> r)).
  exact (link_keep (step_b10 _ _)).
Qed.

End Frames.

Section OneHit.
Variables (v : nat -> side) (mu : nat -> nat).

(* A single hit among i+1 steps. Compare its age with the start
   of the last frame: before it, at it, or in its interior. *)
Lemma run_one i t u h :
  S u = t + 2 ^ S i -> t <= h -> h < u -> single v mu t u h -> forall r,
  link (mu t) (atB (X0 (v t)) (x1n (S i) (S1 >> r)))
       (mu u) (atB (Gb i (v u)) (S1 >> r)).
Proof.
  revert t u h. induction i as [|i IH]; intros t u h hu a b [hit0 H] r.
  - cbn in hu. replace h with t in * by lia.
    via (step_group (sep (v t)) (S1 >> r)).
    chain (frame_f_first v mu 0 t u ltac:(cbn; lia) (conj hit0 H) (S1 >> r)).
    exact (link_keep (step_c1 _ _)).
  - rewrite Nat.pow_succ_r' in hu. pose proof (pow_pos (S i)).
    set (j := t + 2 ^ S i - 1).
    rewrite x1n_rot. destruct (Nat.lt_trichotomy h j) as [lt|[eq|gt]].
    + chain (IH t j h ltac:(lia) a lt
        ltac:(split; [exact hit0|intros; apply H; lia]) (X1 r)).
      via (step_group (S1 >> x1n i (sep (v j))) (S1 >> r)).
      chain (frame_g v mu (S i) j u ltac:(lia) ltac:(intros x ax bx; apply H; lia) (S1 >> r)).
      exact (link_keep (step_c1 _ _)).
    + subst h.
      chain (run_plain v mu (S i) t j ltac:(lia) ltac:(intros x ax bx; apply H; lia)
        (X1 (S1 >> r))).
      via (step_group (x1n (S i) (sep (v j))) (S1 >> r)).
      chain (frame_f_first v mu (S i) j u ltac:(lia)
        ltac:(split; [exact hit0|intros; apply H; lia]) (S1 >> r)).
      exact (link_keep (step_c1 _ _)).
    + chain (run_plain v mu (S i) t j ltac:(lia) ltac:(intros x ax bx; apply H; lia)
        (X1 (S1 >> r))).
      via (step_group (x1n (S i) (sep (v j))) (S1 >> r)).
      chain (enter_f v mu j (S i) ltac:(apply H; lia) (S1 >> r)).
      chain (IH (S j) u h ltac:(lia) gt b
        ltac:(split; [exact hit0|intros; apply H; lia]) (S1 >> S1 >> S0 >> S1 >> r)).
      exact (link_keep (pop_group _ _)).
Qed.

Lemma frame_f_one b t u h :
  u = t + 2 ^ S b -> t < h -> h < u -> single v mu t u h -> forall r,
  link (mu t) (atA (Fb (S (S b)) (v t)) r) (mu u) (atB (Gb (S b) (v u)) r).
Proof.
  intros hu a c [hit0 H] r.
  chain (enter_f v mu t (S b) ltac:(apply H; lia) r).
  chain (run_one b (S t) u h ltac:(lia) a c
    ltac:(split; [exact hit0|intros; apply H; lia]) (S1 >> S1 >> S0 >> r)).
  exact (link_keep (pop_group _ _)).
Qed.

(* An f-frame starting with a hit and a g-frame starting with a
   normal tick have identical interiors. A hit in the first half
   calls a new word. A later one leaves the frame in phase h. *)
Definition entered b t w := forall r,
  link (mu t) (atA w r)
    (mu (S t)) (atB (X0 (v (S t))) (x1n (S b) (S0 >> r))).

Lemma frame_call b t u h w :
  entered b t w -> u = t + 2 ^ S b -> t < h -> h <= t + 2 ^ b ->
  single v mu (S t) u h -> forall r,
  link (mu t) (atA w r) (mu u) (atA (x1n (S b) (sep (v u))) r).
Proof.
  intros g hu a c [hit0 H] r. rewrite Nat.pow_succ_r' in hu.
  pose proof (pow_pos b). set (j := t + 2 ^ b).
  specialize (g r). rewrite x1n_rot in g. chain g.
  destruct (Nat.eq_dec h j) as [eq|ne].
  - subst h. chain (run_plain v mu b (S t) j ltac:(lia)
      ltac:(intros x ax bx; apply H; lia) (X1 (S0 >> r))).
    via (step_group (x1n b (sep (v j))) (S0 >> r)).
    chain (frame_f_first v mu b j u ltac:(lia)
      ltac:(split; [exact hit0|intros; apply H; lia]) (S0 >> r)).
    exact (link_keep (step_c0 _ _)).
  - destruct b as [|b]; [cbn in c, j; lia|].
    chain (run_one b (S t) j h ltac:(lia) a ltac:(lia)
      ltac:(split; [exact hit0|intros; apply H; lia]) (S1 >> S1 >> S1 >> S0 >> r)).
    via (step_group (S1 >> x1n b (sep (v j))) (S0 >> r)).
    chain (frame_g v mu (S b) j u ltac:(lia) ltac:(intros x ax bx; apply H; lia) (S0 >> r)).
    exact (link_keep (step_c0 _ _)).
Qed.

Lemma frame_late b t u h w :
  entered b t w -> u = t + 2 ^ S b -> t + 2 ^ b < h -> h < u ->
  single v mu (S t) u h -> forall r,
  link (mu t) (atA w (S1 >> r)) (mu u) (atB (Hb b (v u)) (S1 >> r)).
Proof.
  intros g hu a c [hit0 H] r. rewrite Nat.pow_succ_r' in hu.
  destruct b as [|b]; [cbn in hu, a; lia|].
  pose proof (pow_pos (S b)). set (j := t + 2 ^ S b).
  specialize (g (S1 >> r)). rewrite x1n_rot in g. chain g.
  chain (run_plain v mu (S b) (S t) j ltac:(lia)
    ltac:(intros x ax bx; apply H; lia) (X1 (S0 >> S1 >> r))).
  via (step_group (x1n (S b) (sep (v j))) (S0 >> S1 >> r)).
  chain (frame_f_one b j u h ltac:(lia) a c
    ltac:(split; [exact hit0|intros; apply H; lia]) (S0 >> S1 >> r)).
  via (step_b0 (Gb (S b) (v u)) (S1 >> r)).
  exact (link_keep (step_c1 _ _)).
Qed.

End OneHit.

(* A context is a list of steps (1111) and pops (1110). *)
Fixpoint ctx (gs : list bool) r :=
  match gs with
  | [] => r
  | true :: xs => X1 (ctx xs r)
  | false :: xs => pop (ctx xs r)
  end.

Lemma ctx_app gs xs r : ctx (gs ++ xs) r = ctx gs (ctx xs r).
Proof. induction gs as [|[] gs IH]; cbn [app ctx]; congruence. Qed.

Lemma ctx_head gs r : S1 >> tl (ctx gs (S1 >> r)) = ctx gs (S1 >> r).
Proof. destruct gs as [|[] gs]; reflexivity. Qed.

Section TwoHits.
Variables (v : nat -> side) (mu : nat -> nat).

(* A new base is born after the second hit, either by a push or
   by a call. Of n groups, e+2 have been used and gs remain. *)
Definition born m f n lo hi :=
  exists e gs j, e + 2 + List.length gs = n /\ lo < j /\ j <= hi /\
    (goes m f (mu j) (fun r => atB (X0 (x1n e (sep (v j)))) (ctx gs (S1 >> r))) \/
     goes m f (mu j) (fun r => atA (x1n (S e) (sep (v j))) (ctx gs (S1 >> r)))).

Lemma born_extend m f k g n lo hi u x :
  born k g n lo hi -> hi <= u ->
  goes m f k (fun r => g (tl (ctx [x] (S1 >> r)))) ->
  born m f (S n) lo u.
Proof.
  intros (e & gs & j & a & b & c & h) d p.
  exists e, (gs ++ [x]), j. rewrite length_app. cbn [List.length].
  split; [lia|]. split; [exact b|]. split; [lia|].
  destruct h as [h|h]; [left|right]; intro r; rewrite ctx_app;
    chain (p r); specialize (h (tl (ctx [x] (S1 >> r))));
    cbv beta in h; rewrite ctx_head in h; exact h.
Qed.

Definition delay t i := fun r => atB (X0 (v t)) (x1n i (S1 >> r)).

(* If both hits occur, either we are late in the last frame and
   finish in phase h, or the remaining groups belong to a new base. *)
Definition two_result i t u k :=
  (exists b, i = S (S b) /\ t + 2 ^ S b <= k /\
    goes (mu t) (delay t i) (mu u) (fun r => atB (Hb b (v u)) (S1 >> r))) \/
  born (mu t) (delay t i) i k u.

(* The last frame has already seen the first hit. Its interior
   is the same whether it started in phase g or hit on entry. *)
Lemma finish_two i t u k j w :
  j = t + 2 ^ S i - 1 -> u = j + 2 ^ S i -> j < k -> k < u ->
  goes (mu t) (delay t (S (S i))) (mu j) (fun r => atA w (S1 >> r)) ->
  entered v mu i j w -> single v mu (S j) u k -> two_result (S (S i)) t u k.
Proof.
  intros hj hu a c g p q. destruct (Nat.le_gt_cases k (j + 2 ^ i)) as [le|gt].
  - right. exists i, (@nil bool), u. cbn [List.length].
    split; [lia|]. split; [lia|]. split; [lia|]. right.
    intro r. chain (g r). exact (frame_call v mu i j u k w p hu a le q (S1 >> r)).
  - left. exists i. split; [reflexivity|]. split; [lia|].
    intro r. chain (g r). exact (frame_late v mu i j u k w p hu gt c q r).
Qed.

Lemma run_two i t u h k :
  S u = t + 2 ^ i -> t <= h -> h < k -> k < u ->
  overflow v mu h -> overflow v mu k ->
  (forall j, t <= j -> j < u -> j <> h -> j <> k -> normal v mu j) ->
  two_result i t u k.
Proof.
  revert t u h k. induction i as [|i IH]; intros t u h k hu a b c H1 H2 H.
  - cbn in hu. lia.
  - rewrite Nat.pow_succ_r' in hu. pose proof (pow_pos i).
    set (j := t + 2 ^ i - 1).
    destruct (Nat.lt_ge_cases k j) as [early|last].
    + (* Both hits precede the last step. *)
      destruct (IH t j h k ltac:(lia) a b early H1 H2
        ltac:(intros; apply H; lia)) as [(d & eq & _ & g)|g].
      * subst i. right. exists (S d), (@nil bool), (j + 2 ^ S d).
        pose proof (Nat.pow_succ_r' 2 (S d)). cbn [List.length].
        split; [lia|]. split; [lia|]. split; [lia|]. left. intro r.
        unfold delay. rewrite x1n_rot. chain (g (X1 r)).
        via (step_group (S1 >> S1 >> x1n d (sep (v j))) (S1 >> r)).
        exact (frame_h v mu (S d) j _ eq_refl
          ltac:(intros z az bz; apply H; lia) (S1 >> r)).
      * right. eapply (born_extend _ _ _ _ _ _ _ _ true); [exact g|lia|].
        intro r. unfold delay. rewrite x1n_rot. apply link_refl.
    + destruct i as [|i]; [cbn in hu, j, last; lia|].
      pose proof (Nat.pow_succ_r' 2 i). pose proof (pow_pos i).
      destruct (Nat.lt_ge_cases h j) as [first|both].
      * (* Exactly one hit precedes the last step. *)
        assert (g : goes (mu t) (delay t (S (S i))) (mu j)
          (fun r => atA (Gb (S i) (v j)) (S1 >> r))).
        { intro r. unfold delay. rewrite x1n_rot.
          chain (run_one v mu i t j h ltac:(lia) a first
            ltac:(split; [exact H1|intros; apply H; lia]) (X1 r)).
          exact (link_keep (step_group _ _)). }
        destruct (Nat.eq_dec k j) as [eq|ne].
        -- subst k. right. exists i, (@nil bool), (j + 2 ^ i). cbn [List.length].
           split; [lia|]. split; [lia|]. split; [lia|]. left.
           intro r. chain (g r).
           exact (frame_g_first v mu i j _ eq_refl
             ltac:(split; [exact H2|intros; apply H; lia]) (S1 >> r)).
        -- eapply (finish_two i t u k j _ eq_refl ltac:(lia) ltac:(lia) c g).
           ++ exact (enter_g v mu j (S i) ltac:(apply H; lia)).
           ++ split; [exact H2|intros; apply H; lia].
      * (* Both hits are in the last step. *)
        assert (g : goes (mu t) (delay t (S (S i))) (mu j)
          (fun r => atA (Fb (S (S i)) (v j)) (S1 >> r))).
        { intro r. unfold delay. rewrite x1n_rot.
          chain (run_plain v mu (S i) t j ltac:(lia)
            ltac:(intros z az bz; apply H; lia) (X1 (S1 >> r))).
          exact (link_keep (step_group _ _)). }
        destruct (Nat.eq_dec h j) as [eq|ne].
        -- subst h. eapply (finish_two i t u k j _ eq_refl ltac:(lia) b c g).
           ++ exact (enter_f_hit v mu j (S i) H1).
           ++ split; [exact H2|intros; apply H; lia].
        -- assert (p : goes (mu t) (delay t (S (S i))) (mu (S j))
             (fun r => delay (S j) (S i) (S1 >> S1 >> S0 >> S1 >> r))).
           { intro r. chain (g r). apply enter_f. apply H; lia. }
           destruct (IH (S j) u h k ltac:(lia) ltac:(lia) b c H1 H2
             ltac:(intros; apply H; lia)) as [(d & eq' & bound & q)|q].
           ++ injection eq' as eq. subst i.
              left. exists (S d). split; [reflexivity|]. split; [lia|].
              intro r. chain (p r). chain (q (S1 >> S1 >> S0 >> S1 >> r)).
              exact (link_keep (pop_group _ _)).
           ++ right. eapply (born_extend _ _ _ _ _ _ _ _ false); [exact q|lia|exact p].
Qed.

Lemma frame_two b t u h k :
  u = t + 2 ^ b -> t < h -> h < k -> k < u ->
  overflow v mu h -> overflow v mu k ->
  (forall j, t <= j -> j < u -> j <> h -> j <> k -> normal v mu j) ->
  let f := fun r => atA (Fb (S b) (v t)) (S1 >> r) in
  (exists d, b = S d /\ t + 2 ^ d <= k /\
    goes (mu t) f (mu u) (fun r => atB (Hb d (v u)) (S1 >> r))) \/
  born (mu t) f (S b) k u.
Proof.
  intros hu a e c H1 H2 H f.
  assert (p : goes (mu t) f (mu (S t))
    (fun r => delay (S t) b (S1 >> S1 >> S0 >> S1 >> r))).
  { intro r. exact (enter_f v mu t b ltac:(apply H; lia) (S1 >> r)). }
  destruct (run_two b (S t) u h k ltac:(lia) a e c H1 H2
    ltac:(intros; apply H; lia)) as [(d & eq & bound & q)|q].
  - subst b. left. exists (S d). split; [reflexivity|]. split; [lia|].
    intro r. chain (p r). chain (q (S1 >> S1 >> S0 >> S1 >> r)).
    exact (link_keep (pop_group _ _)).
  - right. eapply (born_extend _ _ _ _ _ _ _ _ false); [exact q|lia|exact p].
Qed.

End TwoHits.

(* Binary digits. Adding a digit doubles the distance between
   ticks of the underlying word. A carry also propagates a hit. *)
Lemma tick_zero p m : tick (X0 p) m (X1 p) (m - 1).
Proof. split; [lia|]. intro r. apply link_spend, step_d0. Qed.

Lemma tick_one {p m q k} : tick p m q k -> tick (X1 p) m (X0 q) k.
Proof.
  intros [a h]. split; [exact a|]. intro r. via (step_d1 p (S1 >> r)).
  chain (h (S0 >> S1 >> S0 >> S1 >> r)). apply link_keep, step_tick.
Qed.

Lemma hit_one_digit {p m q k} : hit p m q k -> hit (X1 p) m (X0 q) k.
Proof.
  intros [a h]. split; [exact a|]. intros i r. via (step_d1 p (hit_in i r)).
  chain (h (S (S i)) r). exact (link_keep (step_tick q (hit_out i r))).
Qed.

Lemma tick_digits {p m q k} d : tick p m q k -> tick (x1n d p) m (x0n d q) k.
Proof. intro h. induction d; [exact h|exact (tick_one IHd)]. Qed.

Lemma hit_digits {p m q k} d : hit p m q k -> hit (x1n d p) m (x0n d q) k.
Proof. intro h. induction d; [exact h|exact (hit_one_digit IHd)]. Qed.

Definition free (p : nat -> side) n :=
  forall t, t < n -> forall m, tick (p t) m (p (S t)) (m - 1).

Definition digit (p : nat -> side) j :=
  if Nat.eqb (j mod 2) 0 then X0 (p (j / 2)) else X1 (p (j / 2)).
Definition digits k := Nat.iter k digit.
Definition dig k j p := digits k (fun _ => p) j.

Lemma div_two t : t = 2 * (t / 2) + t mod 2 /\ t mod 2 < 2.
Proof. split; [apply Nat.div_mod|apply Nat.mod_upper_bound]; lia. Qed.

Lemma digit_even p j : digit p (2 * j) = X0 (p j).
Proof.
  pose proof (div_two (2 * j)) as [a b]. unfold digit. replace (2 * j mod 2) with 0 by lia.
  now replace (2 * j / 2) with j by lia.
Qed.

Lemma digit_odd p j : digit p (S (2 * j)) = X1 (p j).
Proof.
  pose proof (div_two (S (2 * j))) as [a b]. unfold digit. replace (S (2 * j) mod 2) with 1 by lia.
  now replace (S (2 * j) / 2) with j by lia.
Qed.

Lemma parity t : exists j, t = 2 * j \/ t = S (2 * j).
Proof. exists (t / 2). destruct (div_two t). lia. Qed.

Lemma free_digit p n : free p n -> free (digit p) (S (2 * n)).
Proof.
  intros H t ht m. destruct (parity t) as [j [-> | ->]].
  - rewrite digit_even, digit_odd. apply tick_zero.
  - rewrite digit_odd. replace (S (S (2 * j))) with (2 * S j) by lia.
    rewrite digit_even. apply tick_one, H. lia.
Qed.

Lemma last_tick k n :
  2 ^ S k * S n - 1 = S (2 * (2 ^ k * S n - 1)).
Proof.
  rewrite Nat.pow_succ_r', <- Nat.mul_assoc.
  pose proof (Nat.mul_pos_pos _ _ (pow_pos k) (Nat.lt_0_succ n)). lia.
Qed.

Lemma free_digits p n k : free p n -> free (digits k p) (2 ^ k * S n - 1).
Proof.
  intro H. induction k as [|k IH].
  - replace (2 ^ 0 * S n - 1) with n by (cbn; lia). exact H.
  - rewrite last_tick. exact (free_digit _ _ IH).
Qed.

Lemma digits_low p k j : digits k p (2 ^ k * j) = x0n k (p j).
Proof.
  induction k as [|k IH].
  - rewrite Nat.mul_1_l. reflexivity.
  - rewrite Nat.pow_succ_r', <- Nat.mul_assoc.
    change (digit (digits k p) (2 * (2 ^ k * j)) = X0 (x0n k (p j))).
    now rewrite digit_even, IH.
Qed.

Lemma digits_high p k j : digits k p (2 ^ k * S j - 1) = x1n k (p j).
Proof.
  induction k as [|k IH].
  - replace (2 ^ 0 * S j - 1) with j by (cbn; lia). reflexivity.
  - rewrite last_tick.
    change (digit (digits k p) (S (2 * (2 ^ k * S j - 1))) = X1 (x1n k (p j))).
    now rewrite digit_odd, IH.
Qed.

Lemma dig_zero k p : dig k 0 p = x0n k p.
Proof. pose proof (digits_low (fun _ => p) k 0) as H. now rewrite Nat.mul_0_r in H. Qed.

Lemma dig_full k p : dig k (2 ^ k - 1) p = x1n k p.
Proof. pose proof (digits_high (fun _ => p) k 0) as H. now rewrite Nat.mul_1_r in H. Qed.

Lemma dig_even k j p : dig (S k) (2 * j) p = X0 (dig k j p).
Proof. apply digit_even. Qed.

Lemma dig_odd k j p : dig (S k) (S (2 * j)) p = X1 (dig k j p).
Proof. apply digit_odd. Qed.

Lemma free_dig k p : free (fun j => dig k j p) (2 ^ k - 1).
Proof.
  assert (h : free (fun _ => p) 0) by (intros t ht; lia).
  pose proof (free_digits _ _ k h) as H. now rewrite Nat.mul_1_r in H.
Qed.

(* The four small words (1,1), (4), (1,1,1), (5). *)
Definition small t :=
  match t with
  | 0 => sep blank
  | 1 => S1 >> S1 >> S1 >> blank
  | 2 => X0 blank
  | _ => X1 blank
  end.

Lemma free_small : free small 3.
Proof.
  intros [|[|[|t]]] ht m.
  - split; [lia|]. intro r. apply link_spend, step_small.
  - split; [lia|]. intro r. apply link_spend, step_four.
  - apply tick_zero.
  - lia.
Qed.

(* Overflow has one of two shapes: one block of 4a+1 ones, or
   blocks of (4k+1 or 4k+3), 2 and 4d+1 ones. *)
Inductive form := One (a : nat) | Two (b : bool) (k d : nat).

Definition base (r : bool) := if r then sep blank else blank.
Definition block (b : bool) k :=
  if b then S1 >> S1 >> x1n k blank else x1n k blank.
Definition next_size (b : bool) k := if b then S (S k) else S k.

Definition word f :=
  match f with
  | One a => x1n a blank
  | Two b k d => x1n d (Gb 0 (block b k))
  end.

Lemma pairs_sep n p : pairs S0 S1 (2 * n) p = x0n n p.
Proof.
  induction n; [reflexivity|]. replace (2 * S n) with (S (S (2 * n))) by lia.
  unfold pairs, x0n in *. now rewrite !Nat.iter_succ, IHn.
Qed.

Lemma hit_block b k m :
  hit (block b k) m (x0n (next_size b k) (base (negb b))) (m - 1).
Proof.
  split; [lia|]. intros i r. apply link_spend.
  destruct b.
  - pose proof (hit_one (S (2 * k)) i r) as h.
    replace (S (S (S (S (2 * k))))) with (2 * S (S k)) in h by lia.
    rewrite pairs_sep in h. unfold block. rewrite <- pairs_ones. exact h.
  - pose proof (hit_one (2 * k) i r) as h.
    rewrite pairs_ones, pairs_end in h.
    replace (S (S (2 * k))) with (2 * S k) in h by lia.
    rewrite pairs_sep in h. exact h.
Qed.

Lemma hit_pair b k d m :
  hit (word (Two b k d)) m
    (x0n (S d) (block (negb b) (next_size b k))) (m - 1).
Proof.
  rewrite x0n_rot. apply hit_digits. split; [lia|]. intros i r. apply link_spend.
  destruct b.
  - pose proof (hit_two (S (2 * k)) i r) as h.
    replace (S (S (S (S (2 * k))))) with (2 * S (S k)) in h by lia.
    rewrite pairs_ones in h.
    change (progress tm (atA (Gb 0 (S1 >> S1 >> x1n k blank)) (hit_in i r))
      (atB (X0 (x1n (S (S k)) blank)) (hit_out i r))).
    rewrite <- (pairs_ones k blank). exact h.
  - pose proof (hit_two (2 * k) i r) as h.
    replace (S (S (S (2 * k)))) with (S (2 * S k)) in h by lia.
    rewrite pairs_ones in h. unfold block. cbn [negb next_size].
    rewrite <- (pairs_ones (S k) blank). exact h.
Qed.

(* Finite paths of ordinary ticks. As only the implication of safety
   is needed, at fuel zero any nonempty path is available. *)
Fixpoint path n m x y : Prop :=
  match n with
  | 0 => x = y
  | S j => exists z k, tick x m z k /\ path j k z y
  end.

Lemma path_low n m k x y : path n m x y -> k <= m -> path n k x y.
Proof.
  revert m k x. induction n as [|n IH]; intros m k x H le; [exact H|].
  destruct H as (z & j & [a p] & q).
  exists z, (j - (m - k)). split.
  - split; [lia|]. intro r. exact (link_low k (p r) le).
  - eapply IH; [exact q|lia].
Qed.

Lemma path_one n m x y : path n m x y -> path (2 * n) m (X1 x) (X1 y).
Proof.
  revert m x. induction n as [|n IH]; intros m x h.
  - cbn [path] in h. subst x. reflexivity.
  - destruct h as (z & k & p & q).
    replace (2 * S n) with (S (S (2 * n))) by lia.
    exists (X0 z), k. split; [exact (tick_one p)|].
    exists (X1 z), (k - 1). split; [apply tick_zero|].
    apply IH. eapply path_low; [exact q|lia].
Qed.

Lemma path_zero n m x y : path n m x y -> path (S (2 * n)) m (X0 x) (X1 y).
Proof.
  intro h. exists (X1 x), (m - 1). split; [apply tick_zero|].
  apply path_one. eapply path_low; [exact h|lia].
Qed.

Lemma path_empty n x y : path (S n) 0 x y.
Proof.
  revert x. induction n; intro x; exists y, 0; split.
  1,3: split; [lia|intro r; apply link_zero].
  - reflexivity.
  - apply IHn.
Qed.

(* spec l s m x predicts the first hit of x. The tick number includes
   s ticks already spent. l bounds the number of pending context groups.
   spec1 additionally guarantees a normal first tick. *)
Definition bounds f l t :=
  match f with
  | One a => S l <= a /\ t + 2 ^ l <= 4 * 2 ^ a /\ 2 ^ a + 2 <= 2 * t
  | Two _ k d => l <= k + d /\ t + 2 ^ l <= 2 ^ S (S (k + d)) /\ 2 <= k
  end.

Definition spec l s m x :=
  exists f n, path n m x (word f) /\ bounds f l (S n + s).
Definition spec1 l s m x :=
  exists y k, tick x m y k /\ spec l (S s) k y.

Lemma spec1_spec {l s m x} : spec1 l s m x -> spec l s m x.
Proof.
  intros (y & k & p & f & n & q & b). exists f, (S n).
  split; [now exists y, k|]. now replace (S (S n) + s) with (S n + S s) by lia.
Qed.

Definition raise f :=
  match f with One a => One (S a) | Two b k d => Two b k (S d) end.

Lemma raise_word f : word (raise f) = X1 (word f).
Proof. destruct f; reflexivity. Qed.

Lemma raise_bounds f l t u :
  bounds f l t -> u <= 2 * t -> 2 * t <= S u -> bounds (raise f) (S l) u.
Proof.
  destruct f as [a|b k d]; cbn [bounds raise]; intros (h & p & q) c e.
  - rewrite !Nat.pow_succ_r'. repeat split; lia.
  - rewrite Nat.add_succ_r, (Nat.pow_succ_r' _ l), (Nat.pow_succ_r' _ (S (S (k + d)))).
    repeat split; lia.
Qed.

Lemma spec_one {l m x} : spec l 0 m x -> spec (S l) 0 m (X1 x).
Proof.
  intros (f & n & h & b). exists (raise f), (2 * n). rewrite raise_word.
  split; [now apply path_one|]. eapply raise_bounds; [exact b|lia|lia].
Qed.

Lemma spec_zero {l s m x} : spec l s m x -> s <= 1 -> spec (S l) s m (X0 x).
Proof.
  intros (f & n & h & b) a. exists (raise f), (S (2 * n)). rewrite raise_word.
  split; [now apply path_zero|]. eapply raise_bounds; [exact b|lia|lia].
Qed.

Lemma spec1_zero {l m x} : spec l 0 m x -> spec1 (S l) 0 m (X0 x).
Proof.
  intros (f & n & h & b). exists (X1 x), (m - 1). split; [apply tick_zero|].
  exists (raise f), (2 * n). rewrite raise_word. split.
  - apply path_one. eapply path_low; [exact h|lia].
  - eapply raise_bounds; [exact b|lia|lia].
Qed.

Lemma spec_ones {l m x} e : spec l 0 m x -> spec (l + e) 0 m (x1n e x).
Proof.
  intro h. induction e; [now rewrite Nat.add_0_r|].
  rewrite Nat.add_succ_r. exact (spec_one IHe).
Qed.

Lemma spec_zeros {l s m x} e : spec l s m x -> s <= 1 -> spec (l + e) s m (x0n e x).
Proof.
  intros h a. induction e; [now rewrite Nat.add_0_r|].
  rewrite Nat.add_succ_r. exact (spec_zero IHe a).
Qed.

(* Spending more ticks is allowed if the context budget drops. *)
Lemma spec_shorter {l s m x} j q :
  spec l s m x -> s <= 1 -> S j <= l -> 1 <= q -> q <= 2 ^ l ->
  spec j q m (X0 x).
Proof.
  intros (f & n & h & b) a c d e. exists (raise f), (S (2 * n)).
  rewrite raise_word. split; [now apply path_zero|].
  pose proof (pow_le _ _ c) as p. rewrite Nat.pow_succ_r' in p.
  destruct f as [u|r k w]; cbn [bounds raise] in *; destruct b as [b [b' b'']].
  - rewrite Nat.pow_succ_r'. repeat split; lia.
  - rewrite Nat.add_succ_r, Nat.pow_succ_r'. repeat split; lia.
Qed.

Lemma spec_empty l s x : spec l s 0 x.
Proof.
  pose proof (Nat.pow_gt_lin_r 2 (l + s) ltac:(lia)).
  pose proof (pow_le l (l + s) ltac:(lia)).
  exists (One (S (l + s))), (S (2 * 2 ^ (l + s) - 1)).
  split; [apply path_empty|]. cbn [bounds]. rewrite Nat.pow_succ_r'. repeat split; lia.
Qed.

(* The timetable of two hits. After the second, the base is again
   a binary counter with a+2 digits. Its seed is selected by r. *)
Record schedule v mu h k a r : Prop := {
  ordered : h < k;
  hit1 : overflow v mu h;
  hit2 : overflow v mu k;
  ordinary : forall t, t < k + 2 ^ S (S a) -> t <> h -> t <> k -> normal v mu t;
  resets : forall j, v (S k + j) = dig (S (S a)) j (base r);
  second_word : exists b d, v k = block b d /\ a <= d /\ 2 <= d /\
    S k + 2 * 2 ^ a <= 4 * 2 ^ d;
  upper : S k <= 6 * 2 ^ a;
  positive : 1 <= a
}.

Arguments ordered {v mu h k a r}.
Arguments hit1 {v mu h k a r}.
Arguments hit2 {v mu h k a r}.
Arguments ordinary {v mu h k a r}.
Arguments resets {v mu h k a r}.
Arguments second_word {v mu h k a r}.
Arguments upper {v mu h k a r}.
Arguments positive {v mu h k a r}.

Section Schedule.
Context {v mu h k a r} (s : schedule v mu h k a r).

Lemma tick_cost t : t < k + 2 ^ S (S a) -> mu (S t) <= mu t - 1.
Proof.
  intro ht. destruct (Nat.eq_dec t h) as [-> | ne]; [exact (proj1 (hit1 s))|].
  destruct (Nat.eq_dec t k) as [-> | ne']; [exact (proj1 (hit2 s))|].
  exact (proj1 (ordinary s t ht ne ne')).
Qed.

Lemma fuel_drop t u : t < u -> u <= k + 2 ^ S (S a) -> mu u <= mu t - 1.
Proof.
  intros lt. induction lt as [|u lt IH]; intro hu.
  - apply tick_cost. lia.
  - pose proof (tick_cost u hu). specialize (IH ltac:(lia)). lia.
Qed.

End Schedule.

(* Attach an arbitrary continuation after the first hit. *)
Lemma prefix_path n m x y (p : nat -> side) :
  path n m x y ->
  exists v mu, v 0 = x /\ mu 0 = m /\ v n = y /\
    (forall t, t < n -> normal v mu t) /\
    (forall j, v (S n + j) = p j) /\
    (forall t, n <= t -> mu (S t) = mu t - 1).
Proof.
  revert m x. induction n as [|n IH]; intros m x H.
  - exists (fun t => match t with 0 => x | S j => p j end), (fun t => m - t).
    split; [reflexivity|]. split; [lia|]. split; [exact H|].
    split; [intros; lia|]. split; [reflexivity|intros; lia].
  - destruct H as (z & j & step & rest).
    destruct (IH j z rest) as (v & mu & x0 & m0 & e & g & q & f).
    exists (fun t => match t with 0 => x | S i => v i end),
           (fun t => match t with 0 => m | S i => mu i end).
    split; [reflexivity|]. split; [reflexivity|]. split; [exact e|].
    split.
    + intros [|t] ht.
      * change (tick x m (v 0) (mu 0)). now rewrite x0, m0.
      * exact (g t ltac:(lia)).
    + split; [exact q|]. intros [|t] ht; [lia|]. exact (f t ltac:(lia)).
Qed.

(* p describes the gap g between hits. No actual arrival at either
   hit is assumed, even when g is far larger than the fuel. *)
Lemma build_schedule n m x y (p : nat -> side) g a r b d :
  path n m x y -> 0 < g ->
  (forall k, hit y k (p 0) (k - 1)) -> free p (g - 1) ->
  p (g - 1) = block b d ->
  (forall k, hit (block b d) k (x0n (S (S a)) (base r)) (k - 1)) ->
  a <= d -> 2 <= d -> S (n + g) + 2 * 2 ^ a <= 4 * 2 ^ d ->
  S (n + g) <= 6 * 2 ^ a -> 1 <= a ->
  exists v mu, v 0 = x /\ mu 0 = m /\ schedule v mu n (n + g) a r.
Proof.
  intros H pg h1 fp endp h2 ad d2 bd ub pa.
  set (q := fun j => if Nat.ltb j g then p j else dig (S (S a)) (j - g) (base r)).
  destruct (prefix_path n m x y q H) as (v & mu & x0 & m0 & e & pre & post & fuel).
  assert (midway : forall j, j < g -> v (S n + j) = p j).
  { intros j hj. rewrite post. unfold q. destruct (Nat.ltb_spec0 j g); [reflexivity|lia]. }
  assert (after : forall j, v (S (n + g) + j) = dig (S (S a)) j (base r)).
  { intro j. replace (S (n + g) + j) with (S n + (g + j)) by lia.
    rewrite post. unfold q. destruct (Nat.ltb_spec0 (g + j) g); [lia|].
    now replace (g + j - g) with j by lia. }
  assert (last : v (n + g) = block b d).
  { replace (n + g) with (S n + (g - 1)) by lia. rewrite midway; [exact endp|lia]. }
  exists v, mu. split; [exact x0|]. split; [exact m0|]. constructor.
  - lia.
  - unfold overflow. rewrite e, fuel by lia.
    replace (v (S n)) with (p 0) by (rewrite <- (midway 0 pg), Nat.add_0_r; reflexivity).
    apply h1.
  - unfold overflow. rewrite last, fuel by lia.
    pose proof (after 0) as start. rewrite Nat.add_0_r, dig_zero in start.
    now rewrite start; apply h2.
  - intros t ht hn hk. destruct (Nat.lt_ge_cases t n); [now apply pre|].
    unfold normal. rewrite fuel by lia.
    destruct (Nat.lt_ge_cases t (n + g)).
    + set (j := t - S n). assert (tj : t = S n + j) by lia.
      rewrite tj, <- Nat.add_succ_r, !midway by lia. apply fp. lia.
    + set (j := t - S (n + g)). assert (tj : t = S (n + g) + j) by lia.
      rewrite tj, <- (Nat.add_succ_r (S (n + g)) j), !after.
      exact (free_dig (S (S a)) (base r) j ltac:(lia) _).
  - exact after.
  - now exists b, d.
  - exact ub.
  - exact pa.
Qed.

Lemma schedule_one n m x a :
  path n m x (word (One a)) -> S n <= 4 * 2 ^ a ->
  exists v mu, v 0 = x /\ mu 0 = m /\
    schedule v mu n (n + 2 ^ S (S (S a))) (S a) true.
Proof.
  intros h bound.
  assert (gap : 2 ^ S (S (S a)) = 2 ^ S a * S 3).
  { rewrite !Nat.pow_succ_r'. lia. }
  apply (build_schedule n m x (word (One a)) (digits (S a) small)
    _ _ _ false (S (S a))).
  - exact h.
  - apply pow_pos.
  - intro k. pose proof (digits_low small (S a) 0) as e.
    rewrite Nat.mul_0_r in e. rewrite e. exact (hit_block false a k).
  - rewrite gap. apply free_digits, free_small.
  - rewrite gap, digits_high. exact (eq_sym (x1n_rot (S a) blank)).
  - intro k. exact (hit_block false (S (S a)) k).
  - lia.
  - lia.
  - rewrite !Nat.pow_succ_r'. lia.
  - rewrite !Nat.pow_succ_r'. lia.
  - lia.
Qed.

Lemma extend_block b d k : x1n d (block b k) = block b (d + k).
Proof.
  destruct b; unfold block; [rewrite !x1n_one|]; unfold x1n; now rewrite Nat.iter_add.
Qed.

Lemma schedule_two n m x b k d :
  path n m x (word (Two b k d)) -> S n <= 2 ^ S (S (k + d)) -> 2 <= k ->
  exists v mu, v 0 = x /\ mu 0 = m /\
    schedule v mu n (n + 2 ^ S d) (S (S (k + d))) b.
Proof.
  intros h bound k2. set (a := S (S (k + d))).
  fold a in bound. set (j := S d + next_size b k).
  assert (aj : a <= j) by (unfold j, a, next_size; destruct b; lia).
  pose proof (pow_le _ _ aj).
  pose proof (pow_le (S d) a ltac:(unfold a; lia)).
  apply (build_schedule n m x (word (Two b k d))
    (fun z => dig (S d) z (block (negb b) (next_size b k))) _ _ _ (negb b) j).
  - exact h.
  - apply pow_pos.
  - intro w. rewrite dig_zero. exact (hit_pair b k d w).
  - apply free_dig.
  - rewrite dig_full. apply extend_block.
  - intro w. pose proof (hit_block (negb b) j w) as q.
    rewrite Bool.negb_involutive in q.
    replace (next_size (negb b) j) with (S (S a)) in q
      by (unfold j, a, next_size; destruct b; cbn [negb]; lia).
    exact q.
  - exact aj.
  - lia.
  - lia.
  - lia.
  - lia.
Qed.

(* The only large frame that can contain the second hit is a
   g-frame, and the hit is early enough to force a call. *)
Definition call h k a r t i :=
  i = S (S a) /\ r = true /\ h < t /\ t < k /\ k <= t + 2 ^ S a /\
  16 * (t + 2 ^ S (S a)) <= 16 * k + 15 * 2 ^ S (S a).

Definition radius h k a r l s :=
  forall t i, t + s <= 2 ^ i -> 2 ^ i <= t + 2 ^ l -> t <= k ->
    i <= a \/ (i = S a /\ t + 2 ^ i <= k) \/ call h k a r t i.

Lemma timetable l s m x :
  spec l s m x -> s <= 1 ->
  exists v mu h k a r, v 0 = x /\ mu 0 = m /\ schedule v mu h k a r /\
    S (S l) <= a /\ radius h k a r l s.
Proof.
  intros ([a|b j d] & n & p & [u [w z]]) hs; cbn [bounds] in *.
  - destruct (schedule_one n m x a p ltac:(lia)) as (v & mu & x0 & m0 & g).
    exists v, mu, n, (n + 2 ^ S (S (S a))), (S a), true.
    split; [exact x0|]. split; [exact m0|]. split; [exact g|].
    split; [lia|]. intros t i lo hi ht.
    pose proof (pow_le _ _ u) as q. rewrite Nat.pow_succ_r' in q.
    destruct (Nat.le_gt_cases i (S a)); [now left|]. right.
    destruct (Nat.eq_dec i (S (S a))) as [-> | ne].
    + left. split; [reflexivity|]. rewrite !Nat.pow_succ_r' in *. lia.
    + destruct (Nat.eq_dec i (S (S (S a)))) as [-> | ne'].
      * right. unfold call. rewrite !Nat.pow_succ_r' in *. repeat split; lia.
      * pose proof (pow_le (S (S (S (S a)))) i ltac:(lia)).
        rewrite !Nat.pow_succ_r' in *. lia.
  - destruct (schedule_two n m x b j d p ltac:(lia) z) as (v & mu & x0 & m0 & g).
    exists v, mu, n, (n + 2 ^ S d), (S (S (j + d))), b.
    split; [exact x0|]. split; [exact m0|]. split; [exact g|].
    split; [lia|]. intros t i lo hi ht. left.
    destruct (Nat.le_gt_cases i (S (S (j + d)))); [assumption|].
    pose proof (pow_le (S (S (S (j + d)))) i ltac:(lia)) as bad.
    rewrite Nat.pow_succ_r' in bad. pose proof (pow_le (S d) (S (S (j + d))) ltac:(lia)). lia.
Qed.

(* At the boundary the index counts groups already consumed.
   The three modes record how many hits have occurred. *)
Inductive stage (v : nat -> side) (h k : nat) : nat -> nat -> side -> Prop :=
| stage_f i t : t <= h -> stage v h k i t (Fb i (v t))
| stage_g i t : h < t -> t <= k -> stage v h k (S i) t (Gb i (v t))
| stage_h i t : k < t -> t <= k + 2 ^ i -> stage v h k (S (S i)) t (Hb i (v t)).

(* At entry the index i specifies a frame of 2^i base ticks.
   Phase h pushes a new base in half that time. *)
Inductive frame (v : nat -> side) (h k a : nat) : nat -> nat -> side -> Prop :=
| frame_F i t : t <= h -> frame v h k a i t (Fb (S i) (v t))
| frame_G i t : h < t -> t <= k -> frame v h k a i t (Gb i (v t))
| frame_H i t : k < t -> t + 2 ^ i <= k + 2 ^ S a ->
    frame v h k a (S i) t (Hb i (v t)).

Lemma stage_frame {v h k a i t w} :
  stage v h k (S i) t w -> (k < t -> i <= S a) -> frame v h k a i t w.
Proof.
  intros st lim. inversion st; subst.
  - now apply frame_F.
  - now apply frame_G.
  - apply frame_H; [assumption|].
    specialize (lim ltac:(lia)). apply pow_le in lim.
    rewrite Nat.pow_succ_r' in lim. lia.
Qed.

Lemma grow {v h k i t w} :
  stage v h k i t w ->
  exists p, w = sep p /\ stage v h k (S i) t (sep (X1 p)).
Proof.
  intro st. destruct st as [i t b|i t b c|i t b c].
  - exists (x1n i (sep (v t))). split; [reflexivity|]. now apply stage_f.
  - exists (S1 >> x1n i (sep (v t))). split; [reflexivity|]. now apply stage_g.
  - exists (S1 >> S1 >> x1n i (sep (v t))). split; [reflexivity|].
    apply stage_h; [assumption|]. rewrite Nat.pow_succ_r'. lia.
Qed.

Definition allowed h k a r t i := t <= k -> i <= S a \/ call h k a r t i.
Definition timely k a r u :=
  u <= k + 2 ^ S a \/ (r = true /\ 16 * u <= 16 * k + 15 * 2 ^ S (S a)).

Definition input w := fun r => atA w (S1 >> r).
Definition output w := fun r => atB w (S1 >> r).

Lemma allowed_bound {h k a r t i} :
  t <= k -> allowed h k a r t i ->
  i <= S (S a) /\ timely k a r (t + 2 ^ i) /\ t + 2 ^ i <= k + 2 ^ S (S a).
Proof.
  intros le ok. destruct (ok le) as [b|[eq [tag [_ [_ [_ lim]]]]]].
  - pose proof (pow_le _ _ b). rewrite (Nat.pow_succ_r' 2 (S a)).
    split; [lia|]. split; [left; lia|lia].
  - subst i. split; [lia|]. split; [now right|lia].
Qed.

Section Outcomes.
Variables (v : nat -> side) (mu : nat -> nat) (h k a : nat) (r : bool).

Definition closes i t w :=
  t <= k /\ i <= S a /\ t + 2 ^ i <= k + 2 ^ S (S a) /\
  exists w', stage v h k (S i) (t + 2 ^ i) w' /\
    goes (mu t) (input w) (mu (t + 2 ^ i)) (output w').

Definition restarts i t w :=
  i <= S (S a) /\ exists lo hi, k <= lo /\ t <= lo /\ timely k a r hi /\
    born v mu (mu t) (input w) (S i) lo hi.

Definition outcome i t w :=
  closes i t w \/ restarts i t w \/ (i = 0 /\ t = k).

Lemma frame_interior b t w :
  t < k -> k < t + 2 ^ S b -> allowed h k a r t (S b) ->
  entered v mu b t w -> single v mu (S t) (t + 2 ^ S b) k ->
  outcome (S b) t w.
Proof.
  intros lt gt ok p q.
  destruct (allowed_bound (Nat.lt_le_incl _ _ lt) ok) as [size [tim up]].
  destruct (Nat.le_gt_cases k (t + 2 ^ b)) as [early|late].
  - right. left. split; [exact size|].
    exists k, (t + 2 ^ S b). split; [lia|]. split; [lia|]. split; [exact tim|].
    exists b, (@nil bool), (t + 2 ^ S b). cbn [List.length].
    split; [lia|]. split; [lia|]. split; [lia|]. right.
    intro z. exact (frame_call v mu b t _ k w p eq_refl lt early q (S1 >> z)).
  - left. split; [lia|]. split.
    + destruct (ok ltac:(lia)) as [lim|[eq [_ [_ [_ [early _]]]]]]; [exact lim|].
      injection eq as eq. subst b. lia.
    + split; [exact up|]. exists (Hb b (v (t + 2 ^ S b))). split.
      * apply stage_h; [lia|]. rewrite Nat.pow_succ_r'. lia.
      * exact (frame_late v mu b t _ k w p eq_refl late gt q).
Qed.

End Outcomes.

(* The same frame lemma serves a run of groups and a single
   counter tick. The exceptional zero index is itself a hit word. *)
Lemma frame_result {v mu h k a r i t w} :
  schedule v mu h k a r -> frame v h k a i t w ->
  allowed h k a r t i -> outcome v mu h k a r i t w.
Proof.
  intros s Fm. pose proof (ordered s) as hk.
  destruct Fm as [i t le|i t lt le|b t gt bound]; intro ok.
  - assert (size : i <= S a).
    { destruct (ok ltac:(lia)) as [p|[_ [_ [p _]]]]; lia. }
    pose proof (pow_le _ _ size) as step_size.
    pose proof (Nat.pow_succ_r' 2 (S a)).
    destruct (Nat.le_gt_cases (t + 2 ^ i) h) as [none|first].
    + left. split; [lia|]. split; [lia|]. split; [lia|].
      exists (Fb (S i) (v (t + 2 ^ i))). split; [now apply stage_f|].
      intro z. exact (frame_f v mu i t _ eq_refl
        ltac:(intros j x y; apply (ordinary s); lia) (S1 >> z)).
    + destruct (Nat.le_gt_cases (t + 2 ^ i) k) as [one|two].
      * left. split; [lia|]. split; [lia|]. split; [lia|].
        exists (Gb i (v (t + 2 ^ i))). split; [apply stage_g; lia|].
        assert (q : single v mu t (t + 2 ^ i) h).
        { split; [exact (hit1 s)|intros; apply (ordinary s); lia]. }
        intro z. destruct (Nat.eq_dec t h) as [eq|ne].
        -- subst t. chain (frame_f_first v mu i h _ eq_refl q (S1 >> z)).
           exact (link_keep (step_c1 _ _)).
        -- destruct i as [|b]; [cbn in first; lia|].
           exact (frame_f_one v mu b t _ h eq_refl ltac:(lia) first q (S1 >> z)).
      * destruct i as [|b]; [cbn in two; lia|].
        destruct (Nat.eq_dec t h) as [eq|ne].
        -- subst t. eapply frame_interior; [exact hk|exact two|exact ok| |].
           ++ exact (enter_f_hit v mu h (S b) (hit1 s)).
           ++ split; [exact (hit2 s)|intros; apply (ordinary s); lia].
        -- destruct (frame_two v mu (S b) t _ h k eq_refl ltac:(lia) hk two
             (hit1 s) (hit2 s) ltac:(intros; apply (ordinary s); lia))
             as [(j & eq & late & p)|p].
           ++ injection eq as eq. subst j. left.
              split; [lia|]. split; [lia|]. split; [lia|].
              exists (Hb b (v (t + 2 ^ S b))). split; [|exact p].
              apply stage_h; [lia|]. rewrite Nat.pow_succ_r'. lia.
           ++ right. left. split; [lia|]. exists k, (t + 2 ^ S b).
              split; [lia|]. split; [lia|]. split; [left; lia|exact p].
  - destruct (allowed_bound le ok) as [size [tim up]].
    destruct (Nat.le_gt_cases (t + 2 ^ i) k) as [none|last].
    + left. split; [lia|]. split.
      * destruct (ok le) as [p|[eq [_ [_ [_ [early _]]]]]]; [exact p|].
        subst i. pose proof (pow_pos (S a)). rewrite Nat.pow_succ_r' in none. lia.
      * split; [exact up|]. exists (Gb i (v (t + 2 ^ i))). split; [apply stage_g; lia|].
        intro z. chain (frame_g v mu i t _ eq_refl
          ltac:(intros j x y; apply (ordinary s); lia) (S1 >> z)).
        exact (link_keep (step_c1 _ _)).
    + destruct i as [|b]; [right; right; cbn in last; lia|].
      destruct (Nat.eq_dec t k) as [eq|ne].
      * subst t. right. left. split; [exact size|].
        exists k, (k + 2 ^ S b). split; [lia|]. split; [lia|]. split; [exact tim|].
        exists b, (@nil bool), (k + 2 ^ b). cbn [List.length].
        pose proof (pow_pos b). pose proof (Nat.pow_succ_r' 2 b).
        split; [lia|]. split; [lia|]. split; [lia|]. left.
        intro z. exact (frame_g_first v mu b k _ eq_refl
          ltac:(split; [exact (hit2 s)|intros; apply (ordinary s); lia]) (S1 >> z)).
      * eapply frame_interior; [lia|exact last|exact ok| |].
        -- exact (enter_g v mu t (S b) ltac:(apply (ordinary s); lia)).
        -- split; [exact (hit2 s)|intros; apply (ordinary s); lia].
  - right. left. split.
    + destruct (Nat.le_gt_cases b (S a)); [lia|].
      pose proof (pow_le (S (S a)) b ltac:(lia)) as q.
      rewrite Nat.pow_succ_r' in q. lia.
    + exists t, (t + 2 ^ b). split; [lia|]. split; [lia|]. split; [now left|].
      exists b, (@nil bool), (t + 2 ^ b). cbn [List.length].
      pose proof (pow_pos b). pose proof (Nat.pow_succ_r' 2 (S a)).
      split; [lia|]. split; [lia|]. split; [lia|]. left.
      intro z. exact (frame_h v mu b t _ eq_refl
        ltac:(intros j x y; apply (ordinary s); lia) (S1 >> z)).
Qed.

(* Legal starting digits: below 15/16 of capacity at the double
   root, below half at the single root. The very short words are
   handled directly. *)
Definition good (r : bool) l z :=
  z < 2 ^ l /\
  (r = true -> 4 <= l -> 16 * z < 15 * 2 ^ l) /\
  (r = false -> 0 < l -> 2 * z < 2 ^ l).

Definition class_words m :=
  forall r l z, good r l z -> spec1 l 0 m (sep (dig l z (base r))).

(* A push adds e digits set to one. In a call we perform the
   first tick here, leaving e digits set to zero and one tick spent. *)
Lemma birth {v mu h k a r i t w} limit :
  schedule v mu h k a r -> (forall m, m < limit -> class_words m) ->
  0 < mu t -> mu t <= limit -> restarts v mu k a r i t w ->
  exists l s y gs m, s <= 1 /\ m < mu t /\ spec l s m y /\
    List.length gs + l = a + S i /\ S (S a) <= l /\ List.length gs + 2 <= S i /\
    goes (mu t) (input w) m (fun z => atB (X0 y) (ctx gs (S1 >> z))).
Proof.
  intros sched smaller pos lim
    (_ & lo & hi & h1 & h2 & tim & e & gs & j & size & age & bound & route).
  pose proof (Nat.pow_succ_r' 2 (S a)).
  assert (up : j <= k + 2 ^ S (S a)) by (destruct tim as [p|[_ p]]; lia).
  pose proof (fuel_drop sched t j ltac:(lia) up) as drop.
  set (z := j - S k). assert (fill : j = S k + z) by lia.
  assert (digits_ok : good r (S (S a)) z).
  { unfold good. split; [lia|]. split.
    - intros. destruct tim as [p|[_ p]]; lia.
    - intros eq _. destruct tim as [p|[p _]]; [lia|congruence]. }
  pose proof (smaller (mu j) ltac:(lia) r (S (S a)) z digits_ok) as Q.
  rewrite <- (resets sched z), <- fill in Q.
  destruct route as [push|invoke].
  - exists (S (S a) + e), 0, (x1n e (sep (v j))), gs, (mu j).
    split; [lia|]. split; [lia|]. split; [exact (spec_ones e (spec1_spec Q))|].
    split; [lia|]. split; [lia|]. split; [lia|exact push].
  - destruct Q as (y & m & tick0 & sp). pose proof (proj1 tick0).
    exists (S (S a) + e), 1, (x0n e y), gs, m.
    split; [lia|]. split; [lia|]. split; [exact (spec_zeros e sp (le_n _))|].
    split; [lia|]. split; [lia|]. split; [lia|].
    intro z'. chain (invoke z').
    pose proof (proj2 (tick_digits (S e) tick0) (tl (ctx gs (S1 >> z')))) as q.
    rewrite ctx_head in q. exact q.
Qed.

(* The continuation of a run is either safety of the real tape or
   the next tick of a containing word. Both pull back along goes. *)
Record target (G : nat -> family -> Prop) : Prop := {
  back : forall m f k g, goes m f k g -> G k g -> G m f;
  exhausted : forall f, G 0 f
}.
Arguments back {G} _ {m f k g}.
Arguments exhausted {G} _ _.

Definition exit_case (G : nat -> family -> Prop) (tail : side -> side) c q limit :=
  forall v mu h k a r l s i t w,
    schedule v mu h k a r -> S (S l) <= a -> s <= 1 ->
    spec l s (mu 0) (v 0) -> (i = 0 -> t = 0) -> stage v h k i t w ->
    (k < t -> i <= S a) -> allowed h k a r t i ->
    c <= l + i -> q <= 2 ^ l -> mu t <= limit ->
    G (mu t) (fun z => atB w (tail z)).

Lemma context_head gs z :
  S1 >> tl z = z -> S1 >> tl (ctx gs z) = ctx gs z.
Proof. destruct gs as [|[] gs]; intros; [assumption|reflexivity|reflexivity]. Qed.

(* Start with a base x and some arbitrary groups, followed by j
   steps. With no groups left, either fuel is exhausted or exit_case
   handles the continuation. c and q carry its size and age bounds. *)
Section Run.
Variables (G : nat -> family -> Prop) (gd : target G) (st : nat -> side -> side).
Hypothesis step_st : forall j p z,
  progress tm (atB (sep p) (st (S j) z)) (atA (sep (X1 p)) (st j z)).
Hypothesis head_st : forall j z, S1 >> tl (st j z) = st j z.
Variables c q limit : nat.
Hypothesis smaller : forall m, m < limit -> class_words m.

Definition run_from m :=
  m <= limit -> forall l s x gs j,
    s <= 1 -> spec l s m x -> List.length gs <= l ->
    (m <= j \/ exit_case G (st 0) c q limit) ->
    c <= l + List.length gs + j -> q <= 2 ^ l ->
    G m (fun z => atB (X0 x) (ctx gs (st j z))).

(* Inside one base the age t at index i satisfies
      t + s <= 2^i <= t + 2^l.
   A pop costs no ticks, but can occur only in the first l groups.
   Induct on the groups left; a birth uses the outer fuel induction. *)
Lemma cross_groups v mu h k a r l s :
  (forall m, m < mu 0 -> run_from m) -> mu 0 <= limit ->
  schedule v mu h k a r -> S (S l) <= a -> s <= 1 ->
  spec l s (mu 0) (v 0) -> radius h k a r l s -> q <= 2 ^ l ->
  forall n gs j i t w,
    List.length gs + j = n -> stage v h k i t w -> (i = 0 -> t = 0) ->
    (k < t -> i <= S a) -> t + s <= 2 ^ i -> 2 ^ i <= t + 2 ^ l ->
    (gs = [] \/ i + List.length gs <= l) -> mu t <= mu 0 ->
    (mu t <= j \/ exit_case G (st 0) c q limit) ->
    c <= l + i + List.length gs + j ->
    G (mu t) (fun z => atB w (ctx gs (st j z))).
Proof.
  intros outer lim sch width spent sp rad age n.
  induction n as [|n IH]; intros gs j i t w len boundary zero past lo hi cap cost ending room;
    assert (ad : allowed h k a r t i) by
      (intro tk; destruct (rad t i lo hi tk) as [b|[[b _]|b]]; [left; lia|left; lia|now right]).
  - destruct gs; [|cbn in len; lia]. cbn in len. subst j.
    destruct ending as [end0|finish].
    + replace (mu t) with 0 by lia. apply (exhausted gd).
    + cbn [List.length] in room.
      exact (finish v mu h k a r l s i t w sch width spent sp zero boundary past ad
        ltac:(lia) age ltac:(lia)).
  - destruct (Nat.eq_dec (mu t) 0) as [empty|nz].
    { rewrite empty. apply (exhausted gd). }
    pose proof (pow_pos i) as pi. pose proof (Nat.pow_succ_r' 2 i) as twice.
    destruct (grow boundary) as (p & eq & next). subst w.
    assert (forward : forall xs j',
      List.length xs + j' = n -> (xs = [] \/ S i + List.length xs <= l) ->
      (mu t <= S j' \/ exit_case G (st 0) c q limit) ->
      c <= l + S i + List.length xs + j' ->
      (forall z, progress tm (atB (sep p) (ctx gs (st j z)))
        (atA (sep (X1 p)) (ctx xs (st j' z)))) ->
      G (mu t) (fun z => atB (sep p) (ctx gs (st j z)))).
    { intros xs j' size cap' ending' room' step.
      refine (back gd (k:=mu t) (g:=fun z => atA (sep (X1 p)) (ctx xs (st j' z)))
        (fun z => link_keep (step z)) _).
      assert (front : forall z, S1 >> tl (ctx xs (st j' z)) = ctx xs (st j' z))
        by (intro z; apply context_head, head_st).
      destruct (frame_result sch (stage_frame next past) ad)
        as [(tk & depth & bound & y & boundary' & path')|[fresh|[bad eq]]].
      - pose proof (fuel_drop sch t (t + 2 ^ i) ltac:(lia) bound) as drop.
        refine (back gd (k:=mu (t + 2 ^ i))
          (g:=fun z => atB y (ctx xs (st j' z))) _ _).
        + intro z. specialize (path' (tl (ctx xs (st j' z)))).
          unfold input, output in path'. now rewrite front in path'.
        + apply (IH xs j' (S i) (t + 2 ^ i) y size boundary').
          * lia.
          * intro out. destruct (rad t i lo hi tk) as [b|[[b d]|[b _]]]; lia.
          * lia.
          * lia.
          * exact cap'.
          * lia.
          * destruct ending'; [left; lia|now right].
          * exact room'.
      - pose proof (proj1 fresh) as depth.
        destruct (birth (t:=t) limit sch smaller ltac:(lia) ltac:(lia) fresh)
          as (l' & s' & y & ys & m & spent' & drop & sp' & count & wide & short & path').
        refine (back gd (k:=m) (g:=fun z => atB (X0 y) (ctx (ys ++ xs) (st j' z))) _ _).
        + intro z. specialize (path' (tl (ctx xs (st j' z)))).
          unfold input in path'. cbv beta in path'. rewrite front in path'.
          now rewrite ctx_app.
        + apply (outer m ltac:(lia) ltac:(lia) l' s' y (ys ++ xs) j' spent' sp').
          * rewrite length_app. destruct cap' as [-> | b]; [cbn [List.length]|]; lia.
          * destruct ending'; [left; lia|now right].
          * rewrite length_app. lia.
          * eapply Nat.le_trans; [exact age|apply pow_le; lia].
      - pose proof (ordered sch). specialize (zero bad). lia. }
    destruct gs as [|x xs].
    + destruct j as [|j]; [cbn in len; lia|].
      cbn [List.length] in len, room.
      apply (forward [] j); [cbn; lia|now left|exact ending|cbn; lia|].
      intro z. apply step_st.
    + destruct cap as [bad|cap]; [discriminate|].
      cbn [List.length] in len, cap, room.
      destruct x.
      * apply (forward xs j); [lia|right; lia| |lia|].
        -- destruct ending; [left; lia|now right].
        -- intro z. apply step_group.
      * pose proof (pow_le (S i) l ltac:(lia)).
        refine (back gd (k:=mu t) (g:=fun z => atB (sep (X1 p)) (ctx xs (st j z)))
          (fun z => link_keep (pop_group p (ctx xs (st j z)))) _).
        apply (IH xs j (S i) t _ ltac:(lia) next);
          [lia|lia|lia|lia|right; lia|exact cost|exact ending|lia].
Qed.

Lemma run m : run_from m.
Proof.
  induction m as [m IH] using (well_founded_induction Nat.lt_wf_0).
  intros lim l s x gs j spent sp width ending room age.
  destruct (timetable l s m x sp spent)
    as (v & mu & h & k & a & r & x0 & m0 & sch & wide & rad).
  subst x m.
  refine (cross_groups v mu h k a r l s IH lim sch wide spent sp rad age
    _ gs j 0 0 (X0 (v 0)) eq_refl (stage_f _ _ _ 0 0 (Nat.le_0_l _))
    _ _ _ _ _ _ ending _).
  - reflexivity.
  - lia.
  - cbn. lia.
  - pose proof (pow_pos l). cbn. lia.
  - right. lia.
  - lia.
  - lia.
Qed.

End Run.

(* A frame tick needs a continuation that pulls safety back from
   B and supplies the first-hit specification of the next word. *)
Definition after_tick l s m f :=
  exists y j, goes m f j (output y) /\ spec l (S s) j y.

Lemma tick_target l s : target (after_tick l s).
Proof.
  constructor.
  - intros m f k g p (y & j & q & b). exists y, j.
    split; [exact (goes_trans p q)|exact b].
  - intro f. exists blank, 0. split; [intro z; apply link_zero|apply spec_empty].
Qed.

Lemma spec1_empty l s x : spec1 l s 0 x.
Proof.
  exists x, 0. split; [split; [lia|intro z; apply link_zero]|apply spec_empty].
Qed.

Definition spent_bound k a i t s :=
  (i = 0 -> s <= t + 2 ^ a) /\
  (1 <= i -> 2 * s <= t + 2 ^ a /\ 2 * s <= k + 2 + 2 ^ a).

(* A zero-index g-frame at the second hit is a Two word.
   Every other frame starts with an ordinary tick. *)
Lemma frame_spec {v mu h k a r i t w l s} :
  schedule v mu h k a r -> frame v h k a i t w ->
  l <= a + i -> spent_bound k a i t s ->
  (~ (i = 0 /\ t = k) -> spec1 l s (mu t) w) -> spec l s (mu t) w.
Proof.
  intros sch frm depth [low high] tickable.
  destruct (Nat.eq_dec i 0) as [-> | ne]; [|apply spec1_spec, tickable; lia].
  destruct (Nat.eq_dec t k) as [-> | ne]; [|apply spec1_spec, tickable; lia].
  pose proof (ordered sch). specialize (low eq_refl).
  destruct (second_word sch) as (b & d & word2 & ad & big & limit).
  pose proof (pow_le l a ltac:(lia)).
  inversion frm; subst; [lia|].
  exists (Two b d 0), 0. split.
  - cbn [path]. rewrite word2. reflexivity.
  - cbn [bounds]. rewrite Nat.add_0_r, !Nat.pow_succ_r'. repeat split; lia.
Qed.

Definition ready n :=
  forall v mu h k a r i t w l s,
    schedule v mu h k a r -> frame v h k a i t w -> mu t <= n ->
    allowed h k a r t i -> l <= a + i -> spent_bound k a i t s ->
    ~ (i = 0 /\ t = k) -> spec1 l s (mu t) w.

Lemma exit_tick n m l s : ready n -> m <= n ->
  exit_case (after_tick l s) (fun z => S1 >> z) (S l) (S s) m.
Proof.
  intros IH mn v mu h k a r d u i t w sch width spent sp zero st past ad room age cost.
  exists w, (mu t). split; [intro z; apply link_refl|].
  pose proof (pow_le _ _ width) as q. rewrite !Nat.pow_succ_r' in q.
  destruct i as [|i].
  - specialize (zero eq_refl). subst t. inversion st; subst.
    exact (spec_shorter l (S s) sp spent ltac:(lia) ltac:(lia) age).
  - assert (frm : frame v h k a i t w).
    { apply stage_frame; [exact st|intro tk; specialize (past tk); lia]. }
    assert (sb : spent_bound k a i t (S s)) by (split; intros; lia).
    apply (frame_spec (l:=l) sch frm ltac:(lia) sb). intro normal_start.
    apply (IH v mu h k a r i t w l (S s) sch frm ltac:(lia)); [|lia|exact sb|assumption].
    intro tk. left. destruct (ad tk) as [b|[b _]]; lia.
Qed.

(* Adding ordinary groups in front of a context that begins with 1. *)
Lemma groups_run (G : nat -> family -> Prop) (gd : target G) (tail : side -> side)
    (head : forall z, S1 >> tl (tail z) = tail z) c q m :
  (forall j, j < m -> class_words j) -> exit_case G tail c q m ->
  forall l s x gs j, s <= 1 -> spec l s m x -> List.length gs <= l ->
  c <= l + List.length gs + j -> q <= 2 ^ l ->
  G m (fun z => atB (X0 x) (ctx gs (x1n j (tail z)))).
Proof.
  intros smaller end_case l s x gs j spent sp width room age.
  refine (run G gd (fun j z => x1n j (tail z)) _ _ c q m smaller m (le_n _)
    l s x gs j spent sp width (or_intror end_case) room age).
  - intros j' p z. apply step_group.
  - intros [|j'] z; [apply head|reflexivity].
Qed.

(* The fuel induction for a frame word. Closing a frame spends
   at least one tick. A restart calls run at strictly smaller fuel. *)
Lemma ready_frames n : (forall m, m < n -> class_words m) -> ready n.
Proof.
  induction n as [|n IH].
  - intros _ v mu h k a r i t w l s sch frm cost _ _ _ _.
    replace (mu t) with 0 by lia. apply spec1_empty.
  - intros smaller v mu h k a r i t w l s sch frm cost ad depth sb ne.
    specialize (IH (fun m lt => smaller m ltac:(lia))).
    destruct (Nat.eq_dec (mu t) 0) as [empty|nz].
    { rewrite empty. apply spec1_empty. }
    pose proof (pow_pos i).
    destruct (frame_result sch frm ad)
      as [(tk & size & up & y & boundary & p)|[fresh|bad]]; [| |contradiction].
    + pose proof (fuel_drop sch t (t + 2 ^ i) ltac:(lia) up) as drop.
      exists y, (mu (t + 2 ^ i)). split; [exact (conj drop p)|].
      assert (frm' : frame v h k a i (t + 2 ^ i) y).
      { apply stage_frame; [exact boundary|auto]. }
      assert (sb' : spent_bound k a i (t + 2 ^ i) (S s)).
      { destruct sb as [low high]. split.
        - intro eq. specialize (low eq). lia.
        - intro pos. specialize (high pos). apply pow_le in pos. cbn in pos. lia. }
      apply (frame_spec sch frm' depth sb'). intro ok.
      apply (IH v mu h k a r i _ y l (S s) sch frm' ltac:(lia));
        [now left|exact depth|exact sb'|exact ok].
    + pose proof (proj1 fresh) as size.
      destruct (birth (t:=t) (S n) sch smaller ltac:(lia) cost fresh)
        as (l' & s' & y & gs & m & spent & drop & sp & count & wide & short & p).
      pose proof (proj2 sb ltac:(lia)) as [age1 age2].
      pose proof (upper sch). pose proof (pow_le _ _ (positive sch)) as pa.
      pose proof (pow_le _ _ wide) as cap. rewrite !Nat.pow_succ_r' in cap.
      cbn in pa.
      destruct (groups_run _ (tick_target l s) (fun z => S1 >> z)
        (fun z => eq_refl) (S l) (S s) m (fun j lt => smaller j ltac:(lia))
        (exit_tick n m l s IH ltac:(lia)) l' s' y gs 0 spent sp ltac:(lia)
        ltac:(lia) ltac:(lia)) as (y' & m' & q & sp').
      exists y', m'. split; [|exact sp']. split.
      * pose proof (goes_bound q). lia.
      * exact (goes_trans p q).
Qed.

(* A frame over a class word starts with a tick of that word,
   followed by b ordinary groups and a pop. *)
Lemma exit_pop m j b : (forall k, k < m -> class_words k) ->
  exit_case (after_tick (S (S (j + b))) 0) (fun z => pop (S1 >> z)) (j + b) 1 m.
Proof.
  intros smaller v mu h k a r l s i t w sch width spent sp zero st past ad room age cost.
  destruct (grow st) as (p & eq & next). subst w.
  exists (sep (X1 p)), (mu t). split.
  - intro z. exact (link_keep (pop_group p (S1 >> z))).
  - pose proof (stage_frame (a:=a) next past) as frm.
    pose proof (pow_le _ _ width) as cap. rewrite !Nat.pow_succ_r' in cap.
    assert (sb : spent_bound k a i t 1) by (split; intros; lia).
    apply (frame_spec (l:=S (S (j + b))) sch frm ltac:(lia) sb). intro normal_start.
    apply (ready_frames m smaller v mu h k a r i t _ _ 1 sch frm cost ad);
      [lia|exact sb|assumption].
Qed.

Lemma class_frame m j b y :
  (forall k, k < m -> class_words k) -> spec1 j 0 m y ->
  spec1 (S (S (j + b))) 0 m (Fb (S b) y).
Proof.
  intros smaller first. destruct m as [|m]; [apply spec1_empty|].
  destruct first as (y' & k & [drop tick0] & sp).
  assert (sub : forall i, i < k -> class_words i) by (intros; apply smaller; lia).
  destruct (groups_run _ (tick_target (S (S (j + b))) 0) (fun z => pop (S1 >> z))
    (fun z => eq_refl) (j + b) 1 k sub (exit_pop k j b sub) j 1 y' [] b
    (le_n _) sp (Nat.le_0_l _) ltac:(cbn; lia) (pow_pos j)) as (x & u & g & sp').
  exists x, u. split; [|exact sp']. split; [pose proof (goes_bound g); lia|].
  intro z. via (descend_f b y (S1 >> z)).
  chain (tick0 (S0 >> S1 >> S0 >> x1n b (pop (S1 >> z)))).
  via (step_tick y' (x1n b (pop (S1 >> z)))). exact (g z).
Qed.

(* For the double root an all-ones string can have at most
   three digits. Take its base to be the immediate hit One 0. *)
Lemma class_ones m i :
  (forall k, k < m -> class_words k) -> i <= 2 ->
  spec1 (S i) 0 m (Fb (S i) blank).
Proof.
  intros smaller short.
  destruct (schedule_one 0 m blank 0 eq_refl ltac:(cbn; lia))
    as (v & mu & x0 & m0 & sch).
  rewrite <- x0, <- m0.
  refine (ready_frames m smaller v mu 0 _ 1 true i 0 _ (S i) 0 sch
    (frame_F _ _ _ _ _ _ (le_n _)) _ _ _ _ _).
  - lia.
  - intro. left. lia.
  - lia.
  - split; intros; lia.
  - cbn. lia.
Qed.

(* Value w followed by d low ones represents (w+1)*2^d - 1. *)
Definition suffix_ok (r : bool) j w d :=
  (r = true -> 4 <= j + d -> 16 * (S w * 2 ^ d) < 15 * (2 ^ j * 2 ^ d) + 16) /\
  (r = false -> 0 < j + d -> 2 * (S w * 2 ^ d) < 2 ^ j * 2 ^ d + 2).

Lemma suffix_odd r j w d :
  suffix_ok r (S j) (S (2 * w)) d -> suffix_ok r j w (S d).
Proof.
  unfold suffix_ok. rewrite !Nat.pow_succ_r'.
  replace (S (S (2 * w)) * 2 ^ d) with (S w * (2 * 2 ^ d)) by nia.
  replace (2 * 2 ^ j * 2 ^ d) with (2 ^ j * (2 * 2 ^ d)) by nia.
  intros [p q]. split; intros; [apply p|apply q]; auto; lia.
Qed.

Lemma suffix_even r j w d :
  suffix_ok r (S j) (2 * w) d -> suffix_ok r j w 0.
Proof.
  unfold suffix_ok. rewrite Nat.pow_succ_r', Nat.pow_0_r, !Nat.mul_1_r.
  pose proof (pow_pos d). intros [p q]. split; intros tag len.
  - specialize (p tag ltac:(lia)). nia.
  - specialize (q tag ltac:(lia)). nia.
Qed.

(* The word (4) occurs both one tick into (1,1) and at the B start. *)
Lemma four_spec m s : s <= 1 -> spec 0 s m (small 1).
Proof.
  intro hs. exists (One 1), 2. split.
  - exists (small 2), (m - 1). split; [exact (free_small 1 ltac:(lia) m)|].
    exists (small 3), (m - 1 - 1). split; [exact (free_small 2 ltac:(lia) _)|reflexivity].
  - cbn [bounds]. repeat split; cbn; lia.
Qed.

Lemma small_start m : spec1 0 0 m (sep blank).
Proof.
  exists (small 1), (m - 1). split; [exact (free_small 0 ltac:(lia) m)|].
  apply four_spec. lia.
Qed.

Lemma class_digits m r :
  (forall k, k < m -> class_words k) ->
  forall j w d, w < 2 ^ j -> suffix_ok r j w d ->
    spec1 (j + d) 0 m (sep (x1n d (dig j w (base r)))).
Proof.
  intros smaller j. induction j as [|j IH]; intros w d size legal.
  - assert (w = 0) by (cbn in size; lia). subst w.
    unfold suffix_ok in legal. rewrite Nat.pow_0_r, !Nat.mul_1_l in legal.
    destruct legal as [yes no]. destruct r, d as [|i].
    + exists (X1 blank), (m - 1). split; [exact (tick_zero blank m)|].
      exists (One 1), 0. split; [reflexivity|cbn [bounds]; repeat split; cbn; lia].
    + apply class_ones; [exact smaller|].
      destruct (Nat.le_gt_cases i 2); [assumption|].
      specialize (yes eq_refl ltac:(lia)).
      pose proof (pow_le 4 (S i) ltac:(lia)) as p. change (16 <= 2 ^ S i) in p. lia.
    + exact (small_start m).
    + specialize (no eq_refl ltac:(lia)).
      pose proof (pow_le 1 (S i) ltac:(lia)) as p. change (2 <= 2 ^ S i) in p. lia.
  - rewrite Nat.pow_succ_r' in size. destruct (parity w) as [z [-> | ->]].
    + pose proof (IH z 0 ltac:(lia) (suffix_even r j z d legal)) as prev.
      rewrite dig_even. destruct d as [|b].
      * rewrite Nat.add_0_r in *. exact (spec1_zero (spec1_spec prev)).
      * replace (S j + S b) with (S (S (j + 0 + b))) by lia.
        exact (class_frame m (j + 0) b _ smaller prev).
    + rewrite dig_odd, <- x1n_rot, Nat.add_succ_comm.
      apply IH; [lia|now apply suffix_odd].
Qed.

Lemma all_classes m : class_words m.
Proof.
  induction m as [m IH] using (well_founded_induction Nat.lt_wf_0).
  intros r j w [size [yes no]].
  assert (h : suffix_ok r j w 0).
  { unfold suffix_ok. rewrite Nat.pow_0_r, !Nat.mul_1_r, Nat.add_0_r.
    split; intros tag len; [specialize (yes tag len)|specialize (no tag len)]; lia. }
  pose proof (class_digits m r IH j w 0 size h) as sp.
  rewrite Nat.add_0_r in sp. exact sp.
Qed.

(* The actual right tape begins with 1010 and continues with blanks.
   It supplies as many step groups as we have fuel for. *)
Lemma safety_target : target (fun m f => forall z, safe m (f z)).
Proof.
  constructor.
  - intros m f k g p H z.
    pose proof (proj2 (p z) 0) as h. rewrite !Nat.sub_0_r in h. apply h, H.
  - intros f z. exists (f z). constructor.
Qed.

Lemma root_nonhalt l w :
  (forall m, spec l 0 m w) -> ~ halts tm (atB (X0 w) root).
Proof.
  intros sp [n halt].
  destruct (run _ safety_target (fun _ _ => root) (fun _ p _ => step_root p)
    (fun _ _ => eq_refl) 0 0 (S n) (fun m _ => all_classes m) (S n) (le_n _)
    l 0 w [] (S n) (Nat.le_0_l _) (sp _) (Nat.le_0_l _) (or_introl (le_n _))
    (Nat.le_0_l _) (Nat.le_0_l _) blank) as [d steps].
  exact (exceeds_halt tm _ d (S n) n halt (le_n _) steps).
Qed.

Definition initial_word := X1 (sep (dig 4 1 blank)).

Lemma start_A : multistep tm 527 c0 (atB (X0 initial_word) root).
Proof.
  apply multistep_c_spec. vm_compute. repeat rewrite <- const_unfold. reflexivity.
Qed.

Theorem nonhalt : ~ halts tm c0.
Proof.
  eapply skip_halts; [exact start_A|].
  apply (root_nonhalt 5). intro m.
  apply spec_one, spec1_spec.
  apply (all_classes m false 4 1).
  unfold good. cbn. repeat split; intros; try discriminate; lia.
Qed.

(* With the same table but starting in B the base is the word (4).
   Its next two ticks take it to (1,1,1), then to the hit (5). *)
Lemma start_B : multistep tm 62 (B ;; tape0) (atB (X0 (small 1)) root).
Proof.
  apply multistep_c_spec. vm_compute. repeat rewrite <- const_unfold. reflexivity.
Qed.

Lemma nonhalt_B : ~ halts tm (B ;; tape0).
Proof.
  eapply skip_halts; [exact start_B|]. apply (root_nonhalt 0).
  intro m. apply four_spec. lia.
Qed.

End M133770.

Module Relative.

Definition tm := Eval compute in
  (TM_from_str "1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB").

(* Map the states of the second machine back to the first. *)
Definition rename (q : Q) : Q :=
  match q with
  | A => B | B => C | C => D | D => E | E => F | F => A
  end.

Lemma rename_table : Perm tm M133770.tm rename.
Proof.
  split.
  - intros [] [] H; discriminate || reflexivity.
  - intros [] [] s d q H; inversion H; reflexivity.
Qed.

Theorem nonhalt : ~ halts tm c0.
Proof.
  intro H. exact (M133770.nonhalt_B (perm_halts tm M133770.tm rename A tape0 rename_table H)).
Qed.

End Relative.
