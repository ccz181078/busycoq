(* BB(6) 133770 and its state-B relative.
   BusyCoq proof following the mathematical argument in Javier De Jesus'
   bb6-block-words (https://github.com/javierdejesusda/bb6-block-words,
   commit 537df933b458cfd888134743bb1fee5cf66cacfe, Apache-2.0).
   Here we use the native BusyCoq tape, symbolic scans, a pointwise
   safety relation, and a shared midpoint split for the frame exits. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Lia Arith ZifyNat.
Import ListNotations.
Close Scope sym.
Local Open Scope nat_scope.

Module TM1.
Definition tm := Eval compute in (TM_from_str "1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA").

Module BWFrames.
(* Both half-tapes are nearest first. B scans the first symbol of r. *)
Definition add (p : side) := S0 >> S1 >> p.
Definition x0 p := add (add p).
Definition x1 (p : side) := S1 >> S1 >> S1 >> S1 >> p.
Definition ast (p r : side) := A ;; p {{S1}} r.
Definition bst (p r : side) := (S1 >> p) {{B}}> r.
Definition clock (r : side) := S1 >> S0 >> S1 >> S0 >> r.
Definition root := clock 0inf%sym.
Definition wA := x1 (add (x1 (x0 (x0 (x0 0inf%sym))))).
Definition wB := S1 >> S1 >> S1 >> 0inf%sym.
Definition entry p := bst (x0 p) root.

Ltac exact_run :=
  apply multistep_c_spec; vm_compute; repeat rewrite <- const_unfold; reflexivity.

Lemma start : c0 -[tm]->> 527 / entry wA.
Proof. exact_run. Qed.

Lemma start_B : (B,tape0) -[tm]->> 62 / entry wB.
Proof. exact_run. Qed.

Ltac run t := apply multistep_progress with (n:=t); exact_run.

Lemma root_step p :
  bst (add p) root -[tm]->+ ast (add (x1 p)) root.
Proof. run 36. Qed.

Lemma group_step p r :
  bst (add p) (x1 r) -[tm]->+ ast (add (x1 p)) r.
Proof. run 8. Qed.

Lemma group_pop p r :
  bst (add p) (S1 >> S1 >> S1 >> S0 >> r) -[tm]->+ bst (add (x1 p)) r.
Proof. run 9. Qed.

Lemma tick p r :
  bst p (clock r) -[tm]->+ bst (x0 p) r.
Proof. run 3. Qed.

Definition Al n c := exists d, c -[tm]->> n / d.

Lemma al_le m n a : n <= m -> Al m a -> Al n a.
Proof.
  intros H [d Hd].
  destruct (rewind_split' n (m-n) tm m a d Hd ltac:(lia)) as [e [He _]].
  exists e; exact He.
Qed.

(* Removing the same amount of fuel at both ends is allowed.  A
   zero-fuel path may end anywhere; no return is assumed. *)
Definition Goes m a k b :=
  k <= m /\ forall j, Al (k-j) b -> Al (m-j) a.

Lemma goes_steps m k a b :
  a -[tm]->+ b -> k <= m -> m <= S k -> Goes m a k b.
Proof.
  intros H K L. split; [exact K|].
  apply progress_multistep in H. destruct H as [n H].
  intros j [d D]. pose proof (multistep_trans _ _ _ _ _ _ H D) as W.
  eapply al_le; [ | exists d; exact W]. lia.
Qed.

Lemma goes_trans m k j a b c : Goes m a k b -> Goes k b j c -> Goes m a j c.
Proof. intros [H X] [K Y]. split; [lia|eauto]. Qed.

Lemma goes_low m k a b n :
  Goes m a k b -> n <= m -> Goes n a (n - (m-k)) b.
Proof.
  intros [K H] L. split; [lia|intros i P].
  specialize (H (m-n+i)). replace (m-(m-n+i)) with (n-i) in H by lia.
  apply H. now replace (k-(m-n+i)) with (n-(m-k)-i) by lia.
Qed.

Lemma goes_refl m c : Goes m c m c.
Proof. split; auto. Qed.

Lemma goes_zero a b : Goes 0 a 0 b.
Proof. split; [lia | intros; exists a; constructor]. Qed.

Definition TK p m q k :=
  k <= m-1 /\ forall r, Goes m (ast p (S1 >> r)) k (bst q (S1 >> r)).
Definition pad i (r : side) := [S1;S0]^^i *> r.
Definition three (r : side) := S1 >> S1 >> S1 >> r.
Definition HT p m q k :=
  k <= m-1 /\ forall i r, Goes m (ast p (clock (pad i (three r))))
                                k (bst q (clock (pad i r))).

Lemma digit_zero p r : ast (x0 p) r -[tm]->+ bst (x1 p) r.
Proof. run 6. Qed.

Lemma digit_one p r : ast (x1 p) r -[tm]->+ ast p (clock r).
Proof. run 3. Qed.

Lemma goes_carry p m q k r s :
  Goes m (ast p (clock r)) k (bst q (clock s)) ->
  Goes m (ast (x1 p) r) k (bst (x0 q) s).
Proof.
  intro H. eapply goes_trans.
  - eapply goes_steps with (k:=m); [apply digit_one | lia | lia].
  - eapply goes_trans; [exact H | eapply goes_steps; [apply tick | lia | lia]].
Qed.

Lemma tk_zero p m : TK (x0 p) m (x1 p) (m-1).
Proof.
  split; [lia | intro r; eapply goes_steps; [apply digit_zero | lia | lia]].
Qed.

Lemma tk_one p m q k : TK p m q k -> TK (x1 p) m (x0 q) k.
Proof.
  intros [H K]. split; [exact H | intro r; apply goes_carry; apply K].
Qed.

Lemma ht_one p m q k : HT p m q k -> HT (x1 p) m (x0 q) k.
Proof.
  intros [H K]. split; [exact H | intros i r; apply goes_carry; exact (K (S (S i)) r)].
Qed.

Lemma tick_11 m : TK (add 0inf%sym) m wB (m-1).
Proof. split; [lia | intro r; apply goes_steps; [run 6 | lia | lia]]. Qed.

Lemma tick_4 m : TK wB m (x0 0inf%sym) (m-1).
Proof. split; [lia | intro r; apply goes_steps; [run 8 | lia | lia]]. Qed.

Definition pairs i (r : side) := [S1;S1]^^i *> r.
Definition revpad i (r : side) := [S0;S1]^^i *> r.
Lemma revpad_plus n k r : revpad (n+k) r = revpad n (revpad k r).
Proof. unfold revpad. now rewrite lpow_add, Str_app_assoc. Qed.

Definition narrow p := add (S1 >> add p).

Lemma hit_single k i r :
  ast (pairs k 0inf%sym) (clock (pad i (three r))) -[tm]->+
    bst (revpad (k+3) 0inf%sym) (clock (pad i r)).
Proof.
  rewrite Nat.add_comm.
  eapply progress_evstep_trans with (c':=bst 0inf%sym (pad (3+k) (clock (pad i r)))).
  - unfold ast, bst, pairs, clock, pad, three. es' k i & r.
  - generalize (clock (pad i r)). intro s. unfold bst, pad, revpad. es' k & s.
Qed.

Lemma hit_two k i r :
  ast (narrow (pairs k 0inf%sym)) (clock (pad i (three r))) -[tm]->+
    bst (x0 (pairs (k+3) 0inf%sym)) (clock (pad i r)).
Proof.
  rewrite Nat.add_comm. unfold ast, bst, narrow, x0, add, pairs, clock, pad, three. es' k i & r.
Qed.

Definition power (f : side -> side) := fun n => Nat.iter n f.

Lemma hit_one_HT k m :
  HT (pairs k 0inf%sym) m (revpad (k+3) 0inf%sym) (m-1).
Proof.
  split; [lia | intros i r; eapply goes_steps; [apply hit_single | lia | lia]].
Qed.

Lemma hit_two_HT k d m :
  HT (power x1 d (narrow (pairs k 0inf%sym))) m
     (power x0 d (x0 (pairs (k+3) 0inf%sym))) (m-1).
Proof.
  induction d; [ | now apply ht_one].
  split; [lia | intros i r; eapply goes_steps; [apply hit_two | lia | lia]].
Qed.

Definition pop (r : side) := three (S0 >> r).
Definition cst (p r : side) := (S1 >> p) {{C}}> r.
Definition run1 := power x1.
Definition frF b p := add (run1 b (add p)).
Definition frG b p := add (S1 >> run1 b (add p)).
Definition frH b p := add (S1 >> S1 >> run1 b (add p)).

Lemma run1_one b p : run1 b (S1 >> p) = S1 >> run1 b p.
Proof.
  induction b; [reflexivity | ].
  change (x1 (run1 b (S1 >> p)) = S1 >> x1 (run1 b p)).
  now rewrite IHb.
Qed.
Lemma run1_more b p : run1 b (x1 p) = x1 (run1 b p).
Proof. unfold x1. now rewrite !run1_one. Qed.

Lemma run1_pow b p : run1 b p = [S1;S1;S1;S1]^^b *> p.
Proof. now induction b; [ | cbn; rewrite <- IHb]. Qed.

Ltac descent b p r :=
  unfold ast, frF, frG, frH, add, clock, pop, three;
  rewrite !run1_pow; es' b & p r.

Lemma descF b p r :
  ast (frF (1+b) p) r -[tm]->+ ast p (clock (run1 b (pop r))).
Proof. descent b p r. Qed.

Lemma descG b p r :
  ast (frG b p) r -[tm]->+ ast p (clock (run1 b (S0 >> r))).
Proof. descent b p r. Qed.

Lemma descH b p r :
  ast (frH b p) r -[tm]->+ ast p (clock (run1 b (S1 >> S0 >> r))).
Proof. descent b p r. Qed.

Lemma goes_pre m k a b c :
  a -[tm]->+ b -> Goes m b k c -> Goes m a k c.
Proof. intros H K. eapply goes_trans; [eapply goes_steps; [exact H| | ] | exact K]; lia. Qed.

Lemma goes_post m k a b c :
  Goes m a k b -> b -[tm]->+ c -> Goes m a k c.
Proof. intros H K. eapply goes_trans; [exact H | eapply goes_steps; [exact K| | ]]; lia. Qed.

Lemma enter_tick p m q k a r :
  a -[tm]->+ ast p (clock r) -> TK p m q k ->
  Goes m a k (bst (x0 q) r).
Proof.
  intros H [_ K]. eapply goes_pre; [exact H | ].
  eapply goes_post; [apply K | apply tick].
Qed.

Lemma enter_hit p m q k a r :
  a -[tm]->+ ast p (clock (three r)) -> HT p m q k ->
  Goes m a k (bst (x0 q) r).
Proof.
  intros H [_ K]. eapply goes_pre; [exact H | ].
  eapply goes_post; [exact (K 0 r) | apply tick].
Qed.

Section Frames.
Variables (V : nat -> side) (fuel : nat -> nat).
Definition normal t := TK (V t) (fuel t) (V (S t)) (fuel (S t)).
Definition hit t := HT (V t) (fuel t) (V (S t)) (fuel (S t)).
Definition clear T U := forall t, T <= t -> t < U -> normal t.

(* After the first tick, a frame has just three possible continuations:
   1110, 0 or 10 following its run of step groups. *)
Definition load i T r := bst (x0 (V T)) (run1 i r).
Definition down T a i r := Goes (fuel T) a (fuel (S T)) (load i (S T) r).

Lemma downF b T r : normal T -> down T (ast (frF (S b) (V T)) r) b (pop r).
Proof. intro H. eapply enter_tick; [apply descF|exact H]. Qed.
Lemma downG b T r : normal T -> down T (ast (frG b (V T)) r) b (S0 >> r).
Proof. intro H. eapply enter_tick; [apply descG|exact H]. Qed.
Lemma downH b T r : normal T -> down T (ast (frH b (V T)) r) b (S1 >> S0 >> r).
Proof. intro H. eapply enter_tick; [apply descH|exact H]. Qed.

Lemma downFG b T r : hit T -> down T (ast (frF (S b) (V T)) r) b (S0 >> r).
Proof.
  intro H. eapply enter_hit; [ |exact H].
  pose proof (descF b (V T) r) as P. unfold pop,three in P. now rewrite !run1_one in P.
Qed.
Lemma downGH b T r : hit T -> down T (ast (frG (S b) (V T)) r) b (S1 >> S0 >> r).
Proof. intro H. eapply enter_hit; [rewrite run1_one; apply descG|exact H]. Qed.

Lemma b0 p r : bst p (S0 >> r) -[tm]->+ cst (S1 >> p) r.
Proof. run 0. Qed.
Lemma b10 p r : bst p (S1 >> S0 >> r) -[tm]->+ bst (add p) r.
Proof. run 1. Qed.
Lemma c1 p r : cst (S1 >> add p) (S1 >> r) -[tm]->+ bst (add (S1 >> p)) (S1 >> r).
Proof. run 5. Qed.
Lemma c0_rule p r : cst (S1 >> add p) (S0 >> r) -[tm]->+ ast (x1 p) r.
Proof. run 5. Qed.

Lemma load_step i T r : load (S i) T r = load i T (x1 r).
Proof. unfold load. now rewrite run1_more. Qed.

(* Split the 2^i-1 internal ticks about their midpoint. *)
Lemma run_clear i T U r : S U = T + 2^i -> clear T U ->
  Goes (fuel T) (load i T r) (fuel U) (bst (frF i (V U)) r).
Proof.
  revert T U r. induction i as [|i IH]; intros T U r E K.
  - cbn in E. replace U with T by lia. apply goes_refl.
  - rewrite Nat.pow_succ_r' in E.
    set (M := T+2^i-1). assert (L:S M=T+2^i) by (unfold M;lia).
    rewrite load_step. eapply goes_trans; [apply (IH T M); [lia|intros t A B; apply K;lia]|].
    eapply goes_pre; [apply group_step|].
    eapply goes_trans; [apply downF, K;lia|].
    eapply goes_post; [apply IH; [lia|intros t A B; apply K;lia]|apply group_pop].
Qed.

Lemma finish b T U r p q : U = T + 2^b -> clear (S T) U ->
  down T p b r -> bst (frF b (V U)) r -[tm]->+ q ->
  Goes (fuel T) p (fuel U) q.
Proof.
  intros E N H P. eapply goes_trans; [exact H|].
  eapply goes_post; [apply run_clear; [lia|exact N]|exact P].
Qed.

Definition single T U h :=
  hit h /\ forall t, T <= t -> t < U -> t <> h -> normal t.

(* A single split handles both the normal continuation (next bit 1)
   and the call/late distinction (next bit 0). Keep the C state until
   that bit is actually known. *)
Definition branch b T U h r :=
  if Nat.ltb h (T+2^b) then cst (S1 >> frF b (V U)) r else bst (frG b (V U)) r.

Lemma branch1 b T U h r p m :
  Goes m p (fuel U) (branch b T U h (S1 >> r)) ->
  Goes m p (fuel U) (bst (frG b (V U)) (S1 >> r)).
Proof.
  unfold branch. destruct (Nat.ltb _ _); [intro K | trivial].
  eapply goes_post; [exact K | apply c1].
Qed.

Lemma front b T M r : S M = T + 2^b -> clear T M ->
  Goes (fuel T) (load (S b) T r) (fuel M) (ast (frF (S b) (V M)) r).
Proof.
  intros E K. rewrite load_step. eapply goes_post;
    [apply run_clear; [exact E|exact K]|apply group_step].
Qed.

Definition passes b := forall T U h r, S U = T + 2^(S b) -> T <= h -> h < U ->
  single T U h ->
  Goes (fuel T) (load (S b) T r) (fuel U) (branch b T U h r).

(* Whether the first hit is at the midpoint or before it, its effect
   immediately after the midpoint is exactly the same. *)
Lemma cross b T M h r :
  (forall i,i<b -> passes i) -> S M=T+2^b -> T<=h -> h<=M -> single T (S M) h ->
  Goes (fuel T) (load (S b) T r) (fuel (S M)) (load b (S M) (S0 >> r)).
Proof.
  intros IH E A B [H K]. destruct (Nat.eq_dec h M) as [->|N].
  - eapply goes_trans; [apply front; [exact E|intros t I J;apply K;lia]|apply downFG,H].
  - destruct b as [|b]; [cbn in E;lia|]. rewrite load_step. eapply goes_trans.
    + apply (branch1 b T M h), IH; try lia. split; [exact H|intros t I J;apply K;lia].
    + eapply goes_pre; [apply group_step|apply downG,K;lia].
Qed.

Lemma run_single b : passes b.
Proof.
  induction b as [b IH] using lt_wf_ind. intros T U h r E A B [H K].
  rewrite Nat.pow_succ_r' in E. set (M:=T+2^b-1).
  assert (L:S M=T+2^b) by (unfold M;lia).
  unfold branch. destruct (Nat.ltb_spec h (T+2^b)).
  - eapply goes_trans; [apply (cross b T M h r IH L A); [lia|split;[exact H|intros t I J;apply K;lia]]|].
    eapply goes_post; [apply run_clear; [lia|intros t I J;apply K;lia]|apply b0].
  - eapply goes_trans; [apply front; [exact L|intros t I J;apply K;lia]|].
    destruct b as [|b]; [cbn in E,L;lia|].
    eapply goes_trans; [apply downF,K;lia|].
    eapply goes_post; [ | apply (group_pop (S1 >> run1 b (add (V U))) r)].
    apply (branch1 b (S M) U h), IH; try lia.
    split; [exact H|intros t I J;apply K;lia].
Qed.

(* Keep all choices of the new base independent of the unknown right
   tail. A step group appends 1111 and a pop group appends 1110. *)
(* The leading 1 is implicit, including at the end of a context. *)
Definition trailer (x : bool) r :=
  S1 >> S1 >> (if x then S1 else S0) >> S1 >> r.
Fixpoint ctx (gs:list bool) r :=
  match gs with [] => r | b::gs' => trailer b (ctx gs' r) end.

Lemma ctx_app gs xs r : ctx (gs ++ xs) r = ctx gs (ctx xs r).
Proof. induction gs as [|[] gs IH]; cbn; now rewrite ?IH. Qed.

Definition family := side -> Q * tape.
Definition born m (a : family) n lo hi :=
  exists e gs i, e + 2 + List.length gs = n /\ lo < i /\ i <= hi /\
    ((forall r, Goes m (a r) (fuel i)
         (bst (x0 (run1 e (add (V i)))) (S1 >> ctx gs r))) \/
     (forall r, Goes m (a r) (fuel i)
         (ast (run1 (S e) (add (V i))) (S1 >> ctx gs r)))).

Lemma born_lift (x : bool) m k (a b : family) n lo hi hi' :
  (forall r, Goes m (a r) k (b (trailer x r))) ->
  born k b n lo hi -> hi <= hi' ->
  born m a (S n) lo hi'.
Proof.
  intros H (e & gs & i & E & L & U & K) D.
  exists e, (gs ++ [x]), i. rewrite List.length_app. cbn.
  split; [lia | split; [lia | split; [lia | ]]].
  destruct K as [K|K]; [left|right]; intro r; rewrite ctx_app;
    eapply goes_trans; [apply H | destruct x; apply K | apply H | destruct x; apply K].
Qed.

(* Two hits either return an H frame (second hit no earlier than L),
   or the new base is already known. Its height is fixed, so there is
   no additional choice of a height in the H case. *)
Definition twice m (a:family) b L U h :=
  (L <= h /\ forall r, Goes m (a r) (fuel U) (bst (frH b (V U)) (S1 >> r))) \/
  born m a (S (S b)) h U.

Lemma second_exit m a b L U h M : L <= M+2^b -> h < U ->
  (forall r, Goes m (a r) (fuel U) (branch b M U h (S0 >> S1 >> r))) ->
  twice m a b L U h.
Proof.
  intros E Y G. unfold branch in G. destruct (Nat.ltb_spec h (M+2^b)).
  - right. exists b, (@nil bool), U. cbn [List.length].
    split; [lia|split; [lia|split; [lia|]]]. right. intro r.
    eapply goes_post; [apply G|apply (c0_rule (run1 b (add (V U))) (S1 >> r))].
  - left. split; [lia|]. intro r.
    eapply goes_post; [eapply goes_post; [apply G|apply b0]|apply c1].
Qed.

Definition many i T r := load i T (S1 >> r).

Lemma after_pop m a b L U h M :
  (forall r, Goes m (a r) (fuel M) (many (S (S b)) M (trailer false r))) ->
  twice (fuel M) (many (S (S b)) M) b (M+2^(S b)) U h ->
  L <= M+2^(S b) -> twice m a (S b) L U h.
Proof.
  intros P [[Y G]|K] H.
  - left. split; [lia|]. intro r. eapply goes_trans; [apply P|].
    eapply goes_post; [apply G | apply (group_pop (S1 >> S1 >> run1 b (add (V U))) (S1 >> r))].
  - right. eapply born_lift; [exact P|exact K|lia].
Qed.

Lemma run_double b T U h k :
  S U = T + 2^(S (S b)) -> T <= h -> h < k -> k < U ->
  hit h -> hit k -> (forall t, T <= t -> t < U -> t <> h -> t <> k -> normal t) ->
  twice (fuel T) (many (S (S b)) T) b (T+2^(S b)) U k.
Proof.
  revert T U h k. induction b as [b IH] using lt_wf_ind.
  intros T U h k E A B C H K N. rewrite Nat.pow_succ_r' in E.
  set (M:=T+2^(S b)-1).
  assert (Em : S M=T+2^(S b)) by (unfold M;lia).
  assert (F : U=M+2*2^b) by (rewrite Nat.pow_succ_r' in E,Em;lia).
  destruct (lt_dec k M) as [Y|Y].
  - destruct b as [|b]; [cbn in Em;lia|]. right.
    destruct (IH b ltac:(lia) T M h k Em A B Y H K ltac:(intros t I J;apply N;lia))
      as [[D G]|D].
    + exists (S b), (@nil bool), (M+2^(S b)). cbn [List.length].
      split; [lia|split; [lia|split; [lia|]]]. left. intro r.
      unfold many. rewrite load_step. eapply goes_trans; [apply (G (three (S1 >> r)))|].
      eapply goes_pre; [apply group_step|].
      eapply finish with (b:=S b); [lia | intros t I J;apply N;lia | apply downH,N;lia | apply b10].
    + eapply born_lift with (x:=true); [ |exact D|lia].
      intro r. unfold many. rewrite load_step. apply goes_refl.
  - destruct (Nat.eq_dec k M).
    + subst k. right. exists b, (@nil bool),(M+2^b). cbn [List.length].
      split; [lia|split; [lia|split; [lia|]]]. left. intro r.
      unfold many. rewrite load_step. eapply goes_trans.
      * apply (branch1 b T M h),run_single; try lia.
        split; [exact H|intros t I J W;apply N;lia].
      * eapply goes_pre; [apply (group_step (S1 >> run1 b (add (V M))) (S1 >> r))|].
        eapply finish with (b:=b); [lia|intros t I J;apply N;lia|apply downGH,K|apply b10].
    + destruct (le_dec h M) as [W|W].
      * apply second_exit with (M:=S M); [lia|lia|].
        intro r. eapply goes_trans.
        -- apply (cross _ _ _ h _ (fun i _=>run_single i) Em A W).
           split; [exact H|intros t I J W0;apply N;lia].
        -- apply run_single; try lia. split; [exact K|intros t I J W0;apply N;lia].
      * destruct b as [|b]; [cbn in F;lia|].
        apply after_pop with (M:=S M); [ | |lia].
        -- intro r. eapply goes_trans; [apply front; [exact Em|intros t I J;apply N;lia]|].
           apply downF,N;lia.
        -- apply (IH b ltac:(lia) (S M) U h k); try lia; auto.
           intros t I J;apply N;lia.
Qed.

End Frames.
End BWFrames.

Module BWSchedule.
Import BWFrames.

Lemma ple i j : i <= j -> 2^i <= 2^j.
Proof. apply Nat.pow_le_mono_r. lia. Qed.

Lemma power_more f n p : power f n (f p) = f (power f n p).
Proof. induction n; [reflexivity | exact (f_equal f IHn)]. Qed.

Definition root_word (b : bool) := if b then add 0inf%sym else 0inf%sym.
Definition bit (b : bool) := if b then 1 else 0.
Definition block (b : bool) k := pairs (2*k + bit b) 0inf%sym.

Lemma block_shift b k d : run1 d (block b k) = block b (d+k).
Proof.
  induction d; [reflexivity | ].
  change (x1 (run1 d (block b k)) = block b (S d+k)). rewrite IHd. unfold block.
  replace (2*(S d+k)+bit b) with (S (S (2*(d+k)+bit b))) by lia. reflexivity.
Qed.

Lemma block_false k : block false k = run1 k 0inf%sym.
Proof.
  replace k with (k+0) at 1 by lia. rewrite <-block_shift. reflexivity.
Qed.

Lemma revpad_code k p : revpad (2*k) p = power x0 k p.
Proof.
  induction k; [reflexivity | ].
  replace (2*S k) with (S (S (2*k))) by lia.
  change (x0 (revpad (2*k) p) = x0 (power x0 k p)). now rewrite IHk.
Qed.

Lemma hit_block b k m :
  HT (block b k) m (power x0 (S (k+bit b)) (root_word (negb b))) (m-1).
Proof.
  rewrite <-revpad_code. unfold block.
  replace (revpad (2*S (k+bit b)) (root_word (negb b))) with
      (revpad (2*k+bit b+3) 0inf%sym); [apply hit_one_HT | ].
  destruct b; unfold bit, root_word; cbn [negb].
  - now replace (2*k+1+3) with (2*S (k+1)) by lia.
  - replace (2*k+0+3) with (2*S(k+0)+1) by lia. now rewrite revpad_plus.
Qed.

Lemma hit_pair b k d m :
  HT (run1 d (narrow (block b k))) m
     (power x0 (S d) (block (negb b) (S (k+bit b)))) (m-1).
Proof.
  unfold block. replace (2*S(k+bit b)+bit (negb b)) with (2*k+bit b+3) by
    (destruct b; unfold bit; cbn [negb]; lia).
  change (power x0 (S d) (pairs (2*k+bit b+3) 0inf%sym))
    with (x0 (power x0 d (pairs (2*k+bit b+3) 0inf%sym))).
  rewrite <- power_more. apply hit_two_HT.
Qed.

Inductive form := One (a:nat) | Two (b:bool) (k d:nat).
Definition word f := match f with
  | One a => block false a
  | Two b k d => run1 d (narrow (block b k))
  end.
Definition bounds f l x := match f with
  | One a => S l <= a /\ x + 2^l <= 4*2^a /\ 2^a + 2 <= 2*x
  | Two b k d => l <= k+d /\ x + 2^l <= 4*2^(k+d) /\ 2 <= k
  end.

Fixpoint path n m p q :=
  match n with
  | 0 => p = q
  | S i => exists r k, TK p m r k /\ path i k r q
  end.
Definition Sp l s m p := exists f n, path n m p (word f) /\ bounds f l (S n + s).
Definition Sp1 l s m p := exists q k, TK p m q k /\ Sp l (S s) k q.

Lemma path_low n m k p q : path n m p q -> k <= m -> path n k p q.
Proof.
  revert p m k. induction n; intros p m k H K; [exact H | ].
  destruct H as (r & j & [A B] & L). exists r, (k-(m-j)).
  split; [split; [lia | intro s; apply goes_low; auto] | apply (IHn r j); auto; lia].
Qed.

Lemma path_one n m p q : path n m p q -> path (2*n) m (x1 p) (x1 q).
Proof.
  revert m p. induction n; intros m p H.
  - now rewrite (H : p = q).
  - destruct H as (r & k & K & L). replace (2*S n) with (S (S (2*n))) by lia.
    exists (x0 r), k. split; [now apply tk_one | ].
    exists (x1 r), (k-1). split; [apply tk_zero | ].
    apply IHn, (path_low n k); auto; lia.
Qed.

Lemma path_empty n p q : path (S n) 0 p q.
Proof.
  revert p. induction n; intro p; exists q, 0;
    split; [split; [lia|intro r;apply goes_zero]|reflexivity|
            split; [lia|intro r;apply goes_zero]|apply IHn].
Qed.

Definition up f := match f with One a => One (S a) | Two b k d => Two b k (S d) end.
Lemma word_up f : word (up f) = x1 (word f).
Proof. destruct f; cbn [up word]; [rewrite !block_false|]; reflexivity. Qed.
Lemma sp1_sp l s m p : Sp1 l s m p -> Sp l s m p.
Proof.
  intros (q & k & K & f & n & H & B). exists f, (S n).
  split; [exists q, k; auto | replace (S (S n)+s) with (S n+S s) by lia; exact B].
Qed.

(* A leading one doubles the number of ticks to the next hit. The
   elapsed ticks and free interval may change if they fit this budget. *)
Lemma lift l s m p j t k :
  Sp l s m p -> k<=m -> j<=S l -> 2*s<=t ->
  t+2^j<=1+2*(s+2^l) -> Sp j t k (x1 p).
Proof.
  intros (f & n & K & H) D A B C. exists (up f), (2*n).
  split; [rewrite word_up; apply path_one,(path_low n m); auto|].
  destruct f; cbn [bounds up] in *; rewrite ?Nat.add_succ_r, !Nat.pow_succ_r'; lia.
Qed.
Lemma sp_one l m p : Sp l 0 m p -> Sp (S l) 0 m (x1 p).
Proof. intro H. apply (lift _ _ _ _ _ _ _ H); rewrite ?Nat.pow_succ_r'; lia. Qed.
Lemma lead0 l s m p j t :
  Sp l s m p -> j<=S l -> 2*s<=S t ->
  t+2^j<=2*(s+2^l) -> Sp1 j t m (x0 p).
Proof.
  intros H J S T. exists (x1 p),(m-1). split; [apply tk_zero|].
  apply (lift _ _ _ _ _ _ _ H); lia.
Qed.

Lemma sp_one_n e l m p : Sp l 0 m p -> Sp (l+e) 0 m (run1 e p).
Proof.
  intro K. induction e; [now rewrite Nat.add_0_r | rewrite Nat.add_succ_r; now apply sp_one].
Qed.
Lemma sp_zero_n e l s m p : Sp l s m p -> s <= 1 -> Sp (l+e) s m (power x0 e p).
Proof.
  intros K D. induction e; [now rewrite Nat.add_0_r | rewrite Nat.add_succ_r; apply sp1_sp,(lead0 _ _ _ _ _ _ IHe); rewrite ?Nat.pow_succ_r';lia].
Qed.
Lemma tk_one_n e p m q k : TK p m q k -> TK (run1 e p) m (power x0 e q) k.
Proof. intro K. induction e; [exact K | now apply tk_one]. Qed.

Lemma sp_empty l s p : Sp l s 0 p.
Proof.
  assert (P : forall i, i < 2^i).
  { intro i. induction i; [cbn;lia | rewrite Nat.pow_succ_r'; lia]. }
  pose proof (P (l+s)). pose proof (ple l (l+s) ltac:(lia)).
  exists (One (S (l+s))), (S (2^ (l+s))).
  split; [apply path_empty | cbn [bounds]; rewrite Nat.pow_succ_r'; lia].
Qed.

Definition free (P:nat->side) n := forall t, t<n -> forall m, TK (P t) m (P (S t)) (m-1).
Definition next_digit (P:nat->side) j :=
  (if Nat.eqb (j mod 2) 0 then x0 else x1) (P (j/2)).
Fixpoint digits d P :=
  match d with 0 => P | S i => next_digit (digits i P) end.

Lemma next_even P j : next_digit P (2*j) = x0 (P j).
Proof.
  unfold next_digit.
  replace (2*j mod 2) with 0 by lia. replace (2*j/2) with j by lia. reflexivity.
Qed.
Lemma next_odd P j : next_digit P (S (2*j)) = x1 (P j).
Proof.
  unfold next_digit.
  replace (S (2*j) mod 2) with 1 by lia. replace (S (2*j)/2) with j by lia. reflexivity.
Qed.
Lemma free_next P n : free P n -> free (next_digit P) (S (2*n)).
Proof.
  intros H t E m.
  remember (t/2) as j.
  destruct (Nat.eq_dec (t mod 2) 0).
  - replace t with (2*j) by lia. rewrite next_even,next_odd. apply tk_zero.
  - replace t with (S (2*j)) by lia. replace (S (S (2*j))) with (2*S j) by lia.
    rewrite next_odd,next_even. apply tk_one, H; lia.
Qed.

(* Carry a (possibly nonconstant) high word through d binary digits.
   The same induction gives both endpoints and the whole normal run. *)
Lemma countdown d P n : free P n ->
  exists g, S g = 2^d * S n /\ free (digits d P) g /\
    digits d P 0 = power x0 d (P 0) /\ digits d P g = run1 d (P n).
Proof.
  intros H. induction d as [|d [g [E [F [L R]]]]].
  - exists n. split; [cbn;lia|now split].
  - exists (S (2*g)). rewrite Nat.pow_succ_r', <-Nat.mul_assoc.
    split; [lia|]. split; [now apply free_next|].
    cbn [digits]. now rewrite (next_even _ 0), next_odd, L, R.
Qed.

Definition dig d v p := digits d (fun _ => p) v.

Lemma dig_zero d p : dig d 0 p = power x0 d p.
Proof. unfold dig. now destruct (countdown d (fun _ => p) 0 ltac:(intros i I;lia)) as (? & _ & _ & ? & _). Qed.

Lemma digit_increment d v p m :
  S v < 2^d -> TK (dig d v p) m (dig d (S v) p) (m-1).
Proof.
  intro H. destruct (countdown d (fun _ => p) 0 ltac:(intros i I;lia)) as (g & L & R & _).
  apply R. lia.
Qed.

Definition chain4 t :=
  match t with
  | 0 => add 0inf%sym
  | 1 => wB
  | 2 => x0 0inf%sym
  | _ => x1 0inf%sym
  end.
Lemma free_chain4 : free chain4 3.
Proof.
  intros [|[|[|t]]] H m; [apply tick_11|apply tick_4|apply tk_zero|lia].
Qed.

Record Bas V u t1 t2 a r : Prop := {
  bas_lt : t1 < t2;
  bas_hit1 : hit V u t1;
  bas_hit2 : hit V u t2;
  bas_ok : forall t, t < t2 + 4*2^a -> t <> t1 -> t <> t2 -> normal V u t;
  bas_dig : forall v, v < 4*2^a -> V (S t2+v) = dig (S (S a)) v (root_word r);
  bas_word : exists b k, V t2 = block b k /\ a <= k /\ 2 <= k /\ S t2 + 2*2^a <= 4*2^k;
  bas_up : S t2 <= 6*2^a;
  bas_pos : 1 <= a
}.
Arguments bas_lt {_ _ _ _ _ _}.
Arguments bas_hit1 {_ _ _ _ _ _}.
Arguments bas_hit2 {_ _ _ _ _ _}.
Arguments bas_ok {_ _ _ _ _ _}.
Arguments bas_dig {_ _ _ _ _ _}.
Arguments bas_word {_ _ _ _ _ _}.
Arguments bas_up {_ _ _ _ _ _}.
Arguments bas_pos {_ _ _ _ _ _}.

Lemma bas_dec V u t1 t2 a r (B : Bas V u t1 t2 a r) i j :
  i < j -> j <= t2 + 4*2^a -> u j <= u i - 1.
Proof.
  assert (D : forall t, t < t2 + 4*2^a -> u (S t) <= u t - 1).
  { intros t H. destruct (Nat.eq_dec t t1), (Nat.eq_dec t t2); subst;
      first [exact (proj1 (bas_hit1 B)) | exact (proj1 (bas_hit2 B))
            | exact (proj1 (bas_ok B t H ltac:(lia) ltac:(lia)))]. }
  induction j; intros E F; [lia | ].
  specialize (D j ltac:(lia)). destruct (Nat.eq_dec j i); [subst; exact D | ].
  specialize (IHj ltac:(lia) ltac:(lia)); lia.
Qed.

Definition after_hit P g a r j :=
  if Nat.leb j g then P j else dig (S (S a)) (j - S g) (root_word r).

End BWSchedule.

Module BWBounds.
Import BWFrames BWSchedule.

(* A single-block hit and a two-level hit differ only in the high word
   used between them. The next hit is always a single block. *)
Lemma schedule n m p w d P s j a b k :
  path n m p w -> free P s ->
  (forall y, HT w y (power x0 d (P 0)) (y-1)) ->
  run1 d (P s) = block b k -> j = n + 2^d*S s -> k+bit b = S a ->
  2 <= k -> S j + 2*2^a <= 4*2^k -> S j <= 6*2^a -> 1 <= a ->
  exists V u, V 0 = p /\ u 0 = m /\ Bas V u n j a (negb b).
Proof.
  intros H F K Y E J A B C D.
  destruct (countdown d P s F) as (g & L & R & X & Z). rewrite Y in Z.
  rewrite <- L in E. subst j. rewrite <- X in K.
  set (W:=digits d P) in *.
  assert (I:a<=k) by (destruct b;unfold bit in J;lia).
  enough (exists V u, V 0 = p /\ u 0 = m /\ Bas V u n (n+S g) a (negb b) /\
                     V (n+S g)=block b k) as (V&u&E&U&G&_) by (exists V,u;auto).
  revert m p H B C. induction n; intros m p H B C.
  - change (p=w) in H. subst p. cbn [Nat.add] in B,C |- *.
    pose (V := fun t => match t with 0 => w | S i => after_hit W g a (negb b) i end).
    pose (u := fun t => m-t).
    assert (V1 : forall t, t <= g -> V (S t) = W t).
    { intros t E. unfold V,after_hit. now rewrite (proj2 (Nat.leb_le t g) E). }
    assert (V2 : forall v, V (S (S g)+v) = dig (S (S a)) v (root_word (negb b))).
    { intro v. change (after_hit W g a (negb b) (S g + v) = dig (S (S a)) v (root_word (negb b))).
      unfold after_hit. rewrite (proj2 (Nat.leb_gt (S g+v) g) ltac:(lia)).
      now replace (S g+v-S g) with v by lia. }
    assert (U : forall t, u (S t) = u t-1) by (intro t;unfold u;lia).
    exists V, u. split; [reflexivity | split; [unfold u; lia| ]].
    assert (H:V (S g)=block b k) by (rewrite V1 by lia;exact Z).
    split; [|exact H]. constructor; try lia.
    + unfold hit; rewrite U,V1 by lia; apply K.
    + unfold hit. rewrite (U (S g)),H. specialize (V2 0).
      rewrite Nat.add_0_r,dig_zero,<-J in V2. rewrite V2. apply hit_block.
    + intros [|t] E AA BB; [lia|]. unfold normal. rewrite (U (S t)).
      destruct (lt_dec t g).
      * rewrite !V1 by lia. apply R; lia.
      * replace (S t) with (S (S g)+(t-S g)) by lia.
        rewrite V2. replace (S (S (S g)+(t-S g))) with (S (S g)+S (t-S g)) by lia.
        rewrite V2. apply digit_increment. rewrite !Nat.pow_succ_r'. lia.
    + intros; apply V2.
    + exists b,k;auto.
  - destruct H as (q&k'&H&G).
    destruct (IHn _ _ G ltac:(lia) ltac:(lia)) as (V&u&X0&Y0&O&P0).
    exists (fun t => match t with 0 => p | S i => V i end),
           (fun t => match t with 0 => m | S i => u i end).
    split; [reflexivity|]. split; [reflexivity|]. split; [|exact P0].
    constructor; try lia.
    + exact (bas_hit1 O).
    + exact (bas_hit2 O).
    + intros [|t] E AA BB; [unfold normal;now rewrite X0,Y0|apply (bas_ok O);lia].
    + exact (bas_dig O).
    + exists b,k. split;auto.
Qed.

Lemma schedule_one a n m p :
  path n m p (block false a) -> S n <= 4*2^a ->
  exists V u, V 0 = p /\ u 0 = m /\ Bas V u n (n+8*2^a) (S a) true.
Proof.
  intros H B.
  apply (schedule _ _ _ _ (S a) _ 3 _ _ false (S (S a)) H free_chain4);
    try (unfold bit; rewrite ?Nat.pow_succ_r';lia).
  - intro k. pose proof (hit_block false a k) as K. unfold bit in K. now rewrite Nat.add_0_r in K.
  - rewrite block_false. apply run1_more.
Qed.

Lemma schedule_two b k d n m p :
  path n m p (run1 d (narrow (block b k))) ->
  S n <= 4*2^(k+d) -> 2 <= k ->
  exists V u, V 0 = p /\ u 0 = m /\ Bas V u n (n+2^(S d)) (S (S (k+d))) b.
Proof.
  intros H B K. pose proof (ple (S d) (k+d) ltac:(lia)).
  pose proof (ple (k+d) (k+d+bit b) ltac:(lia)).
  rewrite <- (Bool.negb_involutive b).
  apply (schedule _ _ _ _ (S d) (fun _ => block (negb b) (S (k+bit b))) 0 _ _
           (negb b) (S (S (k+d+bit b))) H); try (rewrite ?Nat.pow_succ_r' in *; lia).
  - intros i E; lia.
  - intro; apply hit_pair.
  - rewrite block_shift. f_equal. lia.
  - destruct b; unfold bit; cbn [negb]; lia.
Qed.

Definition Call t1 t2 a r T i :=
  i = S (S a) /\ r = true /\ t1 < T /\ T < t2 /\ t2 <= T+2*2^a /\
  16*(T+4*2^a) <= 16*t2+15*(4*2^a).
Definition Rad t1 t2 a r l s :=
  forall T i, T+s <= 2^i -> 2^i <= T+2^l -> T <= t2 ->
    i <= a \/ (i = S a /\ T+2^i <= t2) \/ Call t1 t2 a r T i.

Lemma sp_bas l s m p :
  Sp l s m p -> s <= 1 ->
  exists V u t1 t2 a r, V 0 = p /\ u 0 = m /\ Bas V u t1 t2 a r /\
                         S (S l) <= a /\ Rad t1 t2 a r l s.
Proof.
  intros ([a|b k d] & n & P & [E [F G]]) D.
  - destruct (schedule_one a n m p P ltac:(lia)) as (V & u & X & Y & B).
    exists V,u,n,(n+8*2^a),(S a),true.
    split; [exact X|split; [exact Y|split; [exact B|split; [lia|]]]].
    intros T i L U Z. pose proof (ple _ _ E) as Q. rewrite Nat.pow_succ_r' in Q.
    destruct (le_dec i (S a)); [auto|]. right.
    destruct (Nat.eq_dec i (S (S a))) as [J|J].
    + subst i; left. rewrite !Nat.pow_succ_r' in *; lia.
    + destruct (Nat.eq_dec i (S (S (S a)))) as [I|I].
      * subst i. right. unfold Call. rewrite !Nat.pow_succ_r' in *.
        split; [reflexivity | split; [reflexivity | lia]].
      * pose proof (ple (S (S (S (S a)))) i ltac:(lia)) as W.
        rewrite !Nat.pow_succ_r' in W. lia.
  - destruct (schedule_two b k d n m p P ltac:(lia) G) as (V & u & X & Y & B).
    exists V,u,n,(n+2^(S d)),(S (S (k+d))),b.
    split; [exact X|split; [exact Y|split; [exact B|split; [lia|]]]].
    intros T i L U Z. left. destruct (le_dec i (S (S (k+d)))); [lia|].
    pose proof (ple (S d) (k+d) ltac:(lia)).
    pose proof (ple (S (S (S (k+d)))) i ltac:(lia)) as W.
    rewrite !Nat.pow_succ_r' in W. lia.
Qed.

Definition good r k v :=
  v < 2^k /\ (r=true -> 4<=k -> 16*v < 15*2^k) /\ (r=false -> 0<k -> 2*v < 2^k).
Definition class m := forall r k v, good r k v -> Sp1 k 0 m (add (dig k v (root_word r))).

Inductive Sta (V:nat->side) (t1 t2:nat) : nat -> nat -> side -> Prop :=
| stateF i T : T <= t1 -> Sta V t1 t2 i T (frF i (V T))
| stateG i T : t1 < T -> T <= t2 -> Sta V t1 t2 (S i) T (frG i (V T))
| stateH i T : t2 < T -> T <= t2+2^i -> Sta V t1 t2 (S (S i)) T (frH i (V T)).

Inductive Frame (V:nat->side) (t1 t2 a:nat) : nat -> nat -> side -> Prop :=
| enterF i T : T <= t1 -> Frame V t1 t2 a i T (frF (S i) (V T))
| enterG i T : t1 < T -> T <= t2 -> Frame V t1 t2 a i T (frG i (V T))
| enterH i T : t2 < T -> T+2^i <= t2+2*2^a -> Frame V t1 t2 a (S i) T (frH i (V T)).

Lemma sta_frame V t1 t2 a i T w :
  Sta V t1 t2 (S i) T w -> (t2<T -> i <= S a) -> Frame V t1 t2 a i T w.
Proof.
  intros H K. inversion H; subst; [now apply enterF|now apply enterG|].
  apply enterH; [assumption | ]. match goal with
  | |- _ + 2^?b <= _ => pose proof (ple b a ltac:(specialize (K ltac:(lia));lia));lia end.
Qed.

Lemma grow V t1 t2 a i T w : Sta V t1 t2 i T w -> (t2<T -> i <= S a) ->
  exists p, w = add p /\ Frame V t1 t2 a i T (add (x1 p)) /\ Sta V t1 t2 (S i) T (add (x1 p)).
Proof.
  intros H K. destruct H as [b T E|b T E F|b T E F].
  - exists (run1 b (add (V T))). split; [reflexivity | ].
    split; [apply enterF|apply stateF]; exact E.
  - exists (S1 >> run1 b (add (V T))). split; [reflexivity | ].
    split; [apply (enterG V t1 t2 a (S b))|apply (stateG V t1 t2 (S b))]; auto.
  - exists (S1 >> S1 >> run1 b (add (V T))). split; [reflexivity | ].
    specialize (K E). pose proof (ple (S b) a ltac:(lia)) as P.
    split; [apply (enterH V t1 t2 a (S b)) | apply (stateH V t1 t2 (S b))];
      rewrite ?Nat.pow_succ_r' in *; lia.
Qed.

Definition BornAge t2 a r i :=
  i <= t2+2*2^a \/ (r=true /\ 16*i <= 16*t2 + 15*(4*2^a)).
Definition allow t1 t2 a r i T :=
  i <= S a \/ Call t1 t2 a r T i.

Section Exit.
Variables (V:nat->side) (u:nat->nat) (t1 t2 a:nat) (r:bool).
Definition from (w:side) (R:side) := ast w (S1 >> R).
Definition Exit i T w :=
  (T <= t2 /\ (t2 < T+2^i -> i <= S a) /\ T+2^i <= t2+4*2^a /\
   exists w', Sta V t1 t2 (S i) (T+2^i) w' /\
     forall R, Goes (u T) (from w R) (u (T+2^i)) (bst w' (S1 >> R))) \/
  (exists lo hi, t2 <= lo /\ T <= lo /\ BornAge t2 a r hi /\
     born V u (u T) (from w) (S i) lo hi) \/
  (i=0 /\ T=t2 /\ w=frG 0 (V t2)).

Hypothesis B : Bas V u t1 t2 a r.

(* F and G share the same body, as do a first-tick hit in G and a
   normal tick in H. Select the trailer after the first tick. *)
Lemma exit_FG i T w : T < t2 -> allow t1 t2 a r i T ->
  (forall R, down V u T (from w R) i
    (if T <? t1 then pop (S1 >> R) else S0 >> S1 >> R)) ->
  Exit i T w.
Proof.
  intros X A P. pose proof (bas_lt B) as Y.
  assert (L : BornAge t2 a r (T+2^i)).
  { destruct A as [N|(E & K & _ & _ & _ & W)].
    - pose proof (ple _ _ N) as Q. rewrite Nat.pow_succ_r' in Q. left;lia.
    - subst i. right. split; [exact K | rewrite !Nat.pow_succ_r';lia]. }
  assert (Q : T+2^i <= t2+4*2^a) by (unfold BornAge in L;lia).
  destruct (le_dec (T+2^i) t2) as [D|D].
  - left. split;[lia|split;[lia|split;[lia|]]].
    destruct (le_dec (T+2^i) t1).
    + exists (frF (S i) (V (T+2^i))). split; [apply stateF;lia|].
      intro R. destruct (Nat.ltb_spec T t1); [|lia].
      eapply finish; [reflexivity|intros t I J;apply (bas_ok B);lia | apply P|apply group_pop].
    + exists (frG i (V (T+2^i))). split; [apply stateG;lia|].
      intro R. destruct (Nat.ltb_spec T t1).
      * destruct i as [|b]; [cbn in *;lia|]. eapply goes_trans; [apply P|].
        eapply goes_post; [|apply (group_pop (S1 >> run1 b (add (V (T+2^(S b))))) (S1 >> R))].
        apply (branch1 _ _ b (S T) _ t1),run_single; try lia.
        split; [apply (bas_hit1 B)|intros t I J O;apply (bas_ok B);lia].
      * eapply goes_post; [|apply c1].
        eapply finish; [reflexivity|intros t I J;apply (bas_ok B);lia | apply P|apply b0].
  - destruct i as [|b]; [cbn in *;lia|].
    assert (R : twice V u (u T) (from w) b (S T+2^b) (T+2^(S b)) t2).
    { destruct (Nat.ltb_spec T t1).
      - destruct b as [|b]; [cbn in D;lia|].
        apply after_pop with (M:=S T); [intro;apply P| |lia].
        apply run_double with (h:=t1); try lia.
        + apply (bas_hit1 B).
        + apply (bas_hit2 B).
        + intros t I J O Z;apply (bas_ok B);lia.
      - apply second_exit with (M:=S T); [lia|lia|].
        intro R. eapply goes_trans; [apply P|].
        apply run_single; try lia. split; [apply (bas_hit2 B)|intros t I J O;apply (bas_ok B);lia]. }
    destruct R as [[M G]|G].
    + left. split; [lia|split; [|split; [lia|]]].
      * destruct A as [N|(E & _ & _ & _ & U & _)]; [lia|].
        assert (b=S a) by lia. subst b. rewrite Nat.pow_succ_r' in M. lia.
      * exists (frH b (V (T+2^(S b)))). split; [apply stateH; rewrite Nat.pow_succ_r' in *;lia|exact G].
    + right;left. exists t2,(T+2^(S b)). split;[lia|split;[lia|now split]].
Qed.

Lemma exit_H b T w : t2<=T -> T+2^b<=t2+2*2^a ->
  (forall R, down V u T (from w R) b (S1 >> S0 >> S1 >> R)) ->
  Exit (S b) T w.
Proof.
  intros X L P. pose proof (bas_lt B).
  right; left. exists T,(T+2^b). split;[lia|split;[lia|split;[left;lia|]]].
  exists b,(@nil bool),(T+2^b). cbn [List.length]. split;[lia|split;[lia|split;[lia|]]].
  left. intro R. eapply finish; [reflexivity|intros t I J;apply (bas_ok B);lia|apply P|apply b10].
Qed.

Lemma frame_exit i T w :
  Frame V t1 t2 a i T w -> allow t1 t2 a r i T -> Exit i T w.
Proof.
  intros F A. pose proof (bas_lt B) as D. destruct F as [i T H|i T H K|b T H K].
  - apply exit_FG; [lia|exact A|]. intro R. destruct (Nat.ltb_spec T t1).
    + apply downF,(bas_ok B);lia.
    + replace T with t1 by lia. apply downFG, (bas_hit1 B).
  - destruct (Nat.eq_dec T t2).
    + subst T. destruct i as [|b]; [right;right;auto|].
      apply exit_H; [lia| |intro;apply downGH,(bas_hit2 B)].
      destruct A as [N|(_&_&_&W&_)]; [|lia]. pose proof (ple b a ltac:(lia));lia.
    + apply exit_FG; [lia|exact A|]. intro R. destruct (Nat.ltb_spec T t1); [lia|].
      apply downG,(bas_ok B);lia.
  - apply exit_H; [lia|exact K|intro;apply downH,(bas_ok B);lia].
Qed.
End Exit.

Lemma birth V u t1 t2 a r (B : Bas V u t1 t2 a r) M (C : forall m, m<M -> class m)
      T n lo hi f :
  0 < u T -> u T <= M -> t2 <= lo -> T <= lo ->
  BornAge t2 a r hi -> born V u (u T) f n lo hi ->
  exists l s w gs m, s <= 1 /\ m < u T /\ Sp l s m w /\ List.length gs + l = a+n /\
                  S (S a) <= l /\ List.length gs + 2 <= n /\
                  forall R, Goes (u T) (f R) m (bst (x0 w) (S1 >> ctx gs R)).
Proof.
  intros D E L K G (e & gs & i & H & A & I & Q).
  assert (U : i <= t2+4*2^a) by (unfold BornAge in G;lia).
  pose proof (bas_dec _ _ _ _ _ _ B T i ltac:(lia) U) as F.
  set (v := i - S t2). assert (J : i = S t2+v) by (unfold v;lia).
  assert (W : good r (S (S a)) v).
  { unfold good. rewrite !Nat.pow_succ_r'. split; [lia|split].
    - intros. unfold BornAge in G. lia.
    - intros Y _. destruct G as [P|[P _]]; [lia|congruence]. }
  pose proof (C (u i) ltac:(lia) _ _ _ W) as Z.
  rewrite <- (bas_dig B v ltac:(lia)), <-J in Z.
  destruct Q as [Q|Q].
  - exists (S (S a)+e),0,(run1 e (add (V i))),gs,(u i).
    split;[lia|split;[lia|split;[apply sp_one_n,sp1_sp,Z|]]].
    split;[lia|split;[lia|split;[lia|exact Q]]].
  - destruct Z as (w & m & Y & X). pose proof (proj1 Y).
    exists (S (S a)+e),1,(power x0 e w),gs,m.
    split;[lia|split;[lia|split;[apply sp_zero_n; [exact X|lia]|]]].
    split;[lia|split;[lia|split;[lia|]]]. intro R.
    eapply goes_trans; [apply Q|].
    apply (proj2 (tk_one_n (S e) _ _ _ _ Y)).
Qed.
End BWBounds.

Module BWRun.
Import BWFrames BWSchedule BWBounds.

Definition pulls (G:nat->family->Prop) := forall m k a b,
  (forall r, Goes m (a r) k (b r)) -> G k b -> G m a.
Definition at_zero (G:nat->family->Prop) := forall a, G 0 a.
Definition stop (G:nat->family->Prop) (z:side->side) c q M :=
  forall V u t1 t2 a r l s i T w, Bas V u t1 t2 a r -> S (S l) <= a -> s <= 1 ->
  Sp l s (u 0) (V 0) -> (i=0 -> T=0) -> Sta V t1 t2 i T w ->
  (t2<T -> i<=S a) -> allow t1 t2 a r i T -> c <= l+i -> q <= 2^l ->
  u T <= M -> G (u T) (fun R => bst w (S1 >> z R)).

Lemma rad_allow t1 t2 a r l s i T :
  Rad t1 t2 a r l s -> T+s <= 2^i -> 2^i <= T+2^l -> (t2<T -> i<=S a) -> allow t1 t2 a r i T.
Proof. intros H A B D. destruct (le_dec T t2) as [L|]; [|left;lia].
  destruct (H T i A B L) as [K|[[K _]|K]]; [left;lia|left;lia|right;exact K]. Qed.

Section Runs.
Variables (G:nat->family->Prop) (st:nat->side->side) (c q M:nat).
Hypotheses (back:pulls G) (empty:at_zero G)
  (steps:forall j p R m, Goes m (bst (add p) (S1 >> st (S j) R)) m (ast (add (x1 p)) (S1 >> st j R)))
  (classes:forall k, k<M -> class k).

Definition final := stop G (st 0) c q M.
Definition where_B w gs j := fun R => bst w (S1 >> ctx gs (st j R)).
Definition run m := forall l s w gs j, s<=1 -> Sp l s m w -> List.length gs <= l ->
  (m<=j \/ final) -> c<=l+List.length gs+j -> q<=2^l -> G m (where_B (x0 w) gs j).

Section Base.
Variables (V:nat->side) (u:nat->nat) (t1 t2 a:nat) (r:bool) (l s:nat).
Hypotheses (B : Bas V u t1 t2 a r) (A : S (S l) <= a) (W : Sp l s (u 0) (V 0))
  (D : Rad t1 t2 a r l s) (SM : s<=1) (Q : q<=2^l) (U : u 0 <= M)
  (recur : forall m, m<u 0 -> run m).

Definition key n := forall gs j i T w, List.length gs+j=n ->
  Sta V t1 t2 i T w -> (i=0 -> T=0) -> (t2<T -> i<=S a) ->
  T+s <= 2^i -> 2^i <= T+2^l -> (gs=[] \/ i+List.length gs <= l) ->
  u T <= u 0 -> (u T <= j \/ final) -> c <= l+i+List.length gs+j ->
  G (u T) (where_B w gs j).

Lemma key_step n (IH:key n) gs j i T w :
  List.length gs+j=n -> Frame V t1 t2 a i T w ->
  (i=0 -> T=0) -> (t2<T -> i<=S a) -> T+s <= 2^i -> 2^i <= T+2^l ->
  (gs=[] \/ S i+List.length gs <= l) ->
  u T <= u 0 -> 0 < u T -> (u T <= S j \/ final) -> c <= l+S i+List.length gs+j ->
  G (u T) (fun R => ast w (S1 >> ctx gs (st j R))).
Proof.
  intros N F Z L Y X K E P J H.
  pose proof (rad_allow _ _ _ _ _ _ _ _ D Y X L) as Ad.

  destruct (frame_exit _ _ _ _ _ _ B _ _ _ F Ad)
    as [(D1 & D2 & D3 & w' & S' & G1) |
        [(lo & hi & I1 & I2 & I3 & I4)|(Z0 & Z1 & Z2)]].
  - pose proof (bas_dec _ _ _ _ _ _ B T (T+2^i) ltac:(lia) D3).
    apply (back (u T) (u (T+2^i)) _ (where_B w' gs j)).
    + intro R. apply G1.
    + apply (IH gs j (S i) (T+2^i) w' N S'); try exact K; try lia.
      * intro O. specialize (D2 O).
        destruct (D T i Y X D1) as [R|[[R R1]|(R&_ )]]; lia.
      * rewrite Nat.pow_succ_r';lia.
      * rewrite Nat.pow_succ_r';lia.
      * destruct J; [left;lia|now right].
  - destruct (birth _ _ _ _ _ _ B M classes T _ _ _ _ P ltac:(lia) I1 I2 I3 I4)
      as (l' & s' & w' & more & k & R1 & R2 & R3 & R4 & R5 & R6 & G1).
    assert (YI : i <= S (S a)).
    { destruct Ad as [YI|(YI&_)];lia. }
    apply (back (u T) k _ (where_B (x0 w') (more++gs) j)).
    + intro R. unfold where_B. rewrite ctx_app. apply G1.
    + apply (recur k ltac:(lia) l' s' w' (more++gs) j R1 R3).
      * rewrite List.length_app. destruct K as [K|K]; [subst gs;cbn;lia|lia].
      * destruct J; [left;lia|now right].
      * rewrite List.length_app. lia.
      * pose proof (ple l l' ltac:(lia));lia.
  - specialize (Z Z0). pose proof (bas_lt B). lia.
Qed.

Lemma key_all n : key n.
Proof.
  induction n as [|n IH]; intros gs j i T w N H Z L Y X K E J R.
  - assert (gs=[]) by (apply List.length_zero_iff_nil;lia).
    assert (j=0) by lia. subst gs j. cbn [List.length] in R.
    destruct J as [J|J].
    + replace (u T) with 0 by lia. apply empty.
    + apply (J V u t1 t2 a r l s i T w B A SM W Z H L);
        [apply (rad_allow _ _ _ _ _ _ _ _ D Y X L)|lia|exact Q|lia].
  - destruct (Nat.eq_dec (u T) 0) as [P|P]; [rewrite P;apply empty|].
    destruct (grow V t1 t2 a _ _ _ H L) as (p & Qw & F & H').
    subst w.
    destruct gs as [|b gs].
    + destruct j as [|j]; [cbn in N;lia|]. cbn [List.length] in N,R.
      apply (back (u T) (u T) _ (fun z => ast (add (x1 p)) (S1 >> st j z))).
      * intro z. apply steps.
      * apply (key_step n IH [] j i T _ ltac:(cbn;lia) F Z L Y X);
          [now left|exact E|lia|exact J|cbn;lia].
    + cbn [List.length] in N,K,R.
      assert (K' : S i+List.length gs <= l) by (destruct K; [discriminate|lia]).
      destruct b.
      * apply (back (u T) (u T) _ (fun z => ast (add (x1 p)) (S1 >> ctx gs (st j z)))).
        -- intro z. eapply goes_steps; [apply group_step|lia|lia].
        -- apply (key_step n IH gs j i T _ ltac:(lia) F Z L Y X);
             [now right|exact E|lia|destruct J;[left;lia|now right]|lia].
      * apply (back (u T) (u T) _ (where_B (add (x1 p)) gs j)).
        -- intro z. eapply goes_steps; [apply group_pop|lia|lia].
        -- pose proof (ple (S i) l ltac:(lia)).
           apply (IH gs j (S i) T _ ltac:(lia) H');
             [lia|lia|rewrite Nat.pow_succ_r';lia|lia|now right|exact E|exact J|lia].
Qed.
End Base.

Theorem run_all m : m <= M -> run m.
Proof.
  induction m as [m IH] using lt_wf_ind.
  intros E l s w gs j D W K J H Q.
  destruct (sp_bas _ _ _ _ W D) as (V & u & t1 & t2 & a & r & X & Y & B & A & L).
  subst w m.
  assert (R : forall k, k < u 0 -> run k) by (intros k P;apply IH;lia).

  apply (key_all V u t1 t2 a r l s B A W L D Q E R _ gs j 0 0 (x0 (V 0)) eq_refl).
  - apply (stateF V t1 t2 0); lia.
  - lia.
  - lia.
  - cbn;lia.
  - change (1<=0+2^l);lia.
  - right;lia.
  - lia.
  - exact J.
  - lia.
Qed.
End Runs.
End BWRun.

Module BWClass.
Import BWFrames BWSchedule BWBounds BWRun.

(* The property transported back through a run to get the next tick. *)

Definition Gx l s m (a:family) :=
  exists w k, (forall R, Goes m (a R) k (bst w (S1 >> R))) /\ Sp l (S s) k w.

Lemma Gx_back l s : pulls (Gx l s).
Proof.
  intros m k a b G (w & n & F & H). exists w,n.
  split; [intro R; eapply goes_trans; [apply G|apply F]|exact H].
Qed.
Lemma Gx_empty l s : at_zero (Gx l s).
Proof.
  intro a. exists 0inf%sym,0. split; [intro R; apply goes_zero|apply sp_empty].
Qed.

Definition slack t2 a i T s :=
  (i=0 -> s<=T+2^a) /\ (1<=i -> 2*s<=T+2^a /\ 2*s <= t2+2+2^a).

Definition Xm n :=
  forall V u t1 t2 a r i T w l s, Bas V u t1 t2 a r -> Frame V t1 t2 a i T w ->
    u T = n -> allow t1 t2 a r i T -> l<=a+i -> slack t2 a i T s ->
    ~(i=0 /\ T=t2) -> Sp1 l s (u T) w.

Lemma next_sp {V u t1 t2 a r i T w} l {s} (B:Bas V u t1 t2 a r) :
  Frame V t1 t2 a i T w -> l<=a+i -> slack t2 a i T s ->
  Xm (u T) -> allow t1 t2 a r i T -> Sp l s (u T) w.
Proof.
  intros F H [L K] Q O. destruct (Nat.eq_dec i 0), (Nat.eq_dec T t2);
    try (apply sp1_sp,(Q _ _ _ _ _ _ _ _ _ _ _ B F eq_refl O H); [now split |lia]).
  subst i T. specialize (L eq_refl). pose proof (bas_lt B).
  destruct (bas_word B) as (b & k & E & X & Y & Z).
  pose proof (ple l a ltac:(lia)).
  inversion F; subst; [lia|].
  exists (Two b k 0),0. split.
  - rewrite E. reflexivity.
  - cbn [bounds]. rewrite Nat.add_0_r. lia.
Qed.

Lemma empty_tick l s w : Sp1 l s 0 w.
Proof. exists w,0. split; [split;[lia|intro R;apply goes_zero]|apply sp_empty]. Qed.

Lemma xm_end n l s k :
  (forall m, m<n -> Xm m) -> k<n -> stop (Gx l s) (fun R => R) (S l) (S s) k.
Proof.
  intros IH D V u t1 t2 a r j h i T w B L E W Z H Y A X Q P.
  pose proof (ple _ _ L) as U. rewrite !Nat.pow_succ_r' in U.
  exists w,(u T). split; [intro R; apply goes_refl|].
  destruct i as [|i].
  - specialize (Z eq_refl). subst T. inversion H;subst.
    pose proof (ple (S l) j ltac:(lia)) as N0. rewrite Nat.pow_succ_r' in N0.
    apply sp1_sp,(lead0 _ _ _ _ _ _ W);lia.
  - assert (F : Frame V t1 t2 a i T w) by (apply sta_frame; [exact H|intro J;specialize (Y J);lia]).
    assert (S0' : slack t2 a i T (S s)) by (unfold slack;lia).
    apply (next_sp l B F ltac:(lia) S0' (IH (u T) ltac:(lia))).
    destruct A as [M|(M&_)];left;lia.
Qed.

Lemma step_ones (z:side->side) i p R m :
  Goes m (bst (add p) (S1 >> run1 (S i) (z R))) m (ast (add (x1 p)) (S1 >> run1 i (z R))).
Proof. apply goes_steps; [apply group_step|lia|lia]. Qed.

Lemma run_xm n l s k j h p gs :
  (forall m, m<n -> Xm m) -> (forall m, m<k -> class m) ->
  k<n -> h<=1 -> Sp j h k p -> List.length gs<=j ->
  S l <= j+List.length gs -> S s<=2^j ->
  Gx l s k (fun R => bst (x0 p) (S1 >> ctx gs R)).
Proof.
  intros IH C D E W A B F.
  pose (st := fun i (R:side) => run1 i R).
  apply (run_all _ st (S l) (S s) k (Gx_back l s) (Gx_empty l s) (step_ones (fun R => R)) C k
    (le_n k) j h p gs 0 E W A); [right;apply (xm_end n l s k IH D)|lia|lia].
Qed.

Lemma xm M (C:forall m, m<M -> class m) n : n<=M -> Xm n.
Proof.
  induction n as [n IH] using lt_wf_ind.
  intros D V u t1 t2 a r i T w l s B F E A X K Y.
  destruct (Nat.eq_dec (u T) 0); [rewrite e;apply empty_tick|].
  assert (R: forall m, m<n -> Xm m) by (intros m H;apply IH;lia).

  destruct (frame_exit V u t1 t2 a r B i T w F A) as
     [(L & L' & U & p & Hs & G)|[(lo & hi & L1 & L2 & L3 & L4) | (Z1 & Z2 & _)]].
  - pose proof (bas_dec _ _ _ _ _ _ B T (T+2^i) ltac:(lia) U) as J.
    exists p,(u (T+2^i)). split; [split;[exact J|exact G]|].
    pose proof (sta_frame _ _ _ a _ _ _ Hs L') as F'.
    assert (K' : slack t2 a i (T+2^i) (S s)).
    { destruct K as [K1 K2]. split.
      - intro Z; specialize (K1 Z);lia.
      - intro Z; specialize (K2 Z). pose proof (ple _ _ Z) as D2.
        change (2<=2^i) in D2. lia. }
    apply (next_sp l B F' X K' (R (u (T+2^i)) ltac:(lia))).
    left. destruct A as [P|(P & _ & _ & _ & I & _)]; [lia|].
    subst i. rewrite !Nat.pow_succ_r' in L'. lia.
  - destruct (birth _ _ _ _ _ _ B M C T _ _ _ _ ltac:(lia) ltac:(lia) L1 L2 L3 L4)
      as (j & h & p & gs & k & J1 & J2 & J3 & J4 & J5 & J6 & G).
    assert (i<=S (S a)) by (destruct A as [L|(L&_)];lia).
    pose proof (proj2 K ltac:(lia)).
    pose proof (bas_up B). pose proof (ple _ _ J5) as P. rewrite !Nat.pow_succ_r' in P.
    pose proof (ple _ _ (bas_pos B)) as O. change (2<=2^a) in O.
    destruct (run_xm n l s k j h p gs R ltac:(intros;apply C;lia)
      ltac:(lia) J1 J3 ltac:(lia) ltac:(lia) ltac:(lia)) as (z & e & K1 & K2).
    exists z,e. split; [ |exact K2]. split.
    + pose proof (proj1 (K1 0inf%sym));lia.
    + intro T'. eapply goes_trans; [apply G|apply K1].
  - exfalso; apply Y; auto.
Qed.

(* Removing the low bits of a legal word, keeping a trailing string
   of a ones until the next zero exposes a complete frame. *)
Definition guard (r:bool) j w a :=
  (r=true -> 4<=j+a -> 16*(S w*2^a) < 15*(2^j*2^a)+16) /\
  (r=false -> 0<j+a -> 2*(S w*2^a) < 2^j*2^a+2).

Lemma guard_odd r j w a :
  guard r (S j) (S (2*w)) a -> guard r j w (S a).
Proof.
  unfold guard. rewrite !Nat.pow_succ_r'.
  intros [A B]. split; intros X H; [specialize (A X ltac:(lia)) | specialize (B X ltac:(lia))]; nia.
Qed.

Lemma guard_even r j w a :
  guard r (S j) (2*w) a -> guard r j w 0.
Proof.
  unfold guard. rewrite Nat.pow_succ_r', Nat.pow_0_r, !Nat.mul_1_r.
  intros [A B]. split; intros X E; [specialize (A X ltac:(lia))|specialize (B X ltac:(lia))];nia.
Qed.

Lemma class_frame m j b p (C:forall k,k<m -> class k) :
  Sp1 j 0 m p -> Sp1 (S (S (j+b))) 0 m (frF (S b) p).
Proof.
  destruct (Nat.eq_dec m 0); [subst; intro; apply empty_tick|].
  intros (w & k & Y & Z). pose proof (proj1 Y).
  pose (l := S (S (j+b))).
  pose (st := fun i R => run1 i (trailer false R)).
  assert (C' : forall n,n<k -> class n) by (intros;apply C;lia).
  assert (E : stop (Gx l 0) (st 0) (j+b) 1 k).
  { intros V u t1 t2 a r d s i T q B A F W Z0 K L D X U J.
    destruct (grow V t1 t2 a i T q K L) as (y & Q & G & _). subst q.
    pose proof (ple _ _ A) as T'. rewrite !Nat.pow_succ_r' in T'.
    assert (Slack:slack t2 a i T 1) by (unfold slack;lia).
    exists (add (x1 y)),(u T). split.
    - intro R. eapply goes_steps; [apply group_pop|lia|lia].
    - exact (next_sp l B G ltac:(unfold l;lia) Slack (xm k C' (u T) J) D). }
  destruct (run_all _ st (j+b) 1 k (Gx_back l 0) (Gx_empty l 0) (step_ones (trailer false)) C' k (le_n k)
    j 1 w [] b ltac:(lia) Z ltac:(cbn;lia) (or_intror E)
    ltac:(cbn;lia) ltac:(lia)) as (y & t & H1 & H2).
  exists y,t. split; [split|exact H2].
  - pose proof (proj1 (H1 0inf%sym));lia.
  - intro R. eapply goes_trans; [ |apply H1]. unfold where_B,st. cbn [ctx]. rewrite <-run1_one.
    eapply enter_tick; [apply descF|exact Y].
Qed.

Lemma all_ones m i (C : forall k,k<m -> class k) :
  i<=2 -> Sp1 (S i) 0 m (frF (S i) 0inf%sym).
Proof.
  intro E. destruct (schedule_one 0 0 m 0inf%sym eq_refl ltac:(cbn;lia)) as (V & u & X & Y & B).
  rewrite <-Y, <-X.
  apply (xm m C m (le_n m) V u 0 _ 1 true i 0 _ (S i) 0 B);
    [apply enterF;lia | exact Y | unfold allow;intros;left;lia | lia | unfold slack;lia | cbn;lia].
Qed.

Lemma b_schedule m s : s<=1 -> Sp 0 s m wB.
Proof.
  intro S0. exists (One 1),2. split; [|cbn;lia].
  exists (x0 0inf%sym),(m-1). split; [apply tick_4|].
  exists (x1 0inf%sym),(m-1-1). split; [apply tk_zero|reflexivity].
Qed.

Lemma class_base m r a (C : forall k,k<m -> class k) :
  guard r 0 0 a -> Sp1 a 0 m (add (run1 a (root_word r))).
Proof.
  intros [A B]. destruct r.
  - destruct a as [|i].
    + exists (x1 0inf%sym),(m-1). split; [apply tk_zero|].
      exists (One 1),0. split; [reflexivity|cbn;lia].
    + apply (all_ones m i C).
      destruct (le_dec i 2); [lia|].
      specialize (A eq_refl ltac:(lia)).
      pose proof (ple 4 (S i) ltac:(lia)). cbn in *. lia.
  - destruct a as [|i].
    + exists wB,(m-1). split; [apply tick_11|apply b_schedule;lia].
    + specialize (B eq_refl ltac:(lia)).
      pose proof (ple 1 (S i) ltac:(lia)). cbn in *. lia.
Qed.

Lemma class_inner m (C : forall k,k<m -> class k) r j w a :
  w < 2^j -> guard r j w a ->
  Sp1 (j+a) 0 m (add (run1 a (dig j w (root_word r)))).
Proof.
  revert w a. induction j as [|j IH]; intros w a E H.
  - assert (w=0) by (cbn in E;lia). subst w. apply (class_base m r a C H).
  - rewrite Nat.pow_succ_r' in E.
    remember (w/2) as d. unfold dig. cbn [digits].
    destruct (Nat.eq_dec (w mod 2) 0).
    + assert (w=2*d) by lia. subst w. rewrite next_even.
      specialize (IH d 0 ltac:(lia) (guard_even r j d a H)). rewrite Nat.add_0_r in IH.
      change (Sp1 j 0 m (add (dig j d (root_word r)))) in IH.
      destruct a as [|b].
      * rewrite Nat.add_0_r. apply (lead0 _ _ _ _ _ _ (sp1_sp _ _ _ _ IH));
          rewrite ?Nat.pow_succ_r';lia.
      * replace (S j+S b) with (S (S (j+b))) by lia.
        apply (class_frame m j b (add (dig j d (root_word r))) C IH).
    + assert (w=S (2*d)) by lia. subst w. rewrite next_odd.
      rewrite run1_more. replace (S j + a) with (j+S a) by lia.
      apply (IH d (S a)); [lia|now apply guard_odd].
Qed.

Theorem class_all m : class m.
Proof.
  induction m as [m IH] using lt_wf_ind. intros r k v [N [A B]].
  pose proof (class_inner m IH r k v 0 N) as H.
  rewrite Nat.add_0_r in H. apply H.
  unfold guard. rewrite Nat.pow_0_r, !Nat.mul_1_r, Nat.add_0_r.
  split; intros X U; [specialize (A X U)|specialize (B X U)];lia.
Qed.
End BWClass.

Module BWNonhalt.
Import BWFrames BWSchedule BWBounds BWRun BWClass.

Definition safe m (a:family) := forall r, Al m (a r).

Lemma safe_back : pulls safe.
Proof.
  intros m k a b G H R. destruct (G R) as [A B].
  specialize (B 0). rewrite !Nat.sub_0_r in B. auto.
Qed.
Lemma safe_empty : at_zero safe.
Proof. intros a r. exists (a r). constructor. Qed.

Lemma root_safe l m w : Sp l 0 m w -> Al m (entry w).
Proof.
  intro W. pose (st := fun (_:nat) (_:side) => S0 >> S1 >> S0 >> 0inf%sym).
  assert (P : forall i v R n, Goes n (bst (add v) (S1 >> st (S i) R)) n (ast (add (x1 v)) (S1 >> st i R))).
  { intros. eapply goes_steps; [apply root_step|lia|lia]. }
  exact (run_all safe st 0 0 m safe_back safe_empty P (fun k _ => class_all k) m (le_n m)
          l 0 w [] m ltac:(lia) W ltac:(cbn;lia) (or_introl (le_n m))
          (Nat.le_0_l _) (Nat.le_0_l _) 0inf%sym).
Qed.

Lemma run_root m : Al m (entry wA).
Proof.
  apply (root_safe 5).
  exact (sp_one 4 m _ (sp1_sp _ _ _ _ (class_all m false 4 1 ltac:(unfold good;cbn;intuition lia)))).
Qed.

Lemma run_root_B m : Al m (entry wB).
Proof.
  apply (root_safe 0), b_schedule;lia.
Qed.

End BWNonhalt.

Theorem nonhalt : ~halts tm c0.
Proof.
  eapply skip_halts; [exact BWFrames.start|].
  apply nonhalt_iff. exact BWNonhalt.run_root.
Qed.
End TM1.

Module TM2.
Definition tm := Eval compute in (TM_from_str "1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB").

Definition rotate (q:Q) :=
  match q with A => F | B => A | C => B | D => C | E => D | F => E end.

Lemma table : Perm TM1.tm tm rotate.
Proof.
  split; [intros [] [] H; discriminate || reflexivity|].
  intros [] [] w d q H; inversion H; reflexivity.
Qed.

Theorem nonhalt : ~halts tm c0.
Proof.
  intro H. apply (perm_halts' TM1.tm tm rotate B tape0 table) in H.
  revert H. eapply skip_halts; [exact TM1.BWFrames.start_B|].
  apply nonhalt_iff. exact TM1.BWNonhalt.run_root_B.
Qed.
End TM2.

Print Assumptions TM1.nonhalt.
Print Assumptions TM2.nonhalt.
