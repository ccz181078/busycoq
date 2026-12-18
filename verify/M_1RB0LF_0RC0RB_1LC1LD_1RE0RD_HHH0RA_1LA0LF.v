(** Halting of 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF.

    The key is to end a return just before reading the next cell on
    the left. Its behavior is then independent of the rest of that
    half-tape. This lets us reuse a return inside another return.

    [Symbolic.simulate_ok] checks short computations on words with
    variable blocks. [transfer] and [transfer'] lift them to powers,
    including repeated changes to the hidden suffix. [plan_ok] selects
    jumps on compressed words. [check_ok] connects the evaluator to the
    blank tape. The computation needs no external trace or checkpoint.

    Tested with Coq 8.20.1. For coqchk use -bytecode-compiler yes. *)

From BusyCoq Require Import Individual62.
From Coq Require Import String List PeanoNat Lia NArith.
Import ListNotations.
Local Close Scope sym_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition tm := Eval compute in (TM_from_str "1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF").

Module Run436.

Definition z (s : side) := Cons S0 s.
Definition o (s : side) := Cons S1 s.
Definition blank : side := const S0.
Definition x s := z (o s).
Definition a s := z (x s).
Definition b s := z (a s).
Definition d s := x (o (o s)).
Definition f s := d (o (o s)).
Definition m0 s := x (a (a s)).
Definition m3 s := a (x (o (x (f s)))).

Fixpoint xs (n : nat) (s : side) : side :=
  match n with 0 => s | S i => x (xs i s) end.
Fixpoint ds (n : nat) (s : side) : side :=
  match n with 0 => s | S i => d (ds i s) end.

Lemma xs_add i j s : xs i (xs j s) = xs (i+j) s.
Proof. induction i; cbn; congruence. Qed.
Lemma ds_add i j s : ds i (ds j s) = ds (i+j) s.
Proof. induction i; cbn; congruence. Qed.
Lemma xs_one i s : xs i (x s) = x (xs i s).
Proof. induction i; cbn; congruence. Qed.

Definition cfg (q : state) (dirn : dir) (l r : side) : Q * tape :=
  match dirn with
  | R => (q, (l, Streams.hd r, Streams.tl r))
  | L => (q, (Streams.tl l, Streams.hd l, r))
  end.
Definition reaches := evstep tm.
Lemma compose c1 c2 c3 : reaches c1 c2 -> reaches c2 c3 -> reaches c1 c3.
Proof. apply evstep_trans. Qed.

(** In physical order the head starts in A just after 01010 and
    scans the first cell of s. At the exit it is in A on the first
    cell of l, with 101 followed by t on the right. [restore] takes
    six more steps to the next entry when l is blank. *)
Definition enter l r := cfg A R (x (x (z l))) r.
Definition leave l r := cfg A L l (o (x r)).
Definition G (s t : side) := forall l, reaches (enter l s) (leave l t).

(** [power n s t] represents n returns.  Only the semantic index is
    unary.  Large exponents in the evaluator are binary throughout. *)
Fixpoint power (n : nat) (s t : side) : Prop :=
  match n with
  | 0 => s = t
  | S i => exists u, G s u /\ power i u t
  end.

Lemma power_app i j s t :
  power (i+j) s t <-> exists u, power i s u /\ power j u t.
Proof.
  revert s. induction i; intros s; cbn.
  - split. intro H. exists s. auto. intros [u [-> H]]. exact H.
  - split.
    + intros [v [Hv H]]. apply IHi in H. destruct H as [u [Hu Ht]].
      exists u. split. exists v. auto. exact Ht.
    + intros [u [[v [Hv Hu]] Ht]]. exists v. split. exact Hv.
      apply IHi. exists u. auto.
Qed.

Ltac literal :=
  eapply evstep_step; [solve [apply @step_left; reflexivity |
                               apply @step_right; reflexivity] | ].

Lemma restore s : reaches (leave blank s) (enter blank s).
Proof. unfold reaches, leave, enter, cfg, blank, x, o, z.
  do 6 literal. rewrite <- const_unfold. apply evstep_refl.
Qed.

Lemma on_blank n s t :
  power n s t -> reaches (enter blank s) (enter blank t).
Proof.
  revert s. induction n; intros s H; cbn in H.
  - subst. apply evstep_refl.
  - destruct H as [u [H H']]. eapply compose. apply H.
    eapply compose. apply restore. apply IHn. exact H'.
Qed.

(** Three ways to cross repetitions of 01, and a pass across 001.
    The adjacent half-tapes are stored nearest symbol first. *)
Lemma right_pair q l r : q = A \/ q = B ->
  reaches (cfg q R l (x (x r))) (cfg q R (x (x l)) r).
Proof.
  intros [-> | ->]; unfold reaches, cfg, x, o, z;
    do 6 literal; apply evstep_refl.
Qed.
Lemma left_pair l r :
  reaches (cfg F L (x l) r) (cfg F L l (x r)).
Proof. unfold reaches, cfg, x, o, z. do 2 literal. apply evstep_refl. Qed.

Lemma right_many q n l r : q = A \/ q = B ->
  reaches (cfg q R l (xs (2*n) r)) (cfg q R (xs (2*n) l) r).
Proof.
  intro H. revert l. induction n; intro l.
  - apply evstep_refl.
  - replace (2*S n) with (S (S (2*n))) by lia.
    cbn [xs]. eapply compose. apply right_pair. exact H.
    rewrite <- !xs_one. apply IHn.
Qed.
Lemma left_many n l r :
  reaches (cfg F L (xs n l) r) (cfg F L l (xs n r)).
Proof.
  revert r. induction n; intro r.
  - apply evstep_refl.
  - cbn [xs]. eapply compose. apply left_pair.
    rewrite <- xs_one. apply IHn.
Qed.

Lemma G_pair s t : G s t -> G (x (x s)) (x (x t)).
Proof.
  intros H l. unfold enter.
  eapply compose. apply right_pair. left. reflexivity.
  eapply compose. apply (H (o (x (z l)))).
  unfold reaches, leave, cfg, x, z, o. do 4 literal. apply evstep_refl.
Qed.

Lemma pass_pair n s t : power n s t -> power n (x (x s)) (x (x t)).
Proof.
  revert s. induction n; intros v H.
  - cbn in H. subst. reflexivity.
  - destruct H as [u [H K]]. exists (x (x u)). split.
    apply G_pair. exact H. apply IHn. exact K.
Qed.
Lemma pass n i s t :
  power n s t -> power n (xs (2*i) s) (xs (2*i) t).
Proof.
  intro H. induction i. exact H.
  replace (2*S i) with (S (S (2*i))) by lia. apply pass_pair. exact IHi.
Qed.

(** Symbolic returns.  I and J stand for arbitrary even powers of x.
    U is a (possibly empty) sequence of words x^(2k) a.  The same
    symbol on the other stack stands for its image on the outward pass. *)
Fixpoint middle (u : list nat) (s : side) : side :=
  match u with
  | [] => s
  | i :: us => xs (2*i) (a (middle us s))
  end.
Fixpoint backward (u : list nat) (s : side) : side :=
  match u with
  | [] => s
  | i :: us => backward us (x (o (xs (2*i) s)))
  end.

Lemma right_a l r :
  reaches (cfg A R l (a r)) (cfg A R (x (o l)) r).
Proof. unfold reaches, cfg, a, x, z, o. do 5 literal. apply evstep_refl. Qed.
Lemma left_a l r :
  reaches (cfg F L (x (o l)) r) (cfg F L l (a r)).
Proof. unfold reaches, cfg, a, x, z, o. do 3 literal. apply evstep_refl. Qed.
Lemma right_middle u l r :
  reaches (cfg A R l (middle u r)) (cfg A R (backward u l) r).
Proof.
  revert l. induction u; intro l.
  - apply evstep_refl.
  - cbn [middle backward]. eapply compose. apply right_many. auto.
    eapply compose. apply right_a. apply IHu.
Qed.
Lemma left_middle u l r :
  reaches (cfg F L (backward u l) r) (cfg F L l (middle u r)).
Proof.
  revert l. induction u; intro l.
  - apply evstep_refl.
  - cbn [middle backward]. eapply compose. apply IHu.
    eapply compose. apply left_a. apply left_many.
Qed.

Module Symbolic.
Inductive token := Bit (b : sym) | I | J | U.
Definition h := Bit S0.
Definition k := Bit S1.
Inductive pos := At (q : state) (e : dir) (l r : list token).
Inductive action := Stop | Move (p : pos) | Call (p : pos).

Definition write q s l r :=
  match tm (q,s) with
  | None => Stop
  | Some (c,L,q') => Move (At q' L l (Bit c :: r))
  | Some (c,R,q') => Move (At q' R (Bit c :: l) r)
  end.

Definition boundary q l :=
  match q, l with
  | A, Bit S0 :: Bit S1 :: Bit S0 :: Bit S1 :: Bit S0 :: v :: t =>
      Call (At A L (v :: t) [k;h;k])
  | _, _ => Stop
  end.

Definition slide q v l r :=
  match q, v, l with
  | _, Bit _, _ => Stop
  | F, _, _ => Move (At F L l (v :: r))
  | _, U, _ => Stop
  | _, _, Bit S0 :: Bit S1 :: t => Move (At q L (h :: k :: v :: t) r)
  | _, _, _ => Stop
  end.

Definition next (p : pos) : action :=
  match p with
  | At q R l [] => boundary q l
  | At q R l (Bit c :: r) => write q c l r
  | At q R l (v :: r) =>
     match q, v with
     | A, _ | B, I | B, J => Move (At q R (v :: l) r)
     | _, _ => Stop
     end
  | At q L [] r => Stop
  | At q L (Bit c :: l) r => write q c l r
  | At q L (v :: l) r => slide q v l r
  end.

Fixpoint simulate (n : nat) (p : pos) : nat * pos :=
  match n with
  | 0 => (0,p)
  | S j =>
    match next p with
    | Stop => (0,p)
    | Move p' => simulate j p'
    | Call p' => let '(m,t) := simulate j p' in (S m,t)
    end
  end.

Section Sound.
Variables (i j : nat) (u : list nat).

Fixpoint read (e : dir) (w : list token) (s : side) : side :=
  match w with
  | [] => s
  | Bit c :: w' => Cons c (read e w' s)
  | I :: w' => xs (2*i) (read e w' s)
  | J :: w' => xs (2*j) (read e w' s)
  | U :: w' => match e with
               | R => middle u (read e w' s)
               | L => backward u (read e w' s)
               end
  end.

Definition interp p l r :=
  match p with At q e ls rs => cfg q e (read L ls l) (read R rs r) end.

Definition valid (c : side -> side -> Q * tape) act :=
  match act with
  | Stop => True
  | Move p => forall l r, reaches (c l r) (interp p l r)
  | Call p => forall l r t, G r t -> reaches (c l r) (interp p l t)
  end.

Lemma write_ok q s ls rs :
  valid (fun l r => (q,(read L ls l,s,read R rs r))) (write q s ls rs).
Proof.
  destruct q, s; try exact Logic.I; intros l r;
    unfold reaches, interp, cfg; literal; apply evstep_refl.
Qed.

Lemma boundary_ok q ls :
  valid (interp (At q R ls [])) (boundary q ls).
Proof.
  destruct q; try exact Logic.I.
  do 5 (destruct ls as [|[[]| | |] ls]; try exact Logic.I).
  destruct ls as [|v ls]; try exact Logic.I.
  intros l r t H. exact (H (read L (v :: ls) l)).
Qed.

Lemma commute n s :
  xs n (Cons S0 (Cons S1 s)) = Cons S0 (Cons S1 (xs n s)).
Proof. apply xs_one. Qed.

Lemma slide_ok q v ls rs :
  valid (interp (At q L (v :: ls) rs)) (slide q v ls rs).
Proof.
  destruct q; [ | | | | |destruct v; try exact Logic.I;
    intros l r; cbn [interp read]; first [apply left_many | apply left_middle] ].
  all: destruct v; try exact Logic.I;
    do 2 (destruct ls as [|[[]| | |] ls]; try exact Logic.I).
  all: intros l r; unfold interp; cbn [read h k]; unfold h,k;
    cbn [read]; rewrite commute; apply evstep_refl.
Qed.

Lemma next_ok p : valid (interp p) (next p).
Proof.
  destruct p as [q [|] ls rs].
  - destruct ls as [|[c| | |] ls]; [exact Logic.I | apply write_ok |
        apply slide_ok | apply slide_ok | apply slide_ok].
  - destruct rs as [|[c| | |] rs]; [apply boundary_ok | apply write_ok | | | ].
    all: destruct q; try exact Logic.I; intros l r; cbn [interp read];
      first [apply right_many; auto | apply right_middle].
Qed.

Lemma simulate_ok n p l s t :
  power (fst (simulate n p)) s t ->
  reaches (interp p l s) (interp (snd (simulate n p)) l t).
Proof.
  revert p s. induction n; intros p s; cbn [simulate].
  - intro H. change (s = t) in H. subst. apply evstep_refl.
  - pose proof (next_ok p) as H. destruct (next p) as [|q|q].
    + intro K. change (s = t) in K. subst. apply evstep_refl.
    + intro K. eapply compose. apply H. apply IHn. exact K.
    + specialize (IHn q). destruct (simulate n q) as [m w]. cbn [fst snd power].
      intros [v [Hv K]]. eapply compose. apply H. exact Hv. apply IHn. exact K.
Qed.
End Sound.
End Symbolic.

(** The finite symbolic computations below are independent of the
    exponents. A call can touch the unknown suffix only via G.

    Words are functions prepending bits to the remaining tape.
    The abbreviations are x = 01, a = 001, b = 0001, d = 0111,
    f = 011111. The marker m0 is x a a. Three returns take m0 to
    m3 = a 011 x f. The fourth return depends on the suffix. *)
Import Symbolic.
Local Notation tx := [h;k].
Local Notation ta := [h;h;k].
Local Notation tb := [h;h;h;k].
Local Notation td := [h;k;k;k].
Local Notation tm3 := [h;h;k;h;k;k;h;k;h;k;k;k;k;k].

Ltac trace_word w i j u s t H :=
  let c := eval cbv [app h k] in (At A R [h;k;h;k;h] w) in
  let last := eval vm_compute in (simulate 400 c) in
  let Run := fresh "Run" in
  let eq := fresh "eqn" in
  let l := fresh "l" in
  intro l;
  pose proof (simulate_ok i j u 400 c l s t) as Run;
  assert (eq : simulate 400 c = last) by (vm_compute; reflexivity);
  rewrite eq in Run; clear eq;
  specialize (Run H); cbn [snd interp read] in Run;
  eapply compose; [exact Run | ]; repeat rewrite commute; apply evstep_refl.

Ltac simple_word w i j u s :=
  let H := constr:(eq_refl s) in trace_word w i j u s s H.

Lemma r1 s : G (x (a s)) (a (d s)).
Proof. simple_word (tx ++ ta) 0 0 (@nil nat) s. Qed.
Lemma r2 s : G (a (d (a s))) (x (b (f s))).
Proof. simple_word (ta ++ td ++ ta) 0 0 (@nil nat) s. Qed.
Lemma r3 s : G (x (b s)) (a (x (o (x s)))).
Proof. simple_word (tx ++ tb) 0 0 (@nil nat) s. Qed.
Lemma phases s : power 3 (m0 s) (m3 s).
Proof.
  unfold m0. exists (a (d (a s))). split. apply r1.
  exists (x (b (f s))). split. apply r2. exists (m3 s). split.
  apply r3. reflexivity.
Qed.

Lemma r_dec i s :
  G (m3 (xs (4+2*i) (a (d s))))
    (m0 (xs (2+2*i) (a (d (xs 6 s))))).
Proof. simple_word (tm3 ++ tx ++ tx ++ tx ++ tx ++ [I] ++ ta ++ td) i 0 (@nil nat) s. Qed.

Lemma r_transfer i j s t : power 2 s t ->
  G (m3 (xs (1+2*i) (a (xs (2+2*j) (a (ds 2 (x s)))))))
    (m0 (xs (3+2*i) (a (xs (2*j) (a (ds 2 (xs 3 t))))))).
Proof.
  intro H. trace_word (tm3 ++ tx ++ [I] ++ ta ++ tx ++ tx ++ [J] ++
    ta ++ td ++ td ++ tx) i j (@nil nat) s t H.
Qed.

Lemma r_transfer' i j s t : power 2 s t ->
  G (m3 (xs (1+2*i) (a (xs (5+2*j) (a (x s))))))
    (m0 (xs (3+2*i) (a (xs (3+2*j) (a (xs 3 t)))))).
Proof.
  intro H. trace_word (tm3 ++ tx ++ [I] ++ ta ++ tx ++ tx ++ tx ++ tx ++
    tx ++ [J] ++ ta ++ tx) i j (@nil nat) s t H.
Qed.

Lemma r_m6 i s : G (m3 (xs (2*i) (ds 6 s))) (m0 (xs (16+2*i) s)).
Proof. simple_word (tm3 ++ [I] ++ concat (repeat td 6)) i 0 (@nil nat) s. Qed.
Lemma r_m10 i s : G (m3 (xs (1+2*i) (ds 10 s))) (m0 (xs (25+2*i) s)).
Proof. simple_word (tm3 ++ tx ++ [I] ++ concat (repeat td 10)) i 0 (@nil nat) s. Qed.

Lemma r_m8a i j s :
  G (m3 (xs (1+2*i) (a (xs (2*j) (ds 8 s)))))
    (m0 (xs (3+2*i) (a (xs (18+2*j) s)))).
Proof. simple_word (tm3 ++ tx ++ [I] ++ ta ++ [J] ++ concat (repeat td 8)) i j (@nil nat) s. Qed.
Lemma r_m8b i j s :
  G (m3 (xs (1+2*i) (a (xs (1+2*j) (ds 8 s)))))
    (m0 (xs (3+2*i) (a (xs (19+2*j) s)))).
Proof.
  simple_word (tm3 ++ tx ++ [I] ++ ta ++ tx ++ [J] ++ concat (repeat td 8)) i j (@nil nat) s.
Qed.

Lemma r_even i s :
  G (a (d (xs (2+2*i) (a s)))) (x (a (xs (2*i) (a (ds 2 s))))).
Proof. simple_word (ta ++ td ++ tx ++ tx ++ [I] ++ ta) i 0 (@nil nat) s. Qed.
Lemma r_d2 i s :
  G (a (d (xs (2*i) (ds 2 s)))) (x (a (xs (6+2*i) s))).
Proof. simple_word (ta ++ td ++ [I] ++ td ++ td) i 0 (@nil nat) s. Qed.
Lemma r_d6 i s :
  G (a (d (xs (1+2*i) (ds 6 s)))) (x (a (xs (15+2*i) s))).
Proof. simple_word (ta ++ td ++ tx ++ [I] ++ concat (repeat td 6)) i 0 (@nil nat) s. Qed.

Definition long i u j s := xs i (a (middle u (xs j s))).
Lemma r_odd i j u s :
  G (a (d (long (1+2*i) u (5+2*j) (a s))))
    (x (a (long (3+2*i) u (1+2*j) (a (ds 2 s))))).
Proof.
  simple_word (ta ++ td ++ tx ++ [I] ++ ta ++ [U] ++ tx ++ tx ++
    tx ++ tx ++ tx ++ [J] ++ ta) i j u s.
Qed.
Lemma r_odd2 i j u s :
  G (a (d (long (1+2*i) u (1+2*j) (ds 2 s))))
    (x (a (long (3+2*i) u (5+2*j) s))).
Proof.
  simple_word (ta ++ td ++ tx ++ [I] ++ ta ++ [U] ++ tx ++ [J] ++ td ++ td) i j u s.
Qed.
Lemma r_odd6 i j u s :
  G (a (d (long (1+2*i) u (2*j) (ds 6 s))))
    (x (a (long (3+2*i) u (12+2*j) s))).
Proof.
  simple_word (ta ++ td ++ tx ++ [I] ++ ta ++ [U;J] ++ concat (repeat td 6)) i j u s.
Qed.

Lemma r_ddd s : G (ds 3 s) (xs 7 s).
Proof. simple_word (td ++ td ++ td) 0 0 (@nil nat) s. Qed.
Lemma r_xd s : G (x (d s)) (xs 4 s).
Proof. simple_word (tx ++ td) 0 0 (@nil nat) s. Qed.

(** Arithmetic of the return counts.  The two transfer rules use two
    returns on the suffix for each four returns on the whole word.
    During the induction the prefix xx added to the suffix commutes
    through all the remaining returns, by [pass_pair]. *)
Lemma four {s t} : G (m3 s) (m0 t) -> power 4 (m3 s) (m3 t).
Proof. intro H. exists (m0 t). split. exact H. apply phases. Qed.
Definition xa s := x (a s).
Lemma two {s t} : G (a (d s)) (xa t) -> power 2 (xa s) (xa t).
Proof.
  intro H. exists (a (d s)). split. apply r1. exists (xa t). split. exact H. reflexivity.
Qed.

Lemma join n s t n1 s1 t1 n2 s2 t2 :
  power n1 s1 t1 -> power n2 s2 t2 ->
  n = n1+n2 -> s = s1 -> t1 = s2 -> t = t2 ->
  power n s t.
Proof.
  intros H K -> -> -> ->. apply power_app. exists s2. auto.
Qed.

Ltac words_equal :=
  repeat (rewrite xs_add || rewrite ds_add);
  solve [repeat first [reflexivity | solve [lia] | progress f_equal]].
Ltac combine H K :=
  eapply join; [exact H | exact K | lia | words_equal | words_equal | words_equal].
Ltac zero_returns :=
  cbn [Nat.mul power]; repeat rewrite Nat.add_0_r; reflexivity.

Lemma dec_m m i s :
  power (4*m)
    (m3 (xs (2+2*i+2*m) (a (d s))))
    (m3 (xs (2+2*i) (a (d (xs (6*m) s))))).
Proof.
  revert s. induction m; intro s. zero_returns.
  combine (four (r_dec (i+m) s)) (IHm (xs 6 s)).
Qed.

Lemma transfer m i j s t : power (2*m) s t ->
  power (4*m)
    (m3 (xs (1+2*i) (a (xs (2*j+2*m) (a (ds 2 (x s)))))))
    (m3 (xs (1+2*i+2*m) (a (xs (2*j) (a (ds 2 (xs (1+2*m) t))))))).
Proof.
  revert i s t. induction m; intros i s t H.
  - change (s=t) in H. subst. zero_returns.
  - replace (2*S m) with (2+2*m) in H by lia.
    apply power_app in H. destruct H as [v [H K]].
    combine (four (r_transfer i (j+m) s v H))
      (IHm (S i) (xs 2 v) (xs 2 t) (pass_pair _ _ _ K)).
Qed.

Lemma transfer' m i j s t : power (2*m) s t ->
  power (4*m)
    (m3 (xs (1+2*i) (a (xs (3+2*j+2*m) (a (x s))))))
    (m3 (xs (1+2*i+2*m) (a (xs (3+2*j) (a (xs (1+2*m) t)))))).
Proof.
  revert i s t. induction m; intros i s t H.
  - change (s=t) in H. subst. zero_returns.
  - replace (2*S m) with (2+2*m) in H by lia.
    apply power_app in H. destruct H as [v [H K]].
    combine (four (r_transfer' i (j+m) s v H))
      (IHm (S i) (xs 2 v) (xs 2 t) (pass_pair _ _ _ K)).
Qed.

Lemma eat6 m i s :
  power (4*m) (m3 (xs (2*i) (ds (6*m) s))) (m3 (xs (2*i+16*m) s)).
Proof.
  revert i. induction m; intro i. zero_returns.
  combine (four (r_m6 i (ds (6*m) s))) (IHm (i+8)).
Qed.
Lemma eat10 m i s :
  power (4*m) (m3 (xs (1+2*i) (ds (10*m) s))) (m3 (xs (1+2*i+24*m) s)).
Proof.
  revert i. induction m; intro i. zero_returns.
  combine (four (r_m10 i (ds (10*m) s))) (IHm (i+12)).
Qed.
Lemma r_m8 i j s :
  G (m3 (xs (1+2*i) (a (xs j (ds 8 s)))))
    (m0 (xs (3+2*i) (a (xs (18+j) s)))).
Proof.
  destruct (Nat.Even_or_Odd j) as [[k ->] | [k ->]].
  - apply r_m8a.
  - replace (2*k+1) with (1+2*k) by lia. apply r_m8b.
Qed.
Lemma eat8 m i j s :
  power (4*m)
    (m3 (xs (1+2*i) (a (xs j (ds (8*m) s)))))
    (m3 (xs (1+2*i+2*m) (a (xs (j+18*m) s)))).
Proof.
  revert i j. induction m; intros i j. zero_returns.
  combine (four (r_m8 i j (ds (8*m) s))) (IHm (S i) (j+18)).
Qed.

Lemma even_a m i s :
  power (2*m) (xa (xs (2*i+2*m) (a s))) (xa (xs (2*i) (a (ds (2*m) s)))).
Proof.
  revert s. induction m; intro s. zero_returns.
  combine (two (r_even (i+m) s)) (IHm (ds 2 s)).
Qed.
Lemma short2 m i s :
  power (2*m) (xa (xs (2*i) (ds (2*m) s))) (xa (xs (2*i+6*m) s)).
Proof.
  revert i. induction m; intro i. zero_returns.
  combine (two (r_d2 i (ds (2*m) s))) (IHm (i+3)).
Qed.
Lemma short6 m i s :
  power (2*m) (xa (xs (1+2*i) (ds (6*m) s))) (xa (xs (1+2*i+14*m) s)).
Proof.
  revert i. induction m; intro i. zero_returns.
  combine (two (r_d6 i (ds (6*m) s))) (IHm (i+7)).
Qed.

Lemma odd_a m i u j s :
  power (2*m) (xa (long (1+2*i) u (1+2*j+4*m) (a s)))
    (xa (long (1+2*i+2*m) u (1+2*j) (a (ds (2*m) s)))).
Proof.
  revert i s. induction m; intros i s. zero_returns.
  combine (two (r_odd i (j+2*m) u s)) (IHm (S i) (ds 2 s)).
Qed.
Lemma long2 m i u j s :
  power (2*m) (xa (long (1+2*i) u (1+2*j) (ds (2*m) s)))
    (xa (long (1+2*i+2*m) u (1+2*j+4*m) s)).
Proof.
  revert i j. induction m; intros i j. zero_returns.
  combine (two (r_odd2 i j u (ds (2*m) s))) (IHm (S i) (j+2)).
Qed.
Lemma long6 m i u j s :
  power (2*m) (xa (long (1+2*i) u (2*j) (ds (6*m) s)))
    (xa (long (1+2*i+2*m) u (2*j+12*m) s)).
Proof.
  revert i j. induction m; intros i j. zero_returns.
  combine (two (r_odd6 i j u (ds (6*m) s))) (IHm (S i) (j+6)).
Qed.

Lemma four_d s : power 2 (ds 4 s) (xs 10 s).
Proof.
  exists (xs 7 (d s)). split. apply r_ddd.
  exists (xs 10 s). split. 2: reflexivity.
  pose proof (pass 1 3 (x (d s)) (xs 4 s)) as H.
  assert (K : power 1 (x (d s)) (xs 4 s)) by
    (exists (xs 4 s); split; [apply r_xd|reflexivity]).
  destruct (H K) as [v [Hv E]]. cbn [power] in E. subst. exact Hv.
Qed.
Lemma eat4 m s : power (2*m) (ds (4*m) s) (xs (10*m) s).
Proof.
  induction m. zero_returns.
  combine (four_d (ds (4*m) s))
    (pass (2*m) 5 (ds (4*m) s) (xs (10*m) s) IHm).
Qed.

(** Binary run lengths.  X n and Dn n contain n+1 copies of 01 and
    0111, respectively.  No normalization invariant is needed. *)
Inductive word : Type :=
| Nil
| W0 (w : word)
| W1 (w : word)
| X (n : N) (w : word)
| Dn (n : N) (w : word).

Local Notation val := N.to_nat.
Fixpoint denote (w : word) (s : side) : side :=
  match w with
  | Nil => s
  | W0 t => z (denote t s)
  | W1 t => o (denote t s)
  | X n t => xs (S (val n)) (denote t s)
  | Dn n t => ds (S (val n)) (denote t s)
  end.
Definition tape_of w := denote w blank.

Definition putx (n : N) (w : word) : word :=
  match n, w with
  | N0, _ => w
  | _, X k t => X (n+k) t
  | _, _ => X (N.pred n) w
  end.
Definition putd (n : N) (w : word) : word :=
  match n, w with
  | N0, _ => w
  | _, Dn k t => Dn (n+k) t
  | _, _ => Dn (N.pred n) w
  end.

Lemma putx_ok n w l : denote (putx n w) l = xs (val n) (denote w l).
Proof.
  destruct n as [|p]. reflexivity.
  destruct w; cbn [putx denote]; try rewrite xs_add;
    f_equal; lia.
Qed.
Lemma putd_ok n w l : denote (putd n w) l = ds (val n) (denote w l).
Proof.
  destruct n as [|p]. reflexivity.
  destruct w; cbn [putd denote]; try rewrite ds_add;
    f_equal; lia.
Qed.

Definition push (c : sym) (w : word) :=
  match c, w with
  | S1, _ => W1 w
  | S0, W1 (W1 (W1 t)) => putd 1 t
  | S0, W1 t => putx 1 t
  | S0, _ => W0 w
  end.
Definition pop (w : word) : sym * word :=
  match w with
  | Nil => (S0,Nil)
  | W0 t => (S0,t)
  | W1 t => (S1,t)
  | X n t => (S0,W1 (putx n t))
  | Dn n t => (S0,W1 (W1 (W1 (putd n t))))
  end.

Lemma push_ok c w l : denote (push c w) l = Cons c (denote w l).
Proof.
  destruct c, w; try reflexivity.
  destruct w; try destruct w; cbn [push]; rewrite ?putx_ok, ?putd_ok; reflexivity.
Qed.
Lemma pop_ok w l : w <> Nil \/ l = blank ->
  let '(c,t) := pop w in denote w l = Cons c (denote t l).
Proof.
  intro H. destruct w; cbn [pop denote]; rewrite ?putx_ok, ?putd_ok; try reflexivity.
  destruct H as [H | ->]. contradiction. apply const_unfold.
Qed.

Definition wa w := W0 (putx 1 w).
Definition wxa v w := X 0 (W0 (X v w)).
Definition wm3 w := W0 (X 1 (W1 (X 0 (Dn 0 (W1 (W1 w)))))).
Lemma wa_ok w l : denote (wa w) l = a (denote w l).
Proof. unfold wa. cbn [denote]. rewrite putx_ok. reflexivity. Qed.
Lemma wxa_ok v w l : denote (wxa v w) l = xa (xs (val v) (denote w l)).
Proof. reflexivity. Qed.
Lemma wm3_ok w l : denote (wm3 w) l = m3 (denote w l).
Proof. reflexivity. Qed.

(** Fallback for a single return. The concrete simulator uses the
    original transition table, except for runs of 01 in A, B and F.
    If [closed] is false it cannot read past the left boundary. *)
Lemma half n :
  val n = 2 * val (N.div2 n) + (if N.even n then 0 else 1).
Proof.
  pose proof (N.div2_odd n) as H. rewrite <- N.negb_even in H.
  destruct (N.even n); cbn [negb N.b2n] in H; lia.
Qed.

Definition switch q := match q with A => B | _ => A end.
Lemma right_one q l r : q = A \/ q = B ->
  reaches (cfg q R l (x r)) (cfg (switch q) R (x l) r).
Proof.
  intros [->| ->]; unfold reaches, cfg, switch, x, o, z.
  - do 2 literal. apply evstep_refl.
  - do 4 literal. apply evstep_refl.
Qed.
Lemma across q n l r : q = A \/ q = B ->
  reaches (cfg q R l (xs (S (val n)) r))
    (cfg (if N.even n then switch q else q) R (xs (S (val n)) l) r).
Proof.
  intro H. rewrite (half n). destruct (N.even n).
  - rewrite Nat.add_0_r. cbn [xs]. rewrite <- xs_one at 1.
    eapply compose. apply right_many. exact H. apply right_one. exact H.
  - replace (S (2 * val (N.div2 n) + 1)) with (2*S (val (N.div2 n))) by lia.
    apply right_many. exact H.
Qed.

Inductive location := Head (q : state) (e : dir) (l r : word).
Definition meaning (ext : side) p :=
  match p with Head q e l r => cfg q e (denote l ext) (tape_of r) end.
Definition move (q : state) (c : sym) l r :=
  match tm (q,c) with
  | Some (w,R,q') => Some (Head q' R (push w l) r)
  | Some (w,L,q') => Some (Head q' L l (push w r))
  | None => None
  end.
Definition ordinary_l q l r :=
  let '(c,t) := pop l in move q c t r.
Definition ordinary_r q l r :=
  let '(c,t) := pop r in move q c l t.

Definition micro (closed : bool) (p : location) : option location :=
  match p with
  | Head q L l r =>
    match l, q with
    | Nil, _ => if closed then move q S0 Nil r else None
    | X n t, F => Some (Head F L t (putx (N.succ n) r))
    | _, _ => ordinary_l q l r
    end
  | Head q R l r =>
    match r, q with
    | X n t, A | X n t, B =>
        Some (Head (if N.even n then switch q else q) R (putx (N.succ n) l) t)
    | _, _ => ordinary_r q l r
    end
  end.

Definition safe ext c p :=
  match p with
  | None => True
  | Some p' => reaches c (meaning ext p')
  end.

Lemma move_ok ext q s l r :
  safe ext (q,(denote l ext,s,tape_of r)) (move q s l r).
Proof.
  unfold move. match goal with
    |- context [tm ?p] => destruct (tm p) as [[[w [|]] q']|] eqn:H
  end; try exact Logic.I.
  all: cbn [safe meaning]; unfold tape_of; rewrite push_ok;
    eapply evstep_step; [first [apply @step_left; exact H | apply @step_right; exact H]
                       | apply evstep_refl].
Qed.
Lemma ordinary_l_ok ext q l r : l <> Nil ->
  safe ext (meaning ext (Head q L l r)) (ordinary_l q l r).
Proof.
  intro H. unfold ordinary_l, meaning.
  pose proof (pop_ok l ext (or_introl H)) as K.
  destruct (pop l) as [s t]. rewrite K. apply move_ok.
Qed.
Lemma ordinary_r_ok ext q l r :
  safe ext (meaning ext (Head q R l r)) (ordinary_r q l r).
Proof.
  unfold ordinary_r, meaning, tape_of.
  pose proof (pop_ok r blank (or_intror eq_refl)) as K.
  destruct (pop r) as [s t]. rewrite K. apply move_ok.
Qed.

Definition outside (closed : bool) l := if closed then blank else l.
Lemma micro_ok closed l p :
  let ext := outside closed l in safe ext (meaning ext p) (micro closed p).
Proof.
  intro ext. destruct p as [q [|] u v].
  - destruct u; try (apply ordinary_l_ok; discriminate).
    + unfold ext, outside. destruct closed. exact (move_ok blank q S0 Nil v). exact Logic.I.
    + destruct q; try (apply ordinary_l_ok; discriminate).
      cbn [micro safe meaning denote]. unfold tape_of.
      rewrite putx_ok, N2Nat.inj_succ. apply left_many.
  - destruct v; try apply ordinary_r_ok.
    destruct q; try apply ordinary_r_ok.
    all: cbn [micro safe meaning]; unfold tape_of; cbn [denote];
      rewrite putx_ok, N2Nat.inj_succ; apply across; auto.
Qed.

Fixpoint execute (fuel : nat) (closed : bool) p :=
  match fuel with
  | 0 => p
  | S j =>
    match micro closed p with
    | None => p
    | Some p' => execute j closed p'
    end
  end.
Lemma execute_ok n closed l p :
  let ext := outside closed l in
  reaches (meaning ext p) (meaning ext (execute n closed p)).
Proof.
  intro ext. revert p. induction n; intro p. apply evstep_refl.
  cbn [execute]. pose proof (micro_ok closed l p) as H.
  destruct (micro closed p).
  - eapply compose. exact H. apply IHn.
  - apply evstep_refl.
Qed.

Definition start w := Head A R (X 1 (W0 Nil)) w.
Definition extract (p : location) :=
  match p with
  | Head A L Nil (W1 (X n w)) => Some (putx n w)
  | _ => None
  end.
Definition single w := extract (execute 2000 false (start w)).

Lemma extract_ok l p w : extract p = Some w -> meaning l p = leave l (tape_of w).
Proof.
  destruct p as [q e u v]. destruct q, e; try discriminate.
  destruct u; try discriminate. destruct v; try discriminate.
  destruct v; try discriminate.
  cbn [extract]. intro H. injection H as <-. unfold meaning, tape_of.
  rewrite putx_ok. reflexivity.
Qed.
Lemma single_ok w t : single w = Some t -> G (tape_of w) (tape_of t).
Proof.
  intros H l. unfold single in H. rewrite <- (extract_ok l _ _ H).
  exact (execute_ok 2000 false l (start w)).
Qed.

(** The initial segment and the last, incomplete return run on blank
    tails in both directions. They need no symbolic assumptions. *)
Definition boot := execute 420 true (Head A R Nil Nil).
Definition seed := Eval vm_compute in
  match extract boot with Some w => w | None => Nil end.
Lemma boot_ok : reaches c0 (enter blank (tape_of seed)).
Proof.
  eapply compose. 2: apply restore.
  assert (H : extract boot = Some seed) by (vm_compute; reflexivity).
  rewrite <- (extract_ok blank _ _ H).
  exact (execute_ok 420 true blank (Head A R Nil Nil)).
Qed.

Definition is_E0 p :=
  match p with
  | Head E R _ (W1 _) => false
  | Head E R _ _ => true
  | _ => false
  end.
Definition terminal w := is_E0 (execute (32*1000) true (start w)).
Lemma E0_ok p : is_E0 p = true -> halted tm (meaning blank p).
Proof.
  destruct p as [q e l r]. destruct q, e; try discriminate.
  destruct r; try discriminate; reflexivity.
Qed.
Lemma terminal_ok w : terminal w = true -> halts tm (enter blank (tape_of w)).
Proof.
  intro H. eapply halts_evstep. 2: exact (execute_ok (32*1000) true blank (start w)).
  exists 0. eexists. split. constructor. apply E0_ok. exact H.
Qed.

(** Planning one reduction of [power n]. A nested plan asks for an
    evaluation on a suffix. Its continuation is just a word constructor.
    The driver checks that the cost is positive and fits in the budget.
    Failure to match a pattern always allows the single-return fallback. *)
Inductive plan :=
| Skip
| Direct (cost : N) (result : word)
| Nested (cost subcost : N) (input : word) (resume : word -> word).

Definition justified s p :=
  match p with
  | Skip => True
  | Direct n t => n <> 0%N -> power (val n) s (tape_of t)
  | Nested n k w f => n <> 0%N -> forall t,
      power (val k) (tape_of w) (tape_of t) -> power (val n) s (tape_of (f t))
  end.

(** [blocks cap d n] is the number of groups of size d we can take
    from n items. Only the upper bound on the result matters. *)
Local Open Scope N_scope.
Definition blocks cap (d n : N) :=
  N.min cap
    (match d with
     | 2 => N.div2 n
     | 4 => N.div2 (N.div2 n)
     | 8 => N.div2 (N.div2 (N.div2 n))
     | _ => n / d
     end).

Lemma blocks_ok cap d n : d <> 0 -> d * blocks cap d n <= n.
Proof.
  intro H. unfold blocks.
  eapply N.le_trans. apply N.mul_le_mono_l. apply N.le_min_r.
  assert (K : d * (n/d) <= n) by (pose proof (N.div_mod n d H); lia).
  destruct d as [|[p|[p|[p|[p|p|]|]|]|]]; try exact K.
  all: repeat rewrite N.div2_div;
    repeat rewrite N.Div0.div_div by discriminate; exact K.
Qed.

Fixpoint prefix (us : list N) w :=
  match us with
  | [] => w
  | n :: u => putx (2*n) (wa (prefix u w))
  end.
Fixpoint scan (j : N) (t : word) : list N * N * word :=
  match t with
  | W0 (X k s) =>
    if N.even j then
      let '(u,v,r) := scan k s in (N.div2 j :: u,v,r)
    else ([],j,t)
  | _ => ([],j,t)
  end.

Local Close Scope N_scope.
Lemma prefix_ok u w l : denote (prefix u w) l = middle (map val u) (denote w l).
Proof.
  induction u. reflexivity.
  cbn [prefix middle map]. rewrite putx_ok, wa_ok, IHu, N2Nat.inj_mul. reflexivity.
Qed.
Lemma scan_ok j t :
  let '(u,v,r) := scan j t in
  xs (val j) (tape_of t) = middle (map val u) (xs (val v) (tape_of r)).
Proof.
  revert j t. fix IH 2. intros j t. destruct t; try reflexivity.
  destruct t; try reflexivity. cbn [scan]. pose proof (half j) as H.
  destruct (N.even j); [|reflexivity].
  pose proof (IH n t) as IHt. destruct (scan n t) as [[u v] r].
  cbn [middle map]. rewrite <- IHt. rewrite H, Nat.add_0_r. reflexivity.
Qed.

Lemma denote_a j t l : denote (W0 (X j t)) l = a (xs (val j) (denote t l)).
Proof. reflexivity. Qed.
Lemma denote_x j t l : denote (X j t) l = xs (S (val j)) (denote t l).
Proof. reflexivity. Qed.
Lemma denote_d j t l : denote (Dn j t) l = ds (S (val j)) (denote t l).
Proof. reflexivity. Qed.

Lemma adjust n s t n' s' t' :
  power n' s' t' -> n = n' -> s = s' -> t = t' -> power n s t.
Proof. intros H -> -> ->. exact H. Qed.

Ltac decode_words :=
  try unfold tape_of; try unfold long;
  repeat first [rewrite wm3_ok | rewrite wxa_ok | rewrite prefix_ok |
                rewrite wa_ok | rewrite putx_ok | rewrite putd_ok |
                rewrite denote_a | rewrite denote_x | rewrite denote_d].

Ltac by_rule H :=
  eapply adjust; [exact H | lia | decode_words; words_equal | decode_words; words_equal].

Ltac bound m :=
  match goal with
  | |- context [blocks ?c ?d ?n] =>
     let H := fresh "bound" in
     assert (H : (d * blocks c d n <= n)%N) by (apply blocks_ok; discriminate);
     remember (blocks c d n) as m in *
  end.

Local Open Scope N_scope.
Definition after_middle cap v u j t :=
  match t with
  | W0 (X k r) =>
    if N.even j then Skip else
    let m := blocks cap 4 j in
    Direct (2*m) (wxa (v+2*m) (wa (prefix u
      (putx (j-4*m) (wa (putd (2*m) (putx k r)))))))
  | Dn k r =>
    let rate := if N.even j then 6 else 2 in
    let m := blocks cap rate (N.succ k) in
    Direct (2*m) (wxa (v+2*m) (wa (prefix u
      (putx (j+2*rate*m) (putd (N.succ k-rate*m) r)))))
  | _ => Skip
  end.
Local Close Scope N_scope.

Lemma after_middle_ok cap v u j t : N.even v = false ->
  justified (xa (long (val v) (map val u) (val j) (tape_of t)))
    (after_middle cap v u j t).
Proof.
  intro Hv. pose proof (half v) as V. rewrite Hv in V.
  pose proof (half j) as Jv.
  destruct t; try exact Logic.I.
  - destruct t; try exact Logic.I. unfold after_middle.
    destruct (N.even j); [exact Logic.I|]. bound m. intro H.
    by_rule (odd_a (val m) (val (N.div2 v)) (map val u)
      (val (N.div2 j)-2*val m) (xs (val n) (tape_of t))).
  - unfold after_middle. destruct (N.even j); bound m; intro H.
    + by_rule (long6 (val m) (val (N.div2 v)) (map val u) (val (N.div2 j))
        (ds (S (val n)-6*val m) (tape_of t))).
    + by_rule (long2 (val m) (val (N.div2 v)) (map val u) (val (N.div2 j))
        (ds (S (val n)-2*val m) (tape_of t))).
Qed.

Local Open Scope N_scope.
Definition at_xa cap v w :=
  match w with
  | W0 (X j t) =>
    if v =? 0 then Direct 3 (wm3 (putx j t))
    else if N.even v then
      let m := blocks cap 2 v in
      Direct (2*m) (wxa (v-2*m) (wa (putd (2*m) (putx j t))))
    else
      let '(u,k,r) := scan j t in after_middle cap v u k r
  | Dn k t =>
    let rate := if N.even v then 2 else 6 in
    let gain := if N.even v then 6 else 14 in
    let m := blocks cap rate (N.succ k) in
    Direct (2*m) (wxa (v+gain*m) (putd (N.succ k-rate*m) t))
  | _ => Skip
  end.
Local Close Scope N_scope.

Lemma at_xa_ok cap v w :
  justified (xa (xs (val v) (tape_of w))) (at_xa cap v w).
Proof.
  pose proof (half v) as V. destruct w; try exact Logic.I.
  - destruct w; try exact Logic.I. unfold at_xa.
    destruct (v =? 0)%N eqn:Z.
    + apply N.eqb_eq in Z. subst v. intro H.
      unfold tape_of. rewrite wm3_ok, putx_ok. apply phases.
    + destruct (N.even v) eqn:Hv.
      * bound m. intro H.
        by_rule (even_a (val m) (val (N.div2 v)-val m) (xs (val n) (tape_of w))).
      * pose proof (scan_ok n w) as K. destruct (scan n w) as [[u k] r].
        change (justified (xa (xs (val v) (a (xs (val n) (tape_of w)))))
          (after_middle cap v u k r)).
        rewrite K. apply after_middle_ok. exact Hv.
  - unfold at_xa. destruct (N.even v); bound m; intro H.
    + by_rule (short2 (val m) (val (N.div2 v)) (ds (S (val n)-2*val m) (tape_of w))).
    + by_rule (short6 (val m) (val (N.div2 v)) (ds (S (val n)-6*val m) (tape_of w))).
Qed.

Local Open Scope N_scope.
Definition at_x n v w :=
  if v =? 0 then
    match w with
    | W0 (X j t) => at_xa (N.div2 n) j t
    | _ => Skip
    end
  else
    let k := N.succ v in
    Nested n n (if N.even k then w else X 0 w) (putx (2*N.div2 k)).
Definition at_d n v w :=
  let m := blocks (N.div2 n) 4 (N.succ v) in
  Direct (2*m) (putx (10*m) (putd (N.succ v-4*m) w)).
Local Close Scope N_scope.

Lemma at_x_ok n v w : justified (tape_of (X v w)) (at_x n v w).
Proof.
  unfold at_x. destruct (v =? 0)%N eqn:Z.
  - apply N.eqb_eq in Z. subst. destruct w; try exact Logic.I.
    destruct w; try exact Logic.I. apply at_xa_ok.
  - intros H t K. pose proof (half (N.succ v)) as V.
    pose proof (pass _ (val (N.div2 (N.succ v))) _ _ K) as P.
    destruct (N.even (N.succ v)); by_rule P.
Qed.
Lemma at_d_ok n v w : justified (tape_of (Dn v w)) (at_d n v w).
Proof.
  unfold at_d. bound m. intro H.
  by_rule (eat4 (val m) (ds (S (val v)-4*val m) (tape_of w))).
Qed.

(** When M3 is followed by an odd number of copies of x and then a,
    two patterns allow a recursive call. In either case the suffix
    consumes 2m returns, while the whole word consumes 4m. *)
Local Open Scope N_scope.
Definition carry cap v j t :=
  let m := blocks cap 2 j in
  Nested (4*m) (2*m) t (fun r =>
    wm3 (putx (v+2*m) (wa (putx (j-2*m) (wa (putd 2 (putx (1+2*m) r))))))).
Definition carry' cap v j t :=
  let m := blocks cap 2 (j-3) in
  Nested (4*m) (2*m) t (fun r =>
    wm3 (putx (v+2*m) (wa (putx (j-2*m) (wa (putx (1+2*m) r)))))).
Local Close Scope N_scope.

Lemma carry_ok cap v j t : N.even v = false -> N.even j = true ->
  justified (m3 (xs (val v) (a (xs (val j) (a (ds 2 (x (tape_of t))))))))
    (carry cap v j t).
Proof.
  intros Hv Hj. pose proof (half v) as V. rewrite Hv in V.
  pose proof (half j) as Jv. rewrite Hj in Jv.
  unfold carry. bound m. intros H r K. rewrite N2Nat.inj_mul in K.
  by_rule (transfer (val m) (val (N.div2 v)) (val (N.div2 j)-val m)
    (tape_of t) (tape_of r) K).
Qed.
Lemma carry'_ok cap v j t : N.even v = false -> N.even j = false ->
  justified (m3 (xs (val v) (a (xs (val j) (a (x (tape_of t)))))))
    (carry' cap v j t).
Proof.
  intros Hv Hj. pose proof (half v) as V. rewrite Hv in V.
  pose proof (half j) as Jv. rewrite Hj in Jv.
  unfold carry'. bound m. intros H r K. rewrite N2Nat.inj_mul in K.
  by_rule (transfer' (val m) (val (N.div2 v)) (val (N.div2 j)-1-val m)
    (tape_of t) (tape_of r) K).
Qed.

Local Open Scope N_scope.
Definition after_a cap v j w :=
  match w with
  | Dn k t =>
      let m := blocks cap 8 (N.succ k) in
      Direct (4*m) (wm3 (putx (v+2*m) (wa
        (putx (j+18*m) (putd (N.succ k-8*m) t)))))
  | W0 (X k t) =>
      if N.even j then
        match k, t with
        | 0, Dn 1 (X h r) => carry cap v j (putx h r)
        | _, _ => Skip
        end
      else if k =? 0 then Skip else carry' cap v j (putx (N.pred k) t)
  | _ => Skip
  end.
Local Close Scope N_scope.

Lemma after_a_ok cap v j w : N.even v = false ->
  justified (m3 (xs (val v) (a (xs (val j) (tape_of w))))) (after_a cap v j w).
Proof.
  intro Hv. pose proof (half v) as V. rewrite Hv in V.
  destruct w; try exact Logic.I.
  - destruct w; try exact Logic.I. unfold after_a.
    destruct (N.even j) eqn:Hj.
    + destruct n; try exact Logic.I. destruct w; try exact Logic.I.
      destruct n as [|[p|p|]]; try exact Logic.I. destruct w; try exact Logic.I.
      pose proof (carry_ok cap v j (putx n w) Hv Hj) as K.
      unfold tape_of in K. rewrite putx_ok in K. exact K.
    + destruct (n =? 0)%N eqn:Hn. exact Logic.I. apply N.eqb_neq in Hn.
      pose proof (carry'_ok cap v j (putx (N.pred n) w) Hv Hj) as K.
      unfold tape_of in K. rewrite putx_ok in K.
      unfold tape_of. rewrite denote_a. replace (val n) with (S (val (N.pred n))) by lia.
      exact K.
  - unfold after_a. bound m. intro H.
    by_rule (eat8 (val m) (val (N.div2 v)) (val j)
      (ds (S (val n)-8*val m) (tape_of w))).
Qed.

Local Open Scope N_scope.
Definition at_m3 cap v w :=
  match w with
  | W0 (X j t) =>
    if N.even v then
      match j, t with
      | 0, Dn k r =>
        let m := blocks cap 2 (v-2) in
        Direct (4*m) (wm3 (putx (v-2*m)
          (wa (putd 1 (putx (6*m) (putd k r))))))
      | _, _ => Skip
      end
    else after_a cap v j t
  | Dn k r =>
    let rate := if N.even v then 6 else 10 in
    let gain := if N.even v then 16 else 24 in
    let m := blocks cap rate (N.succ k) in
    Direct (4*m) (wm3 (putx (v+gain*m) (putd (N.succ k-rate*m) r)))
  | _ => Skip
  end.
Local Close Scope N_scope.

Lemma at_m3_ok cap v w :
  justified (m3 (xs (val v) (tape_of w))) (at_m3 cap v w).
Proof.
  pose proof (half v) as V. destruct w; try exact Logic.I.
  - destruct w; try exact Logic.I. unfold at_m3.
    destruct (N.even v) eqn:Hv.
    + destruct n; try exact Logic.I. destruct w; try exact Logic.I.
      bound m. intro H.
      eapply adjust.
      1: exact (dec_m (val m) (val (N.div2 v)-1-val m) (ds (val n) (tape_of w))).
      1: lia.
      all: decode_words; try rewrite (N2Nat.inj_mul 6 m); words_equal.
    + apply after_a_ok. exact Hv.
  - unfold at_m3. destruct (N.even v); bound m; intro H.
    + by_rule (eat6 (val m) (val (N.div2 v)) (ds (S (val n)-6*val m) (tape_of w))).
    + by_rule (eat10 (val m) (val (N.div2 v)) (ds (S (val n)-10*val m) (tape_of w))).
Qed.

Definition split_m3 cap w :=
  match w with
  | X k r => at_m3 cap (N.succ k) r
  | _ => at_m3 cap 0%N w
  end.
Lemma split_m3_ok cap w : justified (m3 (tape_of w)) (split_m3 cap w).
Proof.
  destruct w as [|w|w|n w|n w].
  1: exact (at_m3_ok cap 0%N Nil).
  1: exact (at_m3_ok cap 0%N (W0 w)).
  1: exact (at_m3_ok cap 0%N (W1 w)).
  2: exact (at_m3_ok cap 0%N (Dn n w)).
  pose proof (at_m3_ok cap (N.succ n) w) as H.
  rewrite N2Nat.inj_succ in H. exact H.
Qed.

Local Open Scope N_scope.
Definition plan_for n w :=
  match w with
  | X k t => at_x n k t
  | Dn k t => at_d n k t
  | W0 (X 1 (W1 (X 0 (Dn 0 (W1 (W1 t)))))) => split_m3 (N.div2 (N.div2 n)) t
  | _ => Skip
  end.
Local Close Scope N_scope.

Lemma plan_ok n w : justified (tape_of w) (plan_for n w).
Proof.
  destruct w; [exact Logic.I | | exact Logic.I | apply at_x_ok | apply at_d_ok].
  destruct w; try exact Logic.I. destruct n0 as [|[p|p|]]; try exact Logic.I.
  do 2 (destruct w; try exact Logic.I). destruct n0; try exact Logic.I.
  destruct w; try exact Logic.I. destruct n0; try exact Logic.I.
  do 2 (destruct w; try exact Logic.I). exact (split_m3_ok (N.div2 (N.div2 n)) w).
Qed.

(** Stack machine for evaluating a power of G. A frame contains
    the unspent budget and the prefix to restore on return. *)
Definition frame := (N * (word -> word))%type.
Inductive job :=
| Task (budget : N) (input : word) (stack : list frame)
| Failed.

Local Open Scope N_scope.
Definition fallback n w stack :=
  match single w with
  | Some t => Task (N.pred n) t stack
  | None => Failed
  end.
Definition spend n w stack p :=
  match p with
  | Direct cost t =>
    if andb (0 <? cost) (cost <=? n)
    then Task (n-cost) t stack else fallback n w stack
  | Nested cost k t f =>
    if andb (0 <? cost) (cost <=? n)
    then Task k t ((n-cost,f)::stack) else fallback n w stack
  | Skip => fallback n w stack
  end.
Definition advance (j : job) : job :=
  match j with
  | Task 0 w ((n,f)::stack) => Task n (f w) stack
  | Task 0 _ [] | Failed => j
  | Task n w stack => spend n w stack (plan_for n w)
  end.
Definition evaluate (fuel n : N) := N.iter fuel advance (Task n seed []).
Definition check (fuel n : N) :=
  match evaluate fuel n with
  | Task 0 w [] => terminal w
  | _ => false
  end.
Local Close Scope N_scope.

(** Reading the stack from top to bottom gives the outstanding proof
    obligations. Each iteration preserves sufficiency backwards. *)
Fixpoint pending (stack : list frame) w : Prop :=
  match stack with
  | [] => halts tm (enter blank (tape_of w))
  | (n,f) :: st =>
    exists v, power (val n) (tape_of (f w)) (tape_of v) /\ pending st v
  end.
Definition succeeds j :=
  match j with
  | Failed => False
  | Task n w st =>
    exists t, power (val n) (tape_of w) (tape_of t) /\ pending st t
  end.

Lemma fallback_ok n w st :
  n <> 0%N -> succeeds (fallback n w st) -> succeeds (Task n w st).
Proof.
  intros H. unfold fallback. destruct (single w) as [v|] eqn:K.
  - intros [t [P T]]. exists t. split. 2: exact T.
    replace (val n) with (S (val (N.pred n))) by lia.
    exists (tape_of v). split. apply single_ok. exact K. exact P.
  - intro F. contradiction.
Qed.

Lemma spend_ok n w st p : n <> 0%N -> justified (tape_of w) p ->
  succeeds (spend n w st p) -> succeeds (Task n w st).
Proof.
  intros H J. destruct p as [|c u|c k u f].
  - apply fallback_ok. exact H.
  - unfold spend. destruct (andb (0 <? c) (c <=? n))%N eqn:E.
    + apply Bool.andb_true_iff in E. destruct E as [E Lc].
      apply N.ltb_lt in E. apply N.leb_le in Lc.
      intros [t [P T]]. exists t. split. 2: exact T.
      replace (val n) with (val c + val (n-c)) by lia.
      apply power_app. exists (tape_of u). split. apply J. lia. exact P.
    + apply fallback_ok. exact H.
  - unfold spend. destruct (andb (0 <? c) (c <=? n))%N eqn:E.
    + apply Bool.andb_true_iff in E. destruct E as [E Lc].
      apply N.ltb_lt in E. apply N.leb_le in Lc.
      intros [v [P [t [K T]]]]. exists t. split. 2: exact T.
      replace (val n) with (val c + val (n-c)) by lia.
      apply power_app. exists (tape_of (f v)). split. apply J. lia. exact P. exact K.
    + apply fallback_ok. exact H.
Qed.

Lemma advance_ok j : succeeds (advance j) -> succeeds j.
Proof.
  destruct j as [[|n] w st|].
  - destruct st as [|[m f] st]. exact (fun H => H).
    intro H. exists w. split. reflexivity. exact H.
  - apply spend_ok. discriminate. apply plan_ok.
  - exact (fun H => H).
Qed.

Lemma evaluate_ok fuel n : succeeds (evaluate fuel n) -> succeeds (Task n seed []).
Proof.
  unfold evaluate. induction fuel using N.peano_ind.
  - exact (fun H => H).
  - rewrite N.iter_succ. intro H. apply IHfuel. apply advance_ok. exact H.
Qed.

Lemma check_ok fuel n : check fuel n = true -> halts tm c0.
Proof.
  intro H.
  assert (K : succeeds (evaluate fuel n)).
  { unfold check in H. destruct (evaluate fuel n) as [[|m] w st|]; try discriminate.
    destruct st; try discriminate.
    exists w. split. reflexivity. apply terminal_ok. exact H. }
  apply evaluate_ok in K. destruct K as [v [P K]].
  eapply halts_evstep. exact K.
  eapply compose. apply boot_ok. exact (on_blank _ _ _ P).
Qed.

(** The number of complete four-return cycles and the fuel are just
    search hints. [check_ok] is valid for every choice of these numbers.
    The final test still has to reach E scanning a zero. *)
Definition cycles : N :=
  8171497964494720469171362978648517108527520135550104903312248107037520114536168824125072162501408764939795904561332260936528166100795856789663537515878137027973502939792650795051455085144123899408316910566461913415870462247810879483225384323762993643280066856411268952760469953734731841262447442904883286239821506042837841572123716178995101470500881911537597471429990730142949915%N.

End Run436.

Theorem halt : halts tm c0.
Proof.
  apply (Run436.check_ok 5200000%N (4 * Run436.cycles)%N).
  vm_compute. reflexivity.
Qed.
