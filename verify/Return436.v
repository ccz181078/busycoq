From BusyCoq Require Import Individual62 Longitudinal ES_v3.
Require Import ZArith ZifyNat Lia String List NArith.

(* Halting of #436 on the 515 list, following wildfire032 (PR #159).
   The left blank side restores 01010 A> from <A 101. Counting these
   returns lets us run the same evaluator recursively on a suffix. *)
Module TM436.
Definition tm := Eval compute in (TM_from_str "1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF").
Notation hR := (A,[0;1;0;1;0]).
Notation hL := (A,[1;0;1]).
Notation h := [(hR,hL)].
Notation power n := (sideRLs tm (h^^n)).
Notation Xw := [0;1].
Notation Dw := [0;1;1;1].
Notation Aw := [0;0;1].
(* Start the four-return cycles at Xw Aw Aw. This is just the zero-gap
   case of Xw Aw Xw^v Aw, so the same prefix test handles both. *)
Notation M := [0;1;0;0;1;0;0;1].
Notation xs n s := (Xw^^n *> s).
Notation ds n s := (Dw^^n *> s).
Notation x s := (Xw *> s).
Notation d s := (Dw *> s).
Notation a s := (Aw *> s).
Notation xa s := (x (a s)).
Notation ma s := (M *> s).
Notation hf := [((A,@nil Sym),(F,@nil Sym))].

Lemma pass n i s t: power n s t -> power n (xs (i*2) s) (xs (i*2) t).
Proof.
  rewrite lpow_mul. intro H. induction i; [exact H|].
  rewrite lpow_S, !Str_app_assoc. eapply segRLs_sideRLs_concat; [|exact IHi].
  apply segRLs_wall''. esx.
Qed.

(* An even gap and 001 transmit both A/F scans unchanged. *)
Notation transparent u := (segRLs tm (hf^^2) (hf^^2) u u).
Notation long i u j s := (xs i (a (u *> xs j s))).
Lemma through i u s t: transparent u ->
  sideRLs tm (hf^^2) s t ->
  power 2 (xa (xs (1+i*2) (a (u *> s))))
          (xa (xs (3+i*2) (a (u *> t)))).
Proof.
  intros K H.
  assert (P:segRLs tm (h^^2) (hf^^2)
    (Xw ++ Aw ++ Xw^^(1+i*2) ++ Aw) (Xw ++ Aw ++ Xw^^(3+i*2) ++ Aw)) by esx.
  pose proof (segRLs_sideRLs_concat P (segRLs_sideRLs_concat K H)) as T.
  rewrite !Str_app_assoc in T. exact T.
Qed.
Lemma even_gap i : transparent (Xw^^(i*2) ++ Aw).
Proof. esx. Qed.

Local Open Scope nat_scope.
Local Open Scope list_scope.
Ltac words_equal :=
  repeat rewrite lpow_add';
  solve [repeat first [reflexivity | solve [lia] | progress f_equal]].
Lemma adjust n s t n' s' t' :
  power n' s' t' -> n = n' -> s = s' -> t = t' -> power n s t.
Proof. intros H -> -> ->. exact H. Qed.

(* Both transfers shift two copies of Xw from one gap into each of the
   others. The even case has two Dw tokens, the odd case three extra Xw. *)
Definition block (b:bool) i j k :=
  M ++ Xw^^(1+i*2) ++ Aw ++ Xw^^((if b then 0 else 3)+j*2)
    ++ Aw ++ Dw^^(if b then 2 else 0) ++ Xw^^k.
Lemma transfer_step b i j:
  segRLs tm (h^^4) (h^^2) (block b i (1+j) 1) (block b (1+i) j 3).
Proof. unfold block. destruct b; rewrite !Nat.mul_add_distr_r; esx. Qed.

Lemma transfer b m i j s t: power (2*m) s t ->
  power (4*m) (block b i (j+m) 1 *> s) (block b (i+m) j (1+2*m) *> t).
Proof.
  revert i s t. induction m; intros i s t H.
  - inverts H. rewrite !Nat.mul_0_r, !Nat.add_0_r. constructor.
  - replace (2*S m) with (2+2*m) in H by lia. rewrite lpow_add in H.
    destruct (sideRLs_split H) as [v [P K]].
    apply (segRLs_sideRLs_concat (transfer_step b i (j+m))) in P.
    pose proof (IHm (1+i) _ _ (pass _ 1 _ _ K)) as Q.
    unfold block in *. repeat rewrite Str_app_assoc in *.
    rewrite lpow_add' in Q.
    eapply adjust; [eapply sideRLs_trans_add; [exact P|exact Q]|lia|words_equal|words_equal].
Qed.

(* The evaluator represents only run lengths in binary. X and Dn store one less. *)
Notation z s := (S0 >> s).
Notation o s := (S1 >> s).
Notation blank := (0inf).
Notation enter l r := ((x (x (z l))) {{A}}> r).
Notation leave l r := (l <{{A}} (o (x r))).
Notation reaches := (evstep tm).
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
  destruct w; cbn [putx denote]; try rewrite lpow_add';
    f_equal; f_equal; lia.
Qed.
Lemma putd_ok n w l : denote (putd n w) l = ds (val n) (denote w l).
Proof.
  destruct n as [|p]. reflexivity.
  destruct w; cbn [putd denote]; try rewrite lpow_add';
    f_equal; f_equal; lia.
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

Definition wa w := W0 (putx 1 w).
Definition wxa v w := X 0 (W0 (X v w)).
Definition wma w := wxa 0 (wa w).
Lemma wa_ok w l : denote (wa w) l = a (denote w l).
Proof. unfold wa. cbn [denote]. rewrite putx_ok. reflexivity. Qed.
Lemma wxa_ok v w l : denote (wxa v w) l = xa (xs (val v) (denote w l)).
Proof. reflexivity. Qed.
Lemma wma_ok w l : denote (wma w) l = ma (denote w l).
Proof. unfold wma. rewrite wxa_ok, wa_ok. reflexivity. Qed.

(** Fallback for a single return. The concrete simulator uses the
    original transition table, except for runs of 01 in A, B and F.
    No step is allowed to read past the left boundary. *)
Lemma half n :
  val n = 2 * val (N.div2 n) + (if N.even n then 0 else 1).
Proof.
  pose proof (N.div2_odd n) as H. rewrite <- N.negb_even in H.
  destruct (N.even n); cbn [negb N.b2n] in H; lia.
Qed.

Lemma left_many n l r :
  (xs (1+n) l) <{{F}} r -[tm]->+ l <{{F}} (xs (1+n) r).
Proof. es' n & l r. Qed.

Definition switch q := match q with A => B | _ => A end.
Lemma across q n l r : q = A \/ q = B ->
  l {{q}}> (xs (S (val n)) r) -[tm]->+
    (xs (S (val n)) l) {{if N.even n then switch q else q}}> r.
Proof.
  intros [-> | ->]; rewrite (half n); destruct (N.even n);
    try rewrite Nat.add_0_r;
    set (k:=val (N.div2 n));
    try replace (S (2*k+1)) with (2+k*2) by lia;
    try replace (S (2*k)) with (1+k*2) by lia;
    es' k & l r.
Qed.

Inductive loc := LH (q:state) (l r:word) | RH (q:state) (l r:word).
Definition meaning u p :=
  match p with
  | LH q l r => (denote l u) <{{q}} (tape_of r)
  | RH q l r => (denote l u) {{q}}> (tape_of r)
  end.
Definition move q c l r :=
  match tm (q,c) with
  | Some (w,R,q') => Some (RH q' (push w l) r)
  | Some (w,L,q') => Some (LH q' l (push w r))
  | None => None
  end.
Definition micro p :=
  match p with
  | LH _ Nil _ => None
  | LH F (X n l) r => Some (LH F l (putx (N.succ n) r))
  | LH q l r => let '(s,t) := pop l in move q s t r
  | RH (A as q) l (X n t) | RH (B as q) l (X n t) =>
      Some (RH (if N.even n then switch q else q) (putx (N.succ n) l) t)
  | RH q l r => let '(s,t) := pop r in move q s l t
  end.

Definition safe u c p :=
  match p with None => True | Some p' => progress tm c (meaning u p') end.
Lemma micro_ok u p : safe u (meaning u p) (micro p).
Proof.
  destruct p as [q l r|q l r]; [destruct l|destruct r]; destruct q;
    cbn [micro pop move tm safe meaning]; try exact I;
    unfold tape_of; rewrite ?push_ok; cbn [denote];
    rewrite ?putx_ok, ?putd_ok, ?N2Nat.inj_succ;
    first [apply left_many | apply across; auto |
           apply progress_base; first [apply @step_left|apply @step_right]; reflexivity].
Qed.

Fixpoint execute n p :=
  match n with
  | 0 => p
  | S j => match micro p with None => p | Some v => execute j v end
  end.
Lemma execute_ok n u p : reaches (meaning u p) (meaning u (execute n p)).
Proof.
  revert p. induction n; intro p; [finish|].
  cbn [execute]. pose proof (micro_ok u p) as H. destruct (micro p); [|finish].
  eapply evstep_trans; [apply progress_evstep; exact H|apply IHn].
Qed.

Definition start w := RH A (X 1 (W0 Nil)) w.
Definition single w :=
  match execute 2000 (start w) with
  | LH A Nil (W1 (X n t)) => Some (putx n t)
  | _ => None
  end.
Lemma single_ok w t : single w = Some t -> sideRL tm hR hL (tape_of w) (tape_of t).
Proof.
  intros H l.
  assert (K : progress tm (meaning l (start w)) (meaning l (execute 2000 (start w)))).
  { generalize 1999; intro n. cbn [execute]. pose proof (micro_ok l (start w)) as P.
    destruct (micro (start w)) eqn:E; [|destruct w; discriminate].
    eapply progress_evstep_trans; [exact P|apply execute_ok]. }
  unfold single in H. destruct (execute 2000 (start w)) as [q v r|]; try discriminate.
  destruct q, v; try discriminate. destruct r; try discriminate. destruct r; try discriminate.
  injection H as <-. change (progress tm (enter l (tape_of w)) (leave l (tape_of (putx n r)))).
  unfold tape_of. rewrite putx_ok. exact K.
Qed.

Definition seed :=
  wma (putd 3 (X 0 (W1 (Dn 0 (X 0 (W1 (X 0 (Dn 0 (W1 (W1 Nil)))))))))).
Lemma restore r : reaches (leave blank r) (enter blank r).
Proof. es' & r. Qed.
Lemma boot_ok : reaches c0 (enter blank (tape_of seed)).
Proof. esx. Qed.

Definition terminal w :=
  match execute (32*1000) (start w) with
  | RH E _ (W1 _) => false
  | RH E _ _ => true
  | _ => false
  end.
Lemma terminal_ok w : terminal w = true -> halts tm (enter blank (tape_of w)).
Proof.
  unfold terminal. pose proof (execute_ok (32*1000) blank (start w)) as K.
  destruct (execute (32*1000) (start w)) as [|q l r]; try discriminate.
  destruct q; try discriminate. intro H. eapply halts_evstep; [|exact K].
  exists 0. eexists. split; [constructor|]. destruct r; try discriminate; reflexivity.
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

(* Consuming d copies of Dw in c returns creates 2*d+c copies of Xw.
   Some patterns place two of these in the first gap. *)
Definition drain cap c d early j k r (f:N->N->word->word) :=
  let m := blocks cap d (N.succ k) in
  Direct (c*m) (f (early*m) (j+(2*d+c-early)*m) (putd (N.succ k-d*m) r)).
Local Close Scope N_scope.

Lemma denote_a j t l : denote (W0 (X j t)) l = a (xs (val j) (denote t l)).
Proof. reflexivity. Qed.
Lemma denote_x j t l : denote (X j t) l = xs (S (val j)) (denote t l).
Proof. reflexivity. Qed.
Lemma denote_d j t l : denote (Dn j t) l = ds (S (val j)) (denote t l).
Proof. reflexivity. Qed.

Ltac decode_words :=
  try unfold tape_of; try rewrite (N2Nat.inj_mul 6);
  try match goal with |- context [xs (0*?j) ?t] => change (xs (0*j) t) with t end;
  repeat first [rewrite wma_ok | rewrite wxa_ok |
                match goal with F: forall w l, denote (?f w) l = _ |- _ => rewrite F end |
                rewrite wa_ok | rewrite putx_ok | rewrite putd_ok |
                rewrite denote_a | rewrite denote_x | rewrite denote_d].

Ltac by_rule H :=
  eapply adjust; [exact H | lia | decode_words; words_equal | decode_words; words_equal].

(* W p q s is the tape after p blocks, with q still to go. For each
   pattern, roll leaves just the one-block step to symbolic execution. *)
Lemma batch c m (W:nat->nat->side->side):
  (forall p q s, power c (W p (1+q) s) (W (1+p) q s)) ->
  forall s, power (c*m) (W 0 m s) (W m 0 s).
Proof.
  intros H s.
  enough (forall i, power (c*m) (W i m s) (W (i+m) 0 s)) as K by apply (K 0).
  induction m; intro i.
  - rewrite Nat.mul_0_r, Nat.add_0_r. constructor.
  - replace (c*S m) with (c+c*m) by lia.
    replace (i+S m) with (1+i+m) by lia. eapply sideRLs_trans_add; [apply H|apply IHm].
Qed.

Notation div2 n := (val (N.div2 n)).
Ltac roll c m t W :=
  eapply adjust; [eapply (batch c (val m) W) with (s:=t)
    |lia|decode_words; words_equal|decode_words; words_equal];
  intros p q r; try (apply through; [assumption|]); rewrite !Nat.mul_add_distr_r.

Ltac bound m :=
  try unfold drain;
  match goal with
  | |- context [blocks ?c ?d ?n] =>
     let H := fresh "bound" in
     assert (H : (d * blocks c d n <= n)%N) by (apply blocks_ok; discriminate);
     remember (blocks c d n) as m in *
  end.

Local Open Scope N_scope.
(* f rebuilds the prefix already crossed; u in the proof is its bit string. *)
Fixpoint after_middle cap v (f:word->word) j t :=
  match t with
  | W0 (X k r) =>
    if N.even j then after_middle cap v (fun s => f (putx j (wa s))) k r else
    let m := blocks cap 4 j in
    Direct (2*m) (wxa (v+2*m) (wa (f
      (putx (j-4*m) (wa (putd (2*m) (putx k r)))))))
  | Dn k r =>
    drain cap 2 (if N.even j then 6 else 2) 2 j k r
      (fun i j s => wxa (v+i) (wa (f (putx j s))))
  | _ => Skip
  end.
Local Close Scope N_scope.

Lemma after_middle_ok cap v : N.even v = false ->
  forall t j f u, transparent u -> (forall w l, denote (f w) l = u *> denote w l) ->
  justified (xa (long (val v) u (val j) (tape_of t))) (after_middle cap v f j t).
Proof.
  intro Hv. pose proof (half v) as V. rewrite Hv in V.
  fix IH 1. intros t j f u U F. pose proof (half j) as Jv.
  destruct t; try exact I.
  - destruct t; try exact I. cbn [after_middle]. destruct (N.even j).
    { rewrite Nat.add_0_r, Nat.mul_comm in Jv.
      pose proof (IH t n (fun s => f (putx j (wa s))) (u ++ Xw^^(val j) ++ Aw)) as K.
      rewrite !Str_app_assoc in K. apply K.
      - eapply segRLs_concat; [exact U|rewrite Jv; apply even_gap].
      - intros w l. rewrite F, putx_ok, wa_ok, !Str_app_assoc. reflexivity. }
    bound m. intro H.
    roll 2 m (xs (val n) (tape_of t)) (fun p q s =>
      xa (long (1+(p+div2 v)*2) u (1+(div2 j-2*val m)*2+q*4) (a (ds (p*2) s)))).
    es' (div2 j-2*val m) p q & r.
  - cbn [after_middle]. destruct (N.even j); bound m; intro H.
    + roll 2 m (ds (S (val n)-6*val m) (tape_of t)) (fun p q s =>
        xa (long (1+(p+div2 v)*2) u (div2 j*2+p*12) (ds (q*6) s))).
      es' (div2 j) p q & r.
    + roll 2 m (ds (S (val n)-2*val m) (tape_of t)) (fun p q s =>
        xa (long (1+(p+div2 v)*2) u (1+div2 j*2+p*4) (ds (q*2) s))).
      es' (div2 j) p q & r.
Qed.

(** When M is followed by an odd number of copies of x and then a,
    two patterns allow a recursive call. In either case the suffix
    consumes 2m returns, while the whole word consumes 4m. *)
Local Open Scope N_scope.
Definition carry (b:bool) cap v j t :=
  let m := blocks cap 2 (if b then j else j-3) in
  Nested (4*m) (2*m) t (fun r =>
    wma (putx (v+2*m) (wa (putx (j-2*m) (wa
      (putd (if b then 2 else 0) (putx (1+2*m) r))))))).
Definition after_a cap v j w :=
  match w with
  | Dn k t =>
      drain cap 4 8 2 j k t (fun i j s => wma (putx (v+i) (wa (putx j s))))
  | W0 (X k t) =>
      if N.even j then
        match k, t with
        | 0, Dn 1 (X i r) => carry true cap v j (putx i r)
        | _, _ => Skip
        end
      else if k =? 0 then Skip else carry false cap v j (putx (N.pred k) t)
  | _ => Skip
  end.
Local Close Scope N_scope.

Lemma after_a_ok cap v j w : N.even v = false ->
  justified (ma (xs (val v) (a (xs (val j) (tape_of w))))) (after_a cap v j w).
Proof.
  intro Hv. pose proof (half v) as V. rewrite Hv in V.
  destruct w; try exact I.
  - destruct w; try exact I. unfold after_a.
    pose proof (half j) as J. destruct (N.even j).
    + destruct n; try exact I. destruct w; try exact I.
      destruct n as [|[p|p|]]; try exact I. destruct w; try exact I.
      unfold carry; cbn beta iota zeta. bound m. intros _ r K. rewrite N2Nat.inj_mul in K.
      pose proof (transfer true _ (div2 v) (div2 j-val m) _ _ K) as T.
      unfold block in T. rewrite !Str_app_assoc in T. by_rule T.
    + destruct (n =? 0)%N eqn:Z; [exact I|apply N.eqb_neq in Z].
      unfold carry; cbn beta iota zeta. bound m. intros H r K. rewrite N2Nat.inj_mul in K.
      unfold tape_of. rewrite denote_a. replace (val n) with (S (val (N.pred n))) by lia.
      pose proof (transfer false _ (div2 v) (div2 j-1-val m) _ _ K) as T.
      unfold block in T. rewrite !Str_app_assoc in T.
      change (Dw^^(if false then 2 else 0)) with (Dw^^0) in T. by_rule T.
  - unfold after_a. bound m. intro H.
    pose proof (half j) as J. destruct (N.even j);
      [roll 4 m (ds (S (val n)-8*val m) (tape_of w)) (fun p q s =>
        ma (xs (1+div2 v*2+p*2) (a (xs (div2 j*2+p*18) (ds (q*8) s)))))
      |roll 4 m (ds (S (val n)-8*val m) (tape_of w)) (fun p q s =>
        ma (xs (1+div2 v*2+p*2) (a (xs (1+div2 j*2+p*18) (ds (q*8) s)))))].
    all: es' (div2 v) (div2 j) p q & r.
Qed.

Local Open Scope N_scope.
Definition at_ma cap v w :=
  match w with
  | W0 (X j t) =>
    if N.even v then
      match j, t with
      | 0, Dn k r =>
        let m := blocks cap 2 (v-2) in
        Direct (4*m) (wma (putx (v-2*m)
          (wa (putd 1 (putx (6*m) (putd k r))))))
      | _, _ => Skip
      end
    else after_a cap v j t
  | Dn k r =>
    drain cap 4 (if N.even v then 6 else 10) 0 v k r (fun _ j s => wma (putx j s))
  | _ => Skip
  end.
Local Close Scope N_scope.

Lemma at_ma_ok cap v w :
  justified (ma (xs (val v) (tape_of w))) (at_ma cap v w).
Proof.
  pose proof (half v) as V. destruct w; try exact I.
  - destruct w; try exact I. unfold at_ma.
    destruct (N.even v) eqn:Hv.
    + destruct n; try exact I. destruct w; try exact I.
      bound m. intro H.
      roll 4 m (ds (val n) (tape_of w)) (fun p q s =>
        ma (xs (2+(div2 v-1-val m)*2+q*2) (a (d (xs (p*6) s))))).
      es' (div2 v-1-val m) p q & r.
    + apply after_a_ok. exact Hv.
  - unfold at_ma. destruct (N.even v); bound m; intro H.
    + roll 4 m (ds (S (val n)-6*val m) (tape_of w)) (fun p q s =>
        ma (xs (div2 v*2+p*16) (ds (q*6) s))).
      es' (div2 v) p q & r.
    + roll 4 m (ds (S (val n)-10*val m) (tape_of w)) (fun p q s =>
        ma (xs (1+div2 v*2+p*24) (ds (q*10) s))).
      es' (div2 v) p q & r.
Qed.

Local Open Scope N_scope.
Definition at_xa cap v w :=
  match w with
  | W0 (X j t) =>
    if v =? 0 then at_ma (N.div2 cap) j t
    else if N.even v then
      let m := blocks cap 2 v in
      Direct (2*m) (wxa (v-2*m) (wa (putd (2*m) (putx j t))))
    else
      after_middle cap v (fun s => s) j t
  | Dn k t =>
    drain cap 2 (if N.even v then 2 else 6) 0 v k t (fun _ => wxa)
  | _ => Skip
  end.
Local Close Scope N_scope.

Lemma at_xa_ok cap v w :
  justified (xa (xs (val v) (tape_of w))) (at_xa cap v w).
Proof.
  pose proof (half v) as V. destruct w; try exact I.
  - destruct w; try exact I. unfold at_xa.
    destruct (v =? 0)%N eqn:Z.
    + apply N.eqb_eq in Z. subst v. apply at_ma_ok.
    + destruct (N.even v) eqn:Hv.
      * bound m. intro H.
        roll 2 m (xs (val n) (tape_of w)) (fun p q s =>
          xa (xs ((div2 v-val m)*2+q*2) (a (ds (p*2) s)))).
        es' (div2 v-val m) p q & r.
      * apply (after_middle_ok cap v Hv w n (fun s => s) []); [apply segRLs_nil|reflexivity].
  - unfold at_xa. destruct (N.even v); bound m; intro H.
    + roll 2 m (ds (S (val n)-2*val m) (tape_of w)) (fun p q s =>
        xa (xs (div2 v*2+p*6) (ds (q*2) s))).
      es' (div2 v) p q & r.
    + roll 2 m (ds (S (val n)-6*val m) (tape_of w)) (fun p q s =>
        xa (xs (1+div2 v*2+p*14) (ds (q*6) s))).
      es' (div2 v) p q & r.
Qed.

Local Open Scope N_scope.
Definition plan_for n w :=
  match w with
  | X v t =>
    if v =? 0 then
      match t with W0 (X j r) => at_xa (N.div2 n) j r | _ => Skip end
    else
      let k := N.succ v in
      Nested n n (if N.even k then t else X 0 t) (putx (2*N.div2 k))
  | Dn v t => drain (N.div2 n) 2 4 0 0 v t (fun _ => putx)
  | _ => Skip
  end.
Local Close Scope N_scope.

Lemma plan_ok n w : justified (tape_of w) (plan_for n w).
Proof.
  destruct w as [|w|w|v w|v w]; try exact I; unfold plan_for.
  - destruct (v =? 0)%N eqn:Z.
    + apply N.eqb_eq in Z. subst. destruct w; try exact I.
      destruct w; try exact I. apply at_xa_ok.
    + intros H t K. pose proof (half (N.succ v)) as V.
      pose proof (pass _ (div2 (N.succ v)) _ _ K) as P.
      destruct (N.even (N.succ v)); by_rule P.
  - bound m. intro H.
    roll 2 m (ds (S (val v)-4*val m) (tape_of w)) (fun p q s =>
      xs (p*10) (ds (q*4) s)).
    es' p q & r.
Qed.

(* The recursive call on a suffix consumes k returns, not the full c.
   For a failed match spend exactly one return via the run-length simulator. *)
Definition solver := N -> word -> option word.
Local Open Scope N_scope.
Definition advance (rec:solver) n w :=
  if n =? 0 then Some w else
  let slow := fun _ : unit =>
    match single w with Some t => rec (N.pred n) t | _ => None end in
  match plan_for n w with
  | Direct c v =>
      if andb (0 <? c) (c <=? n) then rec (n-c) v else slow tt
  | Nested c k v f =>
      if andb (0 <? c) (c <=? n) then
        match rec k v with Some t => rec (n-c) (f t) | _ => None end
      else slow tt
  | Skip => slow tt
  end.

Definition sound (f:solver) :=
  forall n w t, f n w = Some t -> power (val n) (tape_of w) (tape_of t).

Lemma advance_ok rec : sound rec -> sound (advance rec).
Proof.
  intros H n w t. unfold advance. destruct (n =? 0) eqn:E.
  { apply N.eqb_eq in E; subst. intros K; inversion K; constructor. }
  apply N.eqb_neq in E.
  assert (F: match single w with Some v => rec (N.pred n) v | _ => None end = Some t ->
    power (val n) (tape_of w) (tape_of t)).
  { destruct (single w) as [v|] eqn:K; [|discriminate]. intro P.
    replace (val n) with (S (val (N.pred n))) by lia.
    econstructor; [exact (single_ok _ _ K) | now apply H]. }
  pose proof (plan_ok n w) as P.
  destruct (plan_for n w) as [|c v|c k v f]; [exact F| |].
  all: destruct (andb (0 <? c) (c <=? n)) eqn:K; [|exact F];
    apply Bool.andb_true_iff in K as [K L]; apply N.ltb_lt in K; apply N.leb_le in L;
    replace (val n) with (val c + val (n-c))%nat by lia.
  - intro J. eapply sideRLs_trans_add; [apply P; lia | now apply H].
  - destruct (rec k v) as [z|] eqn:J; [|discriminate]. intro I.
    eapply sideRLs_trans_add; [apply (P ltac:(lia) z); now apply H|now apply H].
Qed.
Local Close Scope N_scope.

(* Doubling: allow 2^d nested reductions without allocating 2^d closures. *)
Fixpoint solve (d:nat) (f:solver) n w :=
  match d with
  | O => advance f n w
  | S i => solve i (solve i f) n w
  end.

Lemma solve_ok d f : sound f -> sound (solve d f).
Proof.
  revert f. induction d; intros f H.
  - exact (advance_ok f H).
  - exact (IHd _ (IHd _ H)).
Qed.

Definition check d n :=
  match solve d (fun _ _ => None) n seed with
  | None => false | Some w => terminal w end.

Lemma on_blank n s t : power n s t -> reaches (enter blank s) (enter blank t).
Proof.
  revert s. induction n; intros s H.
  - inverts H. finish.
  - rewrite lpow_S in H. destruct (sideRLs_split H) as [u [P Q]].
    eapply evstep_trans; [apply progress_evstep; exact (sideRLs_1 _ _ _ _ _ P blank)|].
    eapply evstep_trans; [apply restore|now apply IHn].
Qed.

Lemma check_ok d n : check d n = true -> halts tm c0.
Proof.
  unfold check. destruct (solve d _ n seed) as [v|] eqn:K; [|discriminate].
  intro H. apply (solve_ok d (fun _ _ => None) ltac:(intros ? ? ?; discriminate)) in K.
  eapply halts_evstep; [exact (terminal_ok _ H)|].
  eapply evstep_trans; [apply boot_ok|].
  exact (on_blank _ _ _ K).
Qed.

(* After 4*cycles+3 returns the last scan reaches E on 0 without returning.
   Neither the count nor the depth bound is trusted by the proof. *)
Definition cycles : N :=
  8171497964494720469171362978648517108527520135550104903312248107037520114536168824125072162501408764939795904561332260936528166100795856789663537515878137027973502939792650795051455085144123899408316910566461913415870462247810879483225384323762993643280066856411268952760469953734731841262447442904883286239821506042837841572123716178995101470500881911537597471429990730142949915%N.

Theorem halt: halts tm c0.
Proof.
  apply (check_ok 23 (4*cycles+3)%N). vm_check_eq.
Qed.

End TM436.
