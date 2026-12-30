From BusyCoq Require Import Individual62 Longitudinal ES_v3 Return436.
Require Import PrimInt63 ZArith NArith Lia.
Require BusyCoq.BigUint.
From Big Require BigN.

(* The evaluator of Return436.v on the numbers of BigUint.v, with more fuel for
   a single return, for runs that are too long for binary numbers. Every
   function is the one of Return436.v read through [num] and [aw]; only
   that is proved here, and the rules are used as they stand there. *)
Module TM436Big.
Import TM436.
Import BigN.
Notation big := BigUint.BigUint.
Notation add := BigUint.add.
Notation sub := BigUint.sub.
Notation succ := BigUint.succ.
Notation leb := BigUint.leb.
Notation is0 := BigUint.is0.
Notation times c a := (BigUint.mulc a c%uint63).
Notation "# n" := (lit n%uint63) (at level 1, n constr at level 0).

Inductive bw : Type :=
| bNil | b0 (w:bw) | b1 (w:bw) | bX (n:big) (w:bw) | bD (n:big) (w:bw).
Fixpoint aw w :=
  match w with
  | bNil => Nil | b0 t => W0 (aw t) | b1 t => W1 (aw t)
  | bX n t => X (num n) (aw t) | bD n t => Dn (num n) (aw t)
  end.
Notation T w := (tape_of (aw w)).

Definition bputx n w :=
  if is0 n then w else match w with bX k t => bX (add n k) t | _ => bX (npred n) w end.
Definition bputd n w :=
  if is0 n then w else match w with bD k t => bD (add n k) t | _ => bD (npred n) w end.
Definition bputx1 w := match w with bX k t => bX (succ k) t | _ => bX #0 w end.
Definition bputd1 w := match w with bD k t => bD (succ k) t | _ => bD #0 w end.
Definition bputxs n w := match w with bX k t => bX (succ (add n k)) t | _ => bX n w end.
Definition bpush c w :=
  match c, w with
  | S1, _ => b1 w
  | S0, b1 (b1 (b1 t)) => bputd1 t
  | S0, b1 t => bputx1 t
  | S0, _ => b0 w
  end.
Definition bpop w :=
  match w with
  | bNil => (S0,bNil) | b0 t => (S0,t) | b1 t => (S1,t)
  | bX n t => (S0,b1 (bputx n t))
  | bD n t => (S0,b1 (b1 (b1 (bputd n t))))
  end.
Definition ba w := b0 (bputx1 w).
Definition bxa v w := bX #0 (b0 (bX v w)).
Definition bma w := bxa #0 (ba w).

Lemma num0 : num #0 = 0%N. Proof. reflexivity. Qed.
Lemma num1 : num #1 = 1%N. Proof. reflexivity. Qed.
Lemma num2 : num #2 = 2%N. Proof. reflexivity. Qed.
Lemma num3 : num #3 = 3%N. Proof. reflexivity. Qed.
Hint Rewrite num0 num1 num2 num3 num_add num_sub num_succ num_pred num_min : ab.
Ltac ab := cbn [aw]; autorewrite with ab.

Lemma aputx n w : aw (bputx n w) = putx (num n) (aw w).
Proof.
  unfold bputx. rewrite num_is0. destruct (num n) eqn:E; [reflexivity|].
  cbn [N.eqb]. destruct w; ab; rewrite E; reflexivity.
Qed.
Lemma aputd n w : aw (bputd n w) = putd (num n) (aw w).
Proof.
  unfold bputd. rewrite num_is0. destruct (num n) eqn:E; [reflexivity|].
  cbn [N.eqb]. destruct w; ab; rewrite E; reflexivity.
Qed.
Lemma aputx1 w : aw (bputx1 w) = putx 1 (aw w).
Proof. destruct w; unfold bputx1; ab; try reflexivity. cbn [putx]. f_equal. lia. Qed.
Lemma aputd1 w : aw (bputd1 w) = putd 1 (aw w).
Proof. destruct w; unfold bputd1; ab; try reflexivity. cbn [putd]. f_equal. lia. Qed.
Lemma aputxs n w : aw (bputxs n w) = putx (N.succ (num n)) (aw w).
Proof.
  destruct (N.succ (num n)) eqn:E; [lia|]. destruct w; unfold bputxs; ab; cbn [putx]; f_equal; lia.
Qed.
Hint Rewrite aputx aputd aputx1 aputd1 aputxs : ab.
Lemma apush c w : aw (bpush c w) = push c (aw w).
Proof. destruct c, w; try reflexivity. destruct w; try destruct w; cbn [bpush]; ab; reflexivity. Qed.
Lemma apop w : pop (aw w) = let '(c,t) := bpop w in (c, aw t).
Proof. destruct w; cbn [bpop]; ab; reflexivity. Qed.
Lemma awa w : aw (ba w) = wa (aw w).
Proof. unfold ba. ab. reflexivity. Qed.
Lemma awxa v w : aw (bxa v w) = wxa (num v) (aw w).
Proof. reflexivity. Qed.
Lemma awma w : aw (bma w) = wma (aw w).
Proof. unfold bma. rewrite awxa, awa. reflexivity. Qed.
Hint Rewrite apush awa awxa awma : ab.

(** One return, step by step. *)
Inductive bloc := bL (q:state) (l r:bw) | bR (q:state) (l r:bw).
Definition al p := match p with bL q l r => LH q (aw l) (aw r) | bR q l r => RH q (aw l) (aw r) end.
Definition bmove q c l r :=
  match tm (q,c) with
  | Some (w,R,q') => Some (bR q' (bpush w l) r)
  | Some (w,L,q') => Some (bL q' l (bpush w r))
  | None => None
  end.
Definition bmicro p :=
  match p with
  | bL _ bNil _ => None
  | bL F (bX n l) r => Some (bL F l (bputxs n r))
  | bL q l r => let '(s,t) := bpop l in bmove q s t r
  | bR (A as q) l (bX n t) | bR (B as q) l (bX n t) =>
      Some (bR (if neven n then switch q else q) (bputxs n l) t)
  | bR q l r => let '(s,t) := bpop r in bmove q s l t
  end.
Lemma amove q c l r : move q c (aw l) (aw r) = option_map al (bmove q c l r).
Proof.
  unfold move, bmove. destruct (tm (q,c)) as [[[w d] q']|]; [|reflexivity].
  destruct d; cbn [option_map al]; ab; reflexivity.
Qed.
Lemma amicro p : micro (al p) = option_map al (bmicro p).
Proof.
  assert (PL: forall q l r, (let '(s,t) := pop (aw l) in move q s t (aw r)) =
    option_map al (let '(s,t) := bpop l in bmove q s t r))
    by (intros; rewrite apop; destruct (bpop l); apply amove).
  assert (PR: forall q l r, (let '(s,t) := pop (aw r) in move q s (aw l) t) =
    option_map al (let '(s,t) := bpop r in bmove q s l t))
    by (intros; rewrite apop; destruct (bpop r); apply amove).
  destruct p as [q l r|q l r]; [destruct l|destruct r]; destruct q; try reflexivity;
    first [apply (PL _ (bNil))|apply (PL _ (b0 _))|apply (PL _ (b1 _))|apply (PL _ (bX _ _))|apply (PL _ (bD _ _))
          |apply (PR _ _ (bNil))|apply (PR _ _ (b0 _))|apply (PR _ _ (b1 _))|apply (PR _ _ (bX _ _))|apply (PR _ _ (bD _ _))
          |cbn [al bmicro option_map aw micro]; rewrite ?num_even; ab; reflexivity].
Qed.

Fixpoint bexecute n p :=
  match n with
  | O => p
  | S j => match bmicro p with None => p | Some v => bexecute j v end
  end.
Lemma aexecute n p : al (bexecute n p) = execute n (al p).
Proof.
  revert p. induction n; intro p; [reflexivity|].
  cbn [bexecute execute]. rewrite amicro. destruct (bmicro p); [apply IHn|reflexivity].
Qed.
(* Up to 2^d thousand steps, stopping at the end of the return. *)
Definition thousand := Eval compute in 1000%nat.
Fixpoint more d p :=
  match d with
  | O => bexecute thousand p
  | S i => let q := more i p in match bmicro q with None => q | Some _ => more i q end
  end.
Lemma execute_add n m p : execute (n+m) p = execute m (execute n p).
Proof.
  revert p. induction n; intro p; [reflexivity|]. cbn [Nat.add execute].
  destruct (micro p) eqn:E; [apply IHn|]. destruct m; cbn [execute]; rewrite ?E; reflexivity.
Qed.
Lemma amore d p : exists n, al (more d p) = execute (S n) (al p).
Proof.
  revert p. induction d; intro p; cbn [more].
  - exists 999. apply (aexecute thousand).
  - destruct (IHd p) as [n H]. destruct (bmicro (more d p)); [|now exists n].
    destruct (IHd (more d p)) as [m K]. exists (n + S m)%nat.
    rewrite K, H, <- execute_add. reflexivity.
Qed.

Definition bstart w := bR A (bX #1 (b0 bNil)) w.
Definition bexec w := more 9 (bstart w).
Lemma astart w : al (bstart w) = start (aw w).
Proof. reflexivity. Qed.
Definition back p := match p with bL A bNil (b1 (bX n t)) => Some (bputx n t) | _ => None end.
Definition stopped p := match p with bR E _ (b1 _) => false | bR E _ _ => true | _ => false end.
Definition bsingle w := back (bexec w).
Definition bterminal w := stopped (bexec w).
Lemma back_ok p n w t : al p = execute (S n) (start (aw w)) ->
  back p = Some t -> sideRL tm hR hL (T w) (T t).
Proof.
  intros E H l.
  assert (K : progress tm (meaning l (start (aw w))) (meaning l (al p))).
  { rewrite E. cbn [execute]. pose proof (micro_ok l (start (aw w))) as P.
    destruct (micro (start (aw w))) eqn:M; [|destruct w; discriminate].
    eapply progress_evstep_trans; [exact P|apply execute_ok]. }
  clear E. destruct p as [q v r|]; [|discriminate].
  destruct q, v; try discriminate. destruct r; try discriminate. destruct r; try discriminate.
  injection H as <-. rewrite aputx.
  change (progress tm (enter l (T w)) (leave l (tape_of (putx (num n0) (aw r))))).
  unfold tape_of. rewrite putx_ok. exact K.
Qed.
Lemma stopped_ok p n w : al p = execute (S n) (start (aw w)) ->
  stopped p = true -> halts tm (enter blank (T w)).
Proof.
  intro E. pose proof (execute_ok (S n) blank (start (aw w))) as K. rewrite <- E in K. clear E.
  destruct p as [|q l r]; [discriminate|].
  destruct q; try discriminate. intro H. eapply halts_evstep; [|exact K].
  exists O. eexists. split; [constructor|]. destruct r; try discriminate; reflexivity.
Qed.
Lemma bexec_ok w : exists n, al (bexec w) = execute (S n) (start (aw w)).
Proof. rewrite <- astart. apply amore. Qed.
Global Opaque bexec.
Lemma bsingle_ok w t : bsingle w = Some t -> sideRL tm hR hL (T w) (T t).
Proof. destruct (bexec_ok w) as [n E]. exact (back_ok _ _ _ _ E). Qed.
Lemma bterminal_ok w : bterminal w = true -> halts tm (enter blank (T w)).
Proof. destruct (bexec_ok w) as [n E]. exact (stopped_ok _ _ _ E). Qed.

(** The plans. *)
Inductive bplan :=
| bSkip
| bDirect (cost : big) (result : bw)
| bNested (cost subcost : big) (input : bw) (resume : bw -> bw).
Definition ap p q :=
  match p, q with
  | bSkip, Skip => True
  | bDirect n t, Direct n' t' => num n = n' /\ aw t = t'
  | bNested n k w f, Nested n' k' w' f' =>
      num n = n' /\ num k = k' /\ aw w = w' /\ forall t, aw (f t) = f' (aw t)
  | _, _ => False
  end.

Notation bmin := BigUint.min.
Notation bblocks cap d n := (bmin cap (ndiv d%uint63 n)).
Lemma ablocks cap d n : ge1 d -> lt9 d ->
  num (bblocks cap d n) = blocks (num cap) (Z.to_N (Uint63.to_Z d)) (num n).
Proof.
  intros P Q. rewrite num_min, num_div by assumption. unfold blocks. f_equal.
  generalize (Z.to_N (Uint63.to_Z d)). intro e.
  destruct e as [|[p|[p|[p|[p|p|]|]|]|]]; try reflexivity;
    repeat rewrite N.div2_div; repeat rewrite N.Div0.div_div by discriminate; reflexivity.
Qed.
(* e is 2*d+c-early *)
Definition bdrain cap c d early e j k r (f:big->big->bw->bw) :=
  let sk := succ k in
  let m := bblocks cap d sk in
  bDirect (times c m) (f (times early m) (add j (times e m)) (bputd (sub sk (times d m)) r)).
Notation cst i := (Z.to_N (Uint63.to_Z i)).
Lemma adrain cap c d early e j k r f f' :
  ge1 d -> lt9 c -> lt9 d -> lt9 early -> lt9 e ->
  cst e = (2 * cst d + cst c - cst early)%N ->
  (forall i j s, aw (f i j s) = f' (num i) (num j) (aw s)) ->
  ap (bdrain cap c d early e j k r f) (drain (num cap) (cst c) (cst d) (cst early) (num j) (num k) (aw r) f').
Proof.
  intros P C D A E V F. unfold bdrain, drain, ap. cbv zeta.
  rewrite F. ab. rewrite !num_mul, ablocks, num_succ, V by assumption. split; reflexivity.
Qed.
Ltac by_drain := refine (adrain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _); try reflexivity; intros; ab; try reflexivity.

Fixpoint bafter_middle cap v (f:bw->bw) j t :=
  match t with
  | b0 (bX k r) =>
    if neven j then bafter_middle cap v (fun s => f (bputx j (ba s))) k r else
    let m := bblocks cap 4 j in
    let m2 := times 2 m in
    bDirect m2 (bxa (add v m2) (ba (f
      (bputx (sub j (times 4 m)) (ba (bputd m2 (bputx k r)))))))
  | bD k r =>
    let g := fun i j s => bxa (add v i) (ba (f (bputx j s))) in
    if neven j then bdrain cap 2 6 2 12 j k r g else bdrain cap 2 2 2 4 j k r g
  | _ => bSkip
  end.
Hint Rewrite awxa awma awa : ab.
Ltac blocks_eq := cbv zeta; ab; rewrite ?num_mul, ?ablocks by reflexivity; ab.
Lemma aafter_middle cap v t : forall j f f',
  (forall w, aw (f w) = f' (aw w)) ->
  ap (bafter_middle cap v f j t) (after_middle (num cap) (num v) f' (num j) (aw t)).
Proof.
  revert t. fix IH 1. intros t j f f' F. destruct t as [|t|t|k r|k r]; try exact I.
  - destruct t as [|t|t|k r|k r]; try exact I. cbn [bafter_middle aw after_middle].
    rewrite num_even. destruct (N.even (num j)).
    + apply IH. intro w. rewrite F. ab. reflexivity.
    + split; blocks_eq; rewrite ?F; blocks_eq; reflexivity.
  - cbn [bafter_middle aw after_middle]. cbv zeta. rewrite num_even. destruct (N.even (num j));
    [by_drain|by_drain]; rewrite F; ab; reflexivity.
Qed.

Definition bcarry (b:bool) cap v j t :=
  let m := bblocks cap 2 (if b then j else sub j #3) in
  let m2 := times 2 m in
  bNested (times 4 m) m2 t (fun r =>
    bma (bputx (add v m2) (ba (bputx (sub j m2) (ba
      (bputd (if b then #2 else #0) (bputx (succ m2) r))))))).
Lemma acarry b cap v j t : ap (bcarry b cap v j t) (carry b (num cap) (num v) (num j) (aw t)).
Proof.
  unfold bcarry, carry, ap. cbv zeta.
  repeat split; intros; destruct b; blocks_eq; rewrite ?N.add_1_l; reflexivity.
Qed.
Definition bafter_a cap v j w :=
  match w with
  | bD k t => bdrain cap 4 8 2 18 j k t (fun i j s => bma (bputx (add v i) (ba (bputx j s))))
  | b0 (bX k t) =>
      if neven j then
        if is0 k then
          match t with bD e (bX i r) => if is1 e then bcarry true cap v j (bputx i r) else bSkip | _ => bSkip end
        else bSkip
      else if is0 k then bSkip else bcarry false cap v j (bputx (npred k) t)
  | _ => bSkip
  end.
Definition bat_ma cap v w :=
  match w with
  | b0 (bX j t) =>
    if neven v then
      if is0 j then
        match t with
        | bD k r =>
          let m := bblocks cap 2 (sub v #2) in
          bDirect (times 4 m) (bma (bputx (sub v (times 2 m))
            (ba (bputd #1 (bputx (times 6 m) (bputd k r))))))
        | _ => bSkip
        end
      else bSkip
    else bafter_a cap v j t
  | bD k r =>
    let g := fun _ j s => bma (bputx j s) in
    if neven v then bdrain cap 4 6 0 16 v k r g else bdrain cap 4 10 0 24 v k r g
  | _ => bSkip
  end.
Definition bat_xa cap v w :=
  match w with
  | b0 (bX j t) =>
    if is0 v then bat_ma (ndiv 2%uint63 cap) j t
    else if neven v then
      let m2 := times 2 (bblocks cap 2 v) in
      bDirect m2 (bxa (sub v m2) (ba (bputd m2 (bputx j t))))
    else bafter_middle cap v (fun s => s) j t
  | bD k t =>
    if neven v then bdrain cap 2 2 0 6 v k t (fun _ => bxa) else bdrain cap 2 6 0 14 v k t (fun _ => bxa)
  | _ => bSkip
  end.
Definition bplan_for n w :=
  match w with
  | bX v t =>
    if is0 v then
      match t with b0 (bX j r) => bat_xa (ndiv 2%uint63 n) j r | _ => bSkip end
    else
      let k := succ v in
      bNested n n (if neven k then t else bX #0 t) (bputx (times 2 (ndiv 2%uint63 k)))
  | bD v t => bdrain (ndiv 2%uint63 n) 2 4 0 10 #0 v t (fun _ => bputx)
  | _ => bSkip
  end.

Lemma num_is1 a : is1 a = true -> num a = 1%N.
Proof.
  destruct a as [|x [|]]; try discriminate. cbn [is1]. intro H.
  apply Uint63.eqb_spec in H as ->. reflexivity.
Qed.
Lemma ahalf a : num (ndiv 2%uint63 a) = N.div2 (num a).
Proof. rewrite num_div, N.div2_div by reflexivity. reflexivity. Qed.
(* A Skip of the evaluator here is always allowed. *)
Definition ap' p q := match p with bSkip => True | _ => ap p q end.
Lemma ap_ap' p q : ap p q -> ap' p q.
Proof. destruct p; [intro; exact I|exact (fun H => H)|exact (fun H => H)]. Qed.
Lemma aafter_a cap v j w :
  ap' (bafter_a cap v j w) (after_a (num cap) (num v) (num j) (aw w)).
Proof.
  destruct w as [|t|t|k t|k t]; try exact I.
  - destruct t as [|t|t|k t|k t]; try exact I. cbn [bafter_a aw after_a].
    rewrite num_even, !num_is0. destruct (N.even (num j)).
    + destruct (N.eqb_spec (num k) 0) as [->|]; [|exact I].
      destruct t as [|t|t|e t|e t]; try exact I. destruct t; try exact I.
      destruct (is1 e) eqn:O; [|exact I]. apply num_is1 in O. cbn [aw]. rewrite O.
      rewrite <- aputx. apply ap_ap', acarry.
    + destruct (N.eqb_spec (num k) 0); [exact I|]. rewrite <- num_pred, <- aputx. apply ap_ap', acarry.
  - apply ap_ap'. cbn [bafter_a aw after_a]. by_drain.
Qed.
Lemma aat_ma cap v w : ap' (bat_ma cap v w) (at_ma (num cap) (num v) (aw w)).
Proof.
  destruct w as [|t|t|k t|k t]; try exact I.
  - destruct t as [|t|t|j t|j t]; try exact I. cbn [bat_ma aw at_ma].
    rewrite num_even, num_is0. destruct (N.even (num v)); [|apply aafter_a].
    destruct (N.eqb_spec (num j) 0) as [->|]; [|exact I].
    destruct t; try exact I. split; blocks_eq; reflexivity.
  - apply ap_ap'. cbn [bat_ma aw at_ma]. cbv zeta. rewrite num_even.
    destruct (N.even (num v)); [by_drain|by_drain].
Qed.
Lemma aat_xa cap v w : ap' (bat_xa cap v w) (at_xa (num cap) (num v) (aw w)).
Proof.
  destruct w as [|t|t|k t|k t]; try exact I.
  - destruct t as [|t|t|j t|j t]; try exact I. cbn [bat_xa aw at_xa].
    rewrite num_even, num_is0. destruct (num v =? 0)%N; [rewrite <- ahalf; apply aat_ma|].
    apply ap_ap'. destruct (N.even (num v)); [split; blocks_eq; reflexivity|].
    now apply aafter_middle.
  - apply ap_ap'. cbn [bat_xa aw at_xa]. rewrite num_even.
    destruct (N.even (num v)); [by_drain|by_drain].
Qed.
Lemma aplan n w : ap' (bplan_for n w) (plan_for (num n) (aw w)).
Proof.
  destruct w as [|t|t|v t|v t]; try exact I; cbn [bplan_for aw plan_for].
  - rewrite num_is0. destruct (num v =? 0)%N.
    + destruct t as [|t|t|j t|j t]; try exact I. destruct t; try exact I.
      rewrite <- ahalf. apply aat_xa.
    + apply ap_ap'. cbv zeta. rewrite num_even, num_succ.
      repeat split; [destruct (N.even _); reflexivity|]. intro s. rewrite aputx, num_mul, ahalf, num_succ by reflexivity. reflexivity.
  - apply ap_ap'. rewrite <- ahalf. by_drain.
Qed.

(** Most plans do not reach the budget. For those the words can be written with far
    fewer passes over the numbers, and the budget is compared only once, with the cost. *)
Inductive uplan :=
| uSkip
| uDirect (cost : big) (result : unit -> bw)
| uNested (cost subcost : big) (input : bw) (resume : bw -> bw)
| uAll (input : bw) (resume : bw -> bw).
Definition au p q :=
  match p, q with
  | uSkip, _ => True
  | uDirect n t, Direct n' t' => num n = n' /\ aw (t tt) = t'
  | uNested n k w f, Nested n' k' w' f' =>
      num n = n' /\ num k = k' /\ aw w = w' /\ forall t, aw (f t) = f' (aw t)
  | _, _ => False
  end.
Definition udrain (c d early e : PrimInt63.int) j k r (f:big->big->bw->bw) :=
  let sk := succ k in
  let '(m,y) := ndivmod d sk in
  let cost := if Uint63.eqb d 2%uint63 then even_part sk else times c m in
  uDirect cost (fun _ => f (if Uint63.eqb early 0%uint63 then #0 else if Uint63.eqb early c then cost else times early m)
                          (add j (times e m)) (bputd y r)).
Fixpoint uafter_middle v (f:bw->bw) j t :=
  match t with
  | b0 (bX k r) =>
    if neven j then uafter_middle v (fun s => f (bputx j (ba s))) k r else
    let '(m,y) := ndivmod 4%uint63 j in
    let m2 := times 2 m in
    uDirect m2 (fun _ => bxa (add v m2) (ba (f (bputx y (ba (bputd m2 (bputx k r)))))))
  | bD k r =>
    let g := fun i j s => bxa (add v i) (ba (f (bputx j s))) in
    if neven j then udrain 2 6 2 12 j k r g else udrain 2 2 2 4 j k r g
  | _ => uSkip
  end.
Definition ucarry (b:bool) v j t :=
  let m2 := if b then j else sub j #3 in
  uNested (times 2 m2) m2 t (fun r =>
    bma (bputx (add v m2) (ba (bputx (if b then #0 else #3) (ba
      (bputd (if b then #2 else #0) (bputx (succ m2) r))))))).
Definition uafter_a v j w :=
  match w with
  | bD k t => udrain 4 8 2 18 j k t (fun i j s => bma (bputx (add v i) (ba (bputx j s))))
  | b0 (bX k t) =>
      if neven j then
        if is0 k then
          match t with bD e (bX i r) => if is1 e then ucarry true v j (bputx i r) else uSkip | _ => uSkip end
        else uSkip
      else if is0 k then uSkip else if is0 (npred j) then uSkip else ucarry false v j (bputx (npred k) t)
  | _ => uSkip
  end.
Definition uat_ma v w :=
  match w with
  | b0 (bX j t) =>
    if neven v then
      if is0 j then
        if is0 v then uSkip else
        match t with
        | bD k r =>
          let m2 := sub v #2 in
          uDirect (times 2 m2) (fun _ => bma (bputx #2 (ba (bputd #1 (bputx (times 3 m2) (bputd k r))))))
        | _ => uSkip
        end
      else uSkip
    else uafter_a v j t
  | bD k r =>
    let g := fun _ j s => bma (bputx j s) in
    if neven v then udrain 4 6 0 16 v k r g else udrain 4 10 0 24 v k r g
  | _ => uSkip
  end.
Definition uat_xa v w :=
  match w with
  | b0 (bX j t) =>
    if is0 v then uat_ma j t
    else if neven v then uDirect v (fun _ => bxa #0 (ba (bputd v (bputx j t))))
    else uafter_middle v (fun s => s) j t
  | bD k t =>
    if neven v then udrain 2 2 0 6 v k t (fun _ => bxa) else udrain 2 6 0 14 v k t (fun _ => bxa)
  | _ => uSkip
  end.
Definition uplan_for w :=
  match w with
  | bX v t =>
    if is0 v then match t with b0 (bX j r) => uat_xa j r | _ => uSkip end
    else let k := succ v in uAll (if neven k then t else bX #0 t) (bputx (even_part k))
  | bD v t => udrain 2 4 0 10 #0 v t (fun _ => bputx)
  | _ => uSkip
  end.

Fixpoint size w :=
  match w with Nil => 1 | W0 t | W1 t => size t | X n t | Dn n t => n + 1 + size t end%N.
Lemma size_pos w : (1 <= size w)%N.
Proof. induction w; cbn [size]; lia. Qed.
Lemma blocks_all cap d n : d <> 0%N -> (n <= cap)%N -> blocks cap d n = (n / d)%N.
Proof.
  intros D H. assert (K : (n / d <= cap)%N) by (eapply N.le_trans; [apply N.Div0.div_le_upper_bound|exact H]; nia).
  transitivity (N.min cap (n / d)); [|lia]. unfold blocks. f_equal.
  destruct d as [|[p|[p|[p|[p|p|]|]|]|]]; try reflexivity;
    repeat rewrite N.div2_div; repeat rewrite N.Div0.div_div by discriminate; reflexivity.
Qed.
Lemma udrain_ok cap (c d early e : PrimInt63.int) j k r f f' :
  (N.succ (num k) <= cap)%N ->
  ge1 d -> lt9 c -> lt9 d -> lt9 early -> lt9 e ->
  (if Uint63.eqb d 2%uint63 then cst c = 2%N /\ cst d = 2%N else True) ->
  cst e = (2 * cst d + cst c - cst early)%N ->
  (forall i j s, aw (f i j s) = f' (num i) (num j) (aw s)) ->
  au (udrain c d early e j k r f) (drain cap (cst c) (cst d) (cst early) (num j) (num k) (aw r) f').
Proof.
  intros B P C D A E Z V F.
  assert (D0 : cst d <> 0%N)
    by (apply Uint63.leb_spec in P; change (Uint63.to_Z 1%uint63) with 1%Z in P; lia).
  unfold udrain, drain. cbv zeta. rewrite blocks_all by assumption.
  pose proof (num_divmod d (succ k) P D) as M. destruct (ndivmod d (succ k)) as [m y].
  rewrite num_succ in M. destruct M as [M R].
  set (cost := if Uint63.eqb d 2%uint63 then _ else _).
  assert (K : num cost = (cst c * (N.succ (num k) / cst d))%N).
  { unfold cost. destruct (Uint63.eqb d 2%uint63).
    - destruct Z as [-> ->]. rewrite num_even_part, num_succ. reflexivity.
    - rewrite num_mul, M by assumption. reflexivity. }
  unfold au. split; [exact K|]. rewrite F. ab. rewrite num_mul, M, R, V by assumption. f_equal.
  - destruct (Uint63.eqb early 0%uint63) eqn:X0; [apply Uint63.eqb_spec in X0 as ->; reflexivity|].
    destruct (Uint63.eqb early c) eqn:XC; [apply Uint63.eqb_spec in XC as ->; exact K|].
    rewrite num_mul, M by assumption. reflexivity.
  - f_equal. pose proof (N.div_mod (N.succ (num k)) (cst d) D0). lia.
Qed.

Ltac by_udrain := refine (udrain_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _);
  try exact I; try (split; reflexivity); try reflexivity; first [lia|intros; ab; try reflexivity].
Lemma uafter_middle_ok cap v t : forall j f f',
  (forall w, aw (f w) = f' (aw w)) -> (num j + size (aw t) <= cap)%N ->
  au (uafter_middle v f j t) (after_middle cap (num v) f' (num j) (aw t)).
Proof.
  revert t. fix IH 1. intros t j f f' F B. destruct t as [|t|t|k r|k r]; try exact I.
  - destruct t as [|t|t|k r|k r]; try exact I. cbn [aw size] in B.
    cbn [uafter_middle aw after_middle].
    rewrite num_even. destruct (N.even (num j)).
    + apply IH; [intro w; rewrite F; ab; reflexivity|lia].
    + rewrite blocks_all by lia.
      pose proof (num_divmod 4%uint63 j eq_refl eq_refl) as M. destruct (ndivmod 4%uint63 j) as [m y].
      change (cst 4%uint63) with 4%N in M. destruct M as [M R].
      cbv zeta. split; [rewrite num_mul, M by reflexivity; reflexivity|].
      rewrite awxa, awa, F. ab. rewrite num_mul, M, R by reflexivity.
      change (cst 2%uint63) with 2%N.
      replace (num j - 4 * (num j / 4))%N with (num j mod 4)%N; [reflexivity|].
      pose proof (N.div_mod (num j) 4 ltac:(discriminate)). lia.
  - pose proof (size_pos (aw r)). cbn [aw size] in B. cbn [uafter_middle aw after_middle].
    cbv zeta. rewrite num_even. destruct (N.even (num j)); by_udrain; rewrite F; ab; reflexivity.
Qed.
Lemma even_half n : N.even n = true -> (n = 2 * (n / 2))%N.
Proof. intro E. rewrite <- N.div2_div. pose proof (N.div2_odd n) as H. rewrite <- N.negb_even, E in H. cbn [negb N.b2n] in H. lia. Qed.
Lemma ucarry_ok (b:bool) cap v j t : (num j <= cap)%N ->
  (if b then N.even (num j) = true else N.even (num j) = false /\ num j <> 1%N) ->
  au (ucarry b v j t) (carry b cap (num v) (num j) (aw t)).
Proof.
  intros B E. unfold ucarry, carry. cbv zeta. rewrite blocks_all by (destruct b; lia).
  set (q := ((if b then num j else num j - 3) / 2)%N).
  assert (Q : num (if b then j else sub j #3) = (2 * q)%N).
  { unfold q. destruct b; [now apply even_half|]. rewrite num_sub, num3. apply even_half.
    destruct E as [E N1]. rewrite N.even_sub by (destruct (num j) as [|[[]|[]|]]; cbn in *; try discriminate; try lia).
    rewrite E. reflexivity. }
  unfold au. rewrite num_mul, Q by reflexivity. change (cst 2%uint63) with 2%N.
  repeat split; [lia|]. intro w. ab. rewrite Q.
  replace (num j - 2 * q)%N with (num (if b then #0 else #3)).
  - destruct b; rewrite <- N.add_1_l; reflexivity.
  - destruct b; [rewrite <- Q; ab; lia|]. rewrite num_sub in Q. ab. rewrite num3 in *.
    destruct E as [E N1]. destruct (num j) as [|[[]|[]|]]; cbn in E; try discriminate; lia.
Qed.
Lemma uafter_a_ok cap v j w : (num j + size (aw w) <= cap)%N ->
  au (uafter_a v j w) (after_a cap (num v) (num j) (aw w)).
Proof.
  intro B. destruct w as [|t|t|k t|k t]; try exact I.
  - destruct t as [|t|t|k t|k t]; try exact I. cbn [uafter_a aw after_a].
    rewrite num_even, !num_is0. destruct (N.even (num j)) eqn:J.
    + destruct (N.eqb_spec (num k) 0) as [->|]; [|exact I].
      destruct t as [|t|t|e t|e t]; try exact I. destruct t; try exact I.
      destruct (is1 e) eqn:O; [|exact I]. apply num_is1 in O. cbn [aw]. rewrite O.
      rewrite <- aputx. apply ucarry_ok; [lia|exact J].
    + destruct (N.eqb_spec (num k) 0); [exact I|].
      rewrite num_pred. destruct (N.eqb_spec (N.pred (num j)) 0); [exact I|].
      rewrite <- num_pred, <- aputx. apply ucarry_ok; [lia|split; [exact J|lia]].
  - pose proof (size_pos (aw t)). cbn [aw size] in B. cbn [uafter_a aw after_a]. by_udrain.
Qed.
Lemma uat_ma_ok cap v w : (num v + size (aw w) <= cap)%N ->
  au (uat_ma v w) (at_ma cap (num v) (aw w)).
Proof.
  intro B. destruct w as [|t|t|k t|k t]; try exact I.
  - destruct t as [|t|t|j t|j t]; try exact I. cbn [aw size] in B. cbn [uat_ma aw at_ma].
    rewrite num_even, !num_is0. destruct (N.even (num v)) eqn:V; [|apply uafter_a_ok; lia].
    destruct (N.eqb_spec (num j) 0) as [->|]; [|exact I].
    destruct (N.eqb_spec (num v) 0) as [|V0]; [exact I|].
    destruct t as [|t|t|k t|k t]; try exact I.
    rewrite blocks_all by lia. cbv zeta.
    assert (V2 : num (sub v #2) = (2 * ((num v - 2) / 2))%N).
    { rewrite num_sub, num2. apply even_half.
      rewrite N.even_sub, V by (destruct (num v) as [|[[]|[]|]]; cbn in V; try discriminate; lia). reflexivity. }
    pose proof V2 as V3. rewrite num_sub, num2 in V3.
    assert (2 <= num v)%N by (destruct (num v) as [|[[]|[]|]]; cbn in V; try discriminate; lia).
    split; [rewrite num_mul, V2 by reflexivity; change (cst 2%uint63) with 2%N; lia|].
    ab. rewrite num_mul, V2 by reflexivity. change (cst 3%uint63) with 3%N. cbn [aw].
    set (q := ((num v - 2) / 2)%N) in *.
    replace (num v - 2 * q)%N with 2%N by lia. replace (6 * q)%N with (3 * (2 * q))%N by lia. reflexivity.
  - pose proof (size_pos (aw t)). cbn [aw size] in B. cbn [uat_ma aw at_ma]. cbv zeta. rewrite num_even.
    destruct (N.even (num v)); by_udrain.
Qed.
Lemma uat_xa_ok cap v w : (num v + 2 * size (aw w) <= cap)%N ->
  au (uat_xa v w) (at_xa cap (num v) (aw w)).
Proof.
  intro B. pose proof (size_pos (aw w)). destruct w as [|t|t|k t|k t]; try exact I.
  - destruct t as [|t|t|j t|j t]; try exact I. cbn [aw size] in *. cbn [uat_xa aw at_xa].
    rewrite num_even, num_is0. destruct (N.eqb_spec (num v) 0).
    { apply uat_ma_ok. rewrite N.div2_div. apply N.div_le_lower_bound; lia. }
    destruct (N.even (num v)) eqn:V; [|apply uafter_middle_ok; [reflexivity|cbn [aw]; lia]].
    apply even_half in V. rewrite blocks_all by lia. cbv zeta. rewrite <- V, N.sub_diag.
    split; [reflexivity|]. ab. reflexivity.
  - pose proof (size_pos (aw t)). cbn [aw size] in B. cbn [uat_xa aw at_xa]. rewrite num_even.
    destruct (N.even (num v)); by_udrain.
Qed.

(* What a plan claims. *)
Definition ujust w p :=
  match p with
  | uSkip => True
  | uDirect c r => num c <> 0%N -> power (N.to_nat (num c)) (T w) (T (r tt))
  | uNested c k i f => num c <> 0%N -> forall t,
      power (N.to_nat (num k)) (T i) (T t) -> power (N.to_nat (num c)) (T w) (T (f t))
  | uAll i f => forall n t, num n <> 0%N ->
      power (N.to_nat (num n)) (T i) (T t) -> power (N.to_nat (num n)) (T w) (T (f t))
  end.
Lemma au_ujust n w p : au p (plan_for n (aw w)) -> ujust w p.
Proof.
  intro A. pose proof (plan_ok n (aw w)) as P.
  destruct p as [|c r|c k i f|i f]; [exact I| | |]; destruct (plan_for n (aw w)) as [|c' r'|c' k' i' f']; try contradiction A.
  - destruct A as [<- <-]. exact P.
  - destruct A as [<- [<- [<- A]]]. intros C t K. rewrite A. exact (P C _ K).
Qed.
Lemma uplan_ok w : ujust w (uplan_for w).
Proof.
  destruct w as [|t|t|v t|v t]; try exact I; cbn [uplan_for].
  - rewrite num_is0. destruct (N.eqb_spec (num v) 0) as [V|V].
    + destruct t as [|t|t|j t|j t]; try exact I. destruct t as [|t|t|j t|j t]; try exact I.
      apply (au_ujust (2 * (num j + 2 * size (aw t)))). cbn [aw plan_for]. rewrite V. cbn [N.eqb].
      apply uat_xa_ok. rewrite N.div2_double. reflexivity.
    + cbv zeta. intros n s N0 K.
      pose proof (plan_ok (num n) (aw (bX v t))) as P. cbn [aw plan_for] in P.
      apply N.eqb_neq in V. rewrite V in P. cbv zeta in P.
      rewrite aputx, num_even_part, num_succ, <- N.div2_div. apply (P N0).
      rewrite num_even, num_succ in K. destruct (N.even _); exact K.
  - apply (au_ujust (2 * (num v + 1))). cbn [aw plan_for].
    rewrite N.div2_double. by_udrain.
Qed.

(** The driver. *)
Definition bsolver := big -> bw -> option bw.
Definition slow (rec:bsolver) n w := match bsingle w with Some t => rec (npred n) t | _ => None end.
(* The plan that keeps to the budget. *)
Definition within (rec:bsolver) n w :=
  match bplan_for n w with
  | bDirect c v =>
      if is0 c then slow rec n w else if leb c n then rec (sub n c) v else slow rec n w
  | bNested c k v f =>
      if is0 c then slow rec n w else if leb c n then
        match rec k v with Some t => rec (sub n c) (f t) | _ => None end
      else slow rec n w
  | bSkip => slow rec n w
  end.
Definition badvance (rec:bsolver) n w :=
  if is0 n then Some w else
  match uplan_for w with
  | uSkip => slow rec n w
  | uDirect c v =>
      if is0 c then slow rec n w else
      match BigUint.subge n c with Some m => rec m (v tt) | None => within rec n w end
  | uNested c k v f =>
      if is0 c then slow rec n w else
      match BigUint.subge n c with
      | Some m => match rec k v with Some t => rec m (f t) | None => None end
      | None => within rec n w
      end
  | uAll v f => match rec n v with Some t => Some (f t) | None => None end
  end.
Definition bsound (f:bsolver) := forall n w t, f n w = Some t -> power (N.to_nat (num n)) (T w) (T t).
Lemma slow_ok rec n w t : bsound rec -> num n <> 0%N -> slow rec n w = Some t ->
  power (N.to_nat (num n)) (T w) (T t).
Proof.
  intros H E. unfold slow. destruct (bsingle w) as [v|] eqn:K; [|discriminate]. intro P.
  replace (N.to_nat (num n)) with (S (N.to_nat (num (npred n)))) by (rewrite num_pred; lia).
  econstructor; [exact (bsingle_ok _ _ K) | now apply H].
Qed.
Lemma within_ok rec n w t : bsound rec -> num n <> 0%N -> within rec n w = Some t ->
  power (N.to_nat (num n)) (T w) (T t).
Proof.
  intros H E. pose proof (slow_ok rec n w t H E) as F. unfold within.
  pose proof (plan_ok (num n) (aw w)) as P. pose proof (aplan n w) as A.
  destruct (bplan_for n w) as [|c v|c k v f]; [exact F| |];
    destruct (plan_for (num n) (aw w)) as [|c' v'|c' k' v' f']; try contradiction A;
    rewrite num_is0, num_leb; destruct (N.eqb_spec (num c) 0) as [C|C]; try exact F;
    destruct (N.leb_spec (num c) (num n)) as [L|L]; try exact F;
    replace (N.to_nat (num n)) with (N.to_nat (num c) + N.to_nat (num (sub n c)))%nat by (rewrite num_sub; lia).
  - destruct A as [<- <-]. intro J. eapply sideRLs_trans_add; [apply P; exact C | now apply H].
  - destruct A as [<- [<- [<- A]]]. destruct (rec k v) as [z|] eqn:J; [|discriminate]. intro I.
    apply H in J. apply (P C) in J. rewrite <- A in J.
    eapply sideRLs_trans_add; [exact J|now apply H].
Qed.
Lemma badvance_ok rec : bsound rec -> bsound (badvance rec).
Proof.
  intros H n w t. unfold badvance. rewrite num_is0. destruct (N.eqb_spec (num n) 0) as [E|E].
  { rewrite E. intro K; inversion K; constructor. }
  pose proof (slow_ok rec n w t H E) as F. pose proof (within_ok rec n w t H E) as G.
  pose proof (uplan_ok w) as P. destruct (uplan_for w) as [|c v|c k v f|v f]; [exact F| | |].
  1,2: rewrite num_is0; destruct (N.eqb_spec (num c) 0) as [C|C]; [exact F|];
    pose proof (num_subge n c) as L; destruct (BigUint.subge n c) as [m|]; [|exact G];
    replace (N.to_nat (num n)) with (N.to_nat (num c) + N.to_nat (num m))%nat by lia.
  - intro J. eapply sideRLs_trans_add; [exact (P C)|now apply H].
  - destruct (rec k v) as [u|] eqn:J; [|discriminate]. intro I.
    eapply sideRLs_trans_add; [exact (P C _ (H _ _ _ J))|now apply H].
  - destruct (rec n v) as [u|] eqn:J; [|discriminate]. intro I. injection I as <-.
    exact (P _ _ E (H _ _ _ J)).
Qed.
Fixpoint bsolve (d:nat) (f:bsolver) n w :=
  match d with O => badvance f n w | S i => bsolve i (bsolve i f) n w end.
Lemma bsolve_ok d f : bsound f -> bsound (bsolve d f).
Proof.
  revert f. induction d; intros f H; [exact (badvance_ok f H)|exact (IHd _ (IHd _ H))].
Qed.
Definition brun n w := bsolve 40 (fun _ _ => None) n w.
Lemma brun_ok n w t : brun n w = Some t -> power (N.to_nat (num n)) (T w) (T t).
Proof. apply (bsolve_ok 40). intros ? ? ?; discriminate. Qed.

(** A long run in parts. [leads a b]: from the word a the run comes to the word b.
    The numbers of returns are not trusted, nor are the words in between. *)
Definition leads a b := reaches (enter blank (T a)) (enter blank (T b)).
Lemma leads_trans a b c : leads a b -> leads b c -> leads a c.
Proof. apply evstep_trans. Qed.
Fixpoint beqw a b :=
  match a, b with
  | bNil, bNil => true
  | b0 s, b0 t | b1 s, b1 t => beqw s t
  | bX n s, bX m t | bD n s, bD m t => if BigUint.eqb n m then beqw s t else false
  | _, _ => false
  end.
Lemma beqw_ok a : forall b, beqw a b = true -> a = b.
Proof.
  induction a; intros [| | | |]; try discriminate; cbn [beqw]; intro H; try reflexivity;
    try (destruct (BigUint.eqb_spec n n0); [subst|discriminate]); f_equal; auto.
Qed.
Definition ofN n := BigUint.ofZ (Z.of_N n).
Definition ten e := Pos.iter (fun a => times 10 a) #1 e.
Definition part n a b := match brun n a with Some w => beqw w b | None => false end.
Definition last n a := match brun n a with Some w => bterminal w | None => false end.
Lemma part_ok n a b : part n a b = true -> leads a b.
Proof.
  unfold part. destruct (brun n a) as [w|] eqn:K; [|discriminate].
  intro H. apply beqw_ok in H as <-. exact (on_blank _ _ _ (brun_ok _ _ _ K)).
Qed.
Lemma last_ok n a : last n a = true -> halts tm (enter blank (T a)).
Proof.
  unfold last. destruct (brun n a) as [w|] eqn:K; [|discriminate].
  intro H. eapply halts_evstep; [exact (bterminal_ok _ H)|exact (on_blank _ _ _ (brun_ok _ _ _ K))].
Qed.

(* The seed of Return436.v, with more of the wall at the end. *)
Definition bseed wall :=
  bma (bputd #3 (bX #0 (b1 (bD #0 (bX #0 (b1 (bX #0 (bD #0 (b1 (b1 wall)))))))))).
Lemma halt_again : last (ofN (4*cycles+3)) (bseed bNil) = true -> halts tm c0.
Proof. intro H. eapply halts_evstep; [exact (last_ok _ _ H)|exact boot_ok]. Qed.
End TM436Big.
