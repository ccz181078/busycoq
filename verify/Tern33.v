From BusyCoq Require Import Individual62 Helper Longitudinal.
From Coq Require Import String List NArith PeanoNat Lia.
Open Scope sym.
Module TM33.
Definition tm := Eval compute in (TM_from_str "1RB0LD_1RC1LF_1LA1RF_0LA0RE_1LD---_0RA0RD").
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Local Notation h := ((B,[]),(A,[])).
Local Notation W := [0;1;0;0].
Local Notation V := [1;0;1;1].
Local Notation G := [0;1;0;0;0;0].
Local Notation U := [0;1;0;0;1].
Local Notation H := [h].
Local Notation act n := (sideRLs tm (H^^n)).

(* # = B> returning <A. W passes # unchanged. Each invocation at the
   left boundary supplies another W. At U, two calls move one W from
   right to left. At G, three calls do the same and send one # onward.
   pre1/pre2 enter G from the other two phases of the ternary digit. *)
Ltac small := apply BoundedConfig.segRLs_c_spec with (T:=100); reflexivity.
Lemma shift : segRLs tm H H W W.
Proof. small. Qed.
Lemma pair : segRLs tm (H^^2) [] (U++W) (W++U).
Proof. small. Qed.
Lemma triple : segRLs tm (H^^3) H (G++W) (W++G).
Proof. small. Qed.
Lemma pre1 : segRLs tm H [] ([0;1;0;0;0;1]++W) (W++G).
Proof. small. Qed.
Lemma pre2 : segRLs tm (H^^2) [] ([0;1;0;1;0;1]++W) (W++G).
Proof. small. Qed.

Lemma pass n a r s : act n r s -> act n (W^^a *> r) (W^^a *> s).
Proof.
  intro P. induction a; [exact P|].
  cbn [lpow]. rewrite !Str_app_assoc.
  exact (segRLs_sideRLs_concat (segRLs_wall'' (n:=n) shift) IHa).
Qed.
Lemma carry k p q w r s :
  segRLs tm (H^^p) (H^^q) (w++W) (W++w) ->
  act (k*q) r s -> act (k*p) (w *> W^^k *> r) (W^^k *> w *> s).
Proof.
  intro E. gen r. induction k; intros r P.
  - cbn [Nat.mul lpow] in *. inverts P. constructor.
  - cbn [Nat.mul] in *. rewrite lpow_add in P.
    destruct (sideRLs_split P) as [t [A1 A2]].
    eapply sideRLs_trans_add; [|apply (pass _ 1 _ _ (IHk _ A2))].
    cbn [lpow]. rewrite !Str_app_assoc.
    specialize (pass _ k _ _ A1) as M.
    pose proof (segRLs_sideRLs_concat E M) as size. rewrite !Str_app_assoc in size. exact size.
Qed.

Lemma left : sideRLs (flip tm) [((A,[]),(B,[]))] ([1;1;1;1] *> 0inf)
  (V *> [1;1;1;1] *> 0inf).
Proof. esx. Qed.

Local Notation home := ([1;1;1;1] *> 0inf).
Lemma at_left n r s : act n r s -> home {{B}}> r -->* V^^n *> home {{B}}> s.
Proof.
  intro E.
  assert (X:sideRLs (flip tm) ([((A,[]),(B,[]))]^^n) home (V^^n *> home)).
  { clear E. induction n; [constructor|].
    apply sideRLs_trans_S with (w3:= V^^n *> home); [assumption|].
    clear IHn. induction n; [exact left|].
    cbn [lpow]. rewrite !Str_app_assoc.
    eapply segRLs_sideRLs_concat; [|apply IHn]. small. }
  exact (sideRLs_concat_1 E X).
Qed.

Inductive stack := blank | bit (b:Sym) (s:stack) | run (n:N) (s:stack).
Local Notation size := N.to_nat.
Fixpoint view w t : side :=
  match t with
  | blank => 0inf
  | bit b s => b >> view w s
  | run n s => w^^(S (size n)) *> view w s
  end.
Local Notation rr := (view W).
Local Notation ll := (view V).
Definition push n t :=
  match n,t with
  | N0,_ => t
  | _,run b s => run (n+b) s
  | _,_ => run (N.pred n) t
  end.
Lemma push_ok w n t : view w (push n t) = w^^(size n) *> view w t.
Proof.
  destruct n as [|p]; [reflexivity|].
  destruct t; cbn [push view]; try now rewrite <- N2Nat.inj_succ,N.succ_pred by discriminate.
  rewrite <- Str_app_assoc, <- lpow_add,N2Nat.inj_add,Nat.add_succ_r. reflexivity.
Qed.
Definition bits w t := fold_right bit t w.
Lemma bits_ok w u t : view w (bits u t) = u *> view w t.
Proof. induction u; simpl; congruence. Qed.

Fixpoint count t : N*stack :=
  match t with
  | run n u => let '(a,r):=count u in (N.succ n+a,r)%N
  | bit 0 (bit 1 (bit 0 (bit 0 u))) =>
    let '(a,r):=count u in (N.succ a,r)
  | _ => (0%N,t)
  end.
Lemma count_ok t : let '(a,r):=count t in rr t = W^^(size a) *> rr r.
Proof.
  revert t. fix IH 1. intros [|[] t|n t]; try reflexivity.
  - destruct t as [|[] [|[] [|[] t|]|]|]; try reflexivity.
    specialize (IH t). cbn [count view]. destruct (count t) as [a r].
    rewrite N2Nat.inj_succ,IH. reflexivity.
  - specialize (IH t). cbn [count view]. destruct (count t) as [a r].
    rewrite N2Nat.inj_add,N2Nat.inj_succ,lpow_add,Str_app_assoc,IH. reflexivity.
Qed.
Local Notation result := (N*stack)%type.
Definition valid (r:side) (v:result) := let '(n,t):=v in act (size n) r (rr t).
Definition under a (v:result) := let '(n,t):=v in (n,push a t).
Lemma under_ok a r v : valid r v -> valid (W^^(size a) *> r) (under a v).
Proof. destruct v. cbn [under valid]. rewrite push_ok. apply pass. Qed.
Definition idle t : result := (0%N,t).
Lemma idle_ok t : valid (rr t) (idle t).
Proof. constructor. Qed.

Definition times w p k u := ((k*p)%N,push k (bits w u)).
Lemma times_ok w p q k r u :
  segRLs tm (H^^(size p)) (H^^q) (w++W) (W++w) ->
  act (size k*q) r (rr u) -> valid (w *> W^^(size k) *> r) (times w p k u).
Proof.
  intros E P. unfold times,valid. rewrite push_ok,bits_ok,N2Nat.inj_mul.
  exact (carry _ _ _ _ _ _ E P).
Qed.

Definition binary c t :=
  let '(b,u) := count t in
  let k := N.min b (N.div2 c) in
  times U 2 k (push (b-k) u).
Lemma binary_ok c t : valid (U *> rr t) (binary c t).
Proof.
  unfold binary. pose proof (count_ok t) as E.
  destruct (count t) as [b u]. set (k:=N.min b _).
  rewrite E. replace (size b) with (size k + size (b-k)) by (unfold k;lia).
  rewrite lpow_add, Str_app_assoc.
  eapply times_ok with (q:=O); [exact pair|].
  rewrite Nat.mul_0_r, push_ok. constructor.
Qed.

(* Keep one W with the next digit, so it can be parsed even when
   it starts with W. The returned k is checked before spending k words. *)
Definition leave t :=
  let '(n,u):=count t in (N.pred n,push (N.min n 1) u).
Lemma leave_ok t : let '(b,u):=leave t in rr t = W^^(size b) *> rr u.
Proof.
  unfold leave. pose proof (count_ok t) as E. destruct (count t) as [n u].
  rewrite push_ok, <- Str_app_assoc, <- lpow_add, E.
  replace (size (N.pred n) + size (N.min n 1)) with (size n) by lia. reflexivity.
Qed.
Definition ternary (f:N->stack->result) c t :=
  let '(b,u):=leave t in
  let '(k,s):=f (N.min (c/3) b)%N u in
  if (k <=? b)%N then times G 3 k (push (b-k) s)
  else idle (bits G t).
Definition good (f:N->stack->result) := forall c t, valid (rr t) (f c t).
Lemma ternary_ok f c t : good f -> valid (G *> rr t) (ternary f c t).
Proof.
  intro F0. unfold ternary. pose proof (leave_ok t) as E.
  destruct (leave t) as [b u]. specialize (F0 (N.min (c/3) b)%N u).
  destruct (f _ u) as [k s]. destruct (N.leb_spec0 k b).
  - rewrite E. replace (size b) with (size k + size (b-k)) by lia.
    rewrite lpow_add, Str_app_assoc.
    eapply times_ok with (q:=1%nat); [exact triple|].
    rewrite Nat.mul_1_r,push_ok. apply pass,F0.
  - apply idle_ok.
Qed.

Definition prep f c (p:N) w t :=
  let '(b,u):=count t in
  if andb (N.leb p c) (N.ltb 0 b) then
    let '(j,v):=ternary f (c-p)%N (push (N.pred b) u) in
    ((p+j)%N,push 1 v)
  else idle (bits w t).
Lemma prep_ok f c p w t :
  good f -> segRLs tm (H^^(size p)) [] (w++W) (W++G) ->
  valid (w *> rr t) (prep f c p w t).
Proof.
  intros F0 P. unfold prep. pose proof (count_ok t) as E.
  destruct (count t) as [b u].
  assert (I0:valid (w *> rr t) (idle (bits w t))) by (rewrite <- bits_ok;apply idle_ok).
  destruct (N.leb p c); [|apply I0].
  destruct (N.ltb_spec0 0 b); [|apply I0].
  pose proof (ternary_ok f (c-p)%N (push (N.pred b) u) F0) as T.
  destruct ternary as [j v]. cbn [andb valid] in T |- *.
  rewrite N2Nat.inj_add,push_ok.
  eapply sideRLs_trans_add; [|apply (pass _ 1 _ _ T)].
  rewrite E. replace (size b) with (S (size (N.pred b))) by lia.
  cbn [lpow]. rewrite push_ok,Str_app_assoc, <- (Str_app_assoc w).
  pose proof (segRLs_sideRLs_concat P (sideRLseq_O tm (W^^(size (N.pred b)) *> rr u))) as J.
  rewrite (Str_app_assoc W G) in J. exact J.
Qed.
Definition digit f c t :=
  match t with
  | bit 1 u => binary c u
  | bit 0 (bit 1 (bit 0 (bit 1 (bit 0 (bit 1 u))))) =>
      under 1 (prep f c 2 [0;1;0;1;0;1] u)
  | bit 0 (bit 1 u) => prep f c 1 [0;1;0;0;0;1] u
  | bit 0 (bit 0 u) => ternary f c u
  | _ => idle (bits W t)
  end.
Lemma digit_ok f c t : good f -> valid (W *> rr t) (digit f c t).
Proof.
  intro F0. destruct t as [|[] t|]; try apply idle_ok; [|apply binary_ok].
  destruct t as [|[] t|]; try apply idle_ok; [apply ternary_ok,F0|].
  destruct t as [|[] [|[] [|[] [|[] t|]|]|]|];
    try (apply (prep_ok f c 1%N [0;1;0;0;0;1]); [exact F0|exact pre1]).
  apply (under_ok 1%N). apply (prep_ok f c 2%N [0;1;0;1;0;1]); [exact F0|exact pre2].
Qed.

Fixpoint feed fuel (c:N) t :=
  match fuel,c with
  | O,_ | _,N0 => idle t
  | S f,_ =>
    let '(a,u):=count t in
    match a with
    | N0 => idle t
    | _ => under (N.pred a) (digit (feed f) c u)
    end
  end.
Lemma feed_ok fuel : good (feed fuel).
Proof.
  induction fuel; intros c t; [apply idle_ok|].
  destruct c as [|z]; [apply idle_ok|]. cbn [feed].
  pose proof (count_ok t) as E. destruct (count t) as [[|p] u]; [apply idle_ok|].
  rewrite E. replace (size (Npos p)) with (size (N.pred (Npos p)) + 1) by lia.
  rewrite lpow_add,Str_app_assoc.
  apply under_ok,digit_ok,IHfuel.
Qed.

(* Exact fallback at collisions, with three long sweeps. *)
Lemma fw n l r : l {{B}}> W^^n *> r -->* V^^n *> l {{B}}> r.
Proof. es. Qed.
Lemma bw n l r : V^^n *> l <{{A}} r -->* l <{{A}} W^^n *> r.
Proof. es. Qed.
Lemma alt n l r : V^^n *> l <{{D}} [0;0;1] *> r -->* l <{{D}} [0;0;1] *> W^^n *> r.
Proof. es. Qed.

Definition pop w t : Sym*stack :=
  match t with
  | blank => (0,blank)
  | bit b s => (b,s)
  | run n s => (hd 0 w,bits (tl w) (push n s))
  end.
Lemma pop_ok w t : w<>[] -> view w t = fst (pop w t) >> view w (snd (pop w t)).
Proof.
  intros P. destruct t; [apply const_unfold|reflexivity|].
  destruct w as [|b w]; [contradiction|].
  change (view (b::w) (run n t) = b >> view (b::w) (bits w (push n t))).
  rewrite bits_ok,push_ok. cbn [view lpow]. rewrite Str_app_assoc. reflexivity.
Qed.
Inductive cfg := halt_state | go (d:dir) (q:Q) (l r:stack).
Definition safe c :=
  match c with
  | halt_state => True
  | go d q l r => halts tm (match d with
       | L => ll l <{{q}} rr r
       | R => ll l {{q}}> rr r end)
  end.
Definition raw q l b r :=
  match tm (q,b) with
  | Some (a,L,p) => go L p l (bit a r)
  | Some (a,R,p) => go R p (bit a l) r
  | None => halt_state
  end.
Lemma raw_ok q l b r : safe (raw q l b r) -> halts tm (q;; ll l {{b}} rr r).
Proof.
  unfold raw. destruct (tm (q,b)) as [[[a []] p]|] eqn:E; intro J.
  - eapply halts_step; [exact J|apply step_left,E].
  - eapply halts_step; [exact J|apply step_right,E].
  - apply halted_halts,E.
Qed.

Definition single d q l r :=
  match d with
  | L => let '(b,u) := pop V l in raw q u b r
  | R => let '(b,u) := pop W r in raw q l b u
  end.
Lemma single_ok d q l r : safe (single d q l r) -> safe (go d q l r).
Proof.
  destruct d; cbn [safe single].
  - rewrite (pop_ok V l ltac:(discriminate)). destruct (pop V l). apply raw_ok.
  - rewrite (pop_ok W r ltac:(discriminate)). destruct (pop W r). apply raw_ok.
Qed.

Definition right l r :=
  let '(n,t):=count r in
  match n with
  | N0 => single R B l r
  | _ => go R B (push n l) t
  end.
Lemma right_ok l r : safe (right l r) -> safe (go R B l r).
Proof.
  unfold right. pose proof (count_ok r) as E.
  destruct (count r) as [[|p] t]; [apply single_ok|].
  cbn [safe]. rewrite push_ok,E. intro J. eapply halts_evstep; [exact J|apply fw].
Qed.

Definition start := bits [1;1;1;1] blank.
Definition jump r :=
  let '(n,t):=feed 50 (2^52)%N r in
  match n with N0 => right start r | _ => go R B (push n start) t end.
Lemma jump_ok r : safe (jump r) -> safe (go R B start r).
Proof.
  unfold jump. pose proof (feed_ok 50 (2^52)%N r) as P.
  destruct (feed _ _ _) as [[|p] t]; [apply right_ok|].
  cbn [safe]. rewrite push_ok. intro J. eapply halts_evstep; [exact J|exact (at_left _ _ _ P)].
Qed.

Definition tick d q l r :=
  match d,q with
  | R,B =>
    match l with
    | bit 1 (bit 1 (bit 1 (bit 1 blank))) => jump r
    | _ => right l r
    end
  | L,A =>
    match l with
    | run n s => go L A s (push (N.succ n) r)
    | _ => single d q l r
    end
  | L,D =>
    match l,r with
    | run n s,bit 0 (bit 0 (bit 1 t)) => go L D s (bits [0;0;1] (push (N.succ n) t))
    | _,_ => single d q l r
    end
  | _,_ => single d q l r
  end.
Lemma tick_ok d q l r : safe (tick d q l r) -> safe (go d q l r).
Proof.
  destruct d,q; try apply single_ok.
  - destruct l; try apply single_ok.
    cbn [safe tick view]. rewrite push_ok,N2Nat.inj_succ.
    intro J. eapply halts_evstep; [exact J|apply bw].
  - destruct l; try apply single_ok.
    destruct r as [|[] [|[] [|[] t|]|]|]; try apply single_ok.
    cbn [safe tick view]. rewrite bits_ok,push_ok,N2Nat.inj_succ.
    intro J. eapply halts_evstep; [exact J|apply alt].
  - destruct l as [|[] [|[] [|[] [|[] []|]|]|]|]; try apply right_ok. apply jump_ok.
Qed.

Fixpoint batch n c :=
  match n,c with
  | S n,go d q l r => batch n (tick d q l r)
  | _,_ => c
  end.
Lemma batch_ok n c : safe (batch n c) -> safe c.
Proof.
  gen c. induction n; intro c; [trivial|].
  destruct c; [trivial|]. cbn [batch]. intro J. apply tick_ok,IHn,J.
Qed.
Definition check n :=
  match Nat.iter n (batch 1000) (go R A blank blank) with halt_state => true | _ => false end.
Lemma sound n : check n = true -> halts tm c0.
Proof.
  unfold check. assert (P:forall c, safe (Nat.iter n (batch 1000) c) -> safe c).
  { induction n; intros c J; [exact J|]. apply IHn,(batch_ok 1000),J. }
  specialize (P (go R A blank blank)). destruct Nat.iter; [|discriminate]. intros _. apply P,I.
Qed.
Theorem halt : halts tm c0.
Proof. apply (sound 500). native_check_eq. Qed.
End TM33.
Print Assumptions TM33.halt.
