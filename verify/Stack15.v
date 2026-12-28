From BusyCoq Require Import Individual62 Helper.
From Coq Require Import String List NArith PeanoNat.
Open Scope sym.
Module TM15.
Definition tm := Eval compute in (TM_from_str "1RB0RD_1LC1LD_1RD0LB_1LC0RE_0RF1RA_---1RC").
Notation m := (flip tm).
Notation "c -->* c'" := (c -[m]->* c') (at level 40).

(* Blocks are read from the head outward, so the left block is reversed. *)
Definition W (d:dir) k : list Sym :=
  match d with
  | R => [0;1]^^(1+k) ++ [1]
  | L => 1 :: [0;1]^^(1+k)
  end.
Lemma fw k l r : l {{D}}> W R k *> r -->* l <* W L k {{D}}> r.
Proof. unfold W. es. Qed.
Lemma bw k l r : l <* W L k <{{A}} (1>>r) -->* l <{{A}} (1>> W R k *> r).
Proof. unfold W. es. Qed.

Lemma forward k n l r :
  l {{D}}> (W R k)^^n *> r -->* l <* (W L k)^^n {{D}}> r.
Proof.
  gen l. induction n; intro l; [constructor|].
  cbn [lpow]. rewrite <- (lpow_shift (W L k)), !Str_app_assoc.
  follow fw. apply IHn.
Qed.
Lemma backward k n l r :
  l <* (W L k)^^n <{{A}} (1>>r) -->* l <{{A}} (1>> (W R k)^^n *> r).
Proof.
  gen r. induction n; intro r; [constructor|].
  cbn [lpow]. rewrite <- (lpow_shift (W R k)), !Str_app_assoc.
  follow bw. apply IHn.
Qed.

Inductive stack :=
| blank
| bit (b:Sym) (s:stack)
| run (k:nat) (n:N) (s:stack).
Fixpoint view d t : side :=
  match t with
  | blank => 0inf
  | bit b s => b >> view d s
  | run k n s => (W d k)^^(S (N.to_nat n)) *> view d s
  end.
Definition push k n t :=
  match t with
  | run j p s => if Nat.eqb k j then run k (N.succ (n+p)) s else run k n t
  | _ => run k n t
  end.
Lemma push_ok d k n t : view d (push k n t) = (W d k)^^(S (N.to_nat n)) *> view d t.
Proof.
  destruct t as [| |j p s]; [reflexivity|reflexivity|].
  unfold push. destruct (Nat.eqb_spec k j); [subst j|reflexivity].
  cbn [view]. rewrite N2Nat.inj_succ,N2Nat.inj_add, <- Str_app_assoc, <- lpow_add. cbn [Nat.add]. rewrite Nat.add_succ_r.
  reflexivity.
Qed.

Definition rest k n t :=
  match n with N0 => t | _ => run k (N.pred n) t end.
Lemma rest_ok d k n t : view d (rest k n t) = (W d k)^^(N.to_nat n) *> view d t.
Proof.
  destruct n as [|p]; [reflexivity|].
  cbn [rest].
  cbn [view]. rewrite <- N2Nat.inj_succ, N.succ_pred by discriminate. reflexivity.
Qed.
Definition pop d t :=
  match t with
  | blank => (0,blank)
  | bit b u => (b,u)
  | run k n u =>
    let s := rest k n u in
    match d with
    | L => (1,fold_right bit s ([0;1]^^(1+k)))
    | R => (0,bit 1 (fold_right bit (bit 1 s) ([0;1]^^k)))
    end
  end.
Lemma append_ok d w t : view d (fold_right bit t w) = w *> view d t.
Proof. induction w; simpl; congruence. Qed.
Lemma pop_ok d t : view d t = fst (pop d t) >> view d (snd (pop d t)).
Proof.
  destruct t as [| |k n s]; [apply const_unfold|reflexivity|].
  destruct d; cbn [pop fst snd view]; rewrite append_ok; cbn [view]; rewrite rest_ok;
    cbn [lpow W]; rewrite !Str_app_assoc; reflexivity.
Qed.

(* Parse the tail after 01.  A run may donate its first block. *)
Fixpoint tail t : option (nat*stack) :=
  match t with
  | run k n u => Some (S k,rest k n u)
  | bit 1 u => Some (O,u)
  | bit 0 (bit 1 u) => match tail u with Some (k,s) => Some (S k,s) | _ => None end
  | _ => None
  end.
Lemma tail_ok t k s : tail t = Some (k,s) ->
  view R t = [0;1]^^k *> 1 >> view R s.
Proof.
  revert t k s. fix IH 1. intros [|b t|j n t] k s; [discriminate| |].
  - destruct b; [|intro E;inverts E;reflexivity].
    destruct t as [|[] u|]; try discriminate.
    cbn [tail]. destruct (tail u) as [[a v]|] eqn:E; [|discriminate].
    intro H; inverts H. cbn [view lpow]. rewrite (IH _ _ _ E). reflexivity.
  - intro E; inverts E. cbn [view]. rewrite rest_ok.
    cbn [lpow W]. rewrite !Str_app_assoc. reflexivity.
Qed.

Inductive cfg := halt_state | go (d:dir) (q:Q) (l r:stack).
Definition safe c :=
  match c with
  | halt_state => True
  | go d q l r => halts m (match d with
       | L => view L l <{{q}} view R r
       | R => view L l {{q}}> view R r end)
  end.
Definition raw q l b r :=
  match m (q,b) with
  | Some (a,L,p) => go L p l (bit a r)
  | Some (a,R,p) => go R p (bit a l) r
  | None => halt_state
  end.
Lemma raw_ok q l b r : safe (raw q l b r) -> halts m (q;; view L l {{b}} view R r).
Proof.
  unfold raw. destruct (m (q,b)) as [[[a []] p]|] eqn:E; intro H.
  - eapply halts_step; [exact H|apply step_left,E].
  - eapply halts_step; [exact H|apply step_right,E].
  - apply halted_halts,E.
Qed.

Definition single d q l r :=
  match d with
  | L => let '(b,u) := pop L l in raw q u b r
  | R => let '(b,u) := pop R r in raw q l b u
  end.
Lemma single_ok d q l r : safe (single d q l r) -> safe (go d q l r).
Proof.
  destruct d; cbn [safe single].
  - rewrite (pop_ok L l). destruct (pop L l). apply raw_ok.
  - rewrite (pop_ok R r). destruct (pop R r). apply raw_ok.
Qed.

Definition scan t :=
  match t with
  | run k n u => Some (k,n,u)
  | bit 0 (bit 1 u) =>
    match tail u with Some (k,s) => Some (k,0%N,s) | _ => None end
  | _ => None
  end.
Lemma scan_ok t k n u : scan t = Some (k,n,u) ->
  view R t = (W R k)^^(S (N.to_nat n)) *> view R u.
Proof.
  destruct t as [|[] [|[] v|]|]; try discriminate; try (intro E; inverts E; reflexivity).
  cbn [scan]. destruct (tail v) as [[j s]|] eqn:E; [|discriminate].
  intro H; inverts H. cbn [view N.to_nat lpow W]. rewrite (tail_ok _ _ _ E).
  rewrite !Str_app_assoc. reflexivity.
Qed.

Definition tick d q l r :=
  match d,q with
  | R,D => match scan r with
           | Some (k,n,t) => go R D (push k n l) t
           | None => single R D l r end
  | L,A => match l,r with
           | run k n s,bit 1 t => go L A s (bit 1 (push k n t))
           | _,_ => single L A l r end
  | _,_ => single d q l r
  end.

Lemma tick_ok d q l r : safe (tick d q l r) -> safe (go d q l r).
Proof.
  destruct d,q; try apply single_ok.
  - destruct l as [| |k n s],r as [|[] t|]; try apply single_ok.
    cbn [tick safe view]. rewrite push_ok.
    intro H. eapply halts_evstep; [exact H|apply backward].
  - cbn [tick]. destruct (scan r) as [[[k n] t]|] eqn:E; [|apply single_ok].
    cbn [safe]. rewrite (scan_ok _ _ _ _ E), push_ok.
    intro H. eapply halts_evstep; [exact H|apply forward].
Qed.
Fixpoint batch n c :=
  match n,c with
  | S n,go d q l r => batch n (tick d q l r)
  | _,_ => c
  end.
Lemma batch_ok n c : safe (batch n c) -> safe c.
Proof.
  gen c. induction n; intro c; [trivial|].
  destruct c; [trivial|]. cbn [batch]. intro H. apply tick_ok,IHn,H.
Qed.

Definition init := go R A blank blank.
Definition check t :=
  match N.iter t (batch 1000) init with halt_state => true | _ => false end.
Lemma sound t : check t = true -> halts tm c0.
Proof.
  assert (K: forall c, safe (N.iter t (batch 1000) c) -> safe c).
  { induction t using N.peano_ind; intros c H; [exact H|].
    rewrite N.iter_succ in H. apply IHt,(batch_ok 1000),H. }
  unfold check. specialize (K init). destruct N.iter; [|discriminate].
  intros _. apply flip_halts_iff. specialize (K I).
  cbn [safe init view] in K. exact K.
Qed.
Theorem halt : halts tm c0.
Proof. apply (sound (2*10^8)%N). native_check_eq. Qed.
End TM15.
Print Assumptions TM15.halt.
