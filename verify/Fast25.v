From BusyCoq Require Import Individual62 Helper.
From Coq Require Import String List NArith.

Open Scope sym.
Module TM25.
Definition tm := Eval compute in (TM_from_str "1RB0LE_1LC1RE_0RE1LD_1LB0LC_0RF1RA_---1RE").

(* Read from the head outwards. A segment on the right is the image
   under a left sweep of the like-named segment on the left. *)
Inductive stack :=
| nils
| bit (b:Sym) (s:stack)
| X (s:stack)
| Y (s:stack)
| Z (s:stack).
Fixpoint view (d:dir) s : side :=
  match s with
  | nils => 0inf
  | bit b t => b >> view d t
  | X t => match d with
      | L => [1;1;1;1;1;1] *> view d t
      | R => [0;1;0;1;0;1] *> view d t end
  | Y t => match d with
      | L => [1;0;1;0] *> view d t
      | R => [1;1;1;1] *> view d t end
  | Z t => match d with
      | L => [1;0;1;0;1;0] *> view d t
      | R => [1;1;1;1;1;1] *> view d t end
  end.
Definition pop (d:dir) s :=
  match s,d with
  | nils,_ => (0,nils)
  | bit b t,_ => (b,t)
  | X t,L | Z t,R => (1,bit 1 (bit 1 (bit 1 (bit 1 (bit 1 t)))))
  | X t,R => (0,bit 1 (bit 0 (bit 1 (bit 0 (bit 1 t)))))
  | Y t,L => (1,bit 0 (bit 1 (bit 0 t)))
  | Y t,R => (1,bit 1 (bit 1 (bit 1 t)))
  | Z t,L => (1,bit 0 (bit 1 (bit 0 (bit 1 (bit 0 t)))))
  end.
Lemma pop_ok d t : view d t = fst (pop d t) >> view d (snd (pop d t)).
Proof. destruct t,d; first [reflexivity|apply const_unfold]. Qed.

Inductive cfg := done | go (d:dir) (q:Q) (l r:stack).
Definition safe c :=
  match c with
  | done => True
  | go d q l r => halts_at_trans tm (match d with
       | L => view L l <{{q}} view R r
       | R => view L l {{q}}> view R r end) (F,0)
  end.
Definition raw q l b r :=
  match tm (q,b) with
  | Some (a,L,p) => go L p l (bit a r)
  | Some (a,R,p) => go R p (bit a l) r
  | None => done
  end.
Lemma raw_ok q l b r : safe (raw q l b r) ->
    halts_at_trans tm (q;; view L l {{b}} view R r) (F,0).
Proof.
  unfold raw. destruct (tm (q,b)) as [[[a []] p]|] eqn:E; intro H.
  - eapply halts_at_trans_evstep; [|exact H]. eapply evstep_step; [eapply step_left,E|constructor].
  - eapply halts_at_trans_evstep; [|exact H]. eapply evstep_step; [eapply step_right,E|constructor].
  - destruct q,b; try discriminate. do 4 econstructor.
Qed.
Definition one d q l r :=
  match d with
  | L => let '(b,u) := pop L l in raw q u b r
  | R => let '(b,u) := pop R r in raw q l b u
  end.
Lemma one_ok d q l r : safe (one d q l r) -> safe (go d q l r).
Proof.
  destruct d; cbn [safe one].
  - rewrite (pop_ok L l). destruct (pop L l). apply raw_ok.
  - rewrite (pop_ok R r). destruct (pop R r). apply raw_ok.
Qed.

(* 11 <C 01 -> <C 01 01 ;  1 01 <C 01 -> 1 <C 01 11. *)
Definition guard l := match l with nils | bit 0 _ => false | _ => true end.
Lemma guard_ok l : guard l = true -> exists u, view L l = 1 >> u.
Proof. destruct l as [|[] t|t|t|t]; try discriminate; intro; eexists; reflexivity. Qed.
Definition back l r :=
  match r with
  | bit 0 (bit 1 v) =>
    match l with
    | X t => go L C t (bit 0 (bit 1 (X v)))
    | Y t => if guard t then go L C t (bit 0 (bit 1 (Y v))) else one L C l r
    | Z t => if guard t then go L C t (bit 0 (bit 1 (Z v))) else one L C l r
    | _ => one L C l r
    end
  | _ => one L C l r
  end.
Ltac via := cbn [safe view]; intro; eapply halts_at_trans_evstep; [|eassumption].
Lemma back_ok l r : safe (back l r) -> safe (go L C l r).
Proof.
  destruct r as [|[] [|[] v| | | ]| | | ]; try apply one_ok.
  destruct l as [| |t|t|t]; try apply one_ok; cbn [back].
  - via. es.
  - destruct (guard t) eqn:G; [|apply one_ok].
    apply guard_ok in G as [u U]. via. rewrite U. es.
  - destruct (guard t) eqn:G; [|apply one_ok].
    apply guard_ok in G as [u U]. via. rewrite U. es.
Qed.

(* E> 1111 010101 -> 111111 0101 E>
   E> 1111 111111 -> 111111 E> 1111.
   The short word propagates to the right until it can take a pair 01. *)
Definition forward l r :=
  match r with
  | X t => go R E (Z l) t
  | Z t => go R E (X l) t
  | Y (X t) => go R E (Y (X l)) t
  | Y (Z t) => go R E (X l) (Y t)
  | Y (bit 0 (bit 1 t)) => go R E (X l) t
  | bit 0 (bit 1 (bit 0 (bit 1 (bit 0 (bit 1 t))))) => go R E (Z l) t
  | bit 0 (bit 1 (bit 0 (bit 1 t))) => go R E (Y l) t
  | bit 1 (bit _ (bit 1 (bit 1 (bit _ (bit 1 t))))) => go R E (X l) t
  | _ => one R E l r
  end.
Lemma forward_ok l r : safe (forward l r) -> safe (go R E l r).
Proof.
  destruct r as [|[] t|t|t|t]; try apply one_ok.
  - destruct t as [|[] [|[] [|[] t| | | ]| | | ]| | | ]; try apply one_ok.
    destruct t as [|[] [|[] t| | | ]| | | ]; cbn [forward]; via; es.
  - destruct t as [|a [|[] [|[] [|b [|[] t| | | ]| | | ]| | | ]| | | ]| | | ]; try apply one_ok.
    destruct a,b; cbn [forward]; via; es.
  - cbn [forward]; via; es.
  - destruct t as [|[] [|[] v| | | ]|v|v|v]; try apply one_ok;
      cbn [forward]; via; es.
  - cbn [forward]; via; es.
Qed.

Definition tick d q l r :=
  match d,q with
  | L,C => back l r
  | R,E => forward l r
  | _,_ => one d q l r
  end.
Lemma tick_ok d q l r : safe (tick d q l r) -> safe (go d q l r).
Proof. destruct d,q; first [apply one_ok|apply back_ok|apply forward_ok]. Qed.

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

Definition init := go R A nils nils.
Definition check t :=
  match N.iter t (batch 1000) init with done => true | _ => false end.
Lemma sound t : check t = true -> halts_at_trans tm c0 (F,0).
Proof.
  assert (K: forall c, safe (N.iter t (batch 1000) c) -> safe c).
  { induction t using N.peano_ind; intros c H; [exact H|].
    rewrite N.iter_succ in H. apply IHt,(batch_ok 1000),H. }
  unfold check. specialize (K init). destruct N.iter; [|discriminate].
  intros _. exact (K I).
Qed.

Theorem halt : halts_at_trans tm c0 (F,0).
Proof. apply (sound (4*10^8)%N). native_check_eq. Qed.
End TM25.
Print Assumptions TM25.halt.
