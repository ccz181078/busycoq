From BusyCoq Require Import Individual62 Helper.
From Coq Require Import String NArith PeanoNat.
Import Eqb.
Open Scope sym.

Section Runner.
Variable tm : TM.
Variable opt : nat -> Q*tape -> option (Q*tape).
Hypothesis opt_ok : forall f c u, opt f c = Some u -> c -[tm]->* u.
Definition next f c :=
  match opt f c with Some c' => Some c' | None => step_c tm c end.
Definition safe (s:option (Q*tape)) :=
  match s with Some c => halts tm c | None => True end.

Lemma next_ok f c : safe (next f c) -> halts tm c.
Proof.
  unfold next. destruct opt eqn:E.
  - apply opt_ok in E. intro V. eapply halts_evstep; eauto.
  - destruct (step_c tm c) as [c'|] eqn:F.
    + apply step_c_spec in F. intro K. eapply halts_step; eauto.
    + intros _. apply halted_halts.
      destruct c as [q [[l m] r]]. cbn in *.
      destruct (tm (q,m)) as [[[a []] p]|]; congruence.
Qed.

Fixpoint batch f n s :=
  match n,s with
  | S n,Some c => batch f n (next f c)
  | _,_ => s
  end.
Lemma batch_ok f n s : safe (batch f n s) -> safe s.
Proof.
  revert s. induction n; intros [c|]; auto.
  cbn [batch]. intro V. apply IHn in V. eapply next_ok; eauto.
Qed.

Definition check f t :=
  match N.iter t (batch f 1000) (Some c0) with
  | None => true | _ => false
  end.
Lemma run_ok f t : check f t = true -> halts tm c0.
Proof.
  assert (K: forall s, safe (N.iter t (batch f 1000) s) -> safe s).
  { induction t using N.peano_ind; intros s V; [exact V|].
    rewrite N.iter_succ in V. apply IHt. eapply batch_ok; eauto. }
  unfold check. specialize (K (Some c0)).
  destruct N.iter; [discriminate|]. intros _. apply K. constructor.
Qed.
End Runner.

(* H doubles on 11. At the first binary digit it switches to G,
   whose digits are 000 and 100, least significant digit first.
   Fail rather than assume that a carry escapes the binary region. *)
Fixpoint carry fuel (n:nat) (r:side) : option side :=
  match fuel,r with
  | S f, b >> 0 >> 0 >> t =>
    match n with
    | S m => carry f m t &&& (fun u => Some (b >> 0 >> 0 >> u))
    | O => match b with
           | 0 => Some (1 >> 0 >> 0 >> t)
           | 1 => carry f O t &&& (fun u => Some (0 >> 0 >> 0 >> u))
           end
    end
  | _,_ => None
  end.

Fixpoint jump fuel (n:nat) (r:side) : option side :=
  match fuel,r with
  | S f, 1 >> 1 >> t =>
    jump f (S n) t &&& (fun u => Some (1 >> 1 >> u))
  | _,_ => carry fuel n r
  end.

Section Counter.
Variable tm : TM.
Variables i j k : Q.
Local Notation H := ((i,[0]),(j,[1])).
Local Notation G := ((i,[]),(k,[])).
Hypothesis dbl : segRLs tm [H] [H;H] [1;1] [1;1].
Hypothesis link : segRLs tm [H] [G] [] [].
Hypothesis inc0 : segRLs tm [G] [] [0;0;0] [1;0;0].
Hypothesis inc1 : segRLs tm [G] [G] [1;0;0] [0;0;0].

Lemma halve b : segRLs tm [G;G] [G] [b;0;0] [b;0;0].
Proof.
  destruct b.
  - exact (segRLs_trans inc0 inc1).
  - exact (segRLs_trans inc1 inc0).
Qed.
Lemma carry_ok f n r u : carry f n r = Some u ->
  sideRLs tm ([G]^^(2^n)) r u.
Proof.
  revert n r u. induction f; intros n r u E; [discriminate|].
  destruct r as [b [[] [[] t]]]; try discriminate.
  destruct n as [|m].
  - destruct b.
    + inverts E. exact (segRLs_sideRLs_concat inc0 (sideRLseq_O tm t)).
    + cbn [carry] in E. destruct (carry f O t) as [v|] eqn:F; inverts E.
      exact (segRLs_sideRLs_concat inc1 (IHf _ _ _ F)).
  - cbn [carry] in E. destruct (carry f m t) as [v|] eqn:F; inverts E.
    rewrite Nat.pow_succ_r', Nat.mul_comm, lpow_mul.
    exact (segRLs_sideRLs_concat (segRLs_wall'' (n:=2^m) (halve b)) (IHf _ _ _ F)).
Qed.
Lemma jump_ok f n r u : jump f n r = Some u ->
  sideRLs tm ([H]^^(2^n)) r u.
Proof.
  revert n r u. induction f; intros n r u E; [discriminate|].
  destruct r as [[] [[] t]]; try exact
    (segRLs_sideRLs_concat (segRLs_wall'' (n:=2^n) link) (carry_ok _ _ _ _ E)).
  cbn [jump] in E. destruct (jump f (S n) t) as [v|] eqn:F; inverts E.
  specialize (IHf _ _ _ F). rewrite Nat.pow_succ_r', Nat.mul_comm, lpow_mul in IHf.
  exact (segRLs_sideRLs_concat (segRLs_wall'' (n:=2^n) dbl) IHf).
Qed.

Definition opt (fuel:nat) (c:Q*tape) : option (Q*tape) :=
  match c with
  | (q,(0 >> l,m,r)) =>
    if eqb q i then
      jump fuel O (m >> r) &&& (fun u => Some (l <{{j}} 1 >> u))
    else None
  | _ => None
  end.

Lemma opt_ok f c c' : opt f c = Some c' -> c -[tm]->* c'.
Proof.
  destruct c as [q [[[[|] l] m] r]]; cbn [opt]; [|discriminate].
  destruct (eqb_spec q i); [subst q|discriminate].
  destruct (jump f O (m >> r)) as [u|] eqn:E; [|discriminate].
  intros X. inverts X.
  apply jump_ok in E. cbn in E. inverts E.
  match goal with V:sideRLs _ [] _ _ |- _ => inverts V end.
  apply progress_evstep. match goal with V:sideRL _ _ _ _ _ |- _ => exact (V l) end.
Qed.

Lemma sound f t : check tm opt f t = true -> halts tm c0.
Proof. apply run_ok,opt_ok. Qed.
End Counter.
Module TM8.
Definition tm := Eval compute in (TM_from_str "1RB0RA_1LC1RB_1LF1LD_1RE0LC_---1RD_1RA1LC").
Local Notation H := ((C,[]),(B,[])).
Local Notation G := ((C,[]),(A,[])).
Local Notation J := ((C,[]),(D,[])).
Ltac small := apply BoundedConfig.segRLs_c_spec with (T:=100); reflexivity.
Lemma dbl : segRLs (flip tm) [H] [H;H] [1;1] [1;1].
Proof. small. Qed.
Lemma link : segRLs (flip tm) [H] [G] [1;1] [1;1].
Proof. small. Qed.
Lemma inc0 : segRLs (flip tm) [G] [] [0;0] [0;1].
Proof. small. Qed.
Lemma inc1 : segRLs (flip tm) [G] [G] [0;1] [0;0].
Proof. small. Qed.
Lemma halve b : segRLs (flip tm) [G;G] [G] [0;b] [0;b].
Proof. destruct b; small. Qed.

(* On an odd run of ones the return state is D, not B. *)
Fixpoint odd f (r:side) : option side :=
  match f,r with
  | S _, 1 >> 0 >> t => Some (1 >> 1 >> t)
  | S f, 1 >> 1 >> t => odd f t &&& (fun u => Some (1 >> 1 >> u))
  | _,_ => None
  end.
Lemma odd_ok f r u : odd f r = Some u -> sideRLs (flip tm) [J] r u.
Proof.
  assert (a : segRLs (flip tm) [J] [] [1;0] [1;1]) by small.
  assert (b : segRLs (flip tm) [J] [J] [1;1] [1;1]) by small.
  revert r u. induction f; intros r u E; [discriminate|].
  destruct r as [[] [[] t]]; try discriminate.
  - inverts E. exact (segRLs_sideRLs_concat a (sideRLseq_O _ t)).
  - cbn [odd] in E. destruct (odd f t) as [v|] eqn:F; inverts E.
    exact (segRLs_sideRLs_concat b (IHf _ _ F)).
Qed.
Fixpoint inc fuel (n:nat) (r:side) : option side :=
  match fuel,r with
  | S f, 0 >> b >> t =>
    match n with
    | S m => inc f m t &&& (fun u => Some (0 >> b >> u))
    | O => match b with
           | 0 => Some (0 >> 1 >> t)
           | 1 => inc f O t &&& (fun u => Some (0 >> 0 >> u))
           end
    end
  | _,_ => None
  end.

Lemma inc_ok f n r u : inc f n r = Some u ->
  sideRLs (flip tm) ([G]^^(2^n)) r u.
Proof.
  revert n r u. induction f; intros n r u E; [discriminate|].
  destruct r as [[] [b t]]; try discriminate.
  destruct n as [|m].
  - destruct b.
    + inverts E. exact (segRLs_sideRLs_concat inc0 (sideRLseq_O (flip tm) t)).
    + cbn [inc] in E. destruct (inc f O t) as [v|] eqn:F; inverts E.
      exact (segRLs_sideRLs_concat inc1 (IHf _ _ _ F)).
  - cbn [inc] in E. destruct (inc f m t) as [v|] eqn:F; inverts E.
    rewrite Nat.pow_succ_r', Nat.mul_comm, lpow_mul.
    exact (segRLs_sideRLs_concat (segRLs_wall'' (n:=2^m) (halve b)) (IHf _ _ _ F)).
Qed.

Fixpoint even f n (r:side) : option side :=
  match f,r with
  | S f, 1 >> 1 >> t =>
    (match t with 1 >> _ => even f (S n) t | _ => inc f n t end)
    &&& (fun u => Some (1 >> 1 >> u))
  | _,_ => None
  end.

Lemma even_ok f n r u : even f n r = Some u ->
  sideRLs (flip tm) ([H]^^(2^n)) r u.
Proof.
  revert n r u. induction f; intros n r u E; [discriminate|].
  destruct r as [[] [[] t]]; try discriminate.
  destruct t as [[] t]; cbn [even] in E.
  - change (inc f n (0 >> t) &&& (fun v => Some (1 >> 1 >> v)) = Some u) in E.
    destruct (inc f n (0 >> t)) as [v|] eqn:F; inverts E.
    exact (segRLs_sideRLs_concat (segRLs_wall'' (n:=2^n) link) (inc_ok _ _ _ _ F)).
  - change (even f (S n) (1 >> t) &&& (fun v => Some (1 >> 1 >> v)) = Some u) in E.
    destruct (even f (S n) (1 >> t)) as [v|] eqn:F; inverts E.
    specialize (IHf _ _ _ F). rewrite Nat.pow_succ_r', Nat.mul_comm, lpow_mul in IHf.
    exact (segRLs_sideRLs_concat (segRLs_wall'' (n:=2^n) dbl) IHf).
Qed.

Definition skip f (c:Q*tape) :=
  match c with
  | (C,(l,m,r)) =>
    match odd f (m >> r) with
    | Some u => Some (l <{{D}} u)
    | _ => even f O (m >> r) &&& (fun u => Some (l <{{B}} u))
    end
  | _ => None
  end.
Lemma skip_ok f c c' : skip f c = Some c' -> c -[flip tm]->* c'.
Proof.
  destruct c as [[] [[l m] r]]; cbn [skip]; try discriminate.
  destruct odd eqn:E.
  1: intro K; inverts K; apply odd_ok in E.
  2: destruct (even f O (m >> r)) eqn:F; [|discriminate];
    intro K; inverts K; apply even_ok in F; clear E; rename F into E.
  all: cbn in E; inverts E;
    match goal with V:sideRLs _ [] _ _ |- _ => inverts V end;
    apply progress_evstep; match goal with V:sideRL _ _ _ _ _ |- _ => exact (V l) end.
Qed.
Theorem halt : halts tm c0.
Proof.
  apply flip_halts_iff.
  apply (run_ok (flip tm) skip skip_ok (2*10^4) 150%N). native_check_eq.
Qed.
End TM8.
Print Assumptions TM8.halt.

Module TM9.
Definition tm := Eval compute in (TM_from_str "1RB---_1LC0LB_1RE0RD_0RA1LB_1LB1RF_1RC0RE").
Theorem halt : halts tm c0.
Proof.
  eapply sound with (i:=E) (j:=C) (k:=B) (f:=10^4) (t:=1600%N).
  1-4: apply BoundedConfig.segRLs_c_spec with (T:=500); reflexivity.
  native_check_eq.
Qed.
End TM9.
Print Assumptions TM9.halt.

Module TM10.
Definition tm := Eval compute in (TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RB_1RF0LD_0RD---").
Theorem halt : halts tm c0.
Proof.
  eapply sound with (i:=B) (j:=A) (k:=C) (f:=10^4) (t:=1600%N).
  1-4: apply BoundedConfig.segRLs_c_spec with (T:=500); reflexivity.
  native_check_eq.
Qed.
End TM10.
Print Assumptions TM10.halt.

