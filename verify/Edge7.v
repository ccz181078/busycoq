From BusyCoq Require Import Individual62 Helper Longitudinal.
From Coq Require Import String PeanoNat Lia.
Import Eqb.
Open Scope sym.
Module TM7.
Definition tm := Eval compute in (TM_from_str "1LB0LA_0LC0LE_1RD---_1RE1RD_1LF0RD_1RB1LA").
Local Notation H := [((D,[]),(A,[]))].
Local Notation Z := [0;0].
Local Notation I := [1;1].
Local Notation P := [1;1;0;1].
Local Notation W := [0;1;0;1;1].
Local Notation act n := (sideRLs tm (H^^(2^n))).
Ltac small := apply BoundedConfig.segRLs_c_spec with (T:=100); reflexivity.
Lemma inc : segRLs tm H [] Z I.
Proof. small. Qed.
Lemma ov : segRLs tm H H I Z.
Proof. small. Qed.
Lemma twice : segRLs tm H (H^^2) P P.
Proof. small. Qed.
Lemma halve b n : segRLs tm (H^^(2^(S n))) (H^^(2^n)) [b;b] [b;b].
Proof.
  rewrite Nat.pow_succ_r',Nat.mul_comm,lpow_mul.
  apply segRLs_wall''. destruct b; small.
Qed.

(* The right edge is a sequence of W's. A single call on W^k 00
   produces 11 W^k. Only the indicated finite suffix is needed. *)
Fixpoint edge f (r:side) : option side :=
  match f,r with
  | S _, 0 >> 0 >> t => Some t
  | S j, 0 >> 1 >> 0 >> 1 >> 1 >> t =>
    edge j t &&& (fun u => Some (W *> u))
  | _,_ => None
  end.
Lemma edge_ok f r u : edge f r = Some u -> sideRLs tm H r (I *> u).
Proof.
  assert (step : segRLs tm H H W [1;1;0;1;0]) by small.
  gen r u. induction f; intros r u E; [discriminate|].
  destruct r as [[] [[] t]]; try discriminate.
  - inverts E. exact (segRLs_sideRLs_concat inc (sideRLseq_O tm u)).
  - destruct t as [[] [[] [[] t]]]; try discriminate.
    cbn [edge] in E. destruct (edge f t) as [v|] eqn:F; inverts E.
    exact (segRLs_sideRLs_concat step (IHf _ _ F)).
Qed.

(* 2^n calls consume n+1 pairs 00 after the W's, depositing 00^n 11
   before them. The second half crosses all the new low digits. *)
Fixpoint grow f n r : option side :=
  match n with
  | O => edge f r
  | S k => grow f k r &&& edge f
  end.
Lemma carry n r s : sideRLs tm H r s -> act n (Z^^n *> r) (Z^^n *> s).
Proof.
  intro L. induction n; [exact L|].
  cbn [lpow]. rewrite !Str_app_assoc.
  exact (segRLs_sideRLs_concat (halve 0 n) IHn).
Qed.
Lemma grow_ok f n r u : grow f n r = Some u -> act n r (Z^^n *> I *> u).
Proof.
  gen u. induction n; intros u E; [apply edge_ok in E; exact E|].
  cbn [grow] in E. destruct (grow f n r) as [v|] eqn:F; [|discriminate].
  specialize (IHn v eq_refl). apply edge_ok in E.
  replace (2^S n) with (2^n+2^n) by (rewrite Nat.pow_succ_r'; lia).
  eapply sideRLs_trans_add; [exact IHn|].
  cbn [lpow]. rewrite <- lpow_shift,Str_app_assoc.
  exact (carry n _ _ (segRLs_sideRLs_concat ov E)).
Qed.

(* 1101 can also be the beginning of 11 W^k. Only attempt the
   expensive edge rule if there actually is a W. *)
Definition probe n t :=
  match t with
  | 0 >> 1 >> 0 >> 1 >> 1 >> _ =>
    grow 256 (Nat.pred n) t &&& (fun u => Some (Z^^(Nat.pred n) *> I *> u))
  | _ => None
  end.
Lemma probe_ok n t u : probe n t = Some u -> act (Nat.pred n) t u.
Proof.
  destruct t as [[] [[] [[] [[] [[] t]]]]]; try discriminate.
  unfold probe. destruct grow eqn:F; [|discriminate].
  intro E. inverts E. eapply grow_ok; exact F.
Qed.

Definition digit b n t (rec:nat -> side -> option side) :=
  match n,b with
  | O,0 => Some (I *> t)
  | O,1 => rec O t &&& (fun u => Some (Z *> u))
  | S k,_ => rec k t &&& (fun u => Some (b >> b >> u))
  end.
Definition out n (u:side) :=
  match n with O => Z *> u | S _ => I *> u end.
Fixpoint jump f n r :=
  match f,r with
  | S j,0 >> 0 >> t => digit 0 n t (jump j)
  | S j,1 >> 1 >> t =>
    match t with
    | 0 >> 1 >> v =>
      match probe n t with
      | Some u => Some (out n u)
      | None => jump j (S n) v &&& (fun u => Some (P *> u))
      end
    | _ => digit 1 n t (jump j)
    end
  | _,_ => None
  end.
Lemma digit_ok b n t rec u :
  (forall i x y, rec i x = Some y -> act i x y) ->
  digit b n t rec = Some u -> act n (b >> b >> t) u.
Proof.
  intros IH E. destruct n as [|k].
  - destruct b.
    + inverts E. exact (segRLs_sideRLs_concat inc (sideRLseq_O tm t)).
    + cbn [digit] in E. destruct (rec O t) as [v|] eqn:F; inverts E.
      exact (segRLs_sideRLs_concat ov (IH _ _ _ F)).
  - cbn [digit] in E. destruct (rec k t) as [v|] eqn:F; inverts E.
    exact (segRLs_sideRLs_concat (halve b k) (IH _ _ _ F)).
Qed.
Lemma jump_ok f n r u : jump f n r = Some u -> act n r u.
Proof.
  gen n r u. induction f; intros n r u E; [discriminate|].
  destruct r as [[] [[] t]]; try discriminate.
  - exact (digit_ok 0 _ _ _ _ IHf E).
  - destruct t as [[] [[] t]]; try exact (digit_ok 1 _ _ _ _ IHf E).
    cbn [jump] in E. destruct (probe n (0 >> 1 >> t)) as [v|] eqn:F.
    + inverts E. apply probe_ok in F. destruct n.
      * exact (segRLs_sideRLs_concat ov F).
      * exact (segRLs_sideRLs_concat (halve 1 n) F).
    + destruct (jump f (S n) t) as [v|] eqn:G; inverts E.
      specialize (IHf _ _ _ G). rewrite Nat.pow_succ_r',Nat.mul_comm,lpow_mul in IHf.
      exact (segRLs_sideRLs_concat (segRLs_wall'' (n:=2^n) twice) IHf).
Qed.

Definition next f (c:Q*tape) :=
  match c with
  | (D,(l,m,r)) =>
    match jump f O (m >> r) with
    | Some u => Some (l <{{A}} u)
    | None => step_c tm c
    end
  | _ => step_c tm c
  end.
Definition done c := halts_at_trans tm c (C,1).
Definition safe (s:option (Q*tape)) :=
  match s with Some c => done c | None => True end.
Lemma raw_ok c : safe (step_c tm c) -> done c.
Proof.
  destruct (step_c tm c) as [c'|] eqn:E.
  - intro K. eapply halts_at_trans_evstep; [|exact K].
    apply evstep_one,step_c_spec,E.
  - destruct c as [[] [[l []] r]]; try discriminate.
    intro. exists O. econstructor; [constructor|reflexivity].
Qed.
Lemma next_ok f c : safe (next f c) -> done c.
Proof.
  destruct c as [[] [[l m] r]]; try apply raw_ok.
  cbn [next]. destruct (jump f O (m >> r)) as [u|] eqn:E; [|apply raw_ok].
  apply jump_ok in E. intro V. eapply halts_at_trans_evstep; [|exact V].
  apply progress_evstep. exact (sideRLs_1 _ _ _ _ _ E l).
Qed.
Fixpoint batch f n s :=
  match n,s with
  | S n,Some c => batch f n (next f c)
  | _,_ => s
  end.
Lemma batch_ok f n s : safe (batch f n s) -> safe s.
Proof.
  gen s. induction n; intros [c|]; auto.
  cbn [batch]. intro V. apply IHn in V. eapply next_ok; eauto.
Qed.
Definition check f n :=
  match Nat.iter n (batch f 1000) (Some c0) with None => true | _ => false end.
Lemma sound f n : check f n = true -> done c0.
Proof.
  assert (K:forall s, safe (Nat.iter n (batch f 1000) s) -> safe s).
  { induction n; intros s V; [exact V|]. apply IHn,(batch_ok f 1000),V. }
  unfold check. specialize (K (Some c0)).
  destruct Nat.iter; [discriminate|]. intros _. apply K. constructor.
Qed.
Theorem halt_at : halts_at_trans tm c0 (C,1).
Proof. apply (sound (2*10^4) (11*10^3)). native_check_eq. Qed.
Theorem halt : halts tm c0.
Proof. destruct halt_at as [n H0]. inverts H0. exists n. eexists; split; eassumption. Qed.
End TM7.
Print Assumptions TM7.halt_at.
Print Assumptions TM7.halt.
