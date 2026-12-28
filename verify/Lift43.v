(* Two binary counters.  A complete low digit cycle can be removed from
   both tapes even when the two digits are in different phases. *)
From BusyCoq Require Import Individual62 Helper Eqb SimplTape ES_v2.
From Coq Require Import NArith List String.
Open Scope sym.

Module Lift43.
Section Machine.
Variable tm : TM.
Variables QL QR : Q.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Notation "l |> r" := (l <* [1;0;1;1;1] {{QR}}> r) (at level 30).
Notation "l <| r" := (l <{{QL}} [0;1;0;1;0] *> r) (at level 30).
Local Notation X := [0;1;1;1].
Local Notation Y := [1;1;1;1].
Local Notation U := [0;0;0].
Local Notation V := [1;0;0].
Local Notation W := [1;0].
Local Notation bits := (list Sym).
Local Notation tape l := (l *> 0inf).

Hypothesis L11 : forall l r, [1;1] *> l <| r -->* l <| W *> r.
Hypothesis L0 : forall l r, 0 >> l <| r -->* 1 >> l |> r.
Hypothesis L10 : forall l r, W *> l <| r -->* [0;1] *> l |> r.
Hypothesis R1010 : forall l r, l |> [1;0;1;0] *> r -->* X *> l |> r.
Hypothesis RInc : forall n l r, l |> V^^n *> 0 >> r -->* l <| U^^n *> 1 >> r.

Definition send (b:bool) r := if b then W *> r else r.
Definition LC l b l' := forall r, l <| r -->* l' |> send b r.
Lemma lc_digit l b l' : LC l b l' -> LC (Y *> l) b (X *> l').
Proof.
  intros H r. eapply evstep_trans; [apply L11|].
  eapply evstep_trans; [apply L11|]. eapply evstep_trans; [apply H|].
  destruct b; apply R1010.
Qed.
Lemma lc_many n l b l' : LC l b l' -> LC (Y^^n *> l) b (X^^n *> l').
Proof.
  induction n; [trivial|]. cbn [lpow]; rewrite !Str_app_assoc.
  intro H; apply lc_digit, IHn, H.
Qed.

(* Little-endian left stack. A last half digit goes to the right
   in front of all saved low digits, not next to the high suffix. *)
Fixpoint left (l:bits) : bool*bits :=
  match l with
  | [] => (false,[1]) | 0::l => (false,1::l)
  | [1] => (false,[0;1]) | 1::0::l => (false,0::1::l)
  | [1;1] => (true,[1]) | 1::1::0::l => (true,1::l)
  | [1;1;1] => (true,[0;1]) | 1::1::1::0::l => (true,0::1::l)
  | 1::1::1::1::l => let '(b,t) := left l in (b,X++t)
  end.
Lemma left_ok l b t : left l=(b,t) -> LC (tape l) b (tape t).
Proof.
  revert l b t. fix IH 1. intros [|[] [|[] [|[] [|[] l]]]] b t H;
    cbn [left] in H; try (injection H as <- <-; intro r;
      first [apply L0|apply L10|eapply evstep_trans; [apply L11|first [apply L0|apply L10]]]).
  - injection H as <- <-. intro. cbn [Str_app]. rewrite const_unfold at 1. apply L10.
  - injection H as <- <-. intro. eapply evstep_trans; [apply L11|].
    cbn [Str_app]. rewrite const_unfold at 1. apply L10.
  - destruct (left l) as [e u] eqn:E. injection H as <- <-.
    apply lc_digit. now apply IH.
Qed.

Definition RC r t := forall n l, l |> V^^n *> r -->* l <| U^^n *> t.
Lemma rc_digit r t : RC r t -> RC (V *> r) (U *> t).
Proof.
  intros H n l. rewrite <- (Str_app_assoc (V^^n)), <- (Str_app_assoc (U^^n)), !lpow_shift. apply (H (S n)).
Qed.
Lemma rc0 r : RC (0 >> r) (1 >> r).
Proof. intros n l. apply RInc. Qed.
Lemma rc_nil : RC 0inf (1 >> 0inf).
Proof. rewrite const_unfold at 1. apply rc0. Qed.
Fixpoint inc (r:bits) : option bits :=
  match r with
  | [] => Some [1] | 0::r => Some (1::r)
  | [1] | [1;0] => Some [0;0;0;1]
  | 1::0::0::r => option_map (fun t=>U++t) (inc r)
  | _ => None end.
Lemma inc_ok r t : inc r=Some t -> RC (tape r) (tape t).
Proof.
  revert r t. fix IH 1. intros [|[] [|[] [|[] r]]] t H;
    cbn [inc] in H; try discriminate;
    try (injection H as <-; first [apply rc_nil|apply rc0]).
  - injection H as <-. cbn [Str_app]. rewrite const_unfold at 1.
    rewrite const_unfold at 1. apply rc_digit, rc_nil.
  - injection H as <-. cbn [Str_app]. rewrite const_unfold at 1. apply rc_digit, rc_nil.
  - destruct (inc r) as [u|] eqn:E; [|discriminate].
    injection H as <-. apply rc_digit. now apply IH.
Qed.

Inductive low : nat -> bits -> Prop :=
| low_nil : low 0%nat []
| low_snoc n v b : low n v -> low (S n) (v++[b;0;0]).

(* Twice through n low places.  According to the next right bit,
   the carry to the suffix occurs on the first or the second pass. *)
Lemma cycle n v : low n v -> forall l r t, RC r t ->
  X^^n *> l |> v *> r -->* Y^^n *> l <| v *> t.
Proof.
  induction 1 as [|n v b H IH]; intros l r t G.
  - apply (G O).
  - cbn [lpow]. rewrite <- !lpow_shift, !Str_app_assoc.
    destruct b.
    + eapply evstep_trans; [apply IH, rc0|].
      eapply evstep_trans; [apply lc_many with (b:=false); intro; apply L0|].
      apply IH, rc_digit, G.
    + eapply evstep_trans; [apply IH, rc_digit, G|].
      eapply evstep_trans; [apply lc_many with (b:=false); intro; apply L0|].
      apply IH, rc0.
Qed.

(* A lifted operation leaves every saved pair of digits unchanged.
   b=true inserts 10 at the very front, ending the current batch. *)
Definition up l r b t u := forall n v, low n v ->
  X^^n *> l |> v *> r -->* X^^n *> t |> send b (v *> u).

Lemma advance l r r' b t : RC r r' -> LC l b t -> up l r b t r'.
Proof.
  intros G H n v D. eapply evstep_trans; [apply cycle; eassumption|].
  apply lc_many, H.
Qed.
Lemma lift l r b t u a : up l r b t u ->
  up (X *> l) ([a;0;0] *> r) b (X *> t) ([a;0;0] *> u).
Proof.
  intros H n v D. specialize (H _ _ (low_snoc _ _ a D)).
  cbn [lpow] in H. rewrite <- !lpow_shift, !Str_app_assoc in H. exact H.
Qed.
Lemma chain l r x y b t u : up l r false x y -> up x y b t u -> up l r b t u.
Proof.
  intros H K n v D. eapply evstep_trans; [apply H|apply K]; assumption.
Qed.

Definition split (l r:bits) : option (bits*Sym*bits) :=
  match l,r with
  | 0::1::1::1::l, a::0::0::r => Some (l,a,r)
  | 0::1::1::1::l, [] => Some (l,0,[])
  | 0::1::1::1::l, [a] | 0::1::1::1::l, [a;0] => Some (l,a,[])
  | _,_ => None end.
Lemma split_ok l r x a y : split l r=Some (x,a,y) ->
  tape l=X *> tape x /\ tape r=[a;0;0] *> tape y.
Proof.
  destruct l as [|[|] l]; try discriminate.
  do 3 (destruct l as [|[|] l]; try discriminate).
  destruct r as [|c [|[] [|[] r]]]; intro H; try discriminate;
    injection H as <- <- <-; split; cbn [Str_app]; repeat rewrite <- const_unfold; reflexivity.
Qed.

Fixpoint run f l r : option (bool*bits*bits) :=
  match f with
  | O => None
  | S f =>
    match split l r with
    | Some (x,a,y) =>
      match run f x y with
      | Some (b,t,u) => Some (b,X++t,a::0::0::u)
      | None => match a with
        | 0 => Some (false,Y++x,V++y)
        | 1 => None end end
    | None =>
      match inc r with
      | None => None
      | Some y =>
        let '(b,x) := left l in
        if b then Some (true,x,y) else
        match run f x y with None => Some (false,x,y) | out => out end
      end
    end
  end.

Lemma run_ok f l r b t u : run f l r=Some (b,t,u) ->
  up (tape l) (tape r) b (tape t) (tape u).
Proof.
  revert l r b t u. induction f as [|f IH]; intros l r b t u E; [discriminate|].
  cbn [run] in E. destruct (split l r) as [[[x a] y]|] eqn:G.
  - apply split_ok in G as [-> ->].
    destruct (run f x y) as [[[e i] j]|] eqn:H.
    + injection E as <- <- <-. apply lift, IH, H.
    + destruct a; [|discriminate]. injection E as <- <- <-.
      apply advance; [apply rc0|intro; apply L0].
  - destruct (inc r) as [y|] eqn:F; [|discriminate].
    destruct (left l) as [e x] eqn:K.
    pose proof (advance _ _ _ _ _ (inc_ok _ _ F) (left_ok _ _ _ K)) as A1.
    destruct e; [injection E as <- <- <-; exact A1|].
    destruct (run f x y) as [[[a i] j]|] eqn:H; injection E as <- <- <-.
    + eapply chain; [exact A1|]. now apply IH.
    + exact A1.
Qed.

Definition State := (Q * bits * bits)%type.
Definition denote (s:State) := let '(q,l,r) := s in tape l {{q}}> tape r.
Definition enter (b:bool) l r : State := (QR,[1;0;1;1;1]++l,if b then W++r else r).
Lemma enter_ok b l r : denote (enter b l r) = (tape l |> send b (tape r)).
Proof. destruct b; reflexivity. Qed.

Definition budget := Nat.pow 2 16.
Definition fromR (s:State) :=
  let '(q,l,r) := s in if q_eqb q QR then match l with
  | 1::0::1::1::1::l =>
    match run budget l r with
    | Some (b,t,u) => Some (enter b t u)
    | None => None end
  | _ => None end else None.
Definition fromL (s:State) :=
  let '(q,l,r) := s in if q_eqb q QL then match r with
  | a::0::1::0::1::0::r =>
    let '(b,t) := left (a::l) in Some (enter b t r)
  | _ => None end else None.
Lemma fromR_ok s t : fromR s=Some t -> denote s -->* denote t.
Proof.
  destruct s as [[q l] r]. unfold fromR.
  destruct (q_eqb_spec q QR); [subst|discriminate].
  do 5 (destruct l as [|[] l]; try discriminate).
  destruct (run budget l r) as [[[b x] y]|] eqn:E; [|discriminate].
  intro H. injection H as <-. rewrite enter_ok.
  exact (run_ok _ _ _ _ _ _ E O [] low_nil).
Qed.
Lemma fromL_ok s t : fromL s=Some t -> denote s -->* denote t.
Proof.
  destruct s as [[q l] r]. unfold fromL.
  destruct (q_eqb_spec q QL); [subst|discriminate].
  destruct r as [|a r]; [discriminate|].
  do 5 (destruct r as [|[] r]; try discriminate).
  destruct (left (a::l)) as [b x] eqn:E.
  intro H. injection H as <-. rewrite enter_ok. exact (left_ok _ _ _ E (tape r)).
Qed.

Definition primitive (s:State) : option State :=
  let '(q,l,r):=s in let '(b,r):=match r with nil=>(S0,nil) | b::r=>(b,r) end in
  match tm (q,b) with
  | None=>None
  | Some (b,R,q)=>Some (q,b::l,r)
  | Some (b,L,q)=>match l with nil=>Some (q,nil,S0::b::r) | a::l=>Some (q,l,a::b::r) end
  end.
Lemma primitive_spec s t: primitive s=Some t -> denote s -->* denote t.
Proof.
  destruct s as [[q l] r]; destruct r as [|b r]; unfold primitive;
    match goal with |- context[tm ?x] => destruct (tm x) as [[[a d] q']|] eqn:E end; try discriminate;
    destruct d; try destruct l as [|b' l]; intros H; injection H as <-.
  all: eapply evstep_step; [apply step_c_spec;
      cbn [step_c denote Str_app move_left move_right Streams.hd Streams.tl const];
      fold Q Sym in E; rewrite E; reflexivity|apply evstep_refl].
Qed.
Lemma primitive_halt s: primitive s=None -> halts tm (denote s).
Proof.
  destruct s as [[q l] r]; destruct r as [|b r]; unfold primitive;
    match goal with |- context[tm ?x] => destruct (tm x) as [[[a d] q']|] eqn:E end.
  all: try (destruct d; try destruct l; discriminate).
  all: intros _; apply halted_halts; exact E.
Qed.

Definition next (s:State) : State+unit :=
  match fromR s with Some t=>inl t | None=>
  match fromL s with Some t=>inl t | None=>
  match primitive s with Some t=>inl t | None=>inr tt end end end.
Lemma next_spec s:
  match next s with inl t=>denote s -->* denote t | inr _=>halts tm (denote s) end.
Proof.
  unfold next. destruct (fromR s) eqn:E; [now apply fromR_ok|].
  destruct (fromL s) eqn:G; [now apply fromL_ok|].
  destruct (primitive s) eqn:H; [now apply primitive_spec|now apply primitive_halt].
Qed.
Definition check_from (initial:State) fuel := match N_iter_until next (inl initial) fuel with
  | inr _=>true | inl _=>false end.
Lemma check_from_spec initial fuel: check_from initial fuel=true -> halts tm (denote initial).
Proof.
  pose proof (@N_iter_until_spec State unit next (inl initial) fuel
    (fun s=>denote initial -->* denote s) (fun _=>halts tm (denote initial))) as H.
  assert (K: forall s, denote initial -->* denote s ->
    match next s with inl t=>denote initial -->* denote t | inr _=>halts tm (denote initial) end).
  { intros s Hs; pose proof (next_spec s) as Hn; destruct (next s).
    - eapply evstep_trans; eassumption.
    - eapply halts_evstep; eassumption. }
  specialize (H K (evstep_refl _ _)); unfold check_from.
  destruct (N_iter_until next (inl initial) fuel); cbn in H |- *;
    intros Hc; try discriminate; exact H.
Qed.
End Machine.
End Lift43.

Ltac solve_43_halt q p := apply Lift43.check_from_spec with (QR:=p)
  (initial:=(A,[],[])) (QL:=q) (fuel:=1048576%N);
  [..|native_check_eq]; intros; es.

Module TM1.
Definition tm := Eval compute in (TM_from_str "1RB0RF_1RC0RB_1LD1RA_1LE0LD_1RB0LA_0LD---").
Theorem halt : halts tm c0.
Proof. solve_43_halt A C. Qed.
End TM1.

Module TM2.
Definition tm := Eval compute in (TM_from_str "1LB0LA_1RC0LE_1RD0RC_1LA1RE_1RC0RF_0LA---").
Theorem halt : halts tm c0.
Proof. solve_43_halt E D. Qed.
End TM2.

Module TM14.
Definition tm := Eval compute in (TM_from_str "1RB0RA_1LC1RE_1LD0LC_1RA0LE_1RA0RF_0LC---").
Theorem halt : halts tm c0.
Proof. solve_43_halt E B. Qed.
End TM14.

Module TM15.
Definition tm := Eval compute in (TM_from_str "1LB1RE_1LC0LB_1RD0LE_1RA0RD_1RD0RF_0LB---").
Theorem halt : halts tm c0.
Proof. solve_43_halt E A. Qed.
End TM15.

Print Assumptions TM1.halt.
Print Assumptions TM2.halt.
Print Assumptions TM14.halt.
Print Assumptions TM15.halt.
