(* Pair each low left bit a1 with a right bit b00.  The third argument
   of the column subtraction is the incoming left turn (borrow). *)
From BusyCoq Require Import Individual62 Helper Eqb SimplTape ES_v2 FastRev.
From Coq Require Import NArith List String PeanoNat Lia.
Open Scope sym.

Module Paired.
Section Machine.
Variable tm : TM.
Variables QL QR : Q.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Local Notation P := [1;1;1;0;1].
Notation "l |> r" := (P *> l {{QR}}> r) (at level 30).
Notation "l <| r" := (l <{{QL}} [1;1;1;0;0] *> r) (at level 30).
Local Notation X := [0;1].
Local Notation Y := [1;1].
Local Notation U := [0;0;0].
Local Notation V := [1;0;0].
Local Notation bits := (list sym).

Hypothesis LInc : forall n l r, Y^^n *> X *> l <| r -->* X^^n *> Y *> l |> r.
Hypothesis RInc : forall n l r, l |> V^^n *> 0 >> r -->* l <| U^^n *> 1 >> r.
Hypothesis LOdd : forall n l r, Y^^n *> 1 >> 0 >> l <| r -->*
  X *> X *> X^^n *> 1 >> l {{QR}}> 0 >> 0 >> r.

Fixpoint digits (w:bits) := match w with
  | [] => [] | b::w => b::0::0::digits w end.
Lemma digits_app w v : digits (w++v) = digits w ++ digits v.
Proof. induction w; cbn; [reflexivity|]. rewrite IHw; reflexivity. Qed.
Local Notation len := (@List.length sym).

(* The saved low places s are in reverse order. Between the two turns
   Ls and Rs, Zs is the configuration just after a left carry. *)
Definition Zs (s:bits) l r := X^^(len s) *> l |> digits (rev s) *> r.
Definition Ls (s:bits) l r := Y^^(len s) *> l <| digits (rev s) *> r.
Fixpoint Rs (s:bits) l r := match s with
  | [] => l |> r
  | b::s => Rs s ((if b then Y else X) *> l) (V *> r) end.
Lemma Zs_cons s b l r : Zs (b::s) l r = Zs s (X *> l) ([b;0;0] *> r).
Proof.
  unfold Zs; cbn [rev List.length lpow].
  rewrite digits_app, <-lpow_shift, !Str_app_assoc. reflexivity.
Qed.
Lemma Ls_cons s b l r : Ls (b::s) l r = Ls s (Y *> l) ([b;0;0] *> r).
Proof.
  unfold Ls; cbn [rev List.length lpow].
  rewrite digits_app, <-lpow_shift, !Str_app_assoc. reflexivity.
Qed.
Definition RC r t := forall n l, l |> V^^n *> r -->* l <| U^^n *> t.
Lemma rc_digit r t : RC r t -> RC (V *> r) (U *> t).
Proof.
  intros H n l. rewrite <- (Str_app_assoc (V^^n)), <- (Str_app_assoc (U^^n)), !lpow_shift. apply (H (S n)).
Qed.
Lemma rc0 r : RC (0 >> r) (1 >> r).
Proof. intros n l. apply RInc. Qed.

(* Bring all the right digits to 100, then perform the carry at the
   next place. This restores the saved right digits and leaves Y on
   the left, even when the saved digits are not all equal. *)
Lemma cycle s :
  (forall l r, Zs s l r -->* Rs s l r) /\
  (forall l r t, RC r t -> Rs s l r -->* Ls s l t).
Proof.
  induction s as [|[] s [Z G]].
  - split; [intros; apply evstep_refl|intros l r t H; apply (H O)].
  - split.
    + intros. rewrite Zs_cons.
      eapply evstep_trans; [apply Z|].
      eapply evstep_trans; [apply G, rc0|].
      eapply evstep_trans; [apply LInc|]. apply Z.
    + intros. rewrite Ls_cons. apply G, rc_digit; assumption.
  - split.
    + intros. rewrite Zs_cons. apply Z.
    + intros l r t H. rewrite Ls_cons. cbn [Rs].
      eapply evstep_trans; [apply G, rc_digit, H|].
      eapply evstep_trans; [apply LInc|].
      eapply evstep_trans; [apply Z|]. apply G, rc0.
Qed.

Definition side (p:bool) := if p then Ls else Rs.
Definition sub (p:bool) (a b:sym) : bool*sym :=
  match a,b with
  | 0,0 | 1,1 => (p,if p then S1 else S0)
  | 0,1 => (false,if p then S0 else S1)
  | 1,0 => (true,if p then S0 else S1) end.
Lemma column p a b s l r :
  side p s ([a;1] *> l) ([b;0;0] *> r) -->*
  let '(t,c) := sub p a b in side t (c::s) l r.
Proof.
  destruct (cycle s) as [Z G].
  destruct p,a,b; cbn [side sub Rs]; try rewrite Ls_cons;
    try apply evstep_refl;
    try (eapply evstep_trans; [apply LInc|eapply evstep_trans; [apply Z|]]);
    first [apply evstep_refl|apply G, rc0|
      eapply evstep_trans; [apply G, rc0|];
      eapply evstep_trans; [apply LInc|]; apply Z].
Qed.

(* m stores two ends of a queue of paired digits. z more left zeros
   are available; when crossing the queue they meet blank right digits. *)
Inductive mid := M (z:nat) (f b:bits).
Definition ml m := let 'M z f b := m in
  X^^(z+len (f++rev b)) *> 1 >> 0inf.
Definition mr m := let 'M z f b := m in digits (f++rev b) *> 0inf.
Definition left l m := l *> ml m.
Definition right r m := r *> mr m.
Definition pop m :=
  let 'M z f b := m in
  match f with
  | a::f => Some (a,M (S z) f b)
  | [] => match fast_rev b with
    | [] => None | a::f => Some (a,M (S z) f []) end end.
Lemma pop_ok m :
  match pop m with
  | Some (a,t) => ml m=ml t /\ mr m=[a;0;0] *> mr t
  | None => mr m=0inf end.
Proof.
  destruct m as [z [|a f] b]; cbn [pop ml mr].
  - rewrite fast_rev_spec. cbn [app]. destruct (rev b); [reflexivity|].
    cbn [ml mr rev]. rewrite app_nil_r. cbn [List.length]. rewrite Nat.add_succ_r. split; reflexivity.
  - cbn [app List.length]. rewrite Nat.add_succ_r. split; reflexivity.
Qed.

Definition more r m := match pop m with
  | None => (r++U,m)
  | Some (a,t) => (r++[a;0;0],t) end.
Lemma more_ok r m :
  let '(y,t) := more r m in ml m=ml t /\ right r m=right y t.
Proof.
  unfold more, right. pose proof (pop_ok m).
  destruct (pop m) as [[a t]|]; rewrite Str_app_assoc.
  - now destruct H as [-> ->].
  - rewrite H. cbn [Str_app]. rewrite <- !const_unfold. split; reflexivity.
Qed.

Definition openL l r m :=
  match m with
  | M (S z) f b => (l++X,r,M z f b)
  | M O _ _ => match pop m with
    | Some (a,M _ f b) => (l++X,r++[a;0;0],M O f b)
    | None => (l,r,m) end end.
Definition same l r m l' r' t := left l m=left l' t /\ right r m=right r' t.
Lemma openL_ok l r m : let '(x,y,t) := openL l r m in same l r m x y t.
Proof.
  destruct m as [[|z] f b]; unfold openL, same, left, right.
  - pose proof (pop_ok (M O f b)) as H. unfold pop in H |- *.
    destruct f; [destruct (fast_rev b)|]; try (split; reflexivity);
      destruct H as [-> ->]; rewrite !Str_app_assoc; split; reflexivity.
  - rewrite Str_app_assoc; split; reflexivity.
Qed.

(* A carry on blank tape behind the queue. Prepend the changed digits,
   append z zeros and one new high digit, and leave the middle alone. *)
Definition close s m := let 'M z f b := m in
  M O (fast_rev_append s f) (1::(repeat S0 z ++ b)).
Lemma skip w s l r : Rs s (X^^(len w) *> l) (digits w *> r) -->* Rs (rev w++s) l r.
Proof.
  revert s. induction w as [|a w IH]; intro s; [apply evstep_refl|].
  cbn [List.length rev digits lpow]. rewrite <- app_assoc, Str_app_assoc.
  eapply evstep_trans; [exact (column false S0 a s _ _)|].
  destruct a; apply (IH (_::s)).
Qed.
Lemma zeroes z : digits (repeat S0 z) *> 0inf = 0inf.
Proof.
  induction z; [reflexivity|]. cbn [digits Str_app repeat]. rewrite IHz, <- !const_unfold. reflexivity.
Qed.
Lemma close_ok s m : Rs s (ml m) (mr m) -->*
  left X (close s m) {{QR}}> right [0;0] (close s m).
Proof.
  destruct m as [z f b].
  unfold left, right, close, ml, mr.
  rewrite fast_rev_append_spec. cbn [rev]. rewrite rev_app_distr, rev_repeat.
  rewrite <- !app_assoc.
  set (w:=(f++rev b)++repeat S0 z).
  assert (E:f ++ rev b ++ repeat S0 z ++ [1] = w++[1]).
  { unfold w; rewrite <- !app_assoc. reflexivity. }
  rewrite E.
  replace (z + len (f++rev b))%nat with (len w)
    by (unfold w; rewrite length_app,repeat_length; lia).
  replace (digits (f++rev b) *> 0inf) with (digits w *> 0inf)
    by (unfold w; rewrite digits_app, Str_app_assoc,zeroes; reflexivity).
  clearbody w.
  eapply evstep_trans; [apply skip|].
  eapply evstep_trans; [apply (proj2 (cycle _)); rewrite const_unfold at 1; apply rc0|].
  unfold Ls. rewrite rev_app_distr, rev_involutive.
  rewrite !length_app, !length_rev. cbn [List.length Nat.add].
  rewrite !digits_app, !Str_app_assoc.
  replace (len s + (len w + 1))%nat with (S (len w + len s)) by lia.
  assert (H:digits [1] *> 0inf=1 >> 0inf).
  { cbn [digits Str_app]. rewrite <- !const_unfold. reflexivity. }
  rewrite H. cbn [lpow]. rewrite Str_app_assoc.
  pose proof (LOdd (len w+len s)%nat 0inf (digits (rev s) *> digits w *> 1 >> 0inf)) as L0.
  rewrite <- const_unfold in L0. exact L0.
Qed.

Inductive control := Go (q:Q) (l r:bits) (m:mid) | Halt | Fail.
Definition safe s := match s with
  | Go q l r m => halts tm (left l m {{q}}> right r m)
  | Halt => True | Fail => False end.
Definition ok c s := safe s -> halts tm c.
Lemma forward c d s : c -->* d -> ok d s -> ok c s.
Proof. unfold ok; eauto using halts_evstep. Qed.

Lemma fail_ok c : ok c Fail.
Proof. intro H. destruct H. Qed.
Definition raw q l r m :=
  match r with
  | [] => Fail
  | b::r =>
    match tm (q,b) with
    | None => Halt
    | Some (a,R,u) => Go u (a::l) r m
    | Some (a,L,u) => match l with
      | [] => Fail | x::l => Go u l (x::a::r) m end
    end end.
Lemma raw_ok q l r m : ok (left l m {{q}}> right r m) (raw q l r m).
Proof.
  destruct r as [|b r]; [apply fail_ok|].
  unfold raw. match goal with |- context[tm ?x] => destruct (tm x) as [[[a d] u]|] eqn:H end.
  - destruct d; try destruct l; try apply fail_ok. all:
      eapply forward; [eapply evstep_step;
        [apply step_c_spec; cbn [step_c left right Str_app move_left move_right Streams.hd Streams.tl];
         fold Q Sym in H; rewrite H; reflexivity|apply evstep_refl]|exact (fun h=>h)].
  - intro. apply halted_halts. exact H.
Qed.
Definition prim q l r m :=
  let '(r,m) := match r with [] => more r m | _ => (r,m) end in
  let '(l,r,m) := match l with [] => openL l r m | _ => (l,r,m) end in
  raw q l r m.
Lemma prim_ok q l r m : ok (left l m {{q}}> right r m) (prim q l r m).
Proof.
  unfold prim.
  assert (G:forall x y t, ok (left x t {{q}}> right y t) (let '(l',r',m') :=
    match x with [] => openL x y t | _ => (x,y,t) end in
    raw q l' r' m')).
  { intros [|a x] y t; [|apply raw_ok].
    pose proof (openL_ok [] y t) as H.
    destruct (openL [] y t) as [[i j] k]. destruct H as [-> ->]. apply raw_ok. }
  destruct r; [|apply G]. pose proof (more_ok [] m) as H.
  destruct (more [] m) as [y t]. destruct H as [E ->]. unfold left. rewrite E. apply G.
Qed.

Fixpoint drain (s:bits) l r m :=
  match s with
  | [] => prim QR (P++l) r m
  | a::s => drain s ((if a then Y else X)++l) (V++r) m end.
Lemma drain_ok s l r m : ok (Rs s (left l m) (right r m)) (drain s l r m).
Proof.
  revert l r. induction s as [|[] s IH]; intros; [apply prim_ok|apply IH|apply IH].
Qed.

Fixpoint turn (s:bits) l r m :=
  match s with
  | [] => Go QR (X++X++l) (0::0::r) m
  | a::s => turn s (X++l) (a::0::0::r) m end.
Lemma turn_spec s m : forall x y, ok (X *> X *> X^^(len s) *> left x m {{QR}}>
    0 >> 0 >> digits (rev s) *> right y m) (turn s x y m).
Proof.
  induction s as [|a s IH]; intros x y; [exact (fun h=>h)|].
  cbn [List.length lpow rev turn].
  rewrite digits_app,<-lpow_shift,!Str_app_assoc. apply IH.
Qed.

Lemma turn_ok s l r m :
  ok (Ls s (left (1::0::l) m) (right r m)) (turn s (1::l) r m).
Proof. eapply forward; [apply LOdd|apply turn_spec]. Qed.

(* A left turn without the odd boundary: resume ordinary execution. *)
Fixpoint unwind (s:bits) l r m :=
  match s with
  | a::s => unwind s (Y++l) (a::0::0::r) m
  | [] => match l with
    | a::l => Go QL l (a::1::1::1::0::0::r) m
    | [] => Fail end end.
Lemma unwind_ok s l r m : ok (Ls s (left l m) (right r m)) (unwind s l r m).
Proof.
  revert l r. induction s; intros.
  - destruct l; [apply fail_ok|exact (fun h=>h)].
  - rewrite Ls_cons. apply IHs.
Qed.
Definition back s l r m :=
  match l,m with
  | [],M O [] [] => turn s [] r m
  | _,_ => unwind s l r m end.
Lemma back_ok s l r m : ok (Ls s (left l m) (right r m)) (back s l r m).
Proof.
  destruct l; [|apply unwind_ok].
  destruct m as [[|n] [|a f] [|b g]]; try apply unwind_ok.
  pose proof (LOdd (len s) 0inf (digits (rev s) *> right r (M O [] []))) as H.
  rewrite <- const_unfold in H. eapply forward; [exact H|apply turn_spec].
Qed.

Definition pad r m := match r with
  | _::_::_::_ => (r,m) | _ => more r m end.
Lemma pad_ok r m : let '(y,t) := pad r m in ml m=ml t /\ right r m=right y t.
Proof. destruct r as [|a [|b [|c r]]]; try apply more_ok. split; reflexivity. Qed.

Fixpoint inc n r m : option (bits*mid) :=
  match n with
  | O => None
  | S n => let '(r,m) := pad r m in
    match r with
    | 0::r => Some (1::r,m)
    | 1::0::0::r => match inc n r m with
       | Some (y,t) => Some (U++y,t) | None => None end
    | _ => None end end.
Lemma inc_ok n r m y t : inc n r m=Some (y,t) ->
  ml m=ml t /\ RC (right r m) (right y t).
Proof.
  revert r m y t. induction n as [|n IH]; intros r m y t K; [discriminate|].
  cbn [inc] in K. pose proof (pad_ok r m) as H.
  destruct (pad r m) as [a u]. destruct H as [-> ->].
  destruct a as [|[] a]; [discriminate|injection K as <- <-; split; [reflexivity|apply rc0]|].
  destruct a as [|[] [|[] a]]; try discriminate.
  destruct (inc n a u) as [[b v]|] eqn:J; [|discriminate].
  injection K as <- <-. apply IH in J as [-> G]. split; [reflexivity|apply rc_digit,G].
Qed.

Definition limit := Nat.pow 2 21.
Definition edge s (p:bool) l r m :=
  match l with
  | 1::0::x =>
    if p then turn s (1::x) r m else
    match inc limit r m with
    | Some (y,t) => turn s (1::x) y t
    | None => drain s l r m end
  | _ => if p then back s l r m else drain s l r m end.
Definition valid s p l r m := ok (side p s (left l m) (right r m)).
Lemma edge_ok s p l r m : valid s p l r m (edge s p l r m).
Proof.
  destruct l as [|[] [|[] x]],p; cbn [edge valid side];
    first [apply drain_ok|apply turn_ok|apply back_ok|idtac].
  destruct (inc limit r m) as [[y t]|] eqn:E; [|apply drain_ok].
  apply inc_ok in E as [K G]. unfold valid, left. rewrite K.
  eapply forward; [apply (proj2 (cycle _)),G|apply turn_ok].
Qed.

Definition expose l r m := match l with
  | _::_::_ => (l,r,m) | _ => openL l r m end.
Lemma expose_ok l r m : let '(x,y,t) := expose l r m in same l r m x y t.
Proof. destruct l as [|a [|b l]]; try apply openL_ok; split; reflexivity. Qed.
Definition done (p:bool) (l r:bits) m := match p,l,r with
  | false,[],[] => true
  | false,[],[0;0] => match m with M O [] [] => true | _ => false end
  | _,_,_ => false end.
Lemma done_ok p l r m : done p l r m=true ->
  forall s, side p s (left l m) (right r m)=Rs s (ml m) (mr m).
Proof.
  destruct p,l,r as [|[] [|[] [|a r]]]; try discriminate; try reflexivity.
  destruct m as [[|n] [|a f] [|b g]]; try discriminate.
  cbn [side right mr digits app rev Str_app]. rewrite <- !const_unfold. reflexivity.
Qed.

(* Subtract at the exposed end until the boundary or a paired suffix.
   Neither a failed match nor exhausted fuel can certify a halt. *)
Fixpoint cross n s p l r m :=
  match n with
  | O => Fail
  | S n =>
    if done p l r m then Go QR X [0;0] (close s m) else
    let '(l,r,m) := expose l r m in
    match l with
    | a::1::x =>
      let '(r,m) := pad r m in
      match r with
      | b::0::0::y =>
        let '(t,c) := sub p a b in cross n (c::s) t x y m
      | _ => edge s p l r m end
    | _ => edge s p l r m end
  end.

Lemma cross_ok n s p l r m : valid s p l r m (cross n s p l r m).
Proof.
  revert s p l r m. induction n as [|n IH]; intros s p l r m; [apply fail_ok|].
  cbn [cross]. destruct (done p l r m) eqn:E.
  { unfold valid. rewrite (done_ok _ _ _ _ E). eapply forward; [apply close_ok|exact (fun h=>h)]. }
  pose proof (expose_ok l r m) as H. destruct (expose l r m) as [[x y] t].
  destruct H as [A1 A2]. unfold valid. rewrite A1,A2.
  destruct x as [|a [|[] x]]; try apply edge_ok.
  pose proof (pad_ok y t) as G. destruct (pad y t) as [u v].
  destruct G as [H ->]. unfold left. rewrite H.
  destruct u as [|b [|[] [|[] z]]]; try apply edge_ok.
  eapply forward; [apply column|]. destruct (sub p a b). apply IH.
Qed.

Fixpoint exposeN n l r m :=
  match n with
  | O => (l,r,m)
  | S n => let '(x,y,t) := openL l r m in exposeN n x y t end.
Lemma exposeN_ok n l r m : let '(x,y,t) := exposeN n l r m in same l r m x y t.
Proof.
  revert l r m. induction n; intros; [split; reflexivity|].
  cbn [exposeN]. pose proof (openL_ok l r m) as H.
  destruct (openL l r m) as [[x y] t]. destruct H as [E F].
  specialize (IHn x y t). destruct (exposeN n x y t) as [[u v] w].
  unfold same; rewrite E,F; apply IHn.
Qed.
Definition attempt l r m :=
  match l with
  | 1::1::1::0::1::x => cross limit [] false x r m
  | _ => prim QR l r m end.
Lemma attempt_ok l r m : ok (left l m {{QR}}> right r m) (attempt l r m).
Proof.
  do 5 (destruct l as [|[] l]; try apply prim_ok).
  exact (cross_ok limit [] false l r m).
Qed.
Definition tick u := match u with
  | Go q l r m => if q_eqb q QR then match l with
    | _::_::_::_::_::_ => attempt l r m
    | _ => let '(x,y,t):=exposeN 3 l r m in attempt x y t end
    else prim q l r m
  | _ => u end.
Lemma tick_ok u : safe (tick u) -> safe u.
Proof.
  destruct u as [q l r m| |]; try tauto. cbn [tick].
  destruct (q_eqb_spec q QR); [subst q|apply prim_ok].
  assert (H: ok (left l m {{QR}}> right r m)
    (let '(x,y,t):=exposeN 3 l r m in attempt x y t)).
  { pose proof (exposeN_ok 3 l r m) as K.
    destruct (exposeN 3 l r m) as [[x y] t]. destruct K as [-> ->]. apply attempt_ok. }
  destruct l as [|a [|b [|c [|d [|e l]]]]]; try exact H. apply attempt_ok.
Qed.

Definition init l := Go QR (P++l) [] (M O [] []).
Definition check l n := match N.iter n tick (init l) with Halt => true | _ => false end.
Lemma check_ok l n : c0 -->* P *> l *> 1 >> 0inf {{QR}}> 0inf ->
  check l n=true -> halts tm c0.
Proof.
  assert (G:forall s, safe (N.iter n tick s) -> safe s).
  { induction n using N.peano_ind; intro s; [trivial|].
    rewrite N.iter_succ. intro H. apply IHn,tick_ok,H. }
  specialize (G (init l)). unfold check. intros H E.
  eapply halts_evstep; [|exact H]. apply G.
  destruct (N.iter n tick (init l)); [discriminate|exact I|discriminate].
Qed.
End Machine.
End Paired.

Ltac solve23 ql qr xs :=
  apply Paired.check_ok with (QL:=ql) (QR:=qr) (l:=xs) (n:=10000000%N);
    [..|native_check_eq]; intros; es.

Module TM69.
Definition tm := Eval compute in (TM_from_str "1LB1RF_1RC0RD_1RD1LC_1LE1RB_0RA0LE_1RA---").
Theorem halt : halts tm c0.
Proof. solve23 C D [0;1]. Time Qed.
End TM69.
Print Assumptions TM69.halt.

Module TM72.
Definition tm := Eval compute in (TM_from_str "1RB---_1LC1RA_1RE0RD_1LF1RC_1RD1LE_0RB0LF").
Theorem halt : halts tm c0.
Proof. solve23 E D [1;1;0;1]. Time Qed.
End TM72.
Print Assumptions TM72.halt.

Module TM70.
Definition tm := Eval compute in (TM_from_str "1RB1LA_1LC1RE_0RD0LC_1LE1RF_1RA0RB_1RD---").
Theorem halt : halts tm c0.
Proof. solve23 A B (@nil sym). Time Qed.
End TM70.
Print Assumptions TM70.halt.
