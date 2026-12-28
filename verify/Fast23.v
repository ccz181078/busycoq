From BusyCoq Require Import Individual62 Helper.
From Coq Require Import String List NArith Lia.
Open Scope sym.
Module TM23.
Definition tm := Eval compute in
  (TM_from_str "1RB0LC_0RC0RE_1LD1LA_0LA0LD_1RB0RF_1RA---").
Notation "x -->* y" := (x -[tm]->* y) (at level 40).
Local Notation bits := (list Sym).
Local Notation edge r := (r *> 0inf).
Local Notation V := <[1;1;0;1;1;0].
Local Notation W := [0;0;1;0;0;1].
Local Notation U := [1;0;0;0].

(* The stack is written nearest first.  The leading run is kept apart:
   every ordinary return adds one more W to it. *)
Inductive tile := ww | bb | cc | many (n:N).
Definition before w :=
  match w with ww => W | bb => [1;0;0;1] | cc => [0;1;0;0;1]
  | many n => W^^(N.to_nat n) end.
Definition after w :=
  match w with ww => V | bb => <[0;1;1;0] | cc => <[1;0;1;1;0]
  | many n => V^^(N.to_nat n) end.
Lemma fw w l r : l {{E}}> before w *> r -->* l <* after w {{E}}> r.
Proof. destruct w; cbn [before after]; es. Qed.
Lemma bw w l r : l <* after w <{{D}} 0>>r -->* l <{{D}} 0>>before w *> r.
Proof. destruct w; cbn [before after]; es. Qed.
Lemma alt n l r : l <* V^^n <{{A}} U *> r -->* l <{{A}} U *> W^^n *> r.
Proof. es. Qed.
Fixpoint pref n xs :=
  match xs with
  | [] => 0inf <* V^^(N.to_nat n)
  | w::ys => pref n ys <* after w
  end.
Lemma emit n xs r : pref n xs <{{D}} 0>>r -->* pref (N.succ n) xs {{E}}> r.
Proof.
  gen r. induction xs as [|w xs IH]; intro r; cbn [pref].
  - rewrite N2Nat.inj_succ. follow (bw (many n) 0inf r).
    mid (0inf <* V {{E}}> W^^(N.to_nat n) *> r); [es|].
    cbn [lpow]. rewrite <- lpow_shift,Str_app_assoc. apply (fw (many n)).
  - follow (bw w). follow IH. apply fw.
Qed.
Lemma special n r :
  pref n [] <{{A}} U *> r -->* pref 1 [many n;bb] {{E}}> r.
Proof.
  cbn [pref]. follow alt.
  mid (0inf <* V <* after bb {{E}}> W^^(N.to_nat n) *> r); [es|].
  apply (fw (many n)).
Qed.
Lemma initial : c0 -->* pref 1 [] {{E}}> 0inf.
Proof. unfold pref. esx. Qed.

(* Unpacked transitions at the right boundary. *)
Definition push b (r:bits) := match b,r with 0,[] => [] | _,_ => b::r end.
Lemma push_ok b r : edge (push b r) = b >> edge r.
Proof. destruct b,r; try reflexivity. apply const_unfold. Qed.
Lemma pop_ok (r:bits) : edge r = hd 0 r >> edge (tl r).
Proof. destruct r; [apply const_unfold|reflexivity]. Qed.
Inductive frame := run (d:dir) (q:Q) (l r:bits) | stop.
Definition loc (s:side) d (q:Q) l r :=
  match d with L => s <* l <{{q}} edge r | R => s <* l {{q}}> edge r end.
Definition done c := halts_at_trans tm c (F,1).
Definition leads c s h :=
  match h with run d q l r => c -->* loc s d q l r | stop => done c end.
Definition raw q l a r :=
  match tm (q,a) with
  | Some (b,L,p) => run L p l (push b r)
  | Some (b,R,p) => run R p (b::l) r
  | None => stop
  end.
Lemma raw_ok s q l a r :
  leads (q;; s <* l {{a}} edge r) s (raw q l a r).
Proof.
  unfold raw. match goal with |- leads _ _ (match ?y with _ => _ end) =>
    destruct y as [[[b []] p]|] eqn:J end; cbn [leads loc].
  - rewrite push_ok. apply evstep_one,step_left,J.
  - apply evstep_one,step_right,J.
  - destruct q,a; try discriminate. exists O. econstructor; [constructor|reflexivity].
Qed.
Definition move d q (l r:bits) :=
  match d with
  | L => raw q (tl l) (hd 0 l) r
  | R => raw q l (hd 0 r) (tl r)
  end.
Lemma move_ok s d q l r : (d=L -> l<>[]) ->
  leads (loc s d q l r) s (move d q l r).
Proof.
  destruct d; intro H; cbn [move loc].
  - destruct l; [now elim H|]. apply raw_ok.
  - destruct r; apply raw_ok.
Qed.
Fixpoint local fuel h : option (Q*bits) :=
  match fuel,h with
  | S f,run L q [] r => Some (q,r)
  | S f,run d q l r => local f (move d q l r)
  | _,_ => None
  end.
Lemma local_ok fuel d q l r p u :
  local fuel (run d q l r) = Some (p,u) ->
  forall s, loc s d q l r -->* s <{{p}} edge u.
Proof.
  gen d q l r. induction fuel; intros d q l r H s; [discriminate|].
  destruct d,l; try (inverts H; constructor);
    match goal with
    | |- loc _ ?d ?q ?l ?r -->* _ =>
      pose proof (move_ok s d q l r ltac:(congruence)) as K;
      change (local fuel (move d q l r) = Some (p,u)) in H;
      destruct (move d q l r) as [d1 q1 l1 r1|]; [|destruct fuel;discriminate];
      eapply evstep_trans; [exact K|eapply IHfuel,H]
    end.
Qed.

Definition parse (r:bits) :=
  match r with
  | 0::0::1::0::0::1::u => Some (ww,u)
  | 1::0::0::1::u => Some (bb,u)
  | 0::1::0::0::1::u => Some (cc,u)
  | _ => None
  end.
Lemma parse_ok r w u : parse r = Some (w,u) -> r = before w ++ u.
Proof.
  destruct r as [|[] [|[] [|[] [|[] [|[] [|[] r]]]]]];
    cbn [parse]; intro J; inverts J; reflexivity.
Qed.

(* A memo entry is valid for every prefix.  Returning at the left
   boundary of the key after k completed calls adds k leading tiles. *)
Definition answer := (N * Q * bits)%type.
Definition table := list (bits * answer).
Definition valid (r:bits) (a:answer) :=
  let '(k,q,u) := a in forall n xs,
    pref n xs {{E}}> edge r -->* pref (n+k)%N xs <{{q}} edge u.
Definition good (db:table) := Forall (fun '(r,a) => valid r a) db.
Definition result := option (answer * table).
Definition spec (r:bits) (v:result) :=
  match v with None => True | Some (a,db) => valid r a /\ good db end.
Definition sound (f:table->bits->result) := forall db r, good db -> spec r (f db r).

Fixpoint same (x y:bits) :=
  match x,y with
  | [],[] => true
  | 0::a,0::b | 1::a,1::b => same a b
  | _,_ => false
  end.
Lemma same_ok x y : same x y = true -> x=y.
Proof.
  gen y. induction x as [|[] x IH]; intros [|[] y]; cbn [same];
  try discriminate; try reflexivity; intro K; f_equal; eauto.
Qed.
Fixpoint lookup (db:table) r :=
  match db with
  | [] => None
  | (x,a)::ds => if same x r then Some a else lookup ds r
  end.
Lemma lookup_ok db r a : good db -> lookup db r = Some a -> valid r a.
Proof.
  intros G. induction G as [|[x v] ds H G IH]; cbn [lookup]; [discriminate|].
  destruct (same x r) eqn:J; [|apply IH].
  apply same_ok in J. intro K; inverts K. subst. exact H.
Qed.

Definition finish db k h : result :=
  match local 4096 h with
  | Some (q,u) => Some ((k,q,u),db)
  | None => None
  end.
Lemma finish_ok db k d q l u r :
  good db ->
  (forall n xs, pref n xs {{E}}> edge r -->* loc (pref (n+k)%N xs) d q l u) ->
  spec r (finish db k (run d q l u)).
Proof.
  intros G H. unfold finish.
  destruct local as [[p s]|] eqn:J; [|exact I].
  split; [|exact G]. intros n xs. eapply evstep_trans; [apply H|eapply local_ok,J].
Qed.
Definition enter (f:table->bits->result) db r : result :=
  match parse r with
  | Some (w,u) =>
    match f db u with
    | Some ((k,q,t),ds) => finish ds k (run L q (after w) t)
    | None => None
    end
  | None => finish db 0 (run R E [] r)
  end.
Lemma enter_ok f : sound f -> sound (enter f).
Proof.
  intros F0 db r G. unfold enter. destruct (parse r) as [[w u]|] eqn:J.
  - apply parse_ok in J. subst r. specialize (F0 db u G).
    destruct (f db u) as [[[[k q] t] ds]|]; [|exact I].
    destruct F0 as [H G1]. apply finish_ok; [exact G1|].
    intros n xs. rewrite Str_app_assoc. follow (fw w). exact (H n (w::xs)).
  - apply finish_ok; [exact G|]. intros n xs. rewrite N.add_0_r. constructor.
Qed.

Definition again (f:table->bits->result) db r : result :=
  match enter f db r with
  | Some ((k,D,0::t),ds) =>
    match f ds t with
    | Some ((j,p,u),us) => Some (((N.succ k+j)%N,p,u),us)
    | None => None
    end
  | v => v
  end.
Lemma again_ok f : sound f -> sound (again f).
Proof.
  intros F0 db r G. pose proof (enter_ok f F0 db r G) as H.
  unfold again. destruct (enter f db r) as [[[[k q] t] ds]|]; [|exact I].
  destruct q; try exact H. destruct t as [|[] t]; try exact H.
  destruct H as [H G1]. specialize (F0 ds t G1).
  destruct (f ds t) as [[[[j p] u] us]|]; [|exact I].
  destruct F0 as [H1 G2]. split; [|exact G2].
  intros n xs. follow (H n xs). follow emit.
  replace (n+(N.succ k+j))%N with (N.succ (n+k)+j)%N by lia.
  apply H1.
Qed.

Fixpoint solve fuel db r : result :=
  match fuel with
  | O => None
  | S t =>
    match lookup db r with
    | Some a => Some (a,db)
    | None =>
      match again (solve t) db r with
      | None => None
      | Some (a,ds) => Some (a,(r,a)::ds)
      end
    end
  end.
Lemma solve_ok fuel : sound (solve fuel).
Proof.
  induction fuel; intros db r G; [exact I|].
  cbn [solve]. destruct (lookup db r) as [a|] eqn:H.
  - split; [exact (lookup_ok _ _ _ G H)|exact G].
  - pose proof (again_ok _ IHfuel db r G) as K.
    destruct (again _ db r) as [[v ds]|]; [|exact I].
    destruct K as [J L]. split; [exact J|now constructor].
Qed.

(* Outside the short suffix use a raw zipper, unfolding only the last
   stacked tile on an unexpected return. *)
Inductive state := st (db:table) (n:N) (xs:list tile) (h:frame).
Definition safe c :=
  let 'st db n xs h := c in good db ->
  match h with
  | run d q l r => done (loc (pref n xs) d q l r)
  | stop => True
  end.
Definition single db n xs d q l r := st db n xs (move d q l r).
Lemma single_ok db n xs d q l r : (d=L -> l<>[]) ->
  safe (single db n xs d q l r) -> safe (st db n xs (run d q l r)).
Proof.
  intros P J G. specialize (J G).
  pose proof (move_ok (pref n xs) d q l r P) as K.
  unfold single in J. cbn [safe] in J.
  destruct (move d q l r); [eapply halts_at_trans_evstep; eassumption|exact K].
Qed.

Definition peel db n xs q r :=
  match xs with
  | [] =>
    match n with
    | N0 => st db n [] (run L q [] r)
    | _ => st db (N.pred n) [] (run L q V r)
    end
  | many N0::ys => st db n ys (run L q [] r)
  | many k::ys => st db n (many (N.pred k)::ys) (run L q V r)
  | w::ys => st db n ys (run L q (after w) r)
  end.
Lemma power n : n<>0%N -> V^^(N.to_nat n) = V ++ V^^(N.to_nat (N.pred n)).
Proof.
  intro H. rewrite <- (N.succ_pred n H) at 1.
  rewrite N2Nat.inj_succ. reflexivity.
Qed.
Lemma peel_ok db n xs q r :
  safe (peel db n xs q r) -> safe (st db n xs (run L q [] r)).
Proof.
  destruct xs as [|[ | | |k] xs]; try trivial.
  - destruct n; [trivial|]. cbn [safe loc pref]. rewrite power,Str_app_assoc; [trivial|discriminate].
  - destruct k; [trivial|]. cbn [safe loc pref after].
    rewrite power,Str_app_assoc; [trivial|discriminate].
Qed.

Definition back db n xs q r :=
  match q,r,xs with
  | D,0::s,_ => st db (N.succ n) xs (run R E [] s)
  | A,1::0::0::0::s,[] => st db 1 [many n;bb] (run R E [] s)
  | _,_,_ => peel db n xs q r
  end.
Lemma back_ok db n xs q r :
  safe (back db n xs q r) -> safe (st db n xs (run L q [] r)).
Proof.
  destruct q; try apply peel_ok.
  - destruct r as [|[] [|[] [|[] [|[] r]]]]; try apply peel_ok.
    destruct xs; [|apply peel_ok].
    intros H G. eapply halts_at_trans_evstep; [apply special|apply H,G].
  - destruct r as [|[] r]; try apply peel_ok.
    intros H G. eapply halts_at_trans_evstep; [apply emit|apply H,G].
Qed.

Fixpoint short (fuel:nat) (r:bits) :=
  match fuel,r with
  | S f,_::s => short f s
  | S _,[] => true
  | O,_ => false
  end.
Definition unpacked db n xs r :=
  match parse r with
  | Some (w,s) => st db n (w::xs) (run R E [] s)
  | None => single db n xs R E [] r
  end.
Lemma unpacked_ok db n xs r :
  safe (unpacked db n xs r) -> safe (st db n xs (run R E [] r)).
Proof.
  unfold unpacked. destruct (parse r) as [[w s]|] eqn:H; [|apply single_ok;congruence].
  apply parse_ok in H. subst r. intros J G. cbn [safe loc]. rewrite Str_app_assoc.
  eapply halts_at_trans_evstep; [apply (fw w)|apply J,G].
Qed.
Definition forward db n xs r :=
  match (if short 300 r then solve 2048 db r else None) with
  | Some ((k,q,s),ds) => st ds (n+k) xs (run L q [] s)
  | None => unpacked db n xs r
  end.
Lemma forward_ok db n xs r :
  safe (forward db n xs r) -> safe (st db n xs (run R E [] r)).
Proof.
  unfold forward. destruct short; [|apply unpacked_ok].
  destruct (solve 2048 db r) as [[[[k q] s] ds]|] eqn:H; [|apply unpacked_ok].
  intros J G. pose proof (solve_ok 2048 db r G) as K. rewrite H in K.
  destruct K as [T G1]. eapply halts_at_trans_evstep; [apply T|apply J,G1].
Qed.

Definition tick c :=
  match c with
  | st db n xs (run L q [] r) => back db n xs q r
  | st db n xs (run R E [] r) => forward db n xs r
  | st db n xs (run d q l r) => single db n xs d q l r
  | _ => c
  end.
Lemma tick_ok c : safe (tick c) -> safe c.
Proof.
  destruct c as [db n xs [d q l r|]]; [|trivial].
  destruct d,q,l; try apply back_ok; try apply forward_ok; apply single_ok; congruence.
Qed.
Definition start := st [] 1 [] (run R E [] []).
Definition check t :=
  match N.iter t tick start with st _ _ _ stop => true | _ => false end.
Lemma check_ok t : check t = true -> done c0.
Proof.
  assert (P:forall k c, safe (N.iter k tick c) -> safe c).
  { induction k using N.peano_ind; intros c H; [exact H|].
    rewrite N.iter_succ in H. apply IHk,tick_ok,H. }
  unfold check. specialize (P t start).
  destruct N.iter as [db n xs [|]]; [discriminate|].
  intros _. eapply halts_at_trans_evstep; [exact initial|].
  apply P; constructor.
Qed.

Theorem halt_F1 : halts_at_trans tm c0 (F,1).
Proof. apply (check_ok 40000000%N). native_check_eq. Qed.
Theorem halt : halts tm c0.
Proof.
  destruct halt_F1 as [t H]. inversion H; subst.
  exists t. eexists. split; eassumption.
Qed.
End TM23.
Print Assumptions TM23.halt_F1.
Print Assumptions TM23.halt.
