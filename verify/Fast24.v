From BusyCoq Require Import Individual62 Helper.
From Coq Require Import String List NArith PeanoNat Lia.
Open Scope sym.
Module TM24.
Definition tm := Eval compute in (TM_from_str "1RB1LF_0RC0RB_0LD1RA_1LE1LB_0LA1LC_---0LB").
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Local Notation W := [1;0;1;0].
Local Notation V := [0;0;1;1].
Lemma fw n l r : l {{C}}> W^^n *> r -->* V^^n *> l {{C}}> r.
Proof. es. Qed.
Lemma bw n l r : V^^n *> l {{F}}> 1 >> r -->* l {{F}}> 1 >> W^^n *> r.
Proof.
  gen r. induction n; intro r; [constructor|].
  cbn [lpow]. rewrite !Str_app_assoc.
  mid (V^^n *> l {{F}}> 1 >> W *> r); [es|].
  rewrite <- (lpow_shift' _ n W). apply IHn.
Qed.

(* A block length is a nonnegative linear expression in three parameters.
   Pop refuses to consume an unknown block, but scans can transfer it. *)
Record size := sz { k:N; x:N; y:N; z:N }.
Definition num n := sz n 0 0 0.
Definition add a b := sz (k a+k b) (x a+x b) (y a+y b) (z a+z b).
Definition pred a := sz (N.pred (k a)) (x a) (y a) (z a).
Definition env := (nat*nat*nat)%type.
Definition val (e:env) a :=
  let '(i,j,h) := e in (N.to_nat (k a) + N.to_nat (x a)*i +
    N.to_nat (y a)*j + N.to_nat (z a)*h)%nat.
Lemma val_add e a b : val e (add a b) = (val e a + val e b)%nat.
Proof. destruct e as [[i j] h]. unfold val,add. cbn [k x y z].
  rewrite !N2Nat.inj_add, !Nat.mul_add_distr_r. lia.
Qed.
Lemma val_pred e a : k a <> 0%N -> val e a = S (val e (pred a)).
Proof. destruct e as [[i j] h]. unfold val,pred; cbn [k x y z]. lia. Qed.
Inductive stack := nils | bit (b:Sym) (s:stack) | blk (a:size) (s:stack).
Definition size_eq (a b:size) : {a=b}+{a<>b}.
Proof. decide equality; apply N.eq_dec. Defined.
Definition eqs (a b:stack) : {a=b}+{a<>b}.
Proof. decide equality; [decide equality|apply size_eq]. Defined.
Definition bits w t := fold_right bit t w.
Definition push a t :=
  match a with
  | sz N0 N0 N0 N0 => t
  | _ => match t with blk b u => blk (add a b) u | _ => blk a t end
  end.
Definition pop w t : option (Sym*stack) :=
  match t with
  | nils => Some (0,nils)
  | bit b u => Some (b,u)
  | blk a u => match k a with
      | N0 => None
      | _ => Some (hd 0 w,bits (tl w) (push (pred a) u))
      end
  end.
Fixpoint eat (w:list Sym) t : option stack :=
  match w with
  | [] => Some t
  | b::w => match pop W t with
      | Some (c,u) => match b,c with 0,0 | 1,1 => eat w u | _,_ => None end
      | None => None end
  end.
Section Sem.
Variable e:env.
Fixpoint view w base t : side :=
  match t with
  | nils => base
  | bit b u => b >> view w base u
  | blk a u => w^^(val e a) *> view w base u
  end.
Local Notation rr := (view W 0inf).
Lemma bits_ok w p u t : view w p (bits u t) = u *> view w p t.
Proof. induction u; simpl; congruence. Qed.
Lemma push_ok w p a t : view w p (push a t) = w^^(val e a) *> view w p t.
Proof.
  assert (K:forall a,view w p (match t with blk b u => blk (add a b) u | _ => blk a t end)
           = w^^(val e a) *> view w p t).
  { intros b. destruct t; try reflexivity. cbn [view]. rewrite val_add,lpow_add,Str_app_assoc. reflexivity. }
  destruct a as [ [|k0] [|x0] [|y0] [|z0] ]; try apply K. destruct e as [[i j] h]. reflexivity.
Qed.
Lemma pop_ok w t b u : w <> [] -> pop w t = Some (b,u) ->
  view w 0inf t = b >> view w 0inf u.
Proof.
  intro P. destruct t; cbn [pop]; try (intro E; inverts E; reflexivity).
  - intro E; inverts E. apply const_unfold.
  - destruct (k a) eqn:K; [discriminate|]. intro E; injection E as U B0. subst b u.
    destruct w; [contradiction|]. cbn [view hd tl].
    rewrite bits_ok.
    change ((s::w)^^(val e a) *> view (s::w) 0inf t =
      s >> w *> view (s::w) 0inf (push (pred a) t)).
    rewrite push_ok,(val_pred e a ltac:(congruence)). cbn [lpow]. rewrite Str_app_assoc. reflexivity.
Qed.
Lemma eat_ok w t u : eat w t = Some u -> rr t = w *> rr u.
Proof.
  gen t. induction w as [|[] w IH]; intros t; [intro E;inverts E;reflexivity| |];
    cbn [eat]; destruct (pop W t) as [[[] s]|] eqn:P; try discriminate;
    intro E; rewrite (pop_ok W _ _ _ ltac:(discriminate) P),(IH _ E); reflexivity.
Qed.
End Sem.

Definition db := list (stack*Q*stack).
Inductive state := go (q:Q) (l r:stack) (d:db).
Definition conf (root:bool) (e:env) p c :=
  match c with go q l r _ =>
    view e V (if root then 0inf else p) l {{q}}> view e W 0inf r end.
Definition table c := match c with go _ _ _ d => d end.
Definition entry e (v:stack*Q*stack) :=
  let '(t,q,r):=v in forall p, p {{C}}> view e W 0inf t -->* p {{q}}> view e W 0inf r.
Definition valid e d := Forall (entry e) d.
Definition ok e root c u :=
  valid e (table c) -> valid e (table u) /\ forall p, conf root e p c -->* conf root e p u.
Definition action := (stack->db->state)%type.
Definition correct e (sub:action) := forall r d, ok e false (go C nils r d) (sub r d).

Definition raw root q l r d :=
  let c := go q l r d in
  match pop W r with
  | Some (b,v) =>
    match tm (q,b) with
    | Some (a,R,p) => go p (bit a l) v d
    | Some (a,L,p) =>
      if match l with nils => root | _ => true end then
        match pop V l with
        | Some (m,u) => go p u (bit m (bit a v)) d
        | None => c
        end
      else c
    | None => c
    end
  | None => c
  end.

Section Raw.
Variable e:env.
Lemma same root s : ok e root s s.
Proof. intro H. split; [exact H|constructor]. Qed.
Lemma left_pop root p l m u :
  match l with nils => root | _ => true end = true ->
  pop V l = Some (m,u) ->
  view e V (if root then 0inf else p) l = m >> view e V (if root then 0inf else p) u.
Proof.
  destruct root; [intros _; apply pop_ok; discriminate|].
  destruct l; [discriminate|intro;intro E;inverts E;reflexivity|].
  cbn [pop]. destruct (k a) eqn:H; [discriminate|].
  intros _ E; injection E as A0 B0; subst m u.
  change (V^^(val e a) *> view e V p l = 0 >> 0 >> 1 >> 1 >> view e V p (push (pred a) l)).
  rewrite push_ok,(val_pred e a ltac:(congruence)). cbn [lpow]. rewrite Str_app_assoc. reflexivity.
Qed.
Lemma raw_ok root q l r d : ok e root (go q l r d) (raw root q l r d).
Proof.
  unfold raw. destruct (pop W r) as [[b v]|] eqn:E; [|apply same].
  pose proof (pop_ok e W _ _ _ ltac:(discriminate) E) as R0.
  destruct (tm (q,b)) as [[[a []] q']|] eqn:T; [| |apply same].
  - destruct (match l with nils => root | _ => true end) eqn:J; [|apply same].
    destruct (pop V l) as [[m u]|] eqn:P; [|apply same].
    intro H. split; [exact H|]. intro p. cbn [conf]. rewrite R0,(left_pop root p l _ _ J P).
    apply evstep_one. exact (step_left (l:=m >> view e V (if root then 0inf else p) u)
        (r:=view e W 0inf v) T).
  - intro H. split; [exact H|]. intro p. cbn [conf]. rewrite R0.
    apply evstep_one. exact (step_right (l:=view e V (if root then 0inf else p) l)
        (r:=view e W 0inf v) T).
Qed.
End Raw.

Fixpoint lookup t (d:db) : option (Q*stack) :=
  match d with
  | [] => None
  | (s,q,r)::d => if eqs t s then Some (q,r) else lookup t d
  end.
Definition memo (sub:action) t d :=
  match lookup t d with
  | Some (q,r) => go q nils r d
  | None =>
    match sub t d with
    | go q nils r d' => go q nils r ((t,q,r)::d')
    | _ => go C nils t d
    end
  end.
Lemma memo_ok e sub : correct e sub -> correct e (memo sub).
Proof.
  intros K t d. unfold memo.
  assert (L:valid e d -> forall q r, lookup t d = Some (q,r) -> entry e (t,q,r)).
  { intro H. induction H as [|[[s q] r] d F0 _ IH]; [discriminate|].
    cbn [lookup]. destruct (eqs t s); [subst t; intros i u E; inverts E; exact F0|exact IH]. }
  destruct (lookup t d) as [[q r]|] eqn:E.
  - intro H. split; [exact H|apply (L H q r eq_refl)].
  - specialize (K t d). destruct (sub t d) as [q [| |] r d']; try apply same.
    intro H. destruct (K H) as [H' R0]. split; [constructor;assumption|exact R0].
Qed.

Definition branch (sub:action) l t d :=
  match memo sub t d with go q _ r d' => go q (bits [0;0;0;1;1] l) r d' end.
Definition scan (sub:action) root l r d :=
  match r with
  | blk a u => go C (push a l) u d
  | bit 1 (bit 0 (blk a u)) => go C (push a l) (bit 1 (bit 0 u)) d
  | bit 1 (bit 0 (bit 1 (bit 0 u))) => go C (push (num 1) l) u d
  | _ => match eat [1;0;1;1;0] r with
         | Some t => branch sub l t d
         | None => raw root C l r d end
  end.
Definition tick (sub:action) root c :=
  match c with go q l r d =>
    match q,l,r with
    | C,_,_ => scan sub root l r d
    | F,blk a u,bit 1 v => go F u (bit 1 (push a v)) d
    | _,_,_ => raw root q l r d
    end
  end.

Lemma branch_ok e sub root l r d t : correct e sub -> eat [1;0;1;1;0] r = Some t ->
  ok e root (go C l r d) (branch sub l t d).
Proof.
  intros K P. unfold branch.
  pose proof (memo_ok _ _ K t d) as J.
  assert (B0:match memo sub t d with go _ u _ _ => u = nils end).
  { unfold memo. destruct lookup as [[q s]|]; [reflexivity|]. destruct sub as [q [] s db']; reflexivity. }
  destruct memo as [q u s d']. subst u. intro H. destruct (J H) as [D0 R0].
  split; [exact D0|]. intro p. cbn [conf]. rewrite (eat_ok _ _ _ _ P),bits_ok.
  mid ([0;0;0;1;1] *> view e V (if root then 0inf else p) l {{C}}> view e W 0inf t).
  - es.
  - exact (R0 _).
Qed.
Lemma roll n r : 1 >> 0 >> W^^n *> r = W^^n *> 1 >> 0 >> r.
Proof. induction n; [reflexivity|]. cbn [lpow]. rewrite !Str_app_assoc. cbn. now rewrite IHn. Qed.
Lemma scan_ok e sub root l r d : correct e sub -> ok e root (go C l r d) (scan sub root l r d).
Proof.
  intro K.
  assert (B0:forall r,ok e root (go C l r d)
    (match eat [1;0;1;1;0] r with Some t=>branch sub l t d | None=>raw root C l r d end)).
  { intro u. destruct eat eqn:P; [eapply branch_ok;eassumption|apply raw_ok]. }
  destruct r as [|[] [|[] [|[] [|[] t|]|]|]|]; try apply B0; intro H; split; try exact H; intro p;
    cbn [scan conf view]; rewrite push_ok; try rewrite roll; try apply fw.
  destruct e as [[i j] h]. apply (fw 1).
Qed.
Lemma tick_ok e sub root c : correct e sub -> ok e root c (tick sub root c).
Proof.
  intro K. destruct c as [q l r d]. destruct q; try apply raw_ok; [apply scan_ok,K|].
  destruct l as [| |a u],r as [|[] v|]; try apply raw_ok.
  intro H. split; [exact H|]. intro p. cbn [conf tick view]. rewrite push_ok. apply bw.
Qed.
Fixpoint repeat2 (stop:state->bool) (next:state->state) n c :=
  if stop c then c else match n with
  | O => next c
  | S j => repeat2 stop next j (repeat2 stop next j c)
  end.
Lemma repeat_ok e stop root next n :
  (forall c, ok e root c (next c)) -> forall c, ok e root c (repeat2 stop next n c).
Proof.
  intro K. induction n; intros c; cbn [repeat2]; destruct (stop c); try apply same; try apply K.
  intro H. destruct (IHn c H) as [H' R0]. destruct (IHn _ H') as [H'' R1].
  split; [exact H''|]. intro p. eapply evstep_trans; [apply R0|apply R1].
Qed.
Definition border c :=
  match c with
  | go q nils r _ =>
    match pop W r with
    | Some (b,_) => match tm (q,b) with Some (_,R,_) => false | _ => true end
    | None => true
    end
  | _ => false
  end.
Fixpoint local depth : action :=
  match depth with
  | O => fun t d => go C nils t d
  | S i => fun t d => repeat2 border (tick (local i) false) 24 (go C nils t d)
  end.
Lemma local_ok e depth : correct e (local depth).
Proof.
  induction depth; intros t d; [apply same|].
  cbn [local]. apply repeat_ok. intro c. apply tick_ok,IHdepth.
Qed.
Definition run depth stop n r :=
  repeat2 stop (tick (local depth) true) n (go A nils r []).
Definition start e r := 0inf {{A}}> view e W 0inf r.
Lemma run_ok e depth stop n r :
  start e r -->* conf true e 0inf (run depth stop n r).
Proof.
  pose proof (repeat_ok e stop true (tick (local depth) true) n
    (fun c=>tick_ok e _ true c (local_ok e depth)) (go A nils r []) (Forall_nil _)) as J.
  exact (proj2 J 0inf).
Qed.

(* Canonicalize the right stack in powers of 10 at checkpoints. *)
Local Notation T := [1;0].
Fixpoint norm s :=
  match s with
  | nils => nils
  | bit 1 (bit 0 u) => push (num 1) (norm u)
  | bit b u => bit b (norm u)
  | blk a u => push (add a a) (norm u)
  end.
Lemma double n r : T^^(n+n) *> r = W^^n *> r.
Proof.
  induction n; [reflexivity|]. rewrite Nat.add_succ_r. cbn [lpow Nat.add].
  rewrite !Str_app_assoc, IHn. reflexivity.
Qed.
Lemma norm_ok e t : view e T 0inf (norm t) = view e W 0inf t.
Proof.
  revert t. fix IH 1. intros [|[] t|a t]; [reflexivity| | |].
  - cbn [norm view]. rewrite IH. reflexivity.
  - pose proof (IH t) as J. destruct t as [|[] t|a t]; cbn [norm view]; try rewrite push_ok.
    + reflexivity.
    + rewrite IH. clear IH. destruct e as [[i j] h]. reflexivity.
    + f_equal. apply J.
    + rewrite val_add,double,IH. reflexivity.
  - cbn [norm view]. rewrite push_ok,val_add,double,IH. reflexivity.
Qed.
Definition check s c :=
  match c with go A nils r _ => if eqs (norm r) (norm s) then true else false | _ => false end.
Definition verify depth n r s := check s (run depth (check s) n r).
Lemma checked depth n r s :
  verify depth n r s = true -> forall e, start e r -->* start e s.
Proof.
  unfold verify. intros P e. pose proof (run_ok e depth (check s) n r) as J.
  destruct run as [[] [] t d]; try discriminate.
  cbn [check] in P. destruct eqs as [E|]; [|discriminate].
  change (start e r -->* start e t) in J.
  unfold start in *. rewrite <- (norm_ok e t),E,norm_ok in J. exact J.
Qed.

Definition prefix a s := bits [0;0;1;0;1;1;0] (blk a s).
Definition tail24 c h :=
  bits [1;0;1;1;0] (blk c (bits [1;1;0;1;1;0] (blk (num h) (bits [1;1;0] nils)))).
Definition t3 a b c := prefix a (bits [1;0;1;1;0] (blk b (tail24 c 10))).
Definition t2 a c := prefix a (tail24 c 7).
Definition i n := sz n 1 0 0.
Definition j n := sz n 0 1 0.
Definition h n := sz n 0 0 1.
Definition zero : env := (O,O,O).
Definition s3 a b c := t3 (num a) (num b) (num c).
Definition s2 a c := t2 (num a) (num c).
Definition p3 a b c := start zero (s3 a b c).
Definition p2 a c := start zero (s2 a c).
Definition env3 a b c := (N.to_nat a,N.to_nat b,N.to_nat c).

Lemma env3_ok a b c d f g :
  start (env3 a b c) (t3 (i d) (j f) (h g)) = p3 (d+a) (f+b) (g+c).
Proof.
  unfold p3,start,s3,t3,prefix,tail24,bits,env3,zero,val,num,i,j,h.
  cbn [fold_right view val k x y z].
  rewrite !N2Nat.inj_add. cbn. change (Pos.to_nat 1) with 1%nat.
  rewrite !Nat.mul_1_l,!Nat.add_0_r. reflexivity.
Qed.
Lemma env2_ok a c d g :
  start (env3 a 0 c) (t2 (i d) (h g)) = p2 (d+a) (g+c).
Proof.
  unfold p2,start,s2,t2,prefix,tail24,bits,env3,zero,val,num,i,h.
  cbn [fold_right view val k x y z].
  rewrite !N2Nat.inj_add. cbn. change (Pos.to_nat 1) with 1%nat.
  rewrite !Nat.mul_1_l,!Nat.add_0_r. reflexivity.
Qed.

Lemma once3 a b c : p3 (13+a) (13+b) (10+c) -->* p3 (10+a) (10+b) (24+c).
Proof. rewrite <- !env3_ok. apply (checked 10 14). vm_compute. reflexivity. Qed.
Lemma once2 a c : p2 (13+a) (10+c) -->* p2 (10+a) (17+c).
Proof. rewrite <- !env2_ok. apply (checked 10 14). vm_compute. reflexivity. Qed.

Definition final c :=
  match c with go F _ (bit 0 _) _ => true | _ => false end.
Definition finish r := final (run 0 final 18 r).
Lemma finish_ok r : finish r = true -> halts_at_trans tm (start zero r) (F,0).
Proof.
  unfold finish. intro H. eapply halts_at_trans_evstep; [apply (run_ok zero 0 final 18)|].
  destruct run as [[] l [|[] u|] d]; try discriminate.
  exists O. econstructor; [constructor|reflexivity].
Qed.

Lemma jump3 n a b c :
  p3 (10+(3*n+a)) (10+(3*n+b)) (10+c) -->* p3 (10+a) (10+b) (10+(14*n+c)).
Proof.
  gen c. induction n using N.peano_ind; intro c.
  - constructor.
  - replace (10+(3*N.succ n+a))%N with (13+(3*n+a))%N by lia.
    replace (10+(3*N.succ n+b))%N with (13+(3*n+b))%N by lia.
    follow once3.
    replace (24+c)%N with (10+(14+c))%N by lia.
    replace (14*N.succ n+c)%N with (14*n+(14+c))%N by lia.
    apply IHn.
Qed.
Lemma jump2 n a c :
  p2 (10+(3*n+a)) (10+c) -->* p2 (10+a) (10+(7*n+c)).
Proof.
  gen c. induction n using N.peano_ind; intro c.
  - constructor.
  - replace (10+(3*N.succ n+a))%N with (13+(3*n+a))%N by lia.
    follow once2.
    replace (17+c)%N with (10+(7+c))%N by lia.
    replace (7*N.succ n+c)%N with (7*n+(7+c))%N by lia.
    apply IHn.
Qed.

Lemma rest : halts_at_trans tm (p3 243834198 15632746 21855) (F,0).
Proof.
  eapply halts_at_trans_evstep with (c2:=p3 228201462 10 72974623).
  { exact (jump3 5210912 228201452 0 21845). }
  eapply halts_at_trans_evstep with (c2:=p2 228201450 72974682).
  { apply (checked 10 14). vm_compute. reflexivity. }
  eapply halts_at_trans_evstep with (c2:=p2 12 605444704).
  { exact (jump2 76067146 2 72974672). }
  apply finish_ok. vm_compute. reflexivity.
Qed.
Lemma sound : verify 96 25 nils (s3 243834198 15632746 21855) = true -> halts_at_trans tm c0 (F,0).
Proof.
  intro H. eapply halts_at_trans_evstep; [|exact rest].
  exact (checked 96 25 nils (s3 243834198 15632746 21855) H zero).
Qed.
Lemma forget c : halts_at_trans tm c (F,0) -> halts tm c.
Proof. intros [n H]. inverts H. exists n. eexists; split; eassumption. Qed.
Theorem halt_at : halts_at_trans tm c0 (F,0).
Proof. apply sound. native_check_eq. Qed.
Theorem halt : halts tm c0.
Proof. apply forget,halt_at. Qed.
End TM24.
Print Assumptions TM24.halt_at.
Print Assumptions TM24.halt.
