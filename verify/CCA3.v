From BusyCoq Require Import Individual62 Longitudinal ES_v3 LongitudinalHalt.
From Coq Require Import Bool List String ZArith Lia btauto.Btauto.
From Coq Require Uint63.

Module XorTree.
Fixpoint tree (n:nat) : Type :=
match n with O => bool | S n => (tree n * tree n)%type end.

Fixpoint add n : tree n -> tree n -> tree n :=
match n with
| O => xorb
| S n => fun x y => (add n (fst x) (fst y), add n (snd x) (snd y))
end.

Fixpoint zeta n : tree n -> tree n :=
match n with
| O => fun x => x
| S n => fun x => let a := zeta n (fst x) in
                  let b := zeta n (snd x) in (add n a b,b)
end.

Fixpoint bits n : tree n -> list bool :=
match n with
| O => fun x => [x]
| S n => fun x => bits n (fst x) ++ bits n (snd x)
end.

Lemma add_assoc n (a b c:tree n):
  add n (add n a b) c = add n a (add n b c).
Proof.
  induction n; cbn [tree] in *.
  - cbn [add]. btauto.
  - destruct a,b,c; cbn [add]; f_equal; apply IHn.
Qed.

Lemma add_swap n (a b c d:tree n):
  add n (add n a b) (add n c d) = add n (add n a c) (add n b d).
Proof.
  induction n; cbn [tree] in *.
  - cbn [add]. btauto.
  - destruct a,b,c,d; cbn [add]; f_equal; apply IHn.
Qed.

Lemma add_cancel n (a b:tree n): add n (add n a b) b = a.
Proof.
  induction n; cbn [tree] in *.
  - cbn [add]. btauto.
  - destruct a,b; cbn [add]; f_equal; apply IHn.
Qed.

Lemma zeta_add n (a b:tree n):
  zeta n (add n a b) = add n (zeta n a) (zeta n b).
Proof.
  induction n; cbn [tree] in *.
  - reflexivity.
  - destruct a,b; cbn [add zeta fst snd].
    rewrite !IHn,add_swap. reflexivity.
Qed.

Lemma zeta_involutive n (a:tree n): zeta n (zeta n a) = a.
Proof.
  induction n; cbn [tree] in *.
  - reflexivity.
  - destruct a; cbn [zeta fst snd].
    rewrite zeta_add,!IHn,add_cancel. reflexivity.
Qed.

Lemma add_cancel_six n (a b c d:tree n):
  add n (add n (add n (add n (add n a b) c) d) c) b = add n a d.
Proof.
  induction n; cbn [tree] in *.
  - cbn [add]. btauto.
  - destruct a,b,c,d; cbn [add]; f_equal; apply IHn.
Qed.
End XorTree.

Module PackedTree.
Import XorTree.
Import PrimInt63.
Local Open Scope uint63_scope.
Local Notation int := Uint63.int.
Local Notation bit := Uint63.bit.
Local Infix "lxor" := Uint63.lxor (at level 40, left associativity).

(* Thirty-two bits fit in a Coq native integer, with power-of-two leaves. *)
Fixpoint read n (i x:int) : XorTree.tree n :=
match n with
| O => bit x i
| S n => (read n i x, read n (Uint63.add i (Uint63.of_Z (Z.of_nat (Nat.pow 2 n)))) x)
end.

Lemma read_xor n i x y:
  read n i (x lxor y) = XorTree.add n (read n i x) (read n i y).
Proof.
  gen i. induction n; cbn [read XorTree.add fst snd]; intros.
  - apply Uint63.lxor_spec.
  - rewrite !IHn. reflexivity.
Qed.

Definition word := Eval compute in (fun x => read 5 0 x).
End PackedTree.

Module PackedEncode.
Import PrimInt63.
Local Open Scope uint63_scope.
Fixpoint encode n : XorTree.tree n -> Uint63.int :=
match n with
| O => Uint63.b2i
| S n => fun x => Uint63.lor (encode n (fst x))
    (Uint63.lsl (encode n (snd x)) (Uint63.of_Z (Z.of_nat (Nat.pow 2 n))))
end.
Local Opaque Uint63.bit.
Lemma encode32_spec x: PackedTree.read 5 0 (encode 5 x) = x.
Proof.
  repeat match goal with x:XorTree.tree (S _) |- _ => destruct x end.
  cbn [encode PackedTree.read fst snd].
  let rec split_pairs :=
    match goal with |- (_,_) = (_,_) => apply f_equal2; split_pairs | _ => idtac end
  in split_pairs.
  all: abstract (
    repeat match goal with
    | |- context [Uint63.bit (Uint63.lor ?a ?b) ?i] => rewrite (Uint63.lor_spec a b i)
    | |- context [Uint63.bit (Uint63.lsl ?a ?j) ?i] => rewrite (Uint63.bit_lsl a j i)
    | |- context [Uint63.bit (Uint63.b2i ?b) ?i] => rewrite (Uint63.bit_b2i b i)
    end;
    cbv beta iota zeta delta - [orb andb]; btauto).
Qed.
End PackedEncode.

(* Normalized digits: true = 0011, false = 1111. *)
Module TM1.
Definition tm := Eval compute in (TM_from_str "1RB0RF_1LC1RA_1RA0LD_1RE0LB_0RC---_1RB1RD").
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Definition hR (b:bool) := if b then (F,<[1;1;0]) else (C,<[1;1;0]).
Definition hL := (B,[0;0;1]).
Definition h b := [(hR b,hL)].
Definition w (b:bool) := if b then [0;0;1;1] else [1;1;1;1].

Definition left n := 0inf <* <[1;1]^^n.
Lemma init: c0 -->* left 0 {{{(hR false,R)}}} 0inf.
Proof. unfold left,hR. esx. Qed.

Lemma emit n r:
  left n {{{(hL,L)}}} r -->* left (1+n) {{{(hR false,R)}}} r.
Proof. unfold left,hL,hR. es. Qed.

Lemma cell a b:
  segRLs tm (h a) (h (xorb a b)) (w b) (w (xorb a b)).
Proof.
  destruct a,b; apply BoundedConfig.segRLs_c_spec with (T:=100); reflexivity.
Qed.

Definition hs := flat_map h.
Definition ws := flat_map w.

Fixpoint sweep a bs :=
match bs with
| [] => (a,[])
| b::bs => let (c,bs') := sweep (xorb a b) bs in
           (c,xorb a b::bs')
end.

Lemma sweep_spec a bs c bs':
  sweep a bs = (c,bs') -> segRLs tm (h a) (h c) (ws bs) (ws bs').
Proof.
  gen a c bs'. induction bs; cbn [sweep]; intros.
  - inverts H. apply segRLs_nil.
  - destruct (sweep (xorb a0 a) bs) as [d ds] eqn:E.
    inverts H. cbn [ws flat_map].
    eapply segRLs_concat; [apply cell|eapply IHbs; eauto].
Qed.

Import XorTree.

(* A square of 2^n calls crossing 2^n cells, in O(n*2^n) operations. *)
Lemma square n (a b:tree n):
  segRLs tm (hs (bits n a)) (hs (bits n (add n a (zeta n b))))
    (ws (bits n b)) (ws (bits n (add n b (zeta n a)))).
Proof.
  gen a b. induction n; intros.
  - destruct a,b; apply cell.
  - destruct a as [a0 a1], b as [b0 b1].
    pose proof (segRLs_trans
      (segRLs_concat (IHn a0 b0) (IHn (add n a0 (zeta n b0)) b1))
      (segRLs_concat (IHn a1 (add n b0 (zeta n a0)))
        (IHn (add n a1 (zeta n (add n b0 (zeta n a0))))
          (add n b1 (zeta n (add n a0 (zeta n b0))))))) as H.
    rewrite !zeta_add,!zeta_involutive in H.
    cbn [bits add zeta fst snd].
    unfold hs,ws in *; rewrite !flat_map_app.
    (* Only XOR cancellation remains; no simulated rows are expanded. *)
    rewrite <- !add_assoc.
    rewrite <- !add_assoc in H.
    rewrite !add_cancel_six in H.
    exact H.
Qed.

(* A failed/budget-exhausted return check is not evidence of halting. *)
Fixpoint halt_rec T (q:Q) (l:list Sym) (r:side) :=
match T with
| O => false
| S T =>
  match r with m>>r =>
    match tm (q,m) with
    | None => true
    | Some (m,R,q) => halt_rec T q (m::l) r
    | Some (m,L,q) =>
      match l with
      | [] => false
      | m'::l => halt_rec T q l (m'>>m>>r)
      end
    end
  end
end.

Lemma halt_rec_spec T q l r:
  halt_rec T q l r = true -> forall l0, halts tm (l0 <* l {{q}}> r).
Proof.
  gen q l r. induction T; cbn [halt_rec]; intros; [congruence|].
  destruct r as [m r]. destruct (tm (q,m)) as [[[m0 []] q0]|] eqn:E.
  - destruct l as [|m' l]; [congruence|].
    eapply halts_step; [|econstructor; apply E].
    cbn. eapply IHT in H. apply H.
  - eapply halts_step; [|econstructor; apply E].
    cbn. eapply IHT in H. apply H.
  - eapply halted_halts,E.
Qed.

Lemma calls_halt k n r:
  sideRLs_halt tm (h false^^k) r -> halts tm (left n {{{(hR false,R)}}} r).
Proof.
  gen n r. induction k; cbn [lpow h app]; intros.
  - inverts H.
  - inversion H as [HR HL hs rr HA|HR HL hs rr rr' HA HB]; subst; clear H.
    + apply HA.
    + eapply halts_evstep; [eapply IHk,HB|].
      eapply evstep_trans; [|apply emit]. eapply progress_evstep,HA.
Qed.

Lemma start_halt k:
  sideRLs_halt tm (h false^^k) 0inf -> halts tm c0.
Proof. intros H. eapply halts_evstep; [eapply calls_halt,H|apply init]. Qed.

Import PrimInt63 PackedEncode.

Fixpoint take n (bs:list bool) : option (XorTree.tree n * list bool) :=
match n with
| O => match bs with [] => None | b::bs => Some (b,bs) end
| S n =>
  match take n bs with
  | None => None
  | Some (a,bs) => match take n bs with
                   | None => None | Some (b,bs) => Some ((a,b),bs) end
  end
end.

Lemma take_spec n bs x rest:
  take n bs = Some (x,rest) -> bs = XorTree.bits n x ++ rest.
Proof.
  gen bs x rest. induction n; cbn [take]; intros.
  - destruct bs; inverts H. reflexivity.
  - destruct (take n bs) as [[a bs0]|] eqn:E0; [|congruence].
    destruct (take n bs0) as [[b bs1]|] eqn:E1; [|congruence].
    inverts H. apply IHn in E0. apply IHn in E1.
    rewrite E0,E1. cbn [XorTree.bits]. rewrite app_assoc. reflexivity.
Qed.

Import PackedTree XorTree.

Local Notation int := Uint63.int.
Local Infix "lxor" := Uint63.lxor (at level 40, left associativity).
Definition stream (x:int) := bits 5 (word x).
Definition digits (x:int) := bits 5 (zeta 5 (word x)).
Definition pack32 := Eval compute in (fun x => encode 5 (zeta 5 x)).
Lemma digits_pack x : digits (pack32 x) = bits 5 x.
Proof.
  change (bits 5 (zeta 5 (read 5 0 (encode 5 (zeta 5 x)))) = bits 5 x).
  rewrite encode32_spec,zeta_involutive. reflexivity.
Qed.

Lemma add_comm n (x y:XorTree.tree n) : add n x y = add n y x.
Proof.
  induction n; cbn [add]; [apply xorb_comm|]. rewrite (IHn (fst x)),(IHn (snd x)). reflexivity.
Qed.

Lemma leaf a b :
  segRLs tm (hs (stream a)) (hs (stream (a lxor b)))
    (ws (digits b)) (ws (digits (a lxor b))).
Proof.
  change (segRLs tm (hs (bits 5 (read 5 0 a))) (hs (bits 5 (read 5 0 (a lxor b))))
    (ws (bits 5 (zeta 5 (read 5 0 b)))) (ws (bits 5 (zeta 5 (read 5 0 (a lxor b)))))).
  pose proof (square 5 (read 5 0 a) (zeta 5 (read 5 0 b))) as H.
  rewrite zeta_involutive in H. rewrite !read_xor,zeta_add.
  rewrite (add_comm _ (zeta _ _)) in H. exact H.
Qed.

Fixpoint mix (x y:list int) :=
  match x,y with a::x,b::y => (a lxor b)::mix x y | _,_ => [] end.
(* The FIFO of a block is its response to a run of zero inputs.
   Each element is a column of 32 signals packed in time order.
   Equal blocks compose as (x XOR y) ++ y.  Thus one arbitrary input
   a replaces the queue b::q by q ++ [a XOR b], emitting a XOR b. *)
Inductive Block : list int -> list bool -> Prop :=
| Single b : Block [b] (digits b)
| Pair x y u v : Block x u -> Block y v -> List.length x = List.length y ->
    Block (mix x y ++ y) (u++v).

Lemma mix_rot x y a b : List.length x = List.length y ->
  mix (x++[a]) (y++[b]) = mix x y ++ [a lxor b].
Proof.
  gen y. induction x; destruct y; simpl; intros; try congruence.
  rewrite IHx by lia. reflexivity.
Qed.
Lemma block_nonempty x u : Block x u -> x <> [].
Proof. induction 1; [congruence|]. intro E. apply app_eq_nil in E; tauto. Qed.

Lemma through a x xs bs : Block (x::xs) bs ->
  exists cs, Block (xs++[a lxor x]) cs /\
    segRLs tm (hs (stream a)) (hs (stream (a lxor x))) (ws bs) (ws cs).
Proof.
  intro H. remember (x::xs) as q. gen a x xs.
  induction H; intros.
  - inverts Heqq. eexists. split; [constructor|apply leaf].
  - destruct x as [|b x]; [exfalso; now apply (block_nonempty _ _ H)|].
    destruct y as [|c y]; [discriminate|]. cbn [mix app] in Heqq. inverts Heqq.
    destruct (IHBlock1 a _ _ eq_refl) as [u' [Hu Eu]].
    destruct (IHBlock2 (a lxor b) _ _ eq_refl) as [v' [Hv Ev]].
    assert (E : (a lxor b) lxor c = a lxor (b lxor c))
      by (apply Uint63.bit_ext; intro; rewrite !Uint63.lxor_spec; btauto).
    rewrite E in Ev.
    exists (u'++v'). split.
    + pose proof (Pair _ _ _ _ Hu Hv ltac:(rewrite !length_app; cbn in *; lia)) as K.
      rewrite mix_rot in K by (cbn in *; lia).
      replace ((a lxor b) lxor ((a lxor b) lxor c)) with c in K
        by (apply Uint63.bit_ext; intro; rewrite !Uint63.lxor_spec; btauto).
      rewrite E,<-app_assoc in K. rewrite <-app_assoc. exact K.
    + unfold ws; rewrite !flat_map_app. eapply segRLs_concat; eauto.
Qed.

Definition fifo := (list int*list int)%type.
Definition seqQ (q:fifo) := fst q ++ rev (snd q).
Definition tolist (q:fifo) := rev_append (rev_append (fst q) []) (rev_append (snd q) []).
Lemma tolist_spec q : tolist q = seqQ q.
Proof. unfold tolist, seqQ. rewrite !rev_append_rev,!app_nil_r,rev_involutive. reflexivity. Qed.
Definition queue_step (a:int) (q:fifo) :=
  let '(f,r) := match q with ([],r) => (rev_append r [],[]) | _ => q end in
  match f with
  | b::f => let c := a lxor b in (c,(f,c::r))
  | _ => (a,q)
  end.
Lemma queue_view a q x xs : seqQ q = x::xs ->
  queue_step a q = (a lxor x, snd (queue_step a q)) /\
  seqQ (snd (queue_step a q)) = xs ++ [a lxor x].
Proof.
  destruct q as [[|b f] r]; unfold seqQ; cbn [fst snd queue_step app]; intros.
  - rewrite rev_append_rev,app_nil_r,H. split; reflexivity.
  - inverts H. cbn [fst snd rev]. now rewrite app_assoc.
Qed.

(* All linear traversals during a carry must be tail recursive. *)
Fixpoint mix_back (x y acc:list int) :=
  match x,y with a::x,b::y => mix_back x y ((a lxor b)::acc) | _,_ => acc end.
Lemma mix_back_ok x y acc : mix_back x y acc = rev_append (mix x y) acc.
Proof.
  gen y acc. induction x; destruct y; intros; cbn [mix mix_back rev_append]; auto.
Qed.
Definition merge (l r:fifo) : fifo :=
  let y := tolist r in (rev_append (mix_back (tolist l) y []) [],rev_append y []).

(* One slot per power of two, smallest first.  Carry on insertion
   and visit the largest (leftmost) block first on each sweep. *)
Definition forest := list (option fifo).
Fixpoint put q (fs:forest) : forest :=
  match fs with
  | [] => [Some q]
  | None::fs => Some q::fs
  | Some l::fs => None::put (merge l q) fs
  end.
Fixpoint sweep32 (fs:forest) : int*forest :=
  match fs with
  | [] => (0%uint63,[])
  | f::fs =>
    let '(a,fs) := sweep32 fs in
    match f with
    | None => (a,None::fs)
    | Some q => let '(c,q) := queue_step a q in (c,Some q::fs)
    end
  end.

Fixpoint load_words runs bs fs : forest * list bool :=
  match runs with
  | O => (fs,bs)
  | S runs => match take 5 bs with
    | None => (fs,bs)
    | Some (x,rest) => load_words runs rest (put ([pack32 x],[]) fs)
    end
  end.

Definition Fits k q bs := Block (seqQ q) bs /\ List.length (seqQ q) = k.
Inductive Forest : nat -> forest -> list bool -> Prop :=
| nilF k : Forest k [] []
| gap k fs bs : Forest (k+k) fs bs -> Forest k (None::fs) bs
| joinF k fs bs q ds : Forest (k+k) fs bs -> Fits k q ds ->
    Forest k (Some q::fs) (bs++ds).

Lemma mix_length a b : List.length a = List.length b ->
  List.length (mix a b) = List.length a.
Proof. gen b. induction a; destruct b; cbn; intros; try congruence. f_equal; apply IHa;lia. Qed.

Lemma merge_spec k q p xs ys :
  Fits k q xs -> Fits k p ys -> Fits (k+k) (merge q p) (xs++ys).
Proof.
  intros [H E] [G F]. unfold Fits,merge,seqQ; cbn [fst snd].
  rewrite !tolist_spec,mix_back_ok,!rev_append_rev,!app_nil_r,!rev_involutive.
  split; [apply Pair; eauto; congruence|]. rewrite length_app,mix_length;congruence.
Qed.
Lemma put_spec k fs bs q ds :
  Forest k fs bs -> Fits k q ds -> Forest k (put q fs) (bs++ds).
Proof.
  intros H. gen q ds. induction H; intros; cbn [put].
  - change (Forest k [Some q] ([]++ds)). constructor; [constructor|assumption].
  - constructor; assumption.
  - rewrite <-app_assoc. constructor. apply IHForest. now apply merge_spec.
Qed.

Lemma cross_spec k fs bs a fs':
  Forest k fs bs -> sweep32 fs = (a,fs') ->
  exists cs, Forest k fs' cs /\
    segRLs tm (hs (stream 0%uint63)) (hs (stream a)) (ws bs) (ws cs).
Proof.
  intros H. gen a fs'. induction H; cbn [sweep32]; intros.
  - inverts H. exists (@nil bool). split; [constructor|apply segRLs_nil].
  - destruct (sweep32 fs) as [c gs]. inverts H0.
    destruct (IHForest _ _ eq_refl) as [cs [H1 E]].
    eexists; split; [constructor;eassumption|assumption].
  - destruct (sweep32 fs) as [c gs]. destruct (IHForest _ _ eq_refl) as [cs [H2 G]].
    destruct H0 as [D L]. destruct (seqQ q) as [|x xs] eqn:E;
      [exfalso; now apply (block_nonempty _ _ D)|].
    destruct (through c _ _ _ D) as [u [Du Eu]].
    destruct (queue_view c q x xs E) as [J K].
    destruct (queue_step c q) as [d r]. cbn [snd] in J,K. inverts J. inverts H1.
    exists (cs++u). split.
    + constructor; [assumption|]. unfold Fits. rewrite K. split; [exact Du|].
      rewrite length_app. cbn in L |- *. lia.
    + unfold ws. rewrite !flat_map_app. eapply segRLs_concat; eauto.
Qed.

Lemma load_spec runs bs fs fs' rest xs :
  Forest 1 fs xs -> load_words runs bs fs = (fs',rest) ->
  exists ys, Forest 1 fs' ys /\ ys ++ rest = xs ++ bs.
Proof.
  gen bs fs xs. induction runs; cbn [load_words]; intros.
  - inverts H0. eauto.
  - destruct (take 5 bs) as [[w r]|] eqn:E; [|inverts H0; eauto].
    assert (K : Fits 1 ([pack32 w],[]) (bits 5 w)).
    { split; [rewrite <- digits_pack; constructor|reflexivity]. }
    destruct (IHruns _ _ _ (put_spec _ _ _ _ _ H K) H0) as [ys [G J]].
    exists ys. split; [assumption|]. apply take_spec in E. rewrite J,E,app_assoc. reflexivity.
Qed.

Definition raw (r:list Sym) := r *> 0inf.

(* Keep the finite tail on each return. Off its end, read a blank. *)
Fixpoint local_run T (q:Q) (l r:list Sym) : option (Q * list Sym) :=
  match T with
  | O => None
  | S t =>
    match tm (q,List.hd 0 r) with
    | Some (m,L,q') =>
      match l with
      | [] => Some (q',m::tl r)
      | c::l => local_run t q' l (c::m::tl r)
      end
    | Some (m,R,q') => local_run t q' (m::l) (tl r)
    | None => None
    end
  end.

Lemma local_run_ok T q l r q' r' :
  local_run T q l r = Some (q',r') ->
  sideRL_rec tm l (raw r) q T = Some (q',raw r').
Proof.
  gen q l r. induction T; intros; [discriminate|].
  replace (raw r) with (List.hd 0 r >> raw (tl r)) by (destruct r; [symmetry; apply const_unfold|reflexivity]).
  cbn [local_run sideRL_rec] in *. unfold Sym in *.
  destruct (tm (q,List.hd 0 r)) as [[[m []] u]|]; [| |discriminate].
  - destruct l as [|c l]; [inverts H;reflexivity|]. exact (IHT _ _ _ H).
  - exact (IHT _ _ _ H).
Qed.

Fixpoint unpack T (r:list Sym) : list bool * list Sym :=
  match T,r with
  | S n,0::0::1::1::l => let '(d,t) := unpack n l in (true::d,t)
  | S n,1::1::1::1::l => let '(d,t) := unpack n l in (false::d,t)
  | _,_ => ([],r)
  end.

Lemma unpack_ok T r ds t : unpack T r = (ds,t) -> raw r = ws ds *> raw t.
Proof.
  gen r ds t. induction T; intros; [inverts H;reflexivity|].
  destruct r as [|[] [|[] [|[] [|[] l]]]]; cbn [unpack] in H;
    try solve [inverts H;reflexivity].
  all: destruct (unpack T l) as [d v] eqn:E; inverts H;
    apply IHT in E; unfold ws,raw in *; cbn; rewrite E; reflexivity.
Qed.

Definition answer := ((list bool * list Sym) + bool)%type.
Definition answer0 T a r : answer :=
  match local_run T (fst (hR a)) (snd (hR a)) r with
  | Some (B,0::0::1::t) => inl (unpack T t)
  | _ => inr (halt_rec T (fst (hR a)) (snd (hR a)) (raw r))
  end.
(* A finite trie only changes evaluation order; holes call f directly. *)
(* Memoize all short right ends.  A longer input still runs the same
   interpreter; the depth is a performance parameter, not a bound. *)
Fixpoint memo {A:Type} (n:nat) (f:list Sym -> A) : list Sym -> A :=
  match n with
  | O => f
  | S n =>
    let leaf := f [] in
    let l := memo n (fun r => f (0::r)) in
    let h := memo n (fun r => f (1::r)) in
    fun r => match r with [] => leaf | 0::t => l t | 1::t => h t end
  end.
Lemma memo_eq {A} n (f:list Sym -> A) r : memo n f r = f r.
Proof. gen f r. induction n; intros; [reflexivity|]. destruct r as [|[] r]; cbn [memo]; [reflexivity|rewrite IHn|rewrite IHn]; reflexivity. Qed.
Definition edges T n := (memo n (answer0 T false),memo n (answer0 T true)).
Definition lookup (e:(list Sym -> answer)*(list Sym -> answer)) (a:bool) :=
  if a then snd e else fst e.

Definition once cache a bs r : answer :=
  let (a,bs0) := sweep a bs in
  match lookup cache a r with
  | inl (bs1,r) => inl (bs0++bs1,r)
  | inr b => inr b
  end.

Fixpoint serve32 cache ls bs r : answer :=
match ls with
| [] => inl (bs,r)
| a::ls => match once cache a bs r with
            | inl (bs,r) => serve32 cache ls bs r | inr b => inr b end
end.

Lemma cache_spec T depth a r :
  match lookup (edges T depth) a r with
  | inl (bs,t) => sideRLs tm (h a) (raw r) (ws bs *> raw t)
  | inr true => sideRLs_halt tm (h a) (raw r)
  | inr false => True
  end.
Proof.
  replace (lookup (edges T depth) a r) with (answer0 T a r)
    by (destruct a; unfold lookup,edges; cbn [fst snd]; symmetry; apply memo_eq).
  assert (H : match halt_rec T (fst (hR a)) (snd (hR a)) (raw r) with
             | true => sideRLs_halt tm (h a) (raw r)
             | false => True end).
  { destruct (halt_rec T (fst (hR a)) (snd (hR a)) (raw r)) eqn:E; [|trivial].
    constructor. intros l. destruct a; eapply halt_rec_spec,E. }
  unfold answer0.
  destruct (local_run T (fst (hR a)) (snd (hR a)) r)
    as [[[| | | | |] [|[] [|[] [|[] t]]]]|] eqn:E; try exact H.
  apply local_run_ok in E. destruct (unpack T t) as [ds u] eqn:K.
  apply unpack_ok in K. rewrite <- K. apply sideRL_1.
  eapply sideRL_c_spec with (T:=T).
  unfold sideRL_c,hL. destruct a; cbn [hR fst snd] in *; rewrite E;reflexivity.
Qed.

Lemma once_spec T depth a bs r:
  match once (edges T depth) a bs r with
  | inl (bs',r') => sideRLs tm (h a) (ws bs *> raw r) (ws bs' *> raw r')
  | inr true => sideRLs_halt tm (h a) (ws bs *> raw r)
  | inr false => True
  end.
Proof.
  unfold once. destruct (sweep a bs) as [a0 bs0] eqn:E.
  pose proof (cache_spec T depth a0 r) as H.
  destruct (lookup (edges T depth) a0 r) as [[bs1 r1]|[]].
  - unfold ws; rewrite flat_map_app,Str_app_assoc.
    eapply segRLs_sideRLs_concat; [eapply sweep_spec,E|exact H].
  - eapply segRLs_sideRLs_halt_concat; [eapply sweep_spec,E|exact H].
  - trivial.
Qed.

Lemma serve32_spec T depth ls bs r:
  match serve32 (edges T depth) ls bs r with
  | inl (bs',r') => sideRLs tm (hs ls) (ws bs *> raw r) (ws bs' *> raw r')
  | inr true => sideRLs_halt tm (hs ls) (ws bs *> raw r)
  | inr false => True
  end.
Proof.
  gen bs r. induction ls; intros; cbn [serve32].
  - constructor.
  - pose proof (once_spec T depth a bs r) as H.
    destruct (once (edges T depth) a bs r) as [[bs0 r0]|[]].
    + specialize (IHls bs0 r0). destruct (serve32 (edges T depth) ls bs0 r0) as [[bs1 r1]|[]].
      * eapply sideRLs_trans; eauto.
      * eapply sideRLs_halt_app_right; eauto.
      * trivial.
    + eapply sideRLs_halt_app_left,H.
    + trivial.
Qed.

(* Up to 62 unpacked digits fit next to the incoming signal in one
   register.  Six shifts compute every suffix parity.  If a digit does
   not fit, finish this group of calls with the list implementation. *)
Module Short.

Local Open Scope uint63_scope.
Definition sh k x := x lxor (Uint63.lsr x k).
Definition sx x := sh 32 (sh 16 (sh 8 (sh 4 (sh 2 (sh 1 x))))).
Definition move n x a :=
  let u := sx x in if xorb a (Uint63.bit u n) then u lxor Uint63.max_int else u.

Fixpoint extend (n x:int) (l:list bool) : option (int*int) :=
  match l with
  | [] => Some (n,x)
  | b::t => if Uint63.eqb n 62 then None
            else extend (Uint63.add n 1) (Uint63.lor (Uint63.lsl x 1) (Uint63.b2i b)) t
  end.
Fixpoint readback (fuel:nat) (n x:int) : list bool :=
  match fuel with
  | O => []
  | S t => if Uint63.eqb n 0 then [] else Uint63.bit x (Uint63.sub n 1)::readback t (Uint63.sub n 1) x
  end.
Definition show n x := readback 62 n x.
Fixpoint calls cache ls n x r : answer :=
  match ls with
  | [] => inl (show n x,r)
  | a::ls =>
    let y := move n x a in
    match lookup cache (Uint63.bit y 0) r with
    | inr b => inr b
    | inl (ds,r) => match extend n y ds with
                    | Some (n,x) => calls cache ls n x r
                    | None => serve32 cache ls (show n y ++ ds) r end
    end
  end.
Definition process cache ls bs r :=
  match extend 0 0 bs with
  | Some (n,x) => calls cache ls n x r
  | None => serve32 cache ls bs r
  end.

Lemma shift_xor x y k :
  Uint63.lsr (x lxor y) k = (Uint63.lsr x k) lxor (Uint63.lsr y k).
Proof.
  apply Uint63.bit_ext. intro i. rewrite Uint63.lxor_spec,!Uint63.bit_lsr,Uint63.lxor_spec.
  destruct (Uint63.leb _ _); reflexivity.
Qed.
Lemma commute a b x :
  Uint63.leb b (Uint63.add a b) = true -> Uint63.leb a (Uint63.add a b) = true ->
  sh a (sh b x) = sh b (sh a x).
Proof.
  intros. unfold sh. rewrite !shift_xor,!Uint63.lsr_add,(Uint63.add_comm b a),H,H0.
  apply Uint63.bit_ext. intro. rewrite !Uint63.lxor_spec. btauto.
Qed.
Lemma twice a x :
  Uint63.leb a (Uint63.add a a) = true -> sh a (sh a x) = sh (Uint63.add a a) x.
Proof.
  intro. unfold sh. rewrite shift_xor,Uint63.lsr_add,H.
  apply Uint63.bit_ext. intro. rewrite !Uint63.lxor_spec. btauto.
Qed.
Lemma sx_ok x : sh 1 (sx x) = x.
Proof.
  unfold sx.
  rewrite (commute 1 32), (commute 1 16), (commute 1 8), (commute 1 4), (commute 1 2) by reflexivity.
  repeat rewrite twice by reflexivity.
  change (sh 64 x = x).
  unfold sh. rewrite Uint63.lsr_M_r,Uint63.lxor0_r;reflexivity.
Qed.

Local Open Scope nat_scope.
Fixpoint idx n := match n with O => 0%uint63 | S n => Uint63.add (idx n) 1%uint63 end.
Local Notation get x n := (Uint63.bit x (idx n)).
Fixpoint low n x := match n with O => [] | S n => get x n :: low n x end.
Lemma bounds n : n<62 ->
  Uint63.ltb (idx n) Uint63.digits = true /\ Uint63.eqb (idx n) 62%uint63 = false /\
  Uint63.eqb (idx (S n)) 0%uint63 = false /\ Uint63.sub (idx (S n)) 1%uint63 = idx n /\
  get Uint63.max_int n = true.
Proof. do 62 (destruct n; [intros;repeat split;reflexivity|]). lia. Qed.
Lemma read_ok n x f : n<=62 -> n<=f -> readback f (idx n) x = low n x.
Proof.
  gen f. induction n; intros; destruct f; try reflexivity; try lia.
  destruct (bounds n ltac:(lia)) as [_ [_ [E [J _]]]].
  cbn [readback]. rewrite E,J,IHn by lia. reflexivity.
Qed.
Lemma high n x a : n<=62 -> get (move (idx n) x a) n = a.
Proof.
  intro H. assert (E : get Uint63.max_int n = true).
  { destruct (Nat.eq_dec n 62); [subst;reflexivity|].
    now destruct (bounds n ltac:(lia)) as [_ [_ [_ [_ E]]]]. }
  unfold move. destruct (xorb a (get (sx x) n)) eqn:K;
    [rewrite Uint63.lxor_spec,E|]; destruct a,(get (sx x) n); first [reflexivity|discriminate].
Qed.
Lemma move_spec n x a : n<=62 ->
  let y := move (idx n) x a in
  sweep a (low n x) = (get y O,low n y).
Proof.
  intro L. intros y.
  assert (K : get y n = a) by (apply high;auto). rewrite <-K at 1. clear K.
  assert (E : forall j, j<n -> get y j = xorb (get y (S j)) (get x j)).
  { intros j J. destruct (bounds j ltac:(lia)) as [Lt _].
    assert (M : forall i, i<=62 -> get Uint63.max_int i = true).
    { intros i I. destruct (Nat.eq_dec i 62); [subst;reflexivity|].
      now destruct (bounds i ltac:(lia)) as [_ [_ [_ [_ V]]]]. }
    pose proof (f_equal (fun w => get w j) (sx_ok x)) as P.
    unfold sh in P. cbv beta in P.
    rewrite Uint63.lxor_spec,Uint63.bit_half in P by assumption.
    rewrite <-P. unfold y,move. destruct (xorb a (get (sx x) n));
      [rewrite !Uint63.lxor_spec,!M by lia|]; cbn [idx]; btauto. }
  clearbody y. induction n; [reflexivity|].
  cbn [low sweep]. rewrite <-(E n) by lia. rewrite IHn by (intros;auto;lia). reflexivity.
Qed.
Definition ins (x:int) b := Uint63.lor (Uint63.lsl x 1%uint63) (Uint63.b2i b).
Lemma low_push n x b : n<62 ->
  low (S n) (ins x b) = low n x ++ [b].
Proof.
  induction n; intro H.
  - cbn [low]. unfold ins. rewrite Uint63.lor_spec,Uint63.bit_lsl. destruct b;reflexivity.
  - assert (E : get (ins x b) (S n) = get x n).
    { unfold ins. rewrite Uint63.lor_spec,Uint63.bit_lsl,Uint63.bit_b2i.
      do 61 (destruct n; [rewrite Bool.orb_false_r; reflexivity|]). lia. }
    change (get (ins x b) (S n) :: low (S n) (ins x b) = low (S n) x ++ [b]).
    rewrite E,IHn by lia. reflexivity.
Qed.
Lemma extend_ok n x l m y : n<=62 -> extend (idx n) x l = Some (m,y) ->
  exists j, m=idx j /\ j<=62 /\ low j y = low n x ++ l.
Proof.
  gen n x. induction l; intros.
  - inverts H0. exists n. now rewrite app_nil_r.
  - assert (L : n<62) by (destruct (Nat.eq_dec n 62); [subst;discriminate|lia]).
    cbn [extend] in H0. destruct (bounds n L) as [_ [E _]]. rewrite E in H0.
    destruct (IHl (S n) (ins x a) L H0) as (j&J&K&R).
    exists j. rewrite R,low_push,<-app_assoc by lia. auto.
Qed.

Lemma calls_ok cache ls n x r : n<=62 ->
  calls cache ls (idx n) x r = serve32 cache ls (low n x) r.
Proof.
  gen n x r. induction ls; intros.
  - cbn [calls serve32]. unfold show. now rewrite read_ok.
  - cbn [calls serve32]. unfold once. rewrite move_spec by assumption.
    destruct (lookup cache _ r) as [[ds v]|]; [|reflexivity].
    destruct (extend _ _ ds) as [[m y]|] eqn:E.
    + destruct (extend_ok _ _ _ _ _ H E) as (j&J&K&R). subst m.
      now rewrite IHls,R by assumption.
    + unfold show. now rewrite read_ok.
Qed.
Lemma process_ok cache ls bs r : process cache ls bs r = serve32 cache ls bs r.
Proof.
  unfold process. destruct (extend _ _ _) as [[m x]|] eqn:E; [|reflexivity].
  destruct (extend_ok O _ _ _ _ ltac:(lia) E) as (j&J&K&R). subst m.
  now rewrite calls_ok,R by assumption.
Qed.

End Short.

Definition state := (forest * list bool * list Sym)%type.
Definition step cache T (c:state) : state + bool :=
  let '(fs,bs,r) := c in
  let '(a,fs) := sweep32 fs in
  match Short.process cache (stream a) bs r with
  | inl (bs,r) => inl (load_words T bs fs,r)
  | inr b => inr b
  end.
Definition initial : state := ([],[],[]).
Fixpoint batch cache T k (c:state) : state+bool :=
  match k with
  | O => inl c
  | S k => match step cache T c with inl c => batch cache T k c | inr b => inr b end
  end.
Definition run T depth k n := let cache := edges T depth in Eqb.N_iter_until (batch cache T k) (inl initial) n.
Definition check T depth k n := match run T depth k n with inr b => b | _ => false end.

Inductive View : state -> side -> Prop :=
| view fs bs r xs : Forest 1 fs xs -> View (fs,bs,r) (ws (xs++bs) *> raw r).

Lemma next_ok T depth c s : View c s ->
  match step (edges T depth) T c with
  | inl c' => exists t, View c' t /\ sideRLs tm (hs (stream 0%uint63)) s t
  | inr true => sideRLs_halt tm (hs (stream 0%uint63)) s
  | inr false => True
  end.
Proof.
  intros V. destruct V. unfold step. destruct (sweep32 fs) as [a gs] eqn:E.
  rewrite Short.process_ok.
  destruct (cross_spec _ _ _ _ _ H E) as [ys [F G]].
  pose proof (serve32_spec T depth (stream a) bs r) as K.
  destruct (serve32 (edges T depth) (stream a) bs r) as [[ds t]|[]].
  - destruct (load_words T ds gs) as [js es] eqn:I.
    destruct (load_spec _ _ _ _ _ _ F I) as [zs [J Z]].
    eexists; split; [apply view, J|]. rewrite Z. unfold ws; rewrite !flat_map_app,!Str_app_assoc.
    eapply segRLs_sideRLs_concat; eauto.
  - unfold ws; rewrite flat_map_app,Str_app_assoc. eapply segRLs_sideRLs_halt_concat; eauto.
  - trivial.
Qed.

Definition ok c := exists n s, View c s /\ sideRLs tm (h false^^n) 0inf s.
Definition goal (b:bool) := b = true -> halts tm c0.
Lemma step_ok T depth c : ok c -> match step (edges T depth) T c with inl d => ok d | inr b => goal b end.
Proof.
  intros (n&s&V&H). pose proof (next_ok T depth c s V) as E.
  destruct (step (edges T depth) T c) as [d|[]].
  - destruct E as (t&Hd&K). exists (n+32),t. split; [assumption|].
    rewrite lpow_add. eapply sideRLs_trans; [exact H|exact K].
  - intro. apply start_halt with (k:=n+32). rewrite lpow_add.
    eapply sideRLs_halt_app_right; [exact H|exact E].
  - discriminate.
Qed.
Lemma batch_ok T depth k c : ok c -> match batch (edges T depth) T k c with inl d => ok d | inr b => goal b end.
Proof.
  gen c. induction k; cbn [batch]; intros; [assumption|].
  pose proof (step_ok T depth c H) as G. destruct (step (edges T depth) T c); [apply IHk|]; exact G.
Qed.
Theorem check_spec T depth k n : check T depth k n = true -> halts tm c0.
Proof.
  assert (H : ok initial).
  { exists O,0inf. split; [exact (view [] [] [] [] (nilF 1))|constructor]. }
  pose proof (Eqb.N_iter_until_spec (f:=batch (edges T depth) T k) (x:=inl initial) (T:=n)
    ok goal (batch_ok T depth k) H) as R.
  change (match run T depth k n with inl d => ok d | inr b => goal b end) in R.
  unfold check. destruct (run T depth k n); [discriminate|exact R].
Qed.

(* 21000 batches of 4096 groups of 32 calls, stopping at the first halt. *)
Theorem halt : halts tm c0.
Proof. apply (check_spec 10000 14 4096 21000%N). native_check_eq. Qed.
Print Assumptions halt.
End TM1.
