From BusyCoq Require Import Individual62 Helper LongitudinalHalt.
From Coq Require Import String List NArith ZArith Lia.
Require Uint63. Import PrimInt63.
Import Eqb.
Open Scope sym.
From Coq Require Import Bool PeanoNat btauto.Btauto.

(* A failed or exhausted return check is not evidence of halting.
   Check the actual undefined transition, including inside a batch. *)
Section Edge.
Variable tm : TM.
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

Fixpoint endcheck T (hs:list (DH0*DH0)) r : side + bool :=
  match hs with
  | [] => inl r
  | (a,b)::ls =>
    match sideRL_c tm a b r T with
    | Some u => endcheck T ls u
    | None => inr (halt_rec T (fst a) (snd a) r)
    end
  end.
Lemma endcheck_ok T hs r :
  match endcheck T hs r with
  | inl u => sideRLs tm hs r u
  | inr true => sideRLs_halt tm hs r
  | inr false => True
  end.
Proof.
  gen r. induction hs as [|[[p l] b] ls]; intro r; [constructor|].
  cbn [endcheck fst snd]. destruct sideRL_c as [u|] eqn:E.
  - apply sideRL_c_spec in E. specialize (IHls u).
    destruct endcheck as [v|[]]; [econstructor; eassumption|eapply sideRLs_halt_next; eassumption|trivial].
  - destruct halt_rec eqn:H; [|trivial].
    constructor; intro; eapply halt_rec_spec,H.
Qed.

End Edge.

Module Stagger.
(* Two calls per tick. Even cells use 0010/1010, odd cells 0100/1010.
   If the incoming extra signal is a, a pair (x,y) sends its OLD bit y,
   and becomes (x+a,y+x+a), with addition modulo two. *)
Definition digit x y :=
  ((if x:bool then [0;0;1;0] else [1;0;1;0]) ++
   (if y:bool then [0;1;0;0] else [1;0;1;0]))%sym.

Local Open Scope nat_scope.
Local Notation int := Uint63.int.
Definition push (b:bool) x := Uint63.lor (Uint63.b2i b) (Uint63.lsl x 1%uint63).
Definition get x n := Uint63.bit x (Uint63.of_Z (Z.of_nat n)).
Definition lastbit b x n := match n with O => b | S k => get x k end.
Lemma get_push n b x : n < 32 -> get (push b x) n = lastbit b x n.
Proof.
  unfold get,push. rewrite Uint63.lor_spec,Uint63.bit_b2i,Uint63.bit_lsl.
  do 32 (destruct n; [destruct b; reflexivity|]). lia.
Qed.

Fixpoint view n x y : list Sym :=
  match n with O => [] | S k => view k x y ++ digit (get x k) (get y k) end.
Lemma push_view n a b x y : n < 32 ->
  view (S n) (push a x) (push b y) = digit a b ++ view n x y.
Proof.
  induction n; intro H.
  - cbn [view]. rewrite !get_push by lia. now rewrite app_nil_r.
  - cbn [view] in *. rewrite IHn by lia. rewrite !get_push by lia.
    symmetry; apply app_assoc.
Qed.

Section Machine.
Variable tm : TM.
Variables src g : Q.
Open Scope sym.
Definition signal (p:Q) := ((p,<[1]),(g,<[0])).
Definition h (a:bool) :=
  if a then [signal g; signal src; signal src] else [signal src; signal src].
Hypothesis cell : forall a x y, segRLs tm (h a) (h y) (digit x y)
  (digit (xorb x a) (xorb y (xorb x a))).

Lemma block n a x y : (n <= 32)%nat ->
  let u := Uint63.lxor x (push a y) in
  segRLs tm (h a) (h (lastbit a y n)) (view n x y) (view n u (Uint63.lxor y u)).
Proof.
  induction n; intros L u.
  - apply segRLs_nil.
  - cbn [view]. eapply segRLs_concat; [apply IHn;lia|].
    unfold u,get. rewrite !Uint63.lxor_spec.
    fold (get (push a y) n). rewrite get_push by lia. apply cell.
Qed.

Definition read (r:side) :=
  match r with
  | 0>>0>>1>>0>>u => Some (true,u)
  | 1>>0>>1>>0>>u => Some (false,u)
  | _ => None
  end.
Definition read' (r:side) :=
  match r with
  | 0>>1>>0>>0>>u => Some (true,u)
  | 1>>0>>1>>0>>u => Some (false,u)
  | _ => None
  end.
Fixpoint pack n r : option (int * int * side) :=
  match n with
  | O => Some (0%uint63,0%uint63,r)
  | S k => read r &&& (fun '(a,s) => read' s &&& (fun '(b,t) =>
      pack k t &&& (fun '(x,y,u) => Some (push a x,push b y,u))))
  end.

Lemma pack_ok n r x y u :
  (n<=32)%nat -> pack n r = Some (x,y,u) -> r = view n x y *> u.
Proof.
  assert (R:forall r a s, read r = Some (a,s) ->
    r = (if a then [0;0;1;0] else [1;0;1;0]) *> s).
  { intros [i [j [k [l rest]]]] a s; destruct i,j,k,l;
      cbn [read]; intro E; inverts E; reflexivity. }
  assert (S':forall r a s, read' r = Some (a,s) ->
    r = (if a then [0;1;0;0] else [1;0;1;0]) *> s).
  { intros [i [j [k [l rest]]]] a s; destruct i,j,k,l;
      cbn [read']; intro E; inverts E; reflexivity. }
  gen r x y u. induction n; cbn [pack if_Some]; intros r x y u L E.
  - inverts E; reflexivity.
  - destruct (read r) as [[a s]|] eqn:A; [|discriminate]. cbn [if_Some] in E.
    destruct (read' s) as [[b t]|] eqn:B; [|discriminate]. cbn [if_Some] in E.
    destruct (pack n t) as [[[i j] v]|] eqn:P; inverts E.
    rewrite (R _ _ _ A),(S' _ _ _ B),(IHn _ _ _ _ ltac:(lia) P),push_view by lia.
    unfold digit. rewrite !Str_app_assoc. reflexivity.
Qed.

Definition words := flat_map (fun '(x,y) => view 32 x y).
Definition state := (list (int*int) * side)%type.
Definition cons (x y:int) (v:state+bool) : state+bool :=
  match v with inl (bs,r) => inl ((x,y)::bs,r) | inr b => inr b end.
Fixpoint sweep a bs r : state+bool :=
  match bs with
  | [] =>
    match endcheck tm 2048 (h a) r with
    | inl u =>
      match pack 32 u with
      | Some (x,y,v) => inl ([(x,y)],v)
      | None => inl ([],u)
      end
    | inr b => inr b
    end
  | (x,y)::bs =>
    let u := Uint63.lxor x (push a y) in
    cons u (Uint63.lxor y u) (sweep (get y 31) bs r)
  end.
Lemma sweep_ok a bs r :
  match sweep a bs r with
  | inl (cs,v) => sideRLs tm (h a) (words bs *> r) (words cs *> v)
  | inr true => sideRLs_halt tm (h a) (words bs *> r)
  | inr false => True
  end.
Proof.
  gen a. induction bs as [|[x y] bs IH]; intro a.
  - pose proof (endcheck_ok tm 2048 (h a) r) as H.
    cbn [sweep]. destruct endcheck as [u|[]]; try exact H.
    destruct (pack 32 u) as [[[x y] v]|] eqn:E; [|exact H].
    apply pack_ok in E; [|lia]. subst u. unfold words.
    cbn [flat_map]. rewrite app_nil_r. exact H.
  - specialize (IH (get y 31)). cbn [sweep].
    destruct (sweep _ bs r) as [[cs v]|[]]; [| |exact I];
      cbn [cons]; unfold words; cbn [flat_map]; rewrite !Str_app_assoc.
    + eapply segRLs_sideRLs_concat; [apply (block 32);lia|exact IH].
    + eapply segRLs_sideRLs_halt_concat; [apply (block 32 a x y);lia|exact IH].
Qed.


Definition left n := 0inf <* [0;1]^^n.
Definition atR n r := left n {{{ ((src,<[1]),R) }}} r.
Definition atL n r := left n {{{ ((g,<[0]),L) }}} r.
Local Notation initial := ([0;0;1;0;0;1;0;0;1;0;0;1;0;1] *> 0inf).
Variable n0:nat.
Hypothesis start : c0 -[tm]->* atR n0 initial.
Hypothesis emit : forall n r, atL n r -[tm]->* atR (S n) r.

Definition check t :=
  match N_iter_until (fun '(bs,r) => sweep false bs r) (inl ([],initial)) t with
  | inr true => true
  | _ => false
  end.
Theorem sound t : check t = true -> halts tm c0.
Proof.
  assert (P : match N_iter_until (fun '(bs,r) => sweep false bs r) (inl ([],initial)) t with
             | inl (bs,r) => exists n, c0 -[tm]->* atR n (words bs *> r)
             | inr b => b = true -> halts tm c0
             end).
  { eapply N_iter_until_spec with
      (P:=fun '(bs,r) => exists n, c0 -[tm]->* atR n (words bs *> r))
      (P':=fun b => b = true -> halts tm c0).
    2: { exists n0; exact start. }
    intros [bs r] [n K]. pose proof (sweep_ok false bs r) as H.
    destruct sweep as [[ds u]|[]]; cbn [h signal] in H.
    - inverts H. match goal with T:sideRLs _ _ _ _ |- _ => inverts T end.
      match goal with T:sideRLs _ [] _ _ |- _ => inverts T end.
      exists (S (S n)). eapply evstep_trans; [exact K|].
      do 2 (eapply evstep_trans; [apply progress_evstep; match goal with R:sideRL _ _ _ _ _ |- _ => exact (R _) end|];
        eapply evstep_trans; [apply emit|]). constructor.
    - intros _. eapply halts_evstep; [|exact K].
      inversion H as [b l hs rr F|b l hs rr rr' F G]; subst; [apply F|].
      eapply halts_evstep; [|apply progress_evstep,F].
      eapply halts_evstep; [|apply emit]. eapply sideRLs_halt_single,G.
    - discriminate. }
  unfold check. destruct N_iter_until as [x|[]]; try discriminate. exact P.
Qed.

End Machine.

Ltac solve_pair q g n :=
  apply (sound _ q g) with (n0:=n) (t:=90000%N);
  [ intros a x y; destruct a,x,y;
    apply BoundedConfig.segRLs_c_spec with (T:=150); reflexivity
  | unfold atR,left,to_DH_config; esx
  | intros; unfold atR,atL,left,to_DH_config; es
  | native_check_eq ].

End Stagger.

Module TM21.
Definition tm := Eval compute in (TM_from_str "1RB0RE_0RC0RB_1RD1RE_1LE1RF_1RA0LD_0LE---").
Theorem halt : halts tm c0.
Proof. Stagger.solve_pair A D 5%nat. Qed.
End TM21.
Print Assumptions TM21.halt.

Module TM28.
Definition tm := Eval compute in (TM_from_str "1RB1LF_1LC0RA_1LD0LB_0LE0LD_1LA1LB_0RB---").
Theorem halt : halts tm c0.
Proof. apply flip_halts_iff. Stagger.solve_pair C A 3%nat. Qed.
End TM28.
Print Assumptions TM28.halt.

Module TM30.
Definition tm := Eval compute in (TM_from_str "1RB1RC_1LC1RF_1RD0LB_1RE0RC_0RA0RE_0LC---").
Theorem halt : halts tm c0.
Proof. Stagger.solve_pair D B 4%nat. Qed.
End TM30.
Print Assumptions TM30.halt.

Module TM31.
Definition tm := Eval compute in (TM_from_str "1RB0LE_1RC0RA_0RD0RC_1RE1RA_1LA1RF_0LA---").
Theorem halt : halts tm c0.
Proof. Stagger.solve_pair B E 2%nat. Qed.
End TM31.
Print Assumptions TM31.halt.


(* Unpacked dyadic squares adapted from CCAv2. *)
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

Module Squares.
Import XorTree.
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


Open Scope sym.
Section Machine.
Variable tm : TM.
Variables (oneR oneL:DH0) (zero:list (DH0*DH0)).
Definition h (a:bool) := if a then [(oneR,oneL)] else zero.
Variable w : bool -> list Sym.
Variable parse : side -> option (bool * side).
Hypothesis parse_ok : forall r b u, parse r = Some (b,u) -> r = w b *> u.
Definition hs := flat_map h.
Definition ws := flat_map w.
Hypothesis cell : forall a b, segRLs tm (h a) (h (xorb a b)) (w b) (w (xorb a b)).
Lemma square n (a b:tree n):
  segRLs tm (hs (bits n a)) (hs (bits n (add n a (zeta n b))))
    (ws (bits n b)) (ws (bits n (add n b (zeta n a)))).
Proof.
  gen a b. induction n; intros.
  - cbn [bits hs ws flat_map add zeta]. rewrite !app_nil_r. rewrite (xorb_comm b a). apply cell.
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


Fixpoint strip T (r:side) : list bool * side :=
match T with
| O => ([],r)
| S T =>
  match parse r with
  | Some (b,u) => let (bs,r') := strip T u in (b::bs,r')
  | _ => ([],r)
  end
end.
Lemma strip_spec T r bs r': strip T r = (bs,r') -> r = ws bs *> r'.
Proof.
  gen r bs r'. induction T; cbn [strip]; intros.
  - inverts H. reflexivity.
  - destruct (parse r) as [[b u]|] eqn:E; [|inverts H; reflexivity].
    destruct (strip T u) as [ds v] eqn:F. inverts H.
    rewrite (parse_ok _ _ _ E), (IHT _ _ _ F).
    unfold ws; cbn [flat_map]. rewrite Str_app_assoc. reflexivity.
Qed.

Variable budget:nat.
Definition edge T a r : (list bool * side) + bool :=
match endcheck tm budget (h a) r with
| inl u => inl (strip T u)
| inr b => inr b
end.

Lemma edge_spec T a r:
  match edge T a r with
  | inl (bs,r') => sideRLs tm (h a) r (ws bs *> r')
  | inr true => sideRLs_halt tm (h a) r
  | inr false => True
  end.
Proof.

  unfold edge. pose proof (endcheck_ok tm budget (h a) r) as H.
  destruct endcheck as [u|[]]; try exact H.
  destruct (strip T u) as [bs r'] eqn:E. apply strip_spec in E.
  now rewrite <- E.
Qed.

Definition state := (list bool * side)%type.
Definition result := (state + bool)%type.
Definition good ls r (v:result) :=
  match v with
  | inl (ds,u) => sideRLs tm ls r (ws ds *> u)
  | inr true => sideRLs_halt tm ls r
  | inr false => True
  end.
Definition prepend ds (v:result) : result :=
  match v with inl (bs,u) => inl (ds++bs,u) | inr b => inr b end.

(* Either cross a whole square, or bisect the input in time.
   Only single calls at the moving edge need the raw TM. *)
Fixpoint go fuel n (a:tree n) bs r : result :=
  match fuel with
  | O => inr false
  | S f =>
    match take n bs with
    | Some (b,rest) =>
      prepend (bits n (add n b (zeta n a)))
        (go f n (add n a (zeta n b)) rest r)
    | None =>
      match n as n' return tree n' -> result with
      | O => fun b => edge 256 b r
      | S m => fun x =>
        match go f m (fst x) bs r with
        | inl (bs',r') => go f m (snd x) bs' r'
        | inr b => inr b
        end
      end a
    end
  end.

Lemma go_ok fuel n a bs r :
  good (hs (bits n a)) (ws bs *> r) (go fuel n a bs r).
Proof.
  gen n a bs r. induction fuel as [|f IH]; intros; [exact I|].
  cbn [go]. destruct (take n bs) as [[b ds]|] eqn:E.
  - apply take_spec in E. subst bs.
    specialize (IH n (add n a (zeta n b)) ds r).
    destruct (go f n _ ds r) as [[ts u]|[]]; cbn [prepend good] in *; auto.
    + unfold ws. rewrite !flat_map_app,!Str_app_assoc.
      eapply segRLs_sideRLs_concat; [apply square|exact IH].
    + unfold ws. rewrite flat_map_app,Str_app_assoc.
      eapply segRLs_sideRLs_halt_concat; [apply square|exact IH].
  - destruct n as [|m].
    + destruct bs; [|discriminate]. unfold hs; cbn [bits flat_map]. rewrite app_nil_r. exact (edge_spec 256 a r).
    + destruct a as [a b]. cbn [bits fst snd].
      unfold hs at 1. rewrite flat_map_app.
      pose proof (IH m a bs r) as L.
      destruct (go f m a bs r) as [[ds t]|[]]; cbn [good] in L |- *; try exact I.
      * specialize (IH m b ds t).
        destruct (go f m b ds t) as [[es u]|[]]; cbn [good] in *; try exact I.
        -- eapply sideRLs_trans; eauto.
        -- eapply sideRLs_halt_app_right; eauto.
      * apply sideRLs_halt_app_left,L.
Qed.

Fixpoint ones n : tree n :=
  match n with O => true | S m => let a := ones m in (a,a) end.
Lemma ones_ok n : hs (bits n (ones n)) = h true ^^ (2^n).
Proof.
  induction n; [reflexivity|].
  cbn [bits ones fst snd]. unfold hs in *. rewrite flat_map_app,IHn.
  rewrite Nat.pow_succ_r', Nat.mul_succ_l,Nat.mul_1_l,lpow_add. reflexivity.
Qed.
Variable left : side.
Variable initial : side.
Hypothesis start : c0 -[tm]->* left {{{(oneR,R)}}} initial.
Hypothesis emit : forall r, left {{{(oneL,L)}}} r -[tm]->* left {{{(oneR,R)}}} r.

Lemma calls_halt k r :
  sideRLs_halt tm (h true^^k) r -> halts tm (left {{{(oneR,R)}}} r).
Proof.
  gen r. induction k; cbn [lpow h app]; intros.
  - inverts H.
  - inversion H as [HR HL hs0 rr HA|HR HL hs0 rr rr' HA HB]; subst; clear H.
    + apply HA.
    + eapply halts_evstep; [eapply IHk,HB|].
      eapply evstep_trans; [|apply emit]. eapply progress_evstep,HA.
Qed.

Theorem sound fuel n :
  go fuel n (ones n) [] initial = inr true -> halts tm c0.
Proof.
  intros E. pose proof (go_ok fuel n (ones n) [] initial) as K.
  rewrite E,ones_ok in K.
  eapply halts_evstep; [eapply calls_halt,K|exact start].
Qed.
End Machine.

(* The first four XOR machines feed single calls into 101. *)
Definition word (b:bool) := if b then [1;0;0;0] else [1;0;1;0].
Definition pick (r:side) :=
  match r with
  | 1>>0>>0>>0>>u => Some (true,u)
  | 1>>0>>1>>0>>u => Some (false,u)
  | _ => None
  end.
Lemma pick_ok r b u : pick r = Some (b,u) -> r = word b *> u.
Proof.
  destruct r as [i [j [k [l r]]]]; destruct i,j,k,l; cbn [pick]; intro H; inverts H; reflexivity.
Qed.

Ltac solve_xor q g l env :=
  eapply sound with (oneR:=(g,<[0])) (oneL:=(l,[]))
    (zero:=[((q,<[1]),(l,[]))]) (w:=word) (parse:=pick) (budget:=256)
    (left:=env) (fuel:=128) (n:=18) (initial:=[1;0;1] *> 0inf);
  [ apply pick_ok
  | intros a b; destruct a,b; apply BoundedConfig.segRLs_c_spec with (T:=100); reflexivity
  | unfold to_DH_config; esx
  | intros; unfold to_DH_config; es
  | native_check_eq ].
End Squares.

Module TM22.
Definition tm := Eval compute in (TM_from_str "1RB0LB_0RC0RF_1RD0RC_1LE0LE_1RA0LD_1RE---").
Theorem halt : halts tm c0.
Proof. Squares.solve_xor A C E (0inf <* <[1;0;1;0;1;1;1]). Qed.
End TM22.
Print Assumptions TM22.halt.

Module TM26.
Definition tm := Eval compute in (TM_from_str "1RB---_1RC0LF_1RD0LD_0RE0RA_1RF0RE_1LB0LB").
Theorem halt : halts tm c0.
Proof. Squares.solve_xor C E B (0inf <* <[1;1;1]). Qed.
End TM26.
Print Assumptions TM26.halt.

Module TM29.
Definition tm := Eval compute in (TM_from_str "1RB0RA_1LC0LC_1RD0LB_1RE0LE_0RA0RF_1RC---").
Theorem halt : halts tm c0.
Proof. Squares.solve_xor D A C (0inf <* <[1;0;1;1;1]). Qed.
End TM29.
Print Assumptions TM29.halt.

Module TM32.
Definition tm := Eval compute in (TM_from_str "1RB0LE_1RC0LC_0RD0RF_1RE0RD_1LA0LA_1RA---").
Theorem halt : halts tm c0.
Proof. Squares.solve_xor B D A (0inf <* <[1;1]). Qed.
End TM32.
Print Assumptions TM32.halt.

Module TM19.
Definition tm := Eval compute in (TM_from_str "1RB0RF_0LC0RE_0LD1LC_1LE0LA_1RB1RD_0RA---").

(* Read the machine from the right. Here the zero signal is four calls.
   Keep a short suffix for direct simulation: a word at the blank edge
   need not answer those four calls with the expected heads. *)
Fixpoint look n (r:side) :=
  match n,r with
  | S k, _ >> t => look k t
  | O, 0>>0>>0>>0>>0>>0>>0>>0>>_ => false
  | _,_ => true
  end.
Definition word (b:bool) := if b then [0;1;0;0] else [0;1;0;1].
Definition pick (r:side) :=
  if look 208 r then
    match r with
    | 0>>1>>0>>0>>u => Some (true,u)
    | 0>>1>>0>>1>>u => Some (false,u)
    | _ => None
    end
  else None.
Lemma pick_ok r b u : pick r = Some (b,u) -> r = word b *> u.
Proof.
  unfold pick. destruct (look 208 r); [|discriminate].
  destruct r as [i [j [k [l r]]]]; destruct i,j,k,l; intro H; inverts H; reflexivity.
Qed.
Definition zero : list (DH0 * DH0) :=
  [((D,[]),(A,[])); ((A,[]),(B,[])); ((C,[]),(E,[])); ((C,<[1]),(E,[]))].
Theorem halt : halts tm c0.
Proof.
  apply flip_halts_iff.
  eapply Squares.sound with (oneR:=(C,<[1])) (oneL:=(E,[])) (zero:=zero)
    (w:=word) (parse:=pick) (budget:=4096) (left:=0inf)
    (initial:=0inf) (fuel:=128) (n:=17).
  - apply pick_ok.
  - intros a b; destruct a,b; apply BoundedConfig.segRLs_c_spec with (T:=200); reflexivity.
  - unfold to_DH_config; esx.
  - intros; unfold to_DH_config; es.
  - native_check_eq.
Qed.
End TM19.
Print Assumptions TM19.halt.
