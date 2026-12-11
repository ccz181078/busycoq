(* Adapted from PR #64 by Dahoas (original developed with Claude).
   A repeated word relays one signal for every four it receives. The
   resulting delays are kept symbolic by NatMod, even across overflows. *)
From BusyCoq Require Import Individual62.
From BusyCoq Require NatMod_v2.
Require Import String.
Require Lia PeanoNat NArith.
From Coq Require Lists.List.

Module TM1.
Import Lia PeanoNat String Coq.Lists.List ListNotations.
Local Open Scope list_scope.
Definition tm := Eval compute in (TM_from_str "1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_---0LA").

(** At a record the tape is 0^inf W 1 B> 0^inf, with W over a=11, b=01.
    A leftward D/E/F/C scan and an A/B return act as a three-state
    transducer, reading the rightmost pair first. At the left edge the
    word grows, the machine halts, or the return is displaced by a cell. *)

Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).

(** ** Letters and encodings *)

Inductive L2 := La | Lb.

Definition lcL (x : L2) : Sym := match x with La => 1 | Lb => 0 end.

(** Left side of the tape: the head of the list is the rightmost pair. *)
Fixpoint encL (w : list L2) : side :=
  match w with
  | [] => const 0
  | x :: w' => encL w' << lcL x << 1
  end.

Definition rec (U : list L2) : Q * tape := encL U << 1 {{B}}> const 0.

Lemma D_halt r : halts tm (const 0 << 0 << 1 <{{D}} r).
Proof.
  eapply halts_evstep with (c' := const 0 <{{F}} 1 >> 1 >> r).
  - apply halted_halts. reflexivity.
  - execute.
Qed.

Inductive St := T0 | T1 | T2.

Definition dstep s x := match s,x with
| T0,La | T2,Lb=>Some T0 | T0,Lb=>Some T1 | T1,La=>None | _,_=>Some T2 end.
(* Ordinary output is La on entering T0. The shifted output, one cell
   behind, is La on leaving T1. There is no returning bit to propagate. *)
Definition paint (sh:bool) s t := if sh then match s with T1=>La | _=>Lb end
  else match t with T0=>La | _=>Lb end.
Fixpoint act sh s w : list L2 * option St := match w with
| []=>([],Some s) | x::t=>match dstep s x with None=>(Lb::t,None)
  | Some a=>let '(v,o):=act sh a t in (paint sh s a::v,o) end end.
Notation actp := (act false).
(* Entering a letter block, T1 has a pending b on the left and T2 has
   one pending bit on the right. They fix the alignment of the return. *)
Definition enter s w (r:side) := match s with
| T0 => encL w <{{D}} r | T1 => encL (Lb::w) <{{D}} r
| T2 => encL w <{{C}} 1 >> r end.
Definition prefix s w := match s with T1=>Lb::w | _=>w end.
Definition edge s (r:side) := match s with T2=>1>>r | _=>r end.
Definition leave s w r := encL (prefix s w) {{A}}> edge s r.
Definition pending s (r:side) := match s with T0=>r | T1=>1>>1>>r | T2=>1>>r end.
(* End the shifted return in B, one cell later than the ordinary A
   boundary. Even for the empty word this cuts off exactly the final 1. *)
Fixpoint half w : side := match w with []=>const 0 << 1 << 1 << 1
| x::t=>half t << 1 << lcL x end.
Lemma full_half w : half w << 1=encL (w++[La;La]).
Proof. induction w; cbn [app half encL]; [reflexivity|now rewrite IHw]. Qed.
Lemma half_T0 w u : act true T0 w=(u,Some T2) -> exists l, half u=l << 0.
Proof.
  destruct w as [|[] t]; cbn [act dstep paint]; [discriminate| |];
    destruct (act true _ t); inversion 1; eexists; reflexivity.
Qed.
Definition answer (sh:bool) c s r (z:list L2 * option St) := let '(w,o):=z in
  match sh,o with
  | false,None => c -->* leave s w r
  | false,Some T0 => c -->* leave s (w++[La]) r
  | true,Some T1 => halts tm c
  | true,Some T2 => c -->* half w {{B}}> pending s r
  | _,_ => True end.

Ltac roundtrip H :=
  first [exact I | exact H
        | eapply halts_evstep; [exact H | solve [execute]]
        | eapply evstep_trans; [| eapply evstep_trans; [exact H | solve [execute]]]; solve [execute]].
Ltac pushed :=
  lazymatch goal with
  | |- context [enter T0 (La::_) ?r] => constr:(0>>1>>r)
  | |- context [enter T2 (La::_) ?r] => constr:(1>>1>>r)
  | |- context [enter T0 (Lb::_) ?r] => constr:(r)
  | |- context [enter _ (Lb::_) ?r] => constr:(0>>1>>1>>r) end.
Lemma scan_spec sh w : forall s r, answer sh (enter s w r) s r (act sh s w).
Proof.
  induction w as [|x w IH]; intros s r.
  - destruct s,sh; cbn [act answer enter leave prefix edge pending half];
      first [exact I | apply D_halt | solve [execute]].
  - destruct x,s; cbn [act dstep]; try solve [destruct sh; cbn [answer enter leave prefix edge encL lcL]; first [exact I | solve [execute]]].
    all: lazymatch goal with
    | |- context [act ?mode ?t ?w'] =>
      let k:=pushed in specialize (IH t k); destruct (act mode t w') as [u [[| |]|]] eqn:E; destruct mode;
      cbn [answer enter leave prefix edge pending paint half app encL lcL] in *;
      first [roundtrip IH | destruct (half_T0 _ _ E) as [l P]; rewrite P in *; roundtrip IH]
    end.
Qed.
Definition exits o c d := match o with T0=>True | T1=>halts tm c | T2=>c -->* d end.

Lemma act_app sh u : forall s x,
  act sh s (u ++ x) = match act sh s u with
                    | (u', Some s') => let (x', o) := act sh s' x in (u' ++ x', o)
                    | (u', None) => (u' ++ x, None)
                    end.
Proof.
  induction u as [|a u IH]; intros s x.
  - cbn. destruct (act sh s x); reflexivity.
  - cbn [act app]; destruct (dstep s a) as [t|]; try reflexivity;
      rewrite IH; destruct (act sh _ u) as [u' [s'|]]; try destruct (act sh s' x); reflexivity.
Qed.

Definition UU (n : nat) (Z : list L2) : list L2 := Lb :: repeat La n ++ Lb :: Z.

Lemma act_T0_block sh n Z :
  act sh T0 (repeat La n ++ Lb :: Z) = (repeat (if sh then Lb else La) n ++ Lb :: fst (act sh T1 Z), snd (act sh T1 Z)).
Proof.
  induction n as [|n IH]; cbn [repeat app act dstep paint].
  - destruct sh; destruct (act _ T1 Z); reflexivity.
  - rewrite IH. reflexivity.
Qed.

(* Apply the word rules directly at the record configuration: there is no
   separate interpreter for complete records. *)
Definition edge_bits : side := 0>>1>>1>>0>>const 0.
Lemma record_step n z : let '(v,o):=actp T1 z in
  match o with
  | None => rec (UU n z) -->* rec (UU (S n) v)
  | Some T0 => rec (UU n z) -->* rec (UU (S n) (v++[La]))
  | _ => True end.
Proof.
  pose proof (scan_spec false (repeat La n++Lb::z) T0 edge_bits) as H.
  rewrite (act_T0_block false) in H. destruct (actp T1 z) as [v [[| |]|]]; try exact I;
    cbn [fst snd answer enter leave prefix edge] in H; unfold edge_bits in H;
    rewrite <- ?app_assoc in H; roundtrip H.
Qed.

(** ** Quiet runs and emissions *)

Definition ocons (o : option St) (l : list St) : list St :=
  match o with Some s => s :: l | None => l end.

Definition pulse sh (closed:bool) s w := if closed then match act sh s w with
| (u,Some T0)=>(u++[La],None) | z=>z end else act sh s w.
Fixpoint train sh closed l w : list L2 * list St := match l with
| []=>(w,[]) | s::t=>let '(u,o):=pulse sh closed s w in
  let '(v,r):=train sh closed t u in (v,ocons o r) end.
Notation packets sh := (train sh false).
Notation thru := (packets false).
Definition srun m := thru (repeat T1 m).
Definition zrun m := train false true (repeat T1 m).
Lemma packets_nil sh l : packets sh l []=([],l).
Proof. induction l; cbn [train pulse act]; now rewrite ?IHl. Qed.
Lemma pulse_app sh c s u w : pulse sh c s (u++w)=match act sh s u with
| (v,None)=>(v++w,None)
| (v,Some t)=>let '(a,o):=pulse sh c t w in (v++a,o) end.
Proof.
  unfold pulse; destruct c; rewrite act_app; [|reflexivity].
  destruct (act sh s u) as [v [t|]]; [|reflexivity].
  destruct (act sh t w) as [a [[| |]|]]; now rewrite <-?app_assoc.
Qed.
Lemma train_app sh c l : forall u w, train sh c l (u++w)=
  let '(v,o):=packets sh l u in let '(a,r):=train sh c o w in (v++a,r).
Proof.
  induction l as [|s l IH]; intros u w; cbn [train]; [reflexivity|].
  rewrite pulse_app. change (pulse sh false s u) with (act sh s u).
  destruct (act sh s u) as [v [t|]]; [destruct (pulse sh c t w) as [a b] eqn:E|];
    rewrite IH; destruct (packets sh l v) as [z o]; cbn [ocons train]; rewrite ?E;
    destruct (train sh c o _); reflexivity.
Qed.
Notation packets_app sh := (train_app sh false).
Notation thru_app := (packets_app false).

Lemma record_exit n z v o : act true T1 z=(v,Some o) ->
  exits o (rec (UU n z)) (rec (UU 0 (repeat Lb n++v++[La;La]))).
Proof.
  intro Z. pose proof (scan_spec true (repeat La n++Lb::z) T0 edge_bits) as H.
  rewrite act_T0_block,Z in H; cbn [fst snd] in H.
  replace (repeat Lb n++Lb::v) with (Lb::repeat Lb n++v) in H by
    (change (Lb::repeat Lb n++v) with ((Lb::repeat Lb n)++v);
     rewrite repeat_cons, <-app_assoc; reflexivity).
  destruct o; cbn [answer exits enter pending half] in *;
    rewrite ?full_half, <-?app_assoc in H; unfold edge_bits in H; roundtrip H.
Qed.

Local Open Scope nat_scope.

(** Composition of consecutive signals and relay blocks. *)

(* A block consumes a stream of states, changes its letters and sends a
   stream to the next block. thru_app composes adjacent blocks;
   thru_cat concatenates two time intervals on the same block. *)
Lemma train_cat sh c a : forall b w, train sh c (a++b) w =
  let '(v,i):=train sh c a w in let '(z,k):=train sh c b v in (z,i++k).
Proof.
  induction a as [|s a IH]; intros b w; cbn [train app]; [destruct (train sh c b w); reflexivity|].
  destruct (pulse sh c s w) as [v o]. rewrite IH.
  destruct (train sh c a v) as [z i], (train sh c b z),o; reflexivity.
Qed.
Notation thru_cat := (train_cat false false).
Lemma srun_app m u v : srun m (u++v) =
  let '(w,i):=srun m u in let '(z,k):=thru i v in (w++z,k).
Proof. apply thru_app. Qed.
Lemma srun_add a b w : srun (a+b) w =
  let '(v,i):=srun a w in let '(z,k):=srun b v in (z,i++k).
Proof. unfold srun; rewrite repeat_app; apply thru_cat. Qed.

(* Include the separator in each relay. All blocks are now identical:
   14 inputs emit three T1s; four more emit one and restore the block. *)
Definition relay q := repeat Lb (12*q).
Definition ready := fst (srun 14 (relay 1)).
Definition image := fst (act true T1 ready).
Lemma block_law j : srun (14+4*j) (relay 1)=(ready,repeat T1 (3+j)).
Proof.
  induction j as [|j IH]; [reflexivity|].
  replace (14+4*S j) with ((14+4*j)+4) by lia. rewrite srun_add,IH.
  change (srun 4 ready) with (ready,repeat T1 1).
  cbv iota. rewrite <-repeat_app; f_equal; f_equal; lia.
Qed.
Definition delay q j := ((3*j+11)*4^q-2)/3.
Lemma emit q : forall j, srun (delay q j) (relay q)=(ready^^q,repeat T1 (3+j)).
Proof.
  induction q as [|q IH]; intro j.
  - replace (delay 0 j) with (3+j) by (unfold delay; cbn [Nat.pow]; lia). apply packets_nil.
  - replace (relay (S q)) with (relay q++relay 1) by
      (unfold relay; rewrite <-repeat_app; f_equal; lia).
    replace (delay (S q) j) with (delay q (11+4*j)) by
      (unfold delay; rewrite Nat.pow_succ_r'; f_equal; f_equal; nia).
    rewrite srun_app,IH.
    change (thru (repeat T1 (3+(11+4*j))) (relay 1)) with (srun (14+4*j) (relay 1)).
    now rewrite block_law,lpow_shift.
Qed.
Lemma image_law q v : act true T1 (ready^^q++v)=
  let '(a,o):=act true T1 v in (image^^q++a,o).
Proof.
  induction q; cbn [lpow app]; [now destruct (act true T1 v)|].
  rewrite <-app_assoc,act_app. change (act true T1 ready) with (image,Some T1).
  cbv iota. rewrite IHq; destruct (act true T1 v); now rewrite app_assoc.
Qed.

Lemma zrun_reach j : forall n z v, zrun j z=(v,[]) ->
  rec (UU n z) -->* rec (UU (j+n) v).
Proof.
  induction j as [|j IH]; intros n z v E; [inversion E; apply evstep_refl|].
  cbn [zrun repeat train pulse] in E. pose proof (record_step n z) as H.
  destruct (actp T1 z) as [a [[| |]|]]; destruct (train false true _ _) eqn:V;
    inversion E; subst; replace (S j+n) with (j+S n) by lia;
    eapply evstep_trans; [exact H|now apply IH|exact H|now apply IH].
Qed.
Lemma zrun_add m n u v : zrun m u=(v,[]) -> zrun (m+n) u=zrun n v.
Proof. unfold zrun; rewrite repeat_app,train_cat; intros ->. now destruct (train false true _ v). Qed.
Lemma srun_zrun m z v : srun m z=(v,[]) -> zrun m z=(v,[]).
Proof.
  intro H; unfold srun in H. rewrite <- (app_nil_r z). unfold zrun; rewrite train_app,H. cbn [train]; now rewrite app_nil_r.
Qed.

Lemma level_exit q j z v i s : zrun (3+j) z=(v,[]) -> act true T1 v=(i,Some s) ->
  c0 -->* rec (UU 0 (relay q++z)) ->
  match s with T0=>True | T1=>halts tm c0 | T2=>
    c0 -->* rec (UU 0 (repeat Lb (delay q j)++image^^q++i++[La;La])) end.
Proof.
  intros M I H. pose proof (emit q j) as R; unfold srun in R; unfold zrun in M.
  assert (A:zrun (delay q j) (relay q++z)=(ready^^q++v,[]))
    by (unfold zrun; now rewrite train_app,R,M).
  apply (zrun_reach _ 0) in A; rewrite Nat.add_0_r in A.
  pose proof (record_exit (delay q j) (ready^^q++v) (image^^q++i) s) as E.
  rewrite image_law,I in E; specialize (E eq_refl). destruct s; cbn [exits] in E.
  - exact Logic.I.
  - eapply halts_evstep; [exact E|eapply evstep_trans; eassumption].
  - rewrite <-app_assoc in E. eapply evstep_trans; [exact H|eapply evstep_trans; eassumption].
Qed.

(* At raw step 589507 the first long relay is followed by these short gaps. *)
Definition Z0_1 := flat_map (fun n=>repeat Lb n++[La]) [2;3;3;2;3;3;2;3;4;3;3;3;3;3;0].
Lemma packets_rep sh l u V : packets sh l u = (V, l) -> forall c, packets sh l (u^^c) = (V^^c, l).
Proof.
  intros H. induction c as [|c IH]; cbn [lpow].
  - apply packets_nil.
  - rewrite (packets_app sh), H, IH. reflexivity.
Qed.

(* A period restores R and emits l. These signals cross V unchanged and
   turn F U into V F. Thus R V is again a source for the very same rule. *)
Ltac solve_runs :=
  unfold srun in *; repeat first [assumption | reflexivity |
    match goal with H:thru ?l ?a=(?v,?t) |- context [thru ?l (?a++?r)] =>
      rewrite (thru_app l a r),H; cbn [train pulse]
    | H:thru ?l ?a=_ |- context [thru ?l ?a] => rewrite H end].
Lemma front_gen p l F U V x :
  thru l (F++U)=(V++F,[]) -> thru l V=(V,l) ->
  forall j R, srun p R=(R,l) ->
  srun (p*j) (R++F++U^^j++x)=(R++V^^j++F++x,[]).
Proof.
  intros HF HV. induction j as [|j IH]; intros R HR; [rewrite Nat.mul_0_r; reflexivity|].
  rewrite Nat.mul_succ_r, Nat.add_comm, srun_add.
  change (U^^(S j)) with (U++U^^j). rewrite <- (app_assoc U), (app_assoc F U).
  assert (A:srun p (R++(F++U)++U^^j++x)=(R++(V++F)++U^^j++x,[])) by solve_runs.
  rewrite A. cbn [lpow]. rewrite <- !app_assoc, (app_assoc R V), IH by solve_runs.
  now rewrite <-app_assoc.
Qed.

(* Nine finite copies are kept in the literal immediately preceding a
   variable power. The rest is a marker: no scan may peel even one copy
   from it. Its index names an entry of the NatMod overflow history. *)
Import NArith NatMod_v2 NatModTactics.
Local Open Scope nat_scope.
Definition val h := Neval (Nevals h).
Record item := Cell { body:list L2; exponent:option nat }.
Notation Run u i := (Cell u (Some i)).
Notation Lit u := (Cell u None).
Definition copies h i := match i with Run u j=>u^^(val h (Nvar j)) | Lit u=>u end.
Definition den h := flat_map (copies h).
Lemma den_app h a b : den h (a++b)=den h a++den h b.
Proof. apply flat_map_app. Qed.
Definition states_eq (x y:list St) : {x=y}+{x<>y}. Proof. repeat decide equality. Defined.
Definition tape_eq (a b:list item) : {a=b}+{a<>b}. Proof. repeat decide equality. Defined.
Definition stable e l r := match e : option nat with None=>true | Some _=>if states_eq l r then true else false end.
Fixpoint pass sh l w : option (list item*list St) := match w with
| []=>Some([],l) | Cell u e::t=>let '(v,r):=packets sh l u in
  if stable e r l then option_map (fun z=>(Cell v e::fst z,snd z)) (pass sh r t) else None end.
Lemma pass_sound h sh w : forall l z r, pass sh l w=Some(z,r) -> packets sh l (den h w)=(den h z,r).
Proof.
  induction w as [|[u e] t IH]; intros l z r E; cbn [pass] in E; [inversion E; subst; apply packets_nil|].
  destruct (packets sh l u) as [v a] eqn:T; destruct (stable e a l) eqn:F; [|discriminate].
  destruct (pass sh a t) as [[b o]|] eqn:D; inversion E; subst.
  destruct e; cbn [den flat_map copies]; rewrite (packets_app sh).
  - cbn [stable] in F; destruct (states_eq a l); [subst a|discriminate].
    now rewrite (packets_rep _ _ _ _ T),(IH _ _ _ D).
  - now rewrite T,(IH _ _ _ D).
Qed.
(* Search only handles certified moves. Their law composes in time and
   is parametric in the history, so no enormous natural is evaluated. *)
Record move w := Move { time:Nexpr; dest:list item; law:forall h,
  zrun (val h time) (den h w)=(den h dest,[]) }.
Arguments Move {w}. Arguments time {w}. Arguments dest {w}. Arguments law {w}.
Definition join {w} (a:move w) (b:move (dest a)) : move w.
Proof.
  refine (Move (time a+time b)%Nexpr (dest b) _); intro h.
  change (zrun (val h (time a)+val h (time b)) (den h w)=(den h (dest b),[])).
  now rewrite (zrun_add _ _ _ _ (law a h)),(law b h).
Defined.

Definition sweep d w : option {v | forall h, zrun d (den h w)=(den h v,[])}.
Proof.
  destruct (pass false (repeat T1 d) w) as [[a t]|] eqn:P; [|exact None].
  destruct (train false true t []) as [z [|s l]] eqn:F; [|exact None].
  refine (Some (exist _ (a++[Lit z]) _)); intro h. rewrite <- (app_nil_r (den h w)).
  unfold zrun. rewrite train_app,(pass_sound h _ _ _ _ _ P),F,den_app.
  cbn [den flat_map copies]; now rewrite app_nil_r.
Defined.
Definition finite (d:nat) w : option (move w).
Proof.
  destruct (sweep d w) as [[v H]|]; [|exact None].
  refine (Some (Move (Nnatc d) v _)); intro h.
  unfold val,Nnatc; cbn [Neval]; rewrite Nat2N.id; apply H.
Defined.

Lemma exit_sound h w a s : pass true [T1] w=Some(a,[s]) ->
  act true T1 (den h w)=(den h a,Some s).
Proof.
  intro P. pose proof (pass_sound h _ _ _ _ _ P) as A. cbn [train pulse] in A.
  destruct (act true T1 (den h w)) as [v [t|]]; inversion A; reflexivity.
Qed.

Fixpoint merge w := match w with
| []=>[] | Run u j::t=>Run u j::merge t
| Lit u::t=>match merge t with Lit v::r=>Lit (u++v)::r | r=>Lit u::r end end.
Lemma merge_sound h w : den h (merge w)=den h w.
Proof.
  induction w as [|[u [i|]] t IH]; cbn [merge den flat_map copies]; [reflexivity|now rewrite IH|].
  destruct (merge t) as [|[v [j|]] r]; cbn [den flat_map copies] in *; rewrite <-IH; now rewrite <-?app_assoc.
Qed.
Definition stream_eq (a b:list L2*list St) : {a=b}+{a<>b}. Proof. repeat decide equality. Defined.

(* Split the literal at the collision into a restored prefix and a
   travelling front f. Only the period action on f u and on v is needed. *)
Definition pump (p i k:nat) input : option (move input).
Proof.
  pose (w:=merge input).
  destruct (skipn i w) as [|[x [m|]] t] eqn:D; [exact None|exact None|].
  destruct t as [|[u [j|]] rest]; [exact None| |exact None].
  pose (n:=length x-k); pose (r:=firstn i w++[Lit (firstn n x)]); pose (f:=skipn n x).
  destruct (pass false (repeat T1 p) r) as [[a l]|] eqn:E; [|exact None].
  destruct (tape_eq a r) as [A|]; [|exact None].
  pose (v:=firstn (length u) (fst (thru l (f++u)))).
  destruct (stream_eq (thru l (f++u)) (v++f,[])) as [F|]; [|exact None].
  destruct (stream_eq (thru l v) (v,l)) as [V|]; [|exact None].
  refine (Some (Move (Nnatc p*Nvar j)%Nexpr (r++Run v j::Lit f::rest) _)); intro h.
  unfold val at 1; cbn [Neval Nnatc]; rewrite Nat2N.id, <- (merge_sound h input).
  fold w; subst a. apply (pass_sound h) in E.
  apply srun_zrun. rewrite den_app; cbn [den flat_map copies].
  replace (den h w) with (den h r++f++u^^(val h (Nvar j))++den h rest).
  - exact (front_gen _ _ _ _ _ _ F V _ _ E).
  - unfold r,f. pose proof (firstn_skipn i w) as T; rewrite D in T; rewrite <-T at 2.
    rewrite !den_app; cbn [den flat_map copies]; rewrite app_nil_r, <-app_assoc.
    now rewrite (app_assoc (firstn n x) (skipn n x)),firstn_skipn.
Defined.

(* A probe is just a choice of a verified transition. Failure to find one
   is not evidence of halting: the terminal sweep is checked separately. *)
Fixpoint choose {A B} (f:A->option B) l := match l with []=>None | d::t=>
  match f d with Some x=>Some x | None=>choose f t end end.

Definition try_front p i w d := match finite d w with Some a=>
  option_map (join a) (choose (fun k=>pump p i k (dest a)) (seq 0 12))
  | None=>None end.
Definition front p i w :=
  let g:=length (body (nth i (merge w) (Lit []))) in let b:=p*(g-11)/12 in
  choose (try_front p i w) [b; b+p/4; b-p/4; b-p; b+p/12].
Fixpoint remaining fuel w := match fuel with 0=>0 | S k=>
  match pulse false true T1 w with (z,None)=>S (remaining k z) | _=>0 end end.
Definition terminal w := finite (remaining 8000 (den [] w)) w.
Fixpoint travel depth p i w : option (move w) := match depth with
| 0=>terminal w | S n=>match front p i w with Some a=>
  option_map (join a) (travel n p (2+i) (dest a))
  | None=>terminal w end end.

Definition cap := (2^128)%N.
Definition digit (h:list Nexpr) := match h with []=>Nnatc 34 | _=>Nvar 0 end.
Definition kexpr h (t:Nexpr) := (((3*t+11)*4^(9+digit h)-2)/3)%Nexpr.
Definition shift i := match i with Lit u=>Lit u | Run u j=>Run u (S j) end.
Lemma shifted k h w : den (k::h) (map shift w)=den h w.
Proof. induction w as [|[u [j|]] w IH]; cbn [map den shift flat_map copies]; now rewrite ?IH. Qed.
Definition prefix_run (h:list Nexpr) := match h with
| []=>[Lit (image^^43)] | _=>[Lit (image^^9);Run image 0] end.
Lemma prefix_value h : den h (prefix_run h)=image^^(9+val h (digit h)).
Proof. destruct h; [reflexivity|]. cbn [prefix_run digit den flat_map copies]; rewrite app_nil_r,lpow_add; reflexivity. Qed.
Definition spill h r img := Lit (repeat Lb r)::prefix_run h++img++[Lit [La;La]].
(* NatMod checks both the residue and that the quotient can spare the
   nine literal blocks. Neither check evaluates the tower itself. *)
Lemma zone h r img k q : Nmod'' cap k h 12=Some r -> Nsubge cap (k/12)%Nexpr h 9=Some q ->
  repeat Lb (val h k)++image^^(9+val h (digit h))++den h img++[La;La] =
  relay (9+val h q)++den h (spill h r img).
Proof.
  intros R Q; apply Nexpr_div_mod_v2 in R; apply Nexpr_sub_v1 in Q.
  change (val h k/12=9+val h q) in Q.
  replace (val h k) with (12*(9+val h q)+r) by (unfold val in *; lia).
  unfold relay,spill. rewrite repeat_app; cbn [den flat_map copies].
  now rewrite !den_app,prefix_value, <- !app_assoc.
Qed.
Definition live h w := c0 -->* rec (UU 0 (relay (9+val h (digit h))++den h w)).
(* Stop only at an actual T1 exit. A missing move, residue or fuel cannot
   certify a halt. The new period is only a hint for the next search. *)
Fixpoint check fuel h w p := match fuel with 0=>false | S n=>
  match sweep 3 w with None=>false | Some u=>match travel (length h-1) p 0 (proj1_sig u) with
  | Some a=>match pass true [T1] (dest a) with
    | Some(_, [T1])=>true | Some(v,[T2])=>let k:=kexpr h (time a) in
      match Nmod'' cap k h 12, Nsubge cap (k/12)%Nexpr h 9 with | Some r,Some q=>
        check n (q::h) (map shift (merge (spill h r v))) (if Nat.eqb r 2 then 24 else 96)
      | _,_=>false end | _=>false end | None=>false end end end.
Lemma check_sound n : forall h w p, check n h w p=true -> live h w -> halts tm c0.
Proof.
  induction n as [|n IH]; intros h w p; cbn [check]; [discriminate|].
  destruct (sweep 3 w) as [[u U]|]; [|discriminate]; cbn [proj1_sig].
  destruct (travel _ p 0 u) as [[t v L]|]; [|discriminate]; cbn [time dest].
  specialize (L h) as M; rewrite <- (zrun_add _ _ _ _ (U h)) in M.
  destruct (pass true [T1] v) as [[a [|s l]]|] eqn:P; try discriminate.
  destruct l; [|destruct s; discriminate]. intros C H.
  pose proof (level_exit _ _ _ _ _ _ M (exit_sound h _ _ _ P) H) as G.
  destruct s; [discriminate|exact G|].
  destruct (Nmod'' cap _ h 12) as [r|] eqn:R; [|discriminate].
  destruct (Nsubge cap _ h 9) as [q|] eqn:Q; [|discriminate].
  eapply IH; [exact C|]. unfold live; rewrite shifted,merge_sound.
  change (delay _ _) with (val h (kexpr h t)) in G.
  now rewrite (zone _ _ _ _ _ R Q) in G.
Qed.
Lemma start : live [] [Lit Z0_1].
Proof. eapply without_counter; apply (multistep_c_spec tm (589*1000+507)); vm_check_eq. Qed.
Theorem halt : halts tm c0.
Proof. eapply (check_sound 25 _ _ 96); [|exact start]; vm_check_eq. Qed.
End TM1.

