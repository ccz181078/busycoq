(* Optimized BB(6) enumeration.  All heuristic choices are outside the
   logical preconditions of the deciders.  No enumeration is run here. *)
From Coq Require Import List String ZArith Lia.
Require Uint63 Sint63.
From BusyCoq Require Individual62 TC62 DHTM HashTable CTL62 Inductive62
  RRBA TMAddOneSymbol RWLAcc62 Enumerate62 Eqb.
Require Import EnumerateQueue EnumerateInstance Enumerate62Proof.
Import ListNotations.

Module Enumerate62Fast.

(* Backward reasoning. A match must be impossible for every history of
   length n, and the first n forward steps must actually exist. *)
Module FastBR.
Import BusyCoq.Individual62 PrimInt63.
Local Close Scope sym_scope.
Local Open Scope uint63_scope.

(* The nearest known symbol occupies the low pair of bits; 00 is
   unconstrained. The current square stays outside both stacks. *)
Definition digit (s:sym) : int := match s with S0 => 1 | S1 => 2 end.
Definition push (x:int) s := Uint63.add (Uint63.lsl x 2) (digit s).
Definition pop (x:int) := Uint63.lsr x 2.
Definition conflict (x:int) s :=
  Uint63.eqb (Uint63.land x 3) (match s with S0 => 2 | S1 => 1 end).

Inductive edge := Edge (q:state) (s w:sym) (d:dir).
Inductive index := Tab (a b c d e f stop:list edge).
Definition get t key :=
  let '(Tab a b c d e f h) := t in
  match key with
  | Some A => a | Some B => b | Some C => c | Some D => d
  | Some E => e | Some F => f | None => h
  end.
Definition add_edge t key x :=
  let '(Tab a b c d e f h) := t in
  match key with
  | Some A => Tab (x::a) b c d e f h
  | Some B => Tab a (x::b) c d e f h
  | Some C => Tab a b (x::c) d e f h
  | Some D => Tab a b c (x::d) e f h
  | Some E => Tab a b c d (x::e) f h
  | Some F => Tab a b c d e (x::f) h
  | None => Tab a b c d e f (x::h)
  end.

Definition slots := [(A,S0);(A,S1);(B,S0);(B,S1);(C,S0);(C,S1);
                     (D,S0);(D,S1);(E,S0);(E,S1);(F,S0);(F,S1)].
Fixpoint build (tm:TM) qs :=
  match qs with
  | [] => Tab [] [] [] [] [] [] []
  | (q,s)::xs =>
    let t := build tm xs in
    match tm (q,s) with
    | Some (w,d,p) => add_edge t (Some p) (Edge q s w d)
    | None => add_edge t None (Edge q s S0 L)
    end
  end.
Fixpoint every (test:edge -> bool) xs :=
  match xs with
  | [] => true
  | x::tl => if test x then every test tl else false
  end.

Fixpoint cut (t:index) n q s (l r:int) :=
  match n with
  | O => false
  | S k =>
    every (fun x =>
      let '(Edge p b w d) := x in
      match d with
      | L => if conflict r w then true else cut t k p b (push l s) (pop r)
      | R => if conflict l w then true else cut t k p b (pop l) (push r s)
      end) (get t (Some q))
  end.

Definition backward (tm:TM) n :=
  let t := build tm slots in
  every (fun x => let '(Edge q s _ _) := x in cut t n q s 0 0) (get t None).

(* Keep the small forward prefix purely computational. *)
Fixpoint prefix (tm:TM) n c : bool :=
  match n with
  | O => true
  | S k =>
    match cstep tm c with
    | inleft (exist _ c' _) => prefix tm k c'
    | inright _ => false
    end
  end.

Definition decide (tm:TM) (n:nat) :=
  if backward tm n then
    if Nat.leb n 31 then prefix tm n starting else false
  else false.
Local Close Scope uint63_scope.
Local Notation val := Uint63.to_Z.
Local Open Scope Z_scope.

Lemma pushed x s : val x < 2^61 ->
  val (push x s) = val (digit s) + val x * 4.
Proof.
  intros H. pose proof (Uint63.to_Z_bounded x).
  assert (D: 1 <= val (digit s) <= 2) by (destruct s; vm_compute; intuition congruence).
  unfold push. rewrite Uint63.add_spec, Uint63.lsl_spec.
  change (2 ^ val 2%uint63) with 4. change Uint63.wB with (2^63).
  rewrite (Z.mod_small (val x * 4)) by lia. rewrite Z.mod_small by lia. lia.
Qed.

Lemma pop_push x s : val x < 2^61 ->
  pop (push x s) = x /\ conflict (push x s) s = false.
Proof.
  intros H. assert (D: 1 <= val (digit s) <= 2) by (destruct s; vm_compute; intuition congruence).
  split.
  - apply Uint63.to_Z_inj. unfold pop.
    rewrite Uint63.lsr_spec, pushed by assumption.
    change (2 ^ val 2%uint63) with 4.
    rewrite Z.div_add by lia. rewrite Z.div_small by lia. lia.
  - assert (K: land (push x s) 3%uint63 = digit s).
    { apply Uint63.to_Z_inj. rewrite Uint63.land_spec', pushed by assumption.
      change (val 3%uint63) with (Z.ones 2).
      rewrite Z.land_ones by lia. change (2^2) with 4.
      rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. reflexivity. }
    unfold conflict. rewrite K. destruct s; reflexivity.
Qed.

(* The depth d already traversed bounds the number of known cells. *)
Inductive fits : int -> side -> Prop :=
| gap l : fits 0%uint63 l
| more x s l : val x < 2^61 -> fits x l -> fits (push x s) (Cons s l).
Definition bound (d:nat) x := val x < 4^Z.of_nat d.
Definition ok d x l := bound d x /\ fits x l.

Lemma put_ok d x l : (d < 31)%nat -> ok d x (tl l) ->
  ok (S d) (push x (hd l)) l.
Proof.
  destruct l as [s l]. intros H [B F]. unfold bound in *.
  assert (K : val x < 2^61).
  { eapply Z.lt_le_trans; [exact B|].
    change (2^61) with (4^30*2).
    assert (4^Z.of_nat d <= 4^30) by (apply Z.pow_le_mono_r; lia). lia. }
  split.
  - unfold bound. rewrite pushed, Nat2Z.inj_succ, Z.pow_succ_r by lia.
    assert (D: val (digit s) <= 2) by (destruct s; vm_compute; discriminate).
    cbn [hd]. lia.
  - constructor; assumption.
Qed.

Lemma take_ok d x s l : ok d x (Cons s l) ->
  conflict x s = false /\ ok (S d) (pop x) l.
Proof.
  intros [B F]. assert (K:bound (S d) (pop x)).
  { unfold bound, pop in *. rewrite Uint63.lsr_spec, Nat2Z.inj_succ, Z.pow_succ_r by lia.
    change (2^val 2%uint63) with 4. pose proof (Uint63.to_Z_bounded x). lia. }
  inversion F; subst.
  - split; [destruct s; reflexivity|]. split; [assumption|apply gap].
  - match goal with H: val ?p < _ |- _ => destruct (pop_push p s H) as [E C] end.
    split; [assumption|]. split; [assumption|]. now rewrite E.
Qed.

Lemma every_in f xs e : every f xs = true -> In e xs -> f e = true.
Proof.
  induction xs; cbn; [tauto|]. destruct (f a) eqn:E; [|discriminate].
  intros H [<-|K]; auto.
Qed.

Lemma added t i j x y : In y (get t j) \/ (i=j /\ x=y) ->
  In y (get (add_edge t i x) j).
Proof.
  destruct t, i as [[]|], j as [[]|]; simpl; intuition congruence.
Qed.

Definition dst (op:option (sym*dir*state)) :=
  match op with None => None | Some (_,_,p) => Some p end.
Definition src q s (op:option (sym*dir*state)) :=
  match op with None => Edge q s S0 L | Some (w,d,_) => Edge q s w d end.

Lemma incoming (tm:TM) q s :
  In (src q s (tm (q,s))) (get (build tm slots) (dst (tm (q,s)))).
Proof.
  assert (H: In (q,s) slots) by (destruct q,s; simpl; tauto).
  revert H. generalize slots. intros xs. induction xs as [|[p b] xs IH]; [simpl; tauto|].
  simpl. intros [K|K].
  - injection K as -> ->.
    match goal with |- context [get (match ?op with _ => _ end) _] =>
      change (src q s (tm (q,s))) with (src q s op);
      change (dst (tm (q,s))) with (dst op);
      destruct op as [[[w d] u]|]
    end; apply added; right; split; reflexivity.
  - match goal with |- context [get (match ?op with _ => _ end) _] =>
      destruct op as [[[w d] u]|]
    end; apply added; left; now apply IH.
Qed.

Local Open Scope nat_scope.
Lemma cut_ok (tm:TM) n d c q l s r x y :
  d+n <= 31 ->
  c -[tm]->> n / (q;; l {{s}} r) ->
  ok d x l -> ok d y r ->
  cut (build tm slots) n q s x y = true -> False.
Proof.
  revert d q l s r x y. induction n; intros d q l s r x y D R X Y H; [discriminate|].
  apply multistep_last in R as [u [R T]].
  cbn [cut] in H. inversion T; subst.
  all: pose proof (incoming tm q2 s2) as P;
       match type of P with In (src _ _ ?op) _ => change op with (tm (q2,s2)) in P end;
       rewrite H2 in P;
       cbn [src dst] in P; apply (every_in _ _ _ H) in P; cbn beta iota in P.
  - apply take_ok in Y as [K Y]. rewrite K in P.
    eapply IHn with (d:=S d); [|exact R|eapply put_ok; [|exact X]|exact Y|exact P]; lia.
  - apply take_ok in X as [K X]. rewrite K in P.
    eapply IHn with (d:=S d); [|exact R|exact X|eapply put_ok; [|exact Y]|exact P]; lia.
Qed.

Lemma prefix_ok tm n c : prefix tm n c = true ->
  exists z, lift c -[tm]->> n / z.
Proof.
  revert c. induction n; intro c; cbn [prefix].
  - eauto.
  - destruct (cstep tm c) as [[u H]|]; [|discriminate].
    intros K. apply IHn in K as [z K]. exists z. econstructor; eauto.
Qed.

Theorem decide_spec tm n : decide tm n = true -> ~ halts tm c0.
Proof.
  unfold decide, backward.
  destruct (every _ _) eqn:H; [|discriminate].
  destruct (Nat.leb n 31) eqn:B; [|discriminate]. apply Nat.leb_le in B.
  intros P [k K]. apply prefix_ok in P as [z P]. rewrite lift_starting in P.
  pose proof (within_halt _ _ _ _ _ K P) as D.
  destruct K as [[q [[l s] r]] [R F]]. cbn [halted] in F.
  apply (rewind_split' (k-n) n) in R as [c [_ R]]; [|lia].
  pose proof (incoming tm q s) as J.
  match type of J with In (src _ _ ?op) _ => change op with (tm (q,s)) in J end.
  rewrite F in J. cbn [dst src] in J. apply (every_in _ _ _ H) in J.
  eapply cut_ok with (d:=0); [|exact R| | |exact J].
  - exact B.
  - split; [vm_compute; reflexivity|constructor].
  - split; [vm_compute; reflexivity|constructor].
Qed.
End FastBR.

(* Initial TC with bounded stacks, interleaved with backward reasoning. *)
Module FastTC.
Import BusyCoq.Individual62 BusyCoq.TC62 PrimInt63.
Module BC := BoundedConfig.
Local Close Scope sym_scope.
Local Open Scope uint63_scope.

(* One sentinel above the visited cells; r is the side being read.
   On r=1 the head is just outside the visited interval. *)
Definition rd (r:int) := if Uint63.eqb r 1 then S0 else
  if Uint63.bit r 0 then S1 else S0.
Definition pop (r:int) := if Uint63.eqb r 1 then 1 else lsr r 1.
Definition push (x:int) s :=
  match s with S0 => lsl x 1 | S1 => lor (lsl x 1) 1 end.
Definition room (x:int) := Uint63.ltb x 0x4000000000000000.

Inductive edge := Hit (q:state) (d:dir) (at_time back:int).
Inductive config := At (l r:int) (q:state) (d:dir).
Inductive result :=
  | Exit (ans:DecideResult) (log:list edge)
  | More (c:config) (clock:int) (log:list edge).

Fixpoint common (fuel:nat) (a b:int) : list sym :=
  match fuel with
  | O => []
  | S n =>
    if Uint63.eqb a 1 then [] else
    if Uint63.eqb b 1 then [] else
    if BB62.sym_eqb (rd a) (rd b)
    then rd a :: common n (pop a) (pop b)
    else []
  end.

Fixpoint starts (u v:list sym) :=
  match u,v with
  | [],_ => true
  | _::_,[] => false
  | a::t,b::w => if BB62.sym_eqb a b then starts t w else false
  end.

(* Old snapshots only propose candidates; correctness never trusts them. *)
Definition replay (tm:TM) q d (u:list sym) (n:nat) (period:int) :=
  let c := BC.Build_T u (List.repeat S0 n) q d in
  match BC.progress tm c (Uint.to_N period) with
  | inl (BC.Build_T l [] q' d') =>
    if BB62.q_eqb q q' then if dir_eqb d d' then starts u l else false else false
  | _ => false
  end.

Fixpoint check tm q d t l (hs:list edge) (n:nat) :=
  match hs with
  | [] => false
  | Hit p e s b :: h =>
    if dir_eqb d e then
      if (if BB62.q_eqb q p then replay tm q d (common 62 l b) n (sub t s) else false)
      then true else check tm q d t l h (S n)
    else false
  end.

Definition same c l r q d :=
  let '(At a b p e) := c in
  if Uint63.eqb r b then if Uint63.eqb l a then
    if BB62.q_eqb q p then dir_eqb d e else false else false else false.

Fixpoint scan (tm:TM) (anchor:config) (n:nat) (t l r:int) (q:state) (d:dir) (hs:list edge) : result :=
  match n with
  | O => More (At l r q d) t hs
  | S k =>
    let edge := Uint63.eqb r 1 in
    let log := if edge then Hit q d t l :: hs else hs in
    let a := rd r in
    match tm (q,a) with
    | None => Exit (Halt (q,a)) log
    | Some (w,e,p) =>
      if (if edge then check tm q d t l hs 1%nat else false) then Exit NonHalt log else
      let straight := dir_eqb d e in
      let x := if straight then l else pop r in
      let y := if straight then pop r else l in
      if room x then
        let z := push x w in
        if same anchor z y p e then Exit NonHalt log else
        scan tm anchor k (add t 1) z y p e log
      else Exit Unknown log
    end
  end.

Definition start := More (At 1 1 A R) 0 [].
Definition stretch tm n x :=
  match x with
  | More (At l r q d as c) t hs => scan tm c n t l r q d hs
  | _ => x
  end.
Definition rest tm x := stretch tm 40 (stretch tm 200 (stretch tm 100 (stretch tm 50 x))).
Definition br (tm:TM) depth x :=
  match x with
  | More _ _ hs => if FastBR.decide tm depth then Exit NonHalt hs else x
  | _ => x
  end.
Definition answer x := match x with Exit a _ => a | More _ _ _ => Unknown end.
Definition history x := match x with Exit _ hs | More _ _ hs => hs end.
Definition early tm depth := rest tm (br tm depth (stretch tm 50 start)).
Local Close Scope uint63_scope.
Import TC62.TM.
Local Close Scope string_scope.
Local Open Scope list_scope.
Local Notation val := Uint63.to_Z.
Local Open Scope Z_scope.

Fixpoint rep (x:int) (u:list sym) :=
  match u with
  | [] => x=1%uint63
  | a::v => 1 < val x /\ rd x=a /\ rep (pop x) v
  end.

Lemma put x u w : room x=true -> rep x u -> rep (push x w) (w::u).
Proof.
  intros B H. unfold room in B. apply Uint63.ltb_spec in B.
  change (val 0x4000000000000000%uint63) with (2^62) in B.
  assert (A:1<=val x).
  { destruct u; cbn [rep] in H; [subst; reflexivity|lia]. }
  assert (P:val (push x w) = val x*2 + match w with S0 => 0 | S1 => 1 end).
  { assert (D:val (lsl x 1) = val x*2).
    { clear H. rewrite Uint63.lsl_spec. change (2^val 1%uint63) with 2.
      change Uint63.wB with (2^63). apply Z.mod_small; lia. }
    destruct w; cbn [push]; [rewrite D;lia|].
    rewrite Uint63.lor_spec', D. destruct (val x) as [|p|]; [lia| |lia].
    rewrite Z.mul_comm, Z.add_comm, Z.lor_comm. destruct p; reflexivity. }
  assert (G:1 < val (push x w)) by (destruct w; lia).
  assert (E:Uint63.eqb (push x w) 1=false).
  { destruct (Uint63.eqbP (push x w) 1); [|reflexivity].
    rewrite e in G. change (val 1%uint63) with 1 in G; lia. }
  cbn [rep]. unfold rd at 1, pop at 1. rewrite E.
  split; [assumption|]. split.
  - pose proof (Uint63.bit_0_spec (push x w)) as K. rewrite P in K.
    destruct (Uint63.bit (push x w) 0%uint63), w; try reflexivity; cbn [Uint63.b2i] in K;
      rewrite ?Uint63.to_Z_0, ?Uint63.to_Z_1 in K; lia.
  - assert (R:lsr (push x w) 1=x).
    { apply Uint63.to_Z_inj. rewrite Uint63.lsr_spec,P.
      change (2^val 1%uint63) with 2. destruct w; lia. }
    now rewrite R.
Qed.
Local Close Scope Z_scope.
Lemma take x u : rep x u -> rd x = List.hd S0 u /\ rep (pop x) (List.tl u) /\
  (Uint63.eqb x 1 = true <-> u=[]).
Proof.
  destruct u; cbn [rep]; [intros ->; repeat split|].
  intros [A [B C]]. split; [exact B|]. split; [exact C|].
  rewrite Uint63.eqb_spec. split; [intros ->|discriminate].
  change (1 < 1)%Z in A; lia.
Qed.

Lemma unique x u v : rep x u -> rep x v -> u=v.
Proof.
  revert x v; induction u; intros x v H K.
  - symmetry. apply (proj2 (proj2 (take _ _ K))). cbn [rep] in H. now subst x.
  - destruct (take _ _ H) as [H1 [H2 H3]], (take _ _ K) as [K1 [K2 K3]].
    destruct v; [intuition discriminate|].
    simpl in H1,K1. f_equal; [congruence|eauto].
Qed.

Lemma common_prefix u a b n : rep a u -> exists w, u=common n a b ++ w.
Proof.
  revert u a b; induction n as [|n IHn]; intros; cbn [common]; [now exists u|].
  destruct (take _ _ H) as [A [B C]].
  destruct (Uint63.eqb a 1); [now exists u|]. destruct (Uint63.eqb b 1); [now exists u|].
  destruct (BB62.sym_eqb (rd a) (rd b)); [|now exists u].
  destruct u; [pose proof (proj2 C eq_refl); discriminate|].
  destruct (IHn _ _ (pop b) B) as [w E]. exists w; simpl in *. congruence.
Qed.

Lemma starts_spec u v : starts u v=true -> exists w, v=u++w.
Proof.
  revert v. induction u; intros [|b v]; cbn [starts]; try discriminate; try solve [eexists;reflexivity].
  destruct (BB62.sym_eqb_spec a b); [subst|discriminate].
  intro H. destruct (IHu v H) as [w ->]. now exists w.
Qed.
Section Machine.
Variable tm:TM.
Local Notation cfg u v q d := (BC.to_config' (BC.Build_T u v q d)).
Lemma replay_ok u v q d n p : replay tm q d u n p=true ->
  ~halts tm (cfg (u++v) [] q d).
Proof.
  unfold replay.
  pose proof (BoundedConfig_progress_spec tm (BC.Build_T u (List.repeat S0 n) q d) (Uint.to_N p)) as P.
  destruct (BC.progress _ _ _) as [[l [|] s e]|]; try discriminate.
  destruct (BB62.q_eqb_spec q s); [subst s|discriminate].
  destruct (dir_eqb_spec d e); [subst e|discriminate].
  intros H. apply starts_spec in H as [w ->].
  destruct d; cbn [BC.to_config' BC.to_config] in *; rewrite Str_app_assoc.
  - eapply progress_nonhalt_simple with (C:=fun t => const s0 <{{q}} u *> t).
    intros t. exists (w *> t). specialize (P (const s0) t).
    now rewrite !Str_app_assoc, repeat_s0_const_s0 in P.
  - eapply progress_nonhalt_simple with (C:=fun t => t <* u {{q}}> const s0).
    intros t. exists (w *> t). specialize (P t (const s0)).
    now rewrite !Str_app_assoc, repeat_s0_const_s0 in P.
Qed.

Lemma check_ok x u q d t hs n : rep x u -> check tm q d t x hs n=true ->
  ~halts tm (cfg u [] q d).
Proof.
  intros R. revert n. induction hs as [|[s e a b] hs IH]; intros n; cbn [check]; [discriminate|].
  destruct (dir_eqb d e); [|discriminate]. destruct (BB62.q_eqb q s); [|apply IH].
  destruct (replay _ _ _ _ _ _) eqn:E; [|apply IH].
  destruct (common_prefix _ _ b 62 R) as [w ->]. intros _. eapply replay_ok; exact E.
Qed.

Definition view c y :=
  let '(At a b p e) := c in
  exists u v, rep a u /\ rep b v /\ y=cfg u v p e.

Definition valid z :=
  match z with
  | Exit NonHalt _ => ~halts tm c0
  | Exit (Halt h) _ => halts_at_trans tm c0 h
  | Exit Unknown _ => True
  | More c _ _ => exists y, view c y /\ c0 -[tm]->* y
  end.

Lemma same_ok c a b p e y z : same c a b p e=true ->
  view c y -> view (At a b p e) z -> y=z.
Proof.
  destruct c as [l r q d]; unfold same.
  destruct (Uint63.eqbP b r), (Uint63.eqbP a l), (BB62.q_eqb_spec p q),
           (dir_eqb_spec e d); try discriminate; subst.
  apply Uint63.to_Z_inj in e0,e1. subst.
  intros _ (u&v&H&K&->) (u'&v'&H'&K'&->).
  now rewrite (unique _ _ _ H H'),(unique _ _ _ K K').
Qed.

Lemma move l r u v q d w e p : rep l u -> rep r v ->
  tm (q,rd r)=Some (w,e,p) ->
  let x:=if dir_eqb d e then l else pop r in
  let y:=if dir_eqb d e then pop r else l in
  room x=true -> exists z, view (At (push x w) y p e) z /\ cfg u v q d -[tm]-> z.
Proof.
  intros U V E. destruct (take _ _ V) as [A [B _]]. rewrite A in E.
  destruct d,e; cbn [dir_eqb]; intro W; (eexists; split;
    [cbn [view]; do 2 eexists; split; [apply put; eassumption|]; split; [eassumption|reflexivity]
    |destruct v; constructor; exact E]).
Qed.

Lemma stop u v q d : tm (q,List.hd S0 v)=None ->
  c0 -[tm]->* cfg u v q d -> halts_at_trans tm c0 (q,List.hd S0 v).
Proof.
  intros E T. apply with_counter in T as [n R]. exists n.
  destruct v,d; cbn [BC.to_config'] in R; (econstructor; [exact R|exact E]).
Qed.

Lemma scan_ok a y n t l r q d hs :
  view a y -> c0 -[tm]->* y ->
  forall z, view (At l r q d) z -> y -[tm]->* z ->
  valid (scan tm a n t l r q d hs).
Proof.
  intros A R. revert t l r q d hs.
  induction n; intros t l r q d hs z Z P; cbn [scan].
  - exists z. split; [assumption|eapply evstep_trans; eauto].
  - destruct Z as (u&v&U&V&->).
    assert (M:c0 -[tm]->* cfg u v q d) by (eapply evstep_trans; eauto).
    destruct (tm (q,rd r)) as [[[w e] p]|] eqn:E.
    2: { cbn [valid]. rewrite (proj1 (take _ _ V)) in E |- *. now apply (stop u v q d). }
    destruct (if Uint63.eqb r 1 then check tm q d t l hs 1 else false) eqn:C.
    { destruct (Uint63.eqb r 1) eqn:F; [|discriminate].
      apply (proj2 (proj2 (take _ _ V))) in F. subst v.
      eapply multistep_nonhalt; [exact M|eapply check_ok; eassumption]. }
    destruct (room _) eqn:W; [|exact I].
    destruct (move _ _ _ _ _ _ _ _ _ U V E W) as (z&Z&S).
    destruct (same _ _ _ _ _) eqn:L.
    + pose proof (same_ok _ _ _ _ _ _ _ L A Z) as D. subst z.
      eapply multistep_nonhalt; [exact R|].
      eapply progress_nonhalt_simple with (C:=fun _:unit => y) (i0:=tt).
      intro. exists tt. eapply evstep_progress_trans; [exact P|now constructor].
    + eapply IHn; [exact Z|]. eapply evstep_trans; [exact P|eauto].
Qed.

Lemma stretch_ok n z : valid z -> valid (stretch tm n z).
Proof.
  destruct z as [|[l r q d] t hs]; [trivial|].
  intros (y&V&R). eapply scan_ok; [exact V|exact R|exact V|constructor].
Qed.

Lemma init_ok : valid start.
Proof. exists c0. split; [exists (@nil sym),(@nil sym);repeat split|constructor]. Qed.

Lemma br_ok n z : valid z -> valid (br tm n z).
Proof.
  destruct z as [|z t hs]; [trivial|]. cbn [br]. intros H.
  destruct (FastBR.decide tm n) eqn:E; [|exact H].
  intros (k&c&T&K). apply (FastBR.decide_spec _ _ E).
  exists k,c. split; [|assumption].
  clear -T. change (Individual62.Individual62.Enumerate.Permute.Flip.Compute.TM.multistep tm k c0 c).
  generalize dependent c0. intros x T. induction T; [constructor|].
  inversion H; subst; (econstructor; [constructor; eassumption|eassumption]).
Qed.

Theorem early_ok n : valid (early tm n).
Proof. unfold early, rest. repeat first [apply stretch_ok|apply br_ok]. apply init_ok. Qed.
End Machine.
End FastTC.

(* Three-grams of packed history cells. Soundness only requires the
   erasure map, not an injective representation of the DFA's states. *)
Module FastNG.
Import BusyCoq.Individual62 BusyCoq.DHTM BusyCoq.HashTable BusyCoq.CTL62 PrimInt63.
Local Infix "|||" := Uint63.lor (at level 50, left associativity).
Local Infix "&.&" := Uint63.land (at level 40, left associativity).
Local Close Scope sym_scope.
Local Open Scope uint63_scope.

(* Low bit: current symbol. Above it, most recent first, two full
   observations followed by a move-to-front list of 4 distinct
   observations. Each observation is a nonzero nibble. *)
Definition read (x:int) := if Uint63.bit x 0 then S1 else S0.
Definition write s h := match s with
  | S0 => lsl h 1 | S1 => lsl h 1 ||| 1 end.
Definition obs (q:state) s :=
  Uint63.add (match q with A => 1 | B => 3 | C => 5 | D => 7 | E => 9 | F => 11 end)
    (match s with S0 => 0 | S1 => 1 end).

(* Push h[1] into the LRU list h[2..5]. A hit on the last entry
   is indistinguishable from eviction. Vacant entries are zero. *)
Definition update q s h :=
  let y := lsr h 4 &.& 15 in
  let lo :=
    if Uint63.eqb y (lsr h 8 &.& 15) then 0xff else
    if Uint63.eqb y (lsr h 12 &.& 15) then 0xfff else
    if Uint63.eqb y (lsr h 16 &.& 15) then 0xffff else 0xfffff in
  let rest := (h &.& lo) ||| (lsr h 4 &.& (lxor lo 0xfffff)) in
  lsl rest 4 ||| obs q s.

Module Cell <: DHTM.Ctx.
Definition Q := state.
Definition Sym := int.
Definition q0 := A.
Definition s0 := 0.
Definition q_eqb := BB62.q_eqb.
Definition q_eqb_spec := BB62.q_eqb_spec.
Definition q_hash := BB62.q_hash.
Definition sym_eqb := Uint63.eqb.
Definition sym_eqb_spec := Uint63_K.K_eq_spec.
Definition sym_hash := Uint63_K.K_hash.
End Cell.

Definition lift (tm:TM) (p:state * int) :=
  let '(q,x) := p in
  let s := read x in
  match tm (q,s) with
  | None => None
  | Some (w,d,q') => Some (write w (update q s (lsr x 1)),d,q')
  end.

(* At most one new symbol per CTL step; zero denotes an empty slot.
   Only the forward direction of the interning table is needed. *)
Module Gram <: CTLCtx Uint63_K Cell.
Module M := HashMap Uint63_K Uint63_V.
Definition config_t := int.
Definition global_state_t := (M.hmap_t * int)%type.
Definition global_state_init (n:config_t) : global_state_t := (M.hmap_make n,1).
Definition dfa_state_0 := 0.
Definition dfa_trans (x y:int) (_:dir) (st:global_state_t) :=
  let '(tbl,next) := st in
  let prefix := lsl x 21 in
  match M.hmap_get y tbl with
  | Some i => (prefix ||| i,st)
  | None => (prefix ||| next,(M.hmap_set y next tbl,Uint63.add next 1))
  end.
End Gram.

Module C := CTL Uint63_K Cell Gram.
Definition decide (tm:TM) size :=
  C.CTL_decide_nonhalt (lift tm) C.TM.cc0 size size 3000%N.
Local Close Scope uint63_scope.
Module P := C.TM.
Module D := DHTMFromTM.DHTM.

Lemma read_write w h : read (write w h) = w.
Proof.
  destruct w; unfold read,write; try rewrite Uint63.lor_spec;
    rewrite Uint63.bit_lsl; reflexivity.
Qed.

Definition erase (x:P.DH_cconfig) : D.DH_cconfig :=
  let '(l,r,q,d) := x in (List.map read l,List.map read r,q,d).

Lemma erase_step tm c :
  D.DH_cconfig_step tm (erase c) =
  option_map erase (P.DH_cconfig_step (lift tm) c).
Proof.
  destruct c as [[[l [|m r]] q] d];
    cbn [erase D.DH_cconfig_step P.DH_cconfig_step List.map lift];
    change (read Cell.s0) with S0; change DHTMFromTM.TMCtx.s0 with S0;
    cbv beta iota zeta delta [DHTMFromTM.TMCtx.Q DHTMFromTM.TMCtx.Sym
      BB62.Q BB62.Sym Cell.Q Cell.Sym];
    match goal with |- context [tm ?p] =>
      destruct (tm p) as [[[w d'] q']|]; [destruct (dir_eqb d d')|]
    end; cbn [option_map erase List.map]; try rewrite read_write; reflexivity.
Qed.

Local Opaque C.CTL_decide_nonhalt.
Theorem decide_spec tm size : decide tm size = true ->
  ~ DHTMFromTM.TM.halts' tm DHTMFromTM.TM.c0.
Proof.
  intros H. apply DHTMFromTM.map_nonhalt. rewrite <- D.halts_halts'.
  unfold decide in H.
  pose proof (C.CTL_decide_nonhalt_spec (lift tm) P.cc0 size size 3000%N H) as NH.
  eapply D.step_nonhalt with (P:=fun c => exists x,
    D.DH_cconfig_to_config (erase x) = c /\ ~P.halts (lift tm) (P.DH_cconfig_to_config x)).
  2: exists P.cc0; split; [reflexivity|exact NH].
  intros c [x [<- N]].
  pose proof (P.DH_cconfig_step_spec (lift tm) x) as A0.
  pose proof (D.DH_cconfig_step_spec tm (erase x)) as B0.
  rewrite erase_step in B0. destruct (P.DH_cconfig_step (lift tm) x) as [y|].
  - eexists. split; [|exact B0]. exists y. split; [reflexivity|].
    intros [n [z [R K]]]. apply N. exists (S n),z. split; [econstructor; eauto|exact K].
  - exfalso. apply N. exists O, (P.DH_cconfig_to_config x). split; [constructor|exact A0].
Qed.
End FastNG.

(* Two and three symbols, and an optional position modulus estimated
   from a quadratic edge schedule. *)
Module PosNG.
Import BusyCoq.Individual62 BusyCoq.DHTM BusyCoq.HashTable BusyCoq.CTL62 PrimInt63 FastTC.
Local Close Scope sym_scope.
Local Open Scope uint63_scope.

(* The newest timestamp comes first. Ignore the initial cell (t=0)
   when checking for constant second differences at stride d. *)
Fixpoint until_time t hs :=
  match hs with
  | Hit _ _ a _ :: tail => if Uint63.leb a t then hs else until_time t tail
  | [] => []
  end.

Fixpoint equal_diffs k a b c last :=
  match a,b,c with
  | Hit _ _ x _ :: u, Hit _ _ y _ :: v, Hit _ _ z _ :: w =>
    if Uint63.eqb z 0 then false else
    let diff := sub (add x z) (lsl y 1) in
    if match last with None => true | Some prev => Uint63.eqb diff prev end then
      match k with O => true | S j => equal_diffs j u v w (Some diff) end
    else false
  | _,_,_ => false
  end.

Fixpoint choose hs ds :=
  match ds with
  | [] => O
  | d::tail =>
    let b := List.skipn d hs in
    if equal_diffs d hs b (List.skipn d b) None then d else choose hs tail
  end.
Definition bsz t hs := choose (until_time t hs) [1;2;3;4;5;6]%nat.

(* Low 2*n bits: suffix using 01/10 for 0/1, 00 for missing.
   High bits: length since the outermost 1, mod m. The all-blank
   transition of state 0 is preinstalled by CTL.dfa_0. *)
Module G <: CTLCtx Uint63_K DHTMFromTM.TMCtx.
Definition config_t : Type := int * int.
Definition global_state_t := config_t.
Definition global_state_init (cfg:config_t) := cfg.
Definition dfa_state_0 := 0.
Definition dfa_trans (x:int) (s:sym) (_:dir) (cfg:config_t) :=
  let '(mask,stop) := cfg in
  let word := lor (land (lsl x 2) mask) (match s with S0 => 1 | S1 => 2 end) in
  let p := land (add x 0x10000) 0xffff0000 in
  (if Uint63.eqb p stop then word else lor p word, cfg).
End G.

Module C := CTL Uint63_K DHTMFromTM.TMCtx G.
Definition run tm n m len fuel :=
  let cfg := (sub (lsl 1 (lsl n 1)) 1,lsl m 16) in
  C.CTL_decide_nonhalt tm C.TM.cc0 cfg len fuel.

Definition encode (n:nat) :=
  match n with
  | 1%nat => 1 | 2%nat => 2 | 3%nat => 3 | 4%nat => 4 | 5%nat => 5 | _ => 6
  end.
Definition by_size tm d (use_mod:bool) len fuel :=
  match d with
  | O => false
  | S _ => let n := encode d in run tm n (if use_mod then n else 1) len fuel
  end.

Definition small2 tm := run tm 2 1 31 200%N.
Definition small3 tm := run tm 3 1 67 800%N.
Definition predict tm hs t mod_on fuel :=
  by_size tm (bsz t hs) mod_on 67 fuel.
Definition shallow tm hs :=
  if small2 tm then true else
  if predict tm hs 440 true 400%N then true else small3 tm.
End PosNG.

(* History from the ordinary TC is shared by the three later selectors.
   None of the following soundness lemmas needs a hypothesis about it. *)
Module Cubic.
Import BusyCoq.Inductive62 BusyCoq.TC62 BusyCoq.Individual62 BusyCoq.HashTable PrimInt63 Datatypes.
Local Close Scope sym_scope.
Local Open Scope uint63_scope.

(* TC_state.hs stores gaps, newest first. Take time relative to the
   newest timestamp; omit the initial cell with gap zero. *)
Fixpoint dates (n:nat) (t:int) (xs:list (int*dir*HashConcat.hash_t)) :=
  match n,xs with
  | S m,(x,_,_)::ys =>
    if Uint63.eqb x 0 then [] else t :: dates m (add t x) ys
  | _,_ => []
  end.

Fixpoint agree (k:nat) (p q r s:list int) (prev:option int) :=
  match p,q,r,s with
  | a::p',b::q',c::r',d::s' =>
    let x := add a (mul 3 c) in
    let y := add d (mul 3 b) in
    let diff := sub y x in
    if match prev with None => Uint63.ltb x y | Some v => Uint63.eqb v diff end
    then match k with
         | O => true
         | S j => agree j p' q' r' s' (Some diff)
         end
    else false
  | _,_,_,_ => false
  end.

Fixpoint search (n d:nat) ts :=
  match n with
  | O => O
  | S k =>
    let q := skipn d ts in
    let r := skipn d q in
    let s := skipn d r in
    match s with
    | [] => O
    | _ => if agree d ts q r s None
           then d else search k (S d) ts
    end
  end.
Definition period mx x :=
  let len := (1+4*mx)%nat in
  search mx 1%nat (dates len 0 (TC_state.hs x)).
Local Close Scope uint63_scope.

Definition run mx fuel tm x :=
  match period mx x with
  | O => Unknown
  | S _ =>
    match hlin_layers_steps tm default_config fuel with
    | inr ((_,(_,w),_)::_) =>
      if check_nonhalt (fst w) then NonHalt else
      match get_halts_at tm (fst w) with Some h => Halt h | None => Unknown end
    | _ => Unknown
    end
  end.

Lemma sound mx fuel tm x :
  match run mx fuel tm x with
  | Halt h => Inductive62.TM.halts_at_trans tm Inductive62.TM.c0 h
  | NonHalt => ~Inductive62.TM.halts tm Inductive62.TM.c0
  | Unknown => True
  end.
Proof.
  unfold run; destruct (period mx x); [trivial|].
  pose proof (decide_hlin_nonhalt_spec default_config fuel tm) as NH.
  pose proof (fun h => decide_hlin_halt_spec default_config fuel h tm) as H.
  unfold decide_hlin_nonhalt in NH; unfold decide_hlin_halt in H.
  destruct (hlin_layers_steps tm default_config fuel) as [|[|[[a [b w]] z] l]]; try exact I.
  destruct (check_nonhalt (fst w)); [apply NH; [apply Config_WF_simple|]; reflexivity|].
  destruct (get_halts_at tm (fst w)) as [h|] eqn:E; [|exact I].
  apply (H h); [apply Config_WF_simple; reflexivity|reflexivity].
Qed.
End Cubic.

Module Exponential.
Import BusyCoq.TC62 PrimInt63 Bool.
Local Close Scope sym.
Local Open Scope uint63_scope.
Local Infix "+" := PrimInt63.add.
Local Infix "-" := PrimInt63.sub.
Local Infix "*" := PrimInt63.mul.
Local Infix "/" := PrimInt63.divs.
Local Infix "<?" := PrimInt63.ltsb.
Local Infix "<=?" := PrimInt63.lesb.

(* ts lists ages, newest first.  Thus this is the forward third difference. *)
Definition delta (p q r s:list int) :=
  List.hd 0 s + 3 * List.hd 0 q - (List.hd 0 p + 3 * List.hd 0 r).

Fixpoint agrees (n:nat) a b p q r s u v :=
  match n with
  | O => true
  | S k =>
    if PrimInt63.eqb (delta p q r s)
        (a * delta q r s u + b * delta r s u v)
    then agrees k a b (List.tl p) (List.tl q) (List.tl r) (List.tl s) (List.tl u) (List.tl v)
    else false
  end.

Definition phase (len d:nat) p q r s u :=
  let x := delta p q r s in
  let y := delta q r s u in
  if (64 <=? x) && (0 <? y) && (5*y <? 4*x) then
    let a := x/y in
    if (Nat.leb (5*d) len && (a <=? 32) && PrimInt63.eqb x (a*y) &&
        agrees (Nat.min (2*d) (len-4*d)) a 0 p q r s u [])%bool
    then true
    else if Nat.leb (Nat.max (6*d+1) (5*d+4)) len then
      let v := skipn d u in
      let z := delta r s u v in
      let w := delta s u v (skipn d v) in
      let det := y*w-z*z in
      if PrimInt63.eqb det 0 then false else
      let a := (x*w-y*z)/det in
      let b := (y*y-x*z)/det in
      ((Sint63.abs a <=? 32) && (Sint63.abs b <=? 32) && (1 <? a+b) &&
        agrees (Nat.min (2*d+2) (len-5*d)) a b p q r s u v)%bool
    else false
  else false.

Fixpoint find_period (n len d:nat) ts :=
  match n with
  | O => O
  | S k =>
    if Nat.ltb (4*d) len then
      let q := skipn d ts in
      let r := skipn d q in
      let s := skipn d r in
      if phase len d ts q r s (skipn d s)
      then d else find_period k len (S d) ts
    else O
  end.
Definition period x :=
  let ts := Cubic.dates 160 0 (TC_state.hs x) in
  find_period 32 (List.length ts) 1 ts.
End Exponential.

(* RRBA: try a small set of loop descriptors and certify a successful
   match by the existing rule4 solver. *)
Module ExpPipeline.
Import BusyCoq.Individual62 BusyCoq.RRBA BusyCoq.TMAddOneSymbol PrimInt63.
Local Close Scope sym.
Local Open Scope uint63_scope.

Module Search (C:Ctx).
Module R := RRBA C.
Import R.

Definition closes st ctx k :=
  match check_loop2' st ctx k with
  | Some ls =>
    let (goal,hint) := split ls in
    match solve_rule4 st ctx k goal hint with
    | Some _ => rule4_check_sigma_score goal
    | None => false
    end
  | None => false
  end.
Fixpoint retry st ctx ks :=
  match ks with
  | [] => None
  | k::more => if closes st ctx k then Some k else retry st ctx more
  end.
Fixpoint search st loops one (opts:list (nat*list int)) :=
  match opts with
  | [] => None
  | (s,ks)::more =>
    let res := match find_loop2 1%nat s one loops with
               | Some ctx => retry st ctx ks
               | None => None
               end in
    match res with
    | Some k => Some (s,k)
    | None => search st loops one more
    end
  end.
(* Cheap necessary test on the two parent IDs before computing xyX.
   Also cap the period: unproductive non-periodic stretches can be long. *)
Definition quick st i d :=
  match infoz st i, infoz st (i-d), infoz st (i-2*d), infoz st (i-3*d) with
  | Some (x,y),Some (u,v),Some (r,s),Some (a,b) =>
    if PrimInt63.eqb (x+3*r) (a+3*u) then
    if PrimInt63.eqb (y+3*s) (b+3*v) then check_loop1 st i d (Z.to_nat (Uint63.to_Z d))
    else false else false
  | _,_,_,_ => false
  end.
Fixpoint find st i d p (n:nat) :=
  match n with
  | O => None
  | S n0 =>
    if PrimInt63.ltsb (i-4*d) p then None else
    if quick st i d then Some d else find st i (d+1) p n0
  end.
Fixpoint collect st mb md limit i p n (ls:list loop1_t) :=
  match n with
  | O => ls
  | S n0 =>
    if PrimInt63.lesb (PArray.length (rule0_info st)) i then ls else
    match find st i 1 p limit with
    | Some d =>
      let i0 := i-4*d in
      let i1 := expand_loop1 st i d (Z.to_nat (Uint63.to_Z d)) n in
      let b := (i1-i0)/d in
      if andb (b <? mb) (d <? md) then collect st mb md limit (d+i1) p n0 ls
      else collect st mb md limit (i1+1) i1 n0 ((p,i0-p,d,b)::ls)
    | None => collect st mb md limit (i+1) p n0 ls
    end
  end.
Definition loops_at st b d :=
  collect st b d 192%nat 1 0 MAXT [].

Definition check b d one opts fuel tm :=
  match run0 tm fuel fuel with
  | Some (_,st) => search st (loops_at st b d) one opts
  | None => None
  end.
Lemma retry_sound tm st ctx ks k :
  State_WF tm st -> retry st ctx ks = Some k -> ~halts tm c0.
Proof.
  intros W. induction ks as [|a ks IH]; [discriminate|].
  cbn [retry]. destruct (closes st ctx a) eqn:E; [|exact IH].
  intros _. unfold closes in E.
  destruct (check_loop2' st ctx a) as [ls|]; [|discriminate].
  destruct (split ls) as [g h].
  destruct W as [sid rid mem info rest _ Hrid].
  pose proof (solve_rule4_spec (Build_State sid rid mem info rest) ctx a tm Hrid g h) as G.
  destruct (solve_rule4 _ ctx a g h); [|discriminate].
  pose proof (rule4_check_sigma_score_spec tm g) as H.
  rewrite E in H. exact (H G).
Qed.

Lemma check_sound b d one opts fuel tm v :
  check b d one opts fuel tm = Some v -> ~halts tm c0.
Proof.
  unfold check. pose proof (run0_spec tm fuel fuel) as W.
  destruct (run0 tm fuel fuel) as [[_ st]|]; [|discriminate].
  induction opts as [|[s ks] opts IH]; [discriminate|].
  cbn [search].
  destruct (find_loop2 1 s one _) as [ctx|]; [|exact IH].
  destruct (retry st ctx ks) eqn:E; [|exact IH].
  intros _. eapply retry_sound; eauto.
Qed.
End Search.

Module Plus := TMAddOneSymbolCtx BB62.
Module Added := Search Plus.
Module Raw := Search BB62.
Module P := TMAddOneSymbol BB62.

Definition call (one:bool) t tm :=
  match (if one then Added.check 8 8 true [(1%nat,[0])] t (Plus.from tm)
         else Raw.check 0 0 false
           [(1%nat,[6;5;4;7;3;2;8]);(0%nat,[5;6;4;3;7;2]);(2%nat,[6;7;5;4])] t tm)
  with Some _ => true | None => false end.

Import BusyCoq.TC62.
Local Open Scope uint63_scope.
Lemma call_sound one t tm : call one t tm = true -> ~halts tm c0.
Proof.
  unfold call. destruct one.
  - destruct (Added.check _ _ _ _ _ _) eqn:E; [|discriminate].
    intros _. rewrite halts_halts'. apply P.from_nonhalt.
    rewrite <-Added.R.TM.halts_halts'. eapply Added.check_sound; exact E.
  - destruct (Raw.check _ _ _ _ _ _) eqn:E; [|discriminate].
    intros _. rewrite halts_halts', <-Raw.R.TM.halts_halts'. eapply Raw.check_sound; exact E.
Qed.

Definition plan d wide : list (bool*int) :=
  [(true,300);(true,512);(true,1000);(false,1000);(false,3072)] ++
  (if (Nat.leb 9 d && wide)%bool then [(false,10000)] else []).
Fixpoint attempt tm (xs:list (bool*int)) :=
  match xs with
  | [] => false
  | (one,t)::ys => if call one t tm then true else attempt tm ys
  end.
Definition decide tm x :=
  let d := Exponential.period x in
  match d with
  | O => false
  | _ =>
    let wide := Nat.leb 112 (List.length (Cubic.dates 112 0 (TC_state.hs x))) in
    attempt tm (plan d wide)
  end.

Lemma sound tm x : decide tm x = true -> ~halts tm c0.
Proof.
  unfold decide. destruct (Exponential.period x); [discriminate|].
  match goal with |- attempt _ ?xs = _ -> _ => generalize xs end.
  induction l as [|[one t] ys IH]; [discriminate|].
  cbn [attempt]. destruct (call one t tm) eqn:E; [|exact IH].
  intros _. eapply call_sound; exact E.
Qed.
End ExpPipeline.

Module RWTune.
Import BusyCoq.TC62 BusyCoq.RWLAcc62 BusyCoq.Eqb.
Local Close Scope sym_scope.
Local Close Scope string_scope.
Local Open Scope nat_scope.

(* The score of d is d plus the number of bits that differ at offset d.
   Outside a good short period, each mismatch costs one. *)
Fixpoint cost (x y:list Sym) (acc:nat) :=
  match x,y with
  | a::l,b::r => cost l r (if sym_eqb a b then acc else S acc)
  | _,_ => acc
  end.
Fixpoint pick (t:list Sym) (n:nat) (best:nat*nat) :=
  match n with
  | O => best
  | S k =>
      let c := cost t (skipn n t) n in
      pick t k (if Nat.leb c (snd best) then (n,c) else best)
  end.
Definition width (d:nat) := if Nat.leb d 4 then 12 else Nat.mul (Nat.div (9+d) d) d.
(* Selected full-coverage version. No width, score or progress cutoff. *)
Definition adaptive_width (x:TC_state.T) :=
  let '(TC62.BoundedConfig.Build_T l r _ _) := TC_state.bc x in
  let t := rev_append l r in
  width (fst (pick t 18 (1,S (List.length t)))).
End RWTune.

(* The decider runs on the original TM. Its mirror is only used in the
   expensive suffix, and is never an independent input to decider. *)
Import BusyCoq.Enumerate62 BusyCoq.Individual62 BusyCoq.RWLAcc62 BusyCoq.Inductive62
       BusyCoq.CTL62 BusyCoq.TC62 BusyCoq.Eqb FastTC PrimInt63.
Local Close Scope sym_scope.
Local Open Scope nat_scope.
Module E62 := Enumerate62Proof.Enumerate62Proof.
Module U := E62.U.
Module F := U.P.E.Permute.Flip.
Module G := E62.G.
Module T := E62.T.
Module R := RWLAcc62.TM.
Module J := Inductive62.TM.

(* Reuse the 26 unchanged tests between the first NG30 and TC(10^6).
   The following splice is resolved at definition time. The final TC is
   performed in decider, where its bounded tape and edge log are needed. *)
Definition middle (tm:TM) : DecideResult.
Proof.
  let chain := eval unfold TNF_Node.decider in (TNF_Node.decider tm) in
  lazymatch chain with
  | context [if decide_nonhalt tm (NG 0 30 3000 3 2 4 0 true) then _ else ?k] =>
    let parts := eval pattern (TC_state.decide tm [([1000000]%N,O)]) in k in
    lazymatch parts with
    | ?f ?v => let mid := eval cbv beta iota in (f (Unknown,snd v)) in exact mid
    end
  end.
Defined.

Definition after_shallow tm :=
  match fst (TC_state.decide tm [([2000]%N,O)]) with
  | Unknown => if FastNG.decide tm 257%uint63 then NonHalt else middle tm
  | v => v
  end.

Definition prefix tm :=
  let z := early tm 5 in
  match answer z with
  | Unknown => if PosNG.shallow tm (history z) then NonHalt else after_shallow tm
  | v => v
  end.

Definition far (kind n a b c d budget:N) :=
  let slots := N.max 31 (N.div budget 4) in
  let arg := if N.eqb kind 0 then RWL_mod_FAR budget slots n 3200 a b c d
    else if N.eqb kind 1 then CPS_LRU_FAR budget slots n 3200 a b c d
    else RNGS_mod_QSym_FAR budget slots 0 0 0 a b n c d in
  fun tm => decide_nonhalt tm arg.

Definition far1 tm mir :=
  if far 0 1 3 2 1 0 1200 tm then true else
  if far 0 1 4 1 1 0 1200 mir then true else
  if far 1 2 1 1 0 0 3000 tm then true else
  if far 0 1 3 2 2 0 3000 mir then true else
  if far 2 4 2 6 2 0 12000 tm then true else
  if far 2 8 1 2 4 0 12000 mir then true else
  if far 0 2 2 6 4 0 12000 mir then true else
  if far 0 2 2 6 4 0 12000 tm then true else
  if far 0 4 2 6 8 0 12000 mir then true else
     far 0 4 2 6 8 0 12000 tm.

Definition far2 tm mir :=
  if far 1 12 2 4 2 0 48000 mir then true else
  if far 2 12 2 6 6 0 48000 tm then true else
  if far 0 6 3 6 8 0 48000 tm then true else
     far 0 4 3 2 6 0 48000 mir.

Definition rw tm w t := match RWL_steps tm w 3200 true 2 t with
  | inl _ => R.Unknown | inr v => v end.
Definition rws tm mir :=
  match rw tm 6 2048 with
  | R.Unknown =>
    match rw mir 4 2048 with
    | R.Unknown =>
      match rw mir 10 2048 with
      | R.Unknown => rw mir 12 8192
      | v => v end
    | v => v end
  | v => v end.

Definition from_rw r := match r with
  | R.Halt h => Halt h | R.NonHalt => NonHalt | R.Unknown => Unknown end.

Definition tail tm x :=
  let mir := F.flip tm in
  if far1 tm mir then NonHalt else
  match rws tm mir with
  | R.Unknown =>
    match Cubic.run 64 16384 tm x with
    | Compute.TM.Halt h => Halt h
    | Compute.TM.NonHalt => NonHalt
    | Compute.TM.Unknown =>
      if ExpPipeline.decide tm x then NonHalt else
      if far2 tm mir then NonHalt else
      from_rw (rw tm (RWTune.adaptive_width x) 65536)
    end
  | v => from_rw v
  end.

(* Keep the tests displaced by the fast prefix, but only pay for them on
   final misses. Thus the old TNF residuals also bound the new search. *)
Definition fallback tm :=
  match TC_state.decide tm [([50]%N,20%nat);([50;100;200]%N,40%nat)] with
  | (Halt h,_) => Halt h
  | (NonHalt,_) => NonHalt
  | (Unknown,_) =>
    if decide_nonhalt tm (NG 0 1 100 1 0 0 0 false) then NonHalt else
    if decide_nonhalt tm (NG 0 2 200 2 0 0 0 false) then NonHalt else
    if decide_nonhalt tm (NG 0 8 800 3 0 0 0 false) then NonHalt else
    if decide_nonhalt tm (NG 0 30 3000 3 2 4 0 true) then NonHalt else Unknown
  end.

Definition decider tm :=
  match prefix tm with
  | Unknown =>
    match TC_state.decide tm [([1000000]%N,O)] with
    | (Unknown,x) => match tail tm x with Unknown => fallback tm | v => v end
    | (v,_) => v
    end
  | v => v
  end.

(* The functor instances agree on tapes but have separate inductive
   relations.  Transport both kinds of conclusive answer to TNFCore. *)
Definition cast v := match v with
  | T.Halt h => G.Halt h | T.NonHalt => G.NonHalt | T.Unknown => G.Unknown end.
Local Notation sound tm v := (U.P.result_sound tm (cast v)).

Lemma RG tm n x y : R.multistep tm n x y -> G.multistep tm n x y.
Proof. revert tm n x y. cast_run G.multistep_0 G.multistep_S (@G.step_left) (@G.step_right). Qed.
Lemma GR tm n x y : G.multistep tm n x y -> R.multistep tm n x y.
Proof. revert tm n x y. cast_run R.multistep_0 R.multistep_S (@R.step_left) (@R.step_right). Qed.
Lemma haltR tm h : R.halts_at_trans tm R.c0 h -> G.halts_at_trans tm G.c0 h.
Proof. intros [n H]. inversion H; subst. exists n. econstructor; eauto using RG. Qed.
Lemma noR tm : ~ R.halts tm R.c0 -> ~ G.halts tm G.c0.
Proof. intros H (n&x&M&E). apply H. exists n,x; split; eauto using GR. Qed.
Lemma JG tm n x y : J.multistep tm n x y -> G.multistep tm n x y.
Proof. revert tm n x y. cast_run G.multistep_0 G.multistep_S (@G.step_left) (@G.step_right). Qed.
Lemma GJ tm n x y : G.multistep tm n x y -> J.multistep tm n x y.
Proof. revert tm n x y. cast_run J.multistep_0 J.multistep_S (@J.step_left) (@J.step_right). Qed.
Lemma haltJ tm h : J.halts_at_trans tm J.c0 h -> G.halts_at_trans tm G.c0 h.
Proof. intros [n H]. inversion H; subst. exists n. econstructor; eauto using JG. Qed.
Lemma noJ tm : ~ J.halts tm J.c0 -> ~ G.halts tm G.c0.
Proof. intros H (n&x&M&E). apply H. exists n,x; split; eauto using GJ. Qed.

(* Mirror transport preserves the exact hole (q,s), not just halting.
   Work pointwise to avoid functional extensionality. *)
Lemma slot (tm:G.TM) h : F.flip (F.flip tm) h = tm h.
Proof. unfold F.flip. destruct (tm h) as [[[o []] q]|]; reflexivity. Qed.
Lemma twice tm n x y : G.multistep (F.flip (F.flip tm)) n x y -> G.multistep tm n x y.
Proof.
  intro H. induction H as [x|k x y z A0 B0 IH]; [constructor|].
  refine (G.multistep_S tm k x y z _ IH). inversion A0; subst;
    [apply G.step_left|apply G.step_right]; rewrite <- (slot tm); assumption.
Qed.
Lemma unmirror tm h : G.halts_at_trans (F.flip tm) G.c0 h -> G.halts_at_trans tm G.c0 h.
Proof.
  intros [n H]. inversion H; subst. exists n.
  lazymatch goal with M:G.multistep _ _ _ _, K:G.halted _ _ |- _ =>
    apply F.flip_multistep in M; apply F.flip_halted in K;
    apply twice in M; cbv beta iota zeta delta [G.halted F.flip_conf F.flip_tape] in K; rewrite slot in K;
    exact (G.halts_at_intro _ _ _ _ _ _ _ M K) end.
Qed.

Lemma from_flip tm : ~G.halts (F.flip tm) G.c0 -> ~G.halts tm G.c0.
Proof. intros H W. exact (H (F.flip_halts _ _ W)). Qed.

Local Opaque RWL_steps TC_state.decide Cubic.run FastNG.decide decide_nonhalt.

Module ShallowProof.
Import PosNG.
Local Opaque PosNG.C.CTL_decide_nonhalt.
Lemma run_ok tm n m size fuel : run tm n m size fuel = true -> ~ E62.G.halts tm E62.G.c0.
Proof.
  intros H (k&c&R&K).
  enough (~E62.K.halts' tm E62.K.c0) as B.
  { apply B, E62.K.halts_halts'. exists k,c; split; [apply E62.run_GK|]; assumption. }
  apply DHTMFromTM.map_nonhalt.
  unfold run in H. apply PosNG.C.CTL_decide_nonhalt_spec in H.
  rewrite PosNG.C.TM.halts_halts' in H. exact H.
Qed.
Lemma predict_ok tm hs t mode fuel : predict tm hs t mode fuel=true ->
  ~E62.G.halts tm E62.G.c0.
Proof.
  unfold predict, by_size. destruct (bsz t hs); [discriminate|apply run_ok].
Qed.
Lemma small2ok tm : small2 tm=true -> ~G.halts tm G.c0.
Proof. exact (run_ok tm 2%uint63 1%uint63 31%uint63 200%N). Qed.
Lemma small3ok tm : small3 tm=true -> ~G.halts tm G.c0.
Proof. exact (run_ok tm 3%uint63 1%uint63 67%uint63 800%N). Qed.
Local Opaque small2 small3 predict.
Lemma sh_ok tm hs : shallow tm hs=true -> ~G.halts tm G.c0.
Proof.
  unfold shallow. destruct (small2 tm) eqn:X; [intros _; exact (small2ok tm X)|].
  destruct (predict tm hs 440%uint63 true 400%N) eqn:Y.
  - intros _. exact (predict_ok tm hs 440%uint63 true 400%N Y).
  - exact (small3ok tm).
Qed.
End ShallowProof.

Lemma middle_ok tm : sound tm (middle tm).
Proof.
  unfold cast,middle.
  check_decider TC_state.decide TC_state_decide_spec decide_nonhalt
    E62.no_ctl E62.halt_at_TG E62.no_TG.
Qed.

Lemma after_shallow_ok tm : sound tm (after_shallow tm).
Proof.
  unfold after_shallow.
  pose proof (TC_state_decide_spec tm [([2000]%N,O)]) as H.
  destruct (TC_state.decide tm _) as [[h| |] z].
  - destruct H as (?&?&?). apply E62.halt_at_TG; eexists; eassumption.
  - now apply E62.no_TG.
  - cbn [fst]. destruct (FastNG.decide tm 257%uint63) eqn:M; [|apply middle_ok].
    intros (k&c&Y&K). apply (FastNG.decide_spec _ _ M),E62.K.halts_halts'.
    exists k,c; split; [apply E62.run_GK|]; assumption.
Qed.

Local Opaque early PosNG.shallow after_shallow.
Lemma prefix_ok tm : sound tm (prefix tm).
Proof.
  unfold prefix. pose proof (early_ok tm 5) as H.
  destruct (early tm 5) as [[h| |] hs|c t hs]; cbn [FastTC.answer history].
  { exact (E62.halt_at_TG _ _ H). }
  { exact (E62.no_TG _ H). }
  all: destruct (PosNG.shallow tm hs) eqn:E;
    [exact (ShallowProof.sh_ok tm hs E)|exact (after_shallow_ok tm)].
Qed.

Lemma rw_ok tm w t : sound tm (from_rw (rw tm w t)).
Proof.
  pose proof (RWLAcc62.decide_nonhalt_spec tm w 3200 true 2 t) as A.
  pose proof (RWLAcc62.decide_halt_spec tm w 3200 true 2 t) as B.
  unfold RWLAcc62.decide_nonhalt in A; unfold RWLAcc62.decide_halt in B.
  unfold rw. destruct (RWL_steps tm w 3200 true 2 t) as [|[h| |]]; try exact I.
  - apply haltR, B. reflexivity.
  - apply noR, A. reflexivity.
Qed.
Lemma rws_ok tm : sound tm (from_rw (rws tm (F.flip tm))).
Proof.
  unfold rws.
  repeat match goal with |- context [rw ?m ?w ?t] =>
    let K:=fresh in pose proof (rw_ok m w t) as K;
    destruct (rw m w t);
      [first [exact K|apply unmirror; exact K]
      |first [exact K|apply from_flip; exact K]
      |clear K]
  end. exact I.
Qed.
Lemma far_ok k n a b c d t tm : far k n a b c d t tm=true -> ~G.halts tm G.c0.
Proof. unfold far. apply E62.no_ctl. Qed.
Local Ltac farcheck :=
  repeat match goal with |- context [far ?k ?n ?a ?b ?c ?d ?t ?m] =>
    let K:=fresh in destruct (far k n a b c d t m) eqn:K;
    [apply far_ok in K; first [exact K|apply from_flip; exact K]|clear K] end.

Lemma tail_ok tm x : sound tm (tail tm x).
Proof.
  unfold tail,far1,far2. farcheck.
  pose proof (rws_ok tm) as D. destruct (rws tm (F.flip tm)); [exact D|exact D|clear D].
  pose proof (Cubic.sound 64 16384 tm x) as H.
  destruct (Cubic.run 64 16384 tm x); [now apply haltJ|now apply noJ|clear H].
  destruct (ExpPipeline.decide tm x) eqn:E.
  { apply E62.no_TG. exact (ExpPipeline.sound tm x E). }
  farcheck. apply rw_ok.
Qed.

Lemma fallback_ok tm : sound tm (fallback tm).
Proof.
  unfold cast,fallback.
  check_decider TC_state.decide TC_state_decide_spec decide_nonhalt
    E62.no_ctl E62.halt_at_TG E62.no_TG.
Qed.

Local Opaque prefix tail fallback.
Definition answer tm := cast (decider tm).
Theorem answer_ok tm : U.P.result_sound tm (answer tm).
Proof.
  unfold answer,decider. pose proof (prefix_ok tm) as D.
  destruct (prefix tm); [exact D|exact D|].
  pose proof (TC_state_decide_spec tm [([1000000]%N,O)]) as H.
  destruct (TC_state.decide tm _) as [[h| |] x].
  - destruct H as (?&?&?). apply E62.halt_at_TG; eexists; eassumption.
  - now apply E62.no_TG.
  - pose proof (tail_ok tm x) as K.
    destruct (tail tm x); [exact K|exact K|apply fallback_ok].
Qed.

(* Same BFS front and DFS workers as Enumerate62, with one call to
   the new decider per expanded node. The accumulator reverses chunks. *)
Module N := TNF_Node.
Local Notation rank := N.num_undef_trans.
Local Notation qr := N.min_unused_state.
Local Opaque decider.
Definition q_0 := BinNat.N.iter 4 (N.SearchQueue_upds_bfs decider) N.root_1RB.
Definition q_i l n := (firstn n (skipn l (fst q_0)),snd q_0).
Definition holdout_i l n := show_holdout (N.SearchQueue_upds decider (q_i l n) MAXT).

Local Notation kids := (U.children N.tm rank N.expand answer).
Local Notation keep := (U.hold N.tm answer).
Local Notation fuel := (fun q : N.SearchQueue => N.length_tail (fst q)).

Lemma step_agrees (b : bool) (q : N.SearchQueue) :
  (if b then N.SearchQueue_upd_bfs decider q else N.SearchQueue_upd decider q) =
  EnumerateQueue.step kids keep b q.
Proof.
  destruct q as [[|x p] a]; [destruct b; reflexivity|].
  destruct b; cbn [N.SearchQueue_upd_bfs N.SearchQueue_upd EnumerateQueue.step];
    unfold U.children,U.hold,answer; destruct (decider (N.tm x)); try reflexivity;
    unfold N.expand'; destruct (Eqb.eqb (rank x) 1); reflexivity.
Qed.

Lemma queue_agrees (b : bool) q n :
  N.get_SQ (N_iter_until (if b then N.SearchQueue_upd_bfs decider else N.SearchQueue_upd decider) (inl q) n) =
  steps kids keep b q n.
Proof.
  destruct b; unfold steps;
    [rewrite (iter_until_ext _ _ _ _ (step_agrees true))|rewrite (iter_until_ext _ _ _ _ (step_agrees false))];
    reflexivity.
Qed.

Lemma frontier_agrees : q_0 = U.frontier N.tm rank N.expand answer N.node0 fuel.
Proof.
  unfold q_0,U.frontier. rewrite N2Nat.inj_iter.
  assert (B : forall q, N.SearchQueue_upds_bfs decider q = breadth kids keep q (fuel q)).
  { intro q. unfold N.SearchQueue_upds_bfs,breadth. rewrite <- queue_agrees with (b:=true).
    destruct (N.get_SQ (N_iter_until (N.SearchQueue_upd_bfs decider) (inl q) (fuel q))); reflexivity. }
  change (Nat.iter 4 (N.SearchQueue_upds_bfs decider) N.root_1RB =
    Nat.iter 4 (fun r => breadth kids keep r (fuel r)) N.root_1RB).
  generalize 4 as n. induction n; [reflexivity|].
  exact (eq_trans (B (Nat.iter n (N.SearchQueue_upds_bfs decider) N.root_1RB))
    (f_equal (fun r => breadth kids keep r (fuel r)) IHn)).
Qed.

Definition holdout_list := show_holdout (N.SearchQueue_upds decider q_0 MAXT).
Local Notation encode := (fun x : N.T => TM_to_str (N.tm x)).

Lemma output_agrees : holdout_list = List.map encode (U.output N.tm rank N.expand answer N.node0 fuel MAXT).
Proof.
  unfold holdout_list,show_holdout,N.SearchQueue_upds,U.output,drained,U.frontier_nodes.
  rewrite (queue_agrees false),frontier_agrees.
  generalize (U.frontier_acc N.tm rank N.expand answer N.node0 fuel).
  destruct (U.frontier N.tm rank N.expand answer N.node0 fuel) as [p a].
  cbn [fst snd]. now intros ->.
Qed.

Lemma part_agrees l n :
  holdout_i l n = List.map encode (U.part N.tm rank N.expand answer N.node0 fuel MAXT l n).
Proof.
  unfold holdout_i,show_holdout,N.SearchQueue_upds,q_i,U.part,drained,U.frontier_nodes.
  now rewrite (queue_agrees false),frontier_agrees,U.frontier_acc.
Qed.

Theorem holdout_chunks sizes : List.length (fst q_0) <= fold_right Nat.add 0 sizes ->
  holdout_list = List.concat (rev (List.map (fun '(l,n) => holdout_i l n) (intervals 0 sizes))).
Proof.
  rewrite frontier_agrees,output_agrees. intro B.
  rewrite (@U.output_chunks N.T N.tm rank qr E62.sym_rank E62.states E62.symbols
    E62.states_complete E62.symbols_complete E62.states_nodup E62.symbols_nodup N.expand answer answer_ok
    E62.expansion_info E62.expansion_all E62.expansion_len N.node0 fuel MAXT
    E62.init_wf E62.init_budget sizes B).
  rewrite map_blocks,map_map. f_equal. f_equal. apply map_ext. intros [l n]. symmetry. apply part_agrees.
Qed.

Theorem enumerate_correct :
  Forall (fun s => E62.subtree_known (TM_from_str s)) holdout_list ->
  forall tm, E62.I.halts tm E62.I.c0 \/ ~ E62.I.halts tm E62.I.c0.
Proof.
  rewrite output_agrees. intro H.
  assert (Hout : Forall (U.node_good N.tm) (U.output N.tm rank N.expand answer N.node0 fuel MAXT)).
  { apply Forall_forall. intros x X u C.
    pose proof (@List.in_map N.T string encode _ x X) as Hin.
    pose proof ((proj1 (@Forall_forall string _ _)) H _ Hin) as V.
    unfold U.P.Decided. rewrite <- (E62.halts_agree u). apply (V u).
    intro h. rewrite (E62.decode_encode (N.tm x) h). exact (C h). }
  intro tm. rewrite (E62.halts_agree tm).
  exact (@U.output_decides N.T N.tm rank qr E62.sym_rank E62.states E62.symbols
    E62.states_complete E62.symbols_complete E62.states_nodup E62.symbols_nodup N.expand answer answer_ok
    E62.expansion_info E62.expansion_all E62.expansion_len N.node0 fuel MAXT
    E62.init_wf E62.init_budget E62.init_covers Hout tm).
Qed.

End Enumerate62Fast.
