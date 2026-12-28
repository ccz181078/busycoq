(* Completed machines from cubic.txt: TM1, TM17, TM18, TM39, TM41, TM49.
   Five halt proofs and one nonhalt proof. TM17 and TM18 share their one
   long computation. Only BusyCoq and standard-library dependencies. *)
From BusyCoq Require Import Individual62 ES_v3 Eqb Helper.
From BusyCoq Require BigUint.
Require Import ZifyNat ZifyN ZifyUint63 ZArith Lia String List NArith.
Require Uint63.
Open Scope sym.

Module TM1.
Open Scope sym.
Definition tm := Eval compute in (TM_from_str "1RB0LC_1LA1RB_0LD1LC_1RE1LF_0RE0RB_---0LE").
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Fixpoint LC l := match l with []=>0inf | n::l=>LC l <* [1]^^n <* [0] end.
Fixpoint RC r := match r with []=>0inf | n::r=>[0] *> [1]^^n *> RC r end.
Definition S l a b c r := LC l <* [1]^^a <* [0] <{{D}} [0] *> [1]^^b *> [0] *> [1]^^c *> RC r.
Definition T l a r := LC l <* [1]^^a {{B}}> RC r.
Definition U l a r := LC l <{{C}} [1]^^a *> RC r.
Definition V l a r := LC l {{E}}> [1]^^a *> RC r.
Close Scope sym.
Lemma Inc l a b c r: S l a (2+b) c r -->* S l (1+a) b (1+c) r.
Proof. es. Qed.
Lemma Incs n l a b c r: S l a (n*2+b) c r -->* S l (a+n) b (c+n) r.
Proof. gen a b c. ind n Inc. Qed.
Lemma S0 l a c r: S l a 0 c r -->* V (0::(1+a)::l) c r.
Proof. es. Qed.
Lemma S1 l a c r: S l a 1 c r -->* T ((1+a)::l) (2+c) r.
Proof. es. Qed.
Lemma Tpos l a c r: T l (1+a) (c::r) -->* U l a ((1+c)::r).
Proof. es. Qed.
Lemma Tposnil l a: T l (1+a) [] -->* U l a [1].
Proof. es. Qed.
Lemma T0 l v c r: T (v::l) 0 (c::r) -->* T l (2+c+v) r.
Proof. es. Qed.
Lemma T0nil l v: T (v::l) 0 [] -->* T l (2+v) [].
Proof. es. Qed.
Lemma Tnil c r: T [] 0 (c::r) -->* T [] (2+c) r.
Proof. es. Qed.
Lemma Tnilnil: T [] 0 [] -->* T [] 2 [].
Proof. es. Qed.
Lemma U3 l a b r: U ((3+a)::l) b r -->* U l (2+a) ((1+b)::r).
Proof. es. Qed.
Lemma U00 l v b c r: U (0::v::l) b (c::r) -->* S l v b c r.
Proof. es. Qed.
Lemma U00nil l v b: U (0::v::l) b [] -->* S l v b 0 [].
Proof. es. Qed.
Lemma U0nil b c r: U [0] b (c::r) -->* S [] 0 b c r.
Proof. es. Qed.
Lemma U0nilnil b: U [0] b [] -->* S [] 0 b 0 [].
Proof. es. Qed.
Lemma Unil b c r: U [] b (c::r) -->* S [] 0 b c r.
Proof. es. Qed.
Lemma Unilnil b: U [] b [] -->* S [] 0 b 0 [].
Proof. es. Qed.
Lemma U2 l b r: U (2::l) b r -->* T (0::l) (2+b) r.
Proof. destruct l; es. Qed.
Lemma HU1 l b r: halts tm (U (1::l) b r).
Proof. destruct l; unfold U, LC; cbn; esx. Qed.
Lemma Vpos l a r: V l (1+a) r -->* T (0::l) a r.
Proof. es. Qed.
Lemma V0 l c r: V l 0 (c::r) -->* V (0::l) c r.
Proof. es. Qed.
Lemma Vblank l: ~halts tm (V l 0 []).
Proof.
  apply (progress_nonhalt_simple tm _ (fun l=>V l 0 []) l).
  intro k. exists (0::k). es.
Qed.
Lemma init: c0 -->* S [] 0 0 1 [].
Proof. unfold S, LC, RC; cbn. esx. Qed.

(* Pair a right excursion with its left return. The recursive premise is
   independent of the left context; no temporary left records are needed. *)
Lemma Right l a b c r:
  S l a 0 (2+b) (c::r) -->* S ((1+a)::l) 0 b (1+c) r.
Proof. follow S0. follow Vpos. follow Tpos. follow U00. finish. Qed.
Inductive Pair : nat -> nat -> list nat -> nat -> list nat -> Prop :=
| PairOdd n c d r: Pair (5+n*2) c (d::r) (2+n) ((4+c+n)::(1+d)::r)
| PairOddNil n c: Pair (5+n*2) c [] (2+n) [4+c+n;1]
| PairEven n c d r v s:
    Pair (c+n) (1+d) r v s ->
    Pair (4+n*2) c (d::r) (2+n) ((1+v)::s).
Lemma Pair_spec b c r v s: Pair b c r v s ->
  forall l a, S l a b c r -->* U l (a+v) s.
Proof.
  induction 1; intros.
  - follow (Incs (2+n) l a 1 c (d::r)). follow S1.
    follow Tpos. follow (U3 l (a+n) (3+c+n) ((1+d)::r)). finish.
  - follow (Incs (2+n) l a 1 c []). follow S1.
    follow Tposnil. follow (U3 l (a+n) (3+c+n) [1]). finish.
  - follow (Incs (2+n) l a 0 c (d::r)). follow (Right l (a+2+n) (c+n) d r).
    follow (IHPair ((3+a+n)::l) 0). follow (U3 l (a+n) v s). finish.
Qed.
Lemma U2Return l v b c r: U (2::v::l) b (c::r) -->* S l v (1+b) (1+c) r.
Proof. follow U2. follow Tpos. follow U00. finish. Qed.
Lemma U2Return0 l v b: U (2::v::l) b [] -->* S l v (1+b) 1 [].
Proof. follow U2. follow Tposnil. follow U00. finish. Qed.
Lemma U2ReturnNil b c r: U [2] b (c::r) -->* S [] 0 (1+b) (1+c) r.
Proof. follow U2. follow Tpos. follow U0nil. finish. Qed.
Lemma U2ReturnNil0 b: U [2] b [] -->* S [] 0 (1+b) 1 [].
Proof. follow U2. follow Tposnil. follow U0nil. finish. Qed.

(* Direct machine-integer kernel. Natural numbers occur only in the proof
   interpretation and the centralized mass bound, never in runtime counters. *)
Module Kernel.
Inductive Frame (A : Type) :=
| FS (l : list A) (a b c : A) (r : list A)
| FT (l : list A) (a : A) (r : list A)
| FU (l : list A) (a : A) (r : list A)
| FV (l : list A) (a : A) (r : list A).
Arguments FS {A}. Arguments FT {A}. Arguments FU {A}. Arguments FV {A}.
Definition denote (x : Frame nat) := match x with
| FS l a b c r => S l a b c r | FT l a r => T l a r
| FU l a r => U l a r | FV l a r => V l a r end.
Fixpoint size (l : list nat) := match l with [] => 0 | n::l => n+1+size l end.
Definition mass (x : Frame nat) := match x with
| FS l a b c r => size l+a+b+c+size r+3
| FT l a r | FU l a r | FV l a r => size l+a+size r end.
Lemma Pair_mass b c r v s : Pair b c r v s ->
  v+size s <= b+c+size r+4.
Proof. induction 1; cbn [size] in *; lia. Qed.

Import PrimInt63.
Notation int := PrimInt63.int.
Local Infix "+" := Uint63.add : uint63_scope.
Local Infix "-" := Uint63.sub : uint63_scope.
Local Infix "/" := Uint63.div : uint63_scope.
Local Infix "mod" := Uint63.mod (at level 40, no associativity) : uint63_scope.
Local Infix "=?" := Uint63.eqb (at level 70, no associativity) : uint63_scope.
Local Infix "<=?" := Uint63.leb (at level 70, no associativity) : uint63_scope.
Definition state := Frame int.
Definition to_nat (x : int) := Z.to_nat (Uint63.to_Z x).
Definition read_list := map to_nat.
Definition read (x : state) : Frame nat := match x with
| FS l a b c r => FS (read_list l) (to_nat a) (to_nat b) (to_nat c) (read_list r)
| FT l a r => FT (read_list l) (to_nat a) (read_list r)
| FU l a r => FU (read_list l) (to_nat a) (read_list r)
| FV l a r => FV (read_list l) (to_nat a) (read_list r) end.
Local Open Scope uint63_scope.
Definition head0 (l : list int) := match l with [] => 0 | n::_ => n end.
Fixpoint pair (r : list int) (b c : int) : option (int * list int) :=
  if 4 <=? b then let k := b/2 in
    if b mod 2 =? 0 then match r with
      | [] => None
      | d::r => match pair r (c+k-2) (d+1) with
        | None => None | Some (v,s) => Some (k,(v+1)::s) end
      end
    else Some (k,(c+k+2)::(head0 r+1)::tl r)
  else None.
Fixpoint back (l : list int) (a : int) (r : list int) : state :=
  match l with
  | v::l' =>
    if 3 <=? v then back l' (v-1) ((a+1)::r) else
    if v =? 1 then FU l a r else
    if v =? 2 then FS (tl l') (head0 l') (a+1) (head0 r+1) (tl r)
    else FS (tl l') (head0 l') a (head0 r) (tl r)
  | [] => FS [] 0 a (head0 r) (tl r)
  end.
Definition basic_s l a b c r : state :=
  let k := b/2 in
  if b mod 2 =? 0 then FV (0::(1+a+k)::l) (c+k) r
  else FT ((1+a+k)::l) (2+c+k) r.
Definition next (x : state) : state := match x with
| FS l a b c r => match pair r b c with
    | Some (v,s) => back l (a+v) s | None => basic_s l a b c r end
| FU l a r => back l a r
| FT l a r => if a =? 0 then FT (tl l) (2+head0 r+head0 l) (tl r)
    else FU l (a-1) ((head0 r+1)::tl r)
| FV l a r => if a =? 0 then match r with
    | [] => x | c::r => FV (0::l) c r end
    else FT (0::l) (a-1) r end.
Definition stop (x : state) := match x with
| FU (v::_) _ _ => v =? 1 | _ => false end.
Definition start : state := FS [] 0 0 1 [].
Local Close Scope uint63_scope.

Lemma eqb_nat a b : (a =? b)%uint63 = (to_nat a =? to_nat b)%nat.
Proof. rewrite ZifyUint63.eqb_eq; unfold to_nat; lia. Qed.
Lemma leb_nat a b : (a <=? b)%uint63 = (to_nat a <=? to_nat b)%nat.
Proof. rewrite ZifyUint63.leb_le; unfold to_nat; lia. Qed.
Lemma add_nat a b : to_nat a+to_nat b < 2^63 ->
  to_nat (a+b)%uint63 = to_nat a+to_nat b.
Proof. unfold to_nat; rewrite Uint63.add_spec; unfold Uint63.wB, Uint63.size; intros; rewrite Z.mod_small; lia. Qed.
Lemma sub_nat a b : to_nat b <= to_nat a ->
  to_nat (a-b)%uint63 = to_nat a-to_nat b.
Proof. unfold to_nat; rewrite Uint63.sub_spec; unfold Uint63.wB, Uint63.size; intros; rewrite Z.mod_small; lia. Qed.
Lemma div_nat a b : to_nat (a/b)%uint63 = to_nat a/to_nat b.
Proof. unfold to_nat; rewrite Uint63.div_spec, Z2Nat.inj_div; lia. Qed.
Lemma mod_nat a b : to_nat (a mod b)%uint63 = to_nat a mod to_nat b.
Proof. unfold to_nat; rewrite Uint63.mod_spec, Z2Nat.inj_mod; lia. Qed.
Lemma n0 : to_nat 0%uint63 = 0. Proof. reflexivity. Qed.
Lemma n1 : to_nat 1%uint63 = 1. Proof. reflexivity. Qed.
Lemma n2 : to_nat 2%uint63 = 2. Proof. reflexivity. Qed.
Lemma n3 : to_nat 3%uint63 = 3. Proof. reflexivity. Qed.
Lemma n4 : to_nat 4%uint63 = 4. Proof. reflexivity. Qed.
#[local] Hint Rewrite n0 n1 n2 n3 n4 : uint_const.
Ltac uint :=
  repeat first [rewrite add_nat by uint | rewrite sub_nat by uint
    | rewrite div_nat | rewrite mod_nat | progress autorewrite with uint_const]; try lia.
Ltac tests :=
  repeat first [rewrite eqb_nat | rewrite leb_nat]; autorewrite with uint_const;
  repeat match goal with
  | |- context[if Nat.leb ?a ?b then _ else _] => destruct (Nat.leb_spec a b)
  | |- context[if Nat.eqb ?a ?b then _ else _] => destruct (Nat.eqb_spec a b)
  end.
Ltac rd := cbn [read read_list map mass size denote head0 tl] in *;
  autorewrite with uint_const in *.
Ltac eq_arith := repeat first [reflexivity | solve [fold Nat.add in *; lia] | progress f_equal].
Ltac direct rule := rd; uint; split;
  [applys_eq rule; eq_arith; try lia|lia].

Lemma pair_spec r b c v s :
  to_nat b+to_nat c+size (read_list r)+4 < 2^60 ->
  pair r b c = Some (v,s) ->
  Pair (to_nat b) (to_nat c) (read_list r) (to_nat v) (read_list s).
Proof.
  revert b c v s; induction r as [|d r IH]; intros b c v s H E;
    cbn [pair] in E; rewrite leb_nat, n4 in E;
    destruct (Nat.leb_spec 4 (to_nat b)); try discriminate;
    rewrite eqb_nat, mod_nat, n2, n0 in E;
    destruct (Nat.eqb_spec (to_nat b mod 2) 0).
  - discriminate.
  - inversion E; subst; rd; uint.
    applys_eq (PairOddNil (to_nat b/2-2) (to_nat c)); eq_arith.
  - destruct (pair r (c+b/2-2)%uint63 (d+1)%uint63) as [[v' s']|] eqn:Er; [|discriminate].
    assert (Hr : Pair (to_nat (c+b/2-2)%uint63) (to_nat (d+1)%uint63)
      (read_list r) (to_nat v') (read_list s')).
    { apply IH; [rd; uint|assumption]. }
    assert (Eb : to_nat (c+b/2-2)%uint63 = to_nat c+to_nat b/2-2) by (rd; uint).
    assert (Ed : to_nat (d+1)%uint63 = to_nat d+1) by (rd; uint).
    rewrite Eb, Ed in Hr.
    pose proof (Pair_mass _ _ _ _ _ Hr) as Hm.
    inversion E; subst; rd; uint.
    applys_eq (PairEven (to_nat b/2-2) (to_nat c) (to_nat d) (read_list r)
      (to_nat v') (read_list s')); try eq_arith.
    applys_eq Hr; eq_arith.
  - inversion E; subst; rd; uint.
    applys_eq (PairOdd (to_nat b/2-2) (to_nat c) (to_nat d) (read_list r)); eq_arith.
Qed.

Lemma back_spec l a r : mass (read (FU l a r))+3 < 2^60 ->
  denote (read (FU l a r)) -->* denote (read (back l a r)) /\
  mass (read (back l a r)) <= mass (read (FU l a r))+3.
Proof.
  revert a r; induction l as [|v l IH]; intros a r H.
  - destruct r as [|c r]; cbn [back]; [direct Unilnil|direct Unil].
  - cbn [back]; tests.
    + assert (HM : mass (read (FU l (v-1)%uint63 ((a+1)%uint63::r))) =
        mass (read (FU (v::l) a r))) by (rd; uint).
      destruct (IH (v-1)%uint63 ((a+1)%uint63::r) ltac:(rewrite HM; assumption)) as [Hr Hm].
      split.
      * eapply evstep_trans; [|apply Hr]. rd; uint;
        applys_eq (U3 (read_list l) (to_nat v-3) (to_nat a) (read_list r)); eq_arith.
      * rewrite HM in Hm; assumption.
    + split; [apply evstep_refl|lia].
    + destruct l as [|w l], r as [|c r];
        first [solve [direct U2ReturnNil0]|solve [direct U2ReturnNil]|solve [direct U2Return0]|solve [direct U2Return]].
    + destruct l as [|w l], r as [|c r];
        first [solve [direct U0nilnil]|solve [direct U0nil]|solve [direct U00nil]|solve [direct U00]].
Qed.

Lemma basic_s_spec l a b c r : mass (read (FS l a b c r))+4 < 2^60 ->
  denote (read (FS l a b c r)) -->* denote (read (basic_s l a b c r)) /\
  mass (read (basic_s l a b c r)) = mass (read (FS l a b c r)).
Proof.
  intros H; unfold basic_s; rewrite eqb_nat, mod_nat, n2, n0.
  destruct (Nat.eqb_spec (to_nat b mod 2) 0); rd; uint; split.
  - follow (Incs (to_nat b/2) (read_list l) (to_nat a) 0 (to_nat c) (read_list r)).
    follow S0. finish.
  - lia.
  - follow (Incs (to_nat b/2) (read_list l) (to_nat a) 1 (to_nat c) (read_list r)).
    follow S1. finish.
  - lia.
Qed.

Theorem next_spec x : mass (read x)+4 < 2^60 ->
  denote (read x) -->* denote (read (next x)) /\
  mass (read (next x)) <= mass (read x)+4.
Proof.
  intros H; destruct x as [l a b c r|l a r|l a r|l a r]; cbn [next].
  - destruct (pair r b c) as [[v s]|] eqn:E.
    + assert (HP : Pair (to_nat b) (to_nat c) (read_list r) (to_nat v) (read_list s)).
      { apply pair_spec; [rd; lia|assumption]. }
      pose proof (Pair_mass _ _ _ _ _ HP) as HM.
      assert (HM' : mass (read (FU l (a+v)%uint63 s)) <= mass (read (FS l a b c r))+1)
        by (rd; uint).
      destruct (back_spec l (a+v)%uint63 s ltac:(lia)) as [Hr Hm].
      split; [|lia]. eapply evstep_trans; [|apply Hr]. rd; uint.
      apply Pair_spec; assumption.
    + destruct (basic_s_spec l a b c r H); split; [assumption|lia].
  - tests.
    + destruct l as [|v l], r as [|c r].
      * direct Tnilnil.
      * direct Tnil.
      * direct T0nil.
      * direct T0.
    + destruct r as [|c r]; [direct Tposnil|direct Tpos]; lia.
  - destruct (back_spec l a r ltac:(lia)); split; [assumption|lia].
  - tests.
    + destruct r as [|c r]; [split; [apply evstep_refl|lia]|direct V0].
    + direct Vpos.
Qed.

Lemma stop_sound x : stop x = true -> halts tm (denote (read x)).
Proof.
  destruct x as [l a b c r|l a r|l a r|l a r]; cbn [stop]; try discriminate.
  destruct l as [|v l]; [discriminate|]. rewrite eqb_nat, n1.
  intros H; apply Nat.eqb_eq in H; rd; rewrite H; apply HU1.
Qed.

Fixpoint advance (fuel : nat) (x : state) :=
  match fuel with 0 => x | Datatypes.S n => advance n (next x) end.
Lemma advance_spec fuel x : mass (read x)+4*fuel < 2^60 ->
  denote (read x) -->* denote (read (advance fuel x)) /\
  mass (read (advance fuel x)) <= mass (read x)+4*fuel.
Proof.
  revert x; induction fuel; intros x H; cbn [advance].
  - split; [apply evstep_refl|lia].
  - destruct (next_spec x ltac:(lia)) as [Hr Hm].
    destruct (IHfuel (next x) ltac:(lia)) as [Hrr Hmm].
    split; [eapply evstep_trans; eauto|lia].
Qed.

Definition block_next (s : state*N) : (state*N)+unit :=
  let '(x,budget) := s in
  if stop x then inr tt else match budget with
  | N0 => inl s | Npos _ => inl (advance 1000 x, N.pred budget) end.
Definition checkN (blocks : N) (x : state) :=
  match N_iter_until block_next (inl (x,blocks)) (N.succ blocks) with
  | inl _ => false | inr _ => true end.

Theorem checkN_sound blocks x : mass (read x)+4000*N.to_nat blocks < 2^60 ->
  checkN blocks x = true -> halts tm (denote (read x)).
Proof.
  intros H.
  assert (HI : match N_iter_until block_next (inl (x,blocks)) (N.succ blocks) with
    | inl (y,budget) => denote (read x) -->* denote (read y) /\
        mass (read y)+4000*N.to_nat budget < 2^60
    | inr _ => halts tm (denote (read x)) end).
  { eapply N_iter_until_spec with
      (P := fun s => let '(y,budget) := s in denote (read x) -->* denote (read y) /\
        mass (read y)+4000*N.to_nat budget < 2^60).
    - intros [y budget] [Hr Hm]; unfold block_next; destruct (stop y) eqn:E.
      + eapply halts_evstep; [apply stop_sound, E|apply Hr].
      + destruct budget as [|p]; [split; assumption|].
        destruct (advance_spec 1000 y ltac:(lia)) as [Hrr Hmm].
        split; [eapply evstep_trans; eauto|lia].
    - split; [apply evstep_refl|assumption]. }
  unfold checkN; destruct (N_iter_until block_next (inl (x,blocks)) (N.succ blocks))
    as [[y budget]|u]; [discriminate|intros _; assumption].
Qed.

End Kernel.

Theorem halt_from_check blocks :
  Kernel.mass (Kernel.read Kernel.start)+4000*N.to_nat blocks < 2^60 ->
  Kernel.checkN blocks Kernel.start = true -> halts tm c0.
Proof.
  intros H E; eapply halts_evstep; [apply (Kernel.checkN_sound blocks Kernel.start H E)|apply init].
Qed.

Lemma checker_budget blocks : (blocks <= 1000000000)%N ->
  Kernel.mass (Kernel.read Kernel.start)+4000*N.to_nat blocks < 2^60.
Proof. change ((blocks <= 1000000000)%N -> 4+4000*N.to_nat blocks < 2^60); lia. Qed.

Definition result := Kernel.checkN 35000000%N Kernel.start.
Opaque Kernel.checkN.
Lemma result_sound : result = true -> halts tm c0.
Proof.
  intros H; apply (halt_from_check 35000000%N).
  - apply checker_budget; lia.
  - fold result; assumption.
Qed.

(* The only complete stopping computation: 35 million binary-counted blocks,
   each containing 1000 direct Uint63 next calls. *)
Transparent Kernel.checkN.
Lemma result_check : result = true.
Proof. Helper.native_check_eq. Time Qed.
Opaque Kernel.checkN result.

Theorem halt : halts tm c0.
Proof. apply result_sound, result_check. Qed.

End TM1.

