(* Machine 726, part 4: the search for a closed set of claims, with a table of the claims seen.

   The table is only a help for the search: whatever it answers is checked again on the claims
   themselves, so nothing has to be proved about the packing or about the hash. *)
From Coq Require Import Uint63 PArray List Bool Arith PeanoNat Lia PArith.
From BusyCoq Require Import BB6TailRuns BB6TailClaims.
Import ListNotations.
Import M726 C726.

Module T726.

Local Open Scope uint63_scope.

Fixpoint i_of (n : nat) : int := match n with O => 0 | S n => i_of n + 1 end.

Fixpoint mk_ntab (k : nat) (t : array nat) : array nat :=
  match k with O => t | S k => mk_ntab k (t.[i_of k <- k]) end.
Definition ntab : array nat := mk_ntab 64 (make 64 0%nat).
Definition nat_of (i : int) : nat := ntab.[i land 63].
(* Tables of 64 arrays.  The arrays are kept in two levels of lists with their keys, not
   in an array of arrays: writing a new array into an array costs memory that the
   runtime of Coq does not give back in this loop. *)
Fixpoint alk {A} (k : int) (l : list (int * A)) : option A :=
  match l with
  | [] => None
  | (k', x) :: l' => if k' =? k then Some x else alk k l'
  end.
Fixpoint aupd {A} (k : int) (f : A -> A) (l : list (int * A)) : list (int * A) :=
  match l with
  | [] => []
  | (k', x) :: l' => if k' =? k then (k', f x) :: l' else (k', x) :: aupd k f l'
  end.

Lemma alk_aupd_same {A} k (f : A -> A) l : alk k (aupd k f l) = option_map f (alk k l).
Proof.
  induction l as [|[k' x] l IH]; cbn [alk aupd]; [reflexivity|].
  destruct (k' =? k) eqn:E; cbn [alk]; rewrite E; [reflexivity | exact IH].
Qed.

Lemma alk_aupd_other {A} k k' (f : A -> A) l : k <> k' -> alk k' (aupd k f l) = alk k' l.
Proof.
  intro H. induction l as [|[k0 x] l IH]; cbn [alk aupd]; [reflexivity|].
  destruct (k0 =? k) eqn:E; cbn [alk].
  - apply Uint63.eqb_spec in E. subst k0.
    destruct (k =? k') eqn:E'; [apply Uint63.eqb_spec in E'; contradiction | reflexivity].
  - destruct (k0 =? k'); [reflexivity | exact IH].
Qed.

Lemma alk_in {A} k (l : list (int * A)) x : alk k l = Some x -> exists k', In (k', x) l.
Proof.
  induction l as [|[k' y] l IH]; cbn [alk]; [discriminate|].
  destruct (k' =? k).
  - intro H. inversion H. exists k'. left. reflexivity.
  - intro H. destruct (IH H) as (k0 & H0). exists k0. right. exact H0.
Qed.

Definition arr2 := list (int * list (int * array int)).
Definition get2 (t : arr2) (hi lo : int) : int :=
  match alk (hi >> 3) t with
  | Some r => match alk hi r with Some a => a.[lo] | None => 0 end
  | None => 0
  end.
Definition set2 (t : arr2) (hi lo v : int) : arr2 :=
  aupd (hi >> 3) (aupd hi (fun a => a.[lo <- v])) t.

Lemma get2_set2_other t hi lo v hi' lo' : (hi' = hi /\ lo' = lo -> False) ->
  get2 (set2 t hi lo v) hi' lo' = get2 t hi' lo'.
Proof.
  intro H. unfold get2, set2.
  destruct (hi >> 3 =? hi' >> 3) eqn:E.
  - apply Uint63.eqb_spec in E. rewrite <- E. rewrite alk_aupd_same.
    destruct (alk (hi >> 3) t) as [r|]; cbn [option_map]; [|reflexivity].
    destruct (hi =? hi') eqn:E'.
    + apply Uint63.eqb_spec in E'. subst hi'. rewrite alk_aupd_same.
      destruct (alk hi r) as [a|]; cbn [option_map]; [|reflexivity].
      apply get_set_other. intro; subst; auto.
    + apply Uint63.eqb_false_spec in E'. rewrite alk_aupd_other by exact E'. reflexivity.
  - apply Uint63.eqb_false_spec in E. rewrite alk_aupd_other by exact E. reflexivity.
Qed.

Record tab := mkT { th : arr2; ta : arr2; tb : arr2; tc : arr2; td : arr2 }.

(* decoding *)
Fixpoint dig (f : nat) (w : int) (acc : list nat) : list nat :=
  match f with
  | O => acc
  | S f => if w =? 0 then acc else dig f (w >> 5) (nat_of (w land 31) :: acc)
  end.
Definition runs (a b c d : int) : list nat := dig 12 d (dig 12 c (dig 12 b (dig 12 a []))).
Definition mdec (m : int) : mset := if m <? 64 then Ge (nat_of m) else Eq (nat_of (m - 64)).
Definition menc (M : mset) : int := match M with Ge lo => i_of lo | Eq q => 64 + i_of q end.
Definition pc := (int * int * int * int * int)%type.
Definition decp (x : pc) : claim :=
  let '(hd, a, b, c, d) := x in (mdec (hd land 127), runs a b c d, nat_of ((hd >> 7) land 63)).
Definition slot (t : tab) (hi lo : int) : option claim :=
  let hd := get2 (th t) hi lo in
  if hd =? 0 then None
  else Some (decp (hd, get2 (ta t) hi lo, get2 (tb t) hi lo, get2 (tc t) hi lo, get2 (td t) hi lo)).

Definition Tab (t : tab) (z : claim) : Prop := exists hi lo, slot t hi lo = Some z.

(* equality of claims *)
Definition mset_eqb (M M' : mset) : bool :=
  match M, M' with
  | Ge a, Ge b => Nat.eqb a b
  | Eq a, Eq b => Nat.eqb a b
  | _, _ => false
  end.
Fixpoint list_eqb (x y : list nat) : bool :=
  match x, y with
  | [], [] => true
  | a :: x', b :: y' => Nat.eqb a b && list_eqb x' y'
  | _, _ => false
  end.
Definition claim_eqb (x y : claim) : bool :=
  let '(M, rs, l) := x in let '(M', rs', l') := y in
  mset_eqb M M' && list_eqb rs rs' && Nat.eqb l l'.

Lemma list_eqb_eq x : forall y, list_eqb x y = true -> x = y.
Proof.
  induction x as [|a x IH]; intros [|b y]; cbn; try discriminate; auto.
  intro H. apply andb_true_iff in H. destruct H as [H1 H2].
  apply Nat.eqb_eq in H1. subst. f_equal. auto.
Qed.

Lemma claim_eqb_eq x y : claim_eqb x y = true -> x = y.
Proof.
  destruct x as [[M rs] l], y as [[M' rs'] l']. unfold claim_eqb. intro H.
  apply andb_true_iff in H. destruct H as [H H3]. apply andb_true_iff in H. destruct H as [H1 H2].
  apply Nat.eqb_eq in H3. apply list_eqb_eq in H2. subst.
  destruct M, M'; cbn in H1; try discriminate; apply Nat.eqb_eq in H1; subst; reflexivity.
Qed.

(* hashing *)
Definition mix (h r : int) : int :=
  let h := (h lxor (r + 1)) * 0x3f58476d1ce4e5b9 in
  let h := h lxor (h >> 29) in
  let h := h * 0x14d049bb133111eb in
  h lxor (h >> 32).
Definition spread (h : int) : int := h * 0x1e3779b97f4a7c15.
Definition hiof (h : int) : int := spread h >> 57.
Definition loof (h : int) : int := ((spread h >> 36) land 2097151) land 2097144.
Definition tagof (h : int) : int := spread h land 0x7ffffffff.
Definition seed : int := 77.

Definition mok (m qmin qeq : int) : bool := if m <? 64 then m <=? qmin else m =? qeq.

(* Is the claim o covered by one of the k places from lo on? *)
Fixpoint probe (k : nat) (t : tab) (o : claim) (tag li qmin qeq a b c d hi lo : int) : bool :=
  match k with
  | O => false
  | S k =>
    let hd := get2 (th t) hi lo in
    if hd =? 0 then false
    else if (* nested, so that the later tests are only computed when the earlier ones hold *)
            (if (hd >> 13) =? tag then if li <=? ((hd >> 7) land 63) then
             if mok (hd land 127) qmin qeq then
             if get2 (ta t) hi lo =? a then if get2 (tb t) hi lo =? b then
             if get2 (tc t) hi lo =? c then if get2 (td t) hi lo =? d then
               match slot t hi lo with Some z => covers z o | None => false end
             else false else false else false else false else false else false else false)
         then true
         else probe k t o tag li qmin qeq a b c d hi (lo + 1)
  end.

Lemma probe_sound k t o tag li qmin qeq a b c d hi : forall lo,
  probe k t o tag li qmin qeq a b c d hi lo = true -> exists z, Tab t z /\ covers z o = true.
Proof.
  induction k; intros lo; cbn [probe]; [discriminate|].
  destruct (get2 (th t) hi lo =? 0); [discriminate|].
  match goal with |- (if ?X then _ else _) = _ -> _ => destruct X eqn:E end.
  - intros _.
    repeat match type of E with (if ?c then _ else false) = true => destruct c; [|discriminate E] end.
    destruct (slot t hi lo) as [z|] eqn:Ez; [|discriminate]. exists z. split; [exists hi, lo; exact Ez | assumption].
  - apply IHk.
Qed.

Definition mq (M : mset) : int * int :=
  match M with Ge lo => (i_of lo, 0) | Eq q => (i_of q, 64 + i_of q) end.

(* Is the claim covered by a claim of the table about its first runs? *)
Fixpoint cov (t : tab) (o : claim) (li : int) (M : mset) (rs : list nat) (a b c d h : int) : bool :=
  match rs with
  | [] => let '(qmin, qeq) := mq M in probe 8 t o (tagof h) li qmin qeq a b c d (hiof h) (loof h)
  | r :: rs' =>
    let ri := i_of r in
    if probe 8 t o (tagof h) li ri (64 + ri) a b c d (hiof h) (loof h) then true
    else if (0 <? ri) && (ri <? 32) then
      if (a >> 55) =? 0 then cov t o li M rs' (a * 32 + ri) b c d (mix h ri)
      else if d =? 0 then cov t o li M rs' ri a b c (mix h ri)
      else false
    else false
  end.

Lemma cov_sound t o li M rs : forall a b c d h,
  cov t o li M rs a b c d h = true -> exists z, Tab t z /\ covers z o = true.
Proof.
  induction rs as [|r rs IH]; intros a b c d h; cbn [cov].
  - destruct (mq M) as [qmin qeq]. apply probe_sound.
  - destruct (probe 8 t o (tagof h) li (i_of r) (64 + i_of r) a b c d (hiof h) (loof h)) eqn:E.
    + intros _. eapply probe_sound, E.
    + destruct ((0 <? i_of r) && (i_of r <? 32)); [|discriminate].
      destruct ((a >> 55) =? 0); [apply IH|]. destruct (d =? 0); [apply IH | discriminate].
Qed.

(* packing *)
Fixpoint pack (rs : list nat) (a b c d h : int) : option (int * int * int * int * int) :=
  match rs with
  | [] => Some (a, b, c, d, h)
  | r :: rs' =>
    let ri := i_of r in
    if (0 <? ri) && (ri <? 32) then
      if (a >> 55) =? 0 then pack rs' (a * 32 + ri) b c d (mix h ri)
      else if d =? 0 then pack rs' ri a b c (mix h ri)
      else None
    else None
  end.

Fixpoint free (k : nat) (t : tab) (hi lo : int) : option int :=
  match k with
  | O => None
  | S k => if get2 (th t) hi lo =? 0 then Some lo else free k t hi (lo + 1)
  end.

(* Write the claim into the table (over another one if there is no free place). *)
Definition put (t : tab) (x : claim) : option (tab * pc) :=
  let '(M, rs, l) := x in
  match pack rs 0 0 0 0 seed with
  | None => None
  | Some (a, b, c, d, h) =>
    let hd := (tagof h << 13) lor (i_of l << 7) lor menc M in
    let hi := hiof h in
    let lo := loof h in
    let j := match free 8 t hi lo with Some j => j | None => lo + (tagof h land 7) end in
    let t' := mkT (set2 (th t) hi j hd) (set2 (ta t) hi j a) (set2 (tb t) hi j b)
                  (set2 (tc t) hi j c) (set2 (td t) hi j d) in
    match slot t' hi j with
    | Some z => if claim_eqb z x && claim_eqb (decp (hd, a, b, c, d)) x then Some (t', (hd, a, b, c, d)) else None
    | None => None
    end
  end.

Lemma put_spec t x t' p : put t x = Some (t', p) ->
  decp p = x /\ forall z, Tab t' z -> Tab t z \/ z = x.
Proof.
  destruct x as [[M rs] l]. unfold put.
  destruct (pack rs 0 0 0 0 seed) as [[[[[a b] c] d] h]|]; [|discriminate].
  set (hd := (tagof h << 13) lor (i_of l << 7) lor menc M).
  set (hi := hiof h).
  set (j := match free 8 t hi (loof h) with Some j => j | None => loof h + (tagof h land 7) end).
  set (t1 := mkT _ _ _ _ _).
  destruct (slot t1 hi j) as [z0|] eqn:Ez; [|discriminate].
  destruct (claim_eqb z0 (M, rs, l) && claim_eqb (decp (hd, a, b, c, d)) (M, rs, l)) eqn:Ec; [|discriminate].
  intro H; inversion H; subst t' p. apply andb_true_iff in Ec. destruct Ec as [Ec1 Ec2].
  apply claim_eqb_eq in Ec1, Ec2. split; [exact Ec2|].
  intros z (hi' & lo' & Hs).
  destruct ((hi' =? hi) && (lo' =? j)) eqn:E.
  - apply andb_true_iff in E. destruct E as [E1 E2]. apply Uint63.eqb_spec in E1, E2. subst hi' lo'.
    right. rewrite Ez in Hs. inversion Hs as [Hzz]. rewrite <- Hzz. exact Ec1.
  - left. exists hi', lo'. rewrite <- Hs. unfold slot, t1. cbn [th ta tb tc td].
    assert (Hne : hi' = hi /\ lo' = j -> False).
    { intros [-> ->]. rewrite !Uint63.eqb_refl in E. discriminate. }
    rewrite !get2_set2_other by exact Hne. reflexivity.
Qed.

(* Forget all but the first runs: about want cells of the tape, and at most cnt runs, are kept. *)
Fixpoint cutn (want cnt : nat) (M : mset) (rs : list nat) : mset * list nat :=
  match rs with
  | [] => (M, [])
  | r :: rs' =>
    match cnt with
    | O => (Eq r, [])
    | S cnt' => if (want <=? S r)%nat then (Eq r, [])
                else let '(M', p) := cutn (want - S r) cnt' M rs' in (M', r :: p)
    end
  end.

Section Search.
Variable N : nat.
Variable fuel : nat.
Variables K SL : nat.

(* Treat the outcomes: a claim that is not covered goes on the stack and into the table. *)
Fixpoint absorb (outs : list claim) (stk : list pc) (t : tab) : option (list pc * tab) :=
  match outs with
  | [] => Some (stk, t)
  | o :: outs' =>
    let '(M, rs, l) := o in
    match l with
    | O => absorb outs' stk t
    | _ =>
      if cov t o (i_of l) M rs 0 0 0 0 seed then absorb outs' stk t
      else
        let '(M', rs') := cutn (K + SL * l) 48 M rs in
        if covers (M', rs', l) o then
          match put t (M', rs', l) with
          | Some (t', p) => absorb outs' (p :: stk) t'
          | None => None
          end
        else None
    end
  end.

Definition known (stk : list pc) (z : claim) : Prop := In z (map decp stk).

Lemma absorb_spec outs : forall stk t stk' t', absorb outs stk t = Some (stk', t') ->
  (forall z, known stk z -> known stk' z) /\
  (forall z, Tab t' z -> Tab t z \/ known stk' z) /\
  (forall o, In o outs -> snd o = 0%nat \/ exists z, (Tab t z \/ known stk' z) /\ covers z o = true).
Proof.
  induction outs as [|o outs IH]; intros stk t stk' t'; cbn [absorb].
  - intro H; inversion H; subst. split; [auto|]. split; [auto|]. intros o [].
  - destruct o as [[M rs] l]. destruct l as [|l'].
    + intro H. destruct (IH _ _ _ _ H) as (H1 & H2 & H3). split; [exact H1|]. split; [exact H2|].
      intros o [<-|Ho]; [left; reflexivity | auto].
    + remember (S l') as l.
      destruct (cov t (M, rs, l) (i_of l) M rs 0 0 0 0 seed) eqn:Ec.
      * intro H. destruct (IH _ _ _ _ H) as (H1 & H2 & H3). split; [exact H1|]. split; [exact H2|].
        intros o [<-|Ho]; [|auto]. right. destruct (cov_sound _ _ _ _ _ _ _ _ _ _ Ec) as (z & Hz & Hc).
        exists z. auto.
      * destruct (cutn (K + SL * l) 48 M rs) as [M' rs'].
        destruct (covers (M', rs', l) (M, rs, l)) eqn:Ecv; [|discriminate].
        destruct (put t (M', rs', l)) as [[t1 p]|] eqn:Ep; [|discriminate].
        intro H. destruct (IH _ _ _ _ H) as (H1 & H2 & H3). destruct (put_spec _ _ _ _ Ep) as [Hd Ht].
        assert (Hk : known stk' (M', rs', l)).
        { apply H1. unfold known. cbn [map]. left. exact Hd. }
        split; [|split].
        -- intros z Hz. apply H1. unfold known in *. cbn [map]. right. exact Hz.
        -- intros z Hz. destruct (H2 z Hz) as [Hz'|Hz']; [|auto].
           destruct (Ht z Hz') as [Hz''| ->]; auto.
        -- intros o [<-|Ho].
           ++ right. exists (M', rs', l). auto.
           ++ destruct (H3 o Ho) as [H0|(z & [Hz|Hz] & Hc)]; [auto| |].
              ** right. exists z. split; [|exact Hc]. destruct (Ht z Hz) as [Hz'| ->]; auto.
              ** right. exists z. auto.
Qed.

Record state := mkS { stk : list pc; tbl : tab; ok : bool; cnt : int }.

Definition body (s : state) : state :=
  if ok s then
    match stk s with
    | [] => s
    | p :: rest =>
      match succ N fuel (decp p) with
      | None => mkS (stk s) (tbl s) false (cnt s)
      | Some outs =>
        match absorb outs rest (tbl s) with
        | None => mkS (stk s) (tbl s) false (cnt s)
        | Some (stk', t') => mkS stk' t' true (cnt s + 1)
        end
      end
    end
  else s.

Definition follows (S : claim -> Prop) (x : claim) : Prop :=
  exists outs, succ N fuel x = Some outs /\
    forall o, In o outs -> snd o = 0%nat \/ exists z, S z /\ covers z o = true.

Definition inv (s : state) : Prop :=
  ok s = true -> exists D : list claim,
    let S := fun z => In z D \/ known (stk s) z in
    (forall z, Tab (tbl s) z -> S z) /\ (forall x, In x D -> follows S x) /\ S root.

Lemma body_inv s : inv s -> inv (body s).
Proof.
  intro H. unfold body. destruct (ok s) eqn:Eo; [|exact H].
  destruct (stk s) as [|p rest] eqn:Es; [exact H|].
  destruct (succ N fuel (decp p)) as [outs|] eqn:Esu; [|intro; discriminate].
  destruct (absorb outs rest (tbl s)) as [[stk' t']|] eqn:Ea; [|intro; discriminate].
  intros _. destruct (H Eo) as (D & HT & HD & HR). rewrite Es in *.
  destruct (absorb_spec _ _ _ _ _ Ea) as (H1 & H2 & H3).
  exists (decp p :: D). cbn [stk tbl].
  assert (Hold : forall z, In z D \/ known (p :: rest) z -> In z (decp p :: D) \/ known stk' z).
  { intros z [Hz|Hz]; [left; right; exact Hz|]. unfold known in Hz. cbn [map] in Hz.
    destruct Hz as [<-|Hz]; [left; left; reflexivity | right; apply H1; exact Hz]. }
  split; [|split].
  - intros z Hz. destruct (H2 z Hz) as [Hz'|Hz']; [apply Hold, HT, Hz' | right; exact Hz'].
  - intros x [<-|Hx].
    + exists outs. split; [exact Esu|]. intros o Ho.
      destruct (H3 o Ho) as [H0|(z & [Hz|Hz] & Hc)]; [auto| |].
      * right. exists z. split; [apply Hold, HT, Hz | exact Hc].
      * right. exists z. auto.
    + destruct (HD x Hx) as (outs' & Hs & Hc). exists outs'. split; [exact Hs|].
      intros o Ho. destruct (Hc o Ho) as [H0|(z & Hz & Hcz)]; [auto|].
      right. exists z. split; [apply Hold, Hz | exact Hcz].
  - apply Hold, HR.
Qed.

Definition done (s : state) : bool := ok s && match stk s with [] => true | _ => false end.

Theorem search_closed (s0 : state) (n : positive) :
  inv s0 -> done (Pos.iter body s0 n) = true ->
  exists F : claim -> Prop, F root /\ forall x, F x -> follows F x.
Proof.
  intros H0 Hd. pose proof (Pos.iter_invariant n _ body inv body_inv s0 H0) as H.
  unfold done in Hd. apply andb_true_iff in Hd. destruct Hd as [Ho Hs].
  destruct (stk (Pos.iter body s0 n)) eqn:Es; [|discriminate].
  destruct (H Ho) as (D & _ & HD & HR). rewrite Es in *.
  exists (fun z => In z D). split.
  - destruct HR as [HR|[]]. exact HR.
  - intros x Hx. destruct (HD x Hx) as (outs & Hsu & Hc). exists outs. split; [exact Hsu|].
    intros o Ho'. destruct (Hc o Ho') as [H1|(z & [Hz|[]] & Hcz)]; [auto|]. right. exists z. auto.
Qed.

End Search.

(* the empty table *)
Definition inner_len : int := 2097160.
Definition keys8 : list int := [0; 1; 2; 3; 4; 5; 6; 7].
Definition empty2 (u : unit) : arr2 :=
  map (fun i => (i, map (fun j => (i * 8 + j, make inner_len 0)) keys8)) keys8.

Lemma empty2_zero hi lo : get2 (empty2 tt) hi lo = 0.
Proof.
  unfold get2. destruct (alk (hi >> 3) (empty2 tt)) as [r|] eqn:E; [|reflexivity].
  destruct (alk hi r) as [a|] eqn:E'; [|reflexivity].
  apply alk_in in E. destruct E as (k & E). unfold empty2 in E.
  apply in_map_iff in E. destruct E as (i & E & _).
  apply (f_equal snd) in E. cbn [snd] in E. rewrite <- E in E'.
  apply alk_in in E'. destruct E' as (k' & E').
  apply in_map_iff in E'. destruct E' as (j & E' & _).
  apply (f_equal snd) in E'. cbn [snd] in E'. rewrite <- E'.
  apply get_make.
Qed.

Definition empty_tab (u : unit) : tab :=
  mkT (empty2 u) (empty2 u) (empty2 u) (empty2 u) (empty2 u).

Lemma empty_tab_none z : Tab (empty_tab tt) z -> False.
Proof.
  intros (hi & lo & H). unfold slot, empty_tab in H. cbn [th] in H.
  rewrite empty2_zero in H. discriminate.
Qed.

Definition root_pc : pc := (0, 0, 0, 0, 0).
Definition init (u : unit) : state := mkS [root_pc] (empty_tab u) true 0.

Lemma init_inv N fuel : inv N fuel (init tt).
Proof.
  intros _. exists []. cbn [stk tbl init]. split; [|split].
  - intros z Hz. destruct (empty_tab_none z Hz).
  - intros x [].
  - right. left. vm_compute. reflexivity.
Qed.

End T726.
