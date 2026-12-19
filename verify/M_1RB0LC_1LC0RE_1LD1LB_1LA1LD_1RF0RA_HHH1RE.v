(* PR #137. Split a low working tape from a high tape at a computed checkpoint.
   The high tape either halts or returns at a bounded loss of credit.
   At each call the low-tape simulator pays that cost; no schedule or
   intermediate tapes are part of the certificate. *)

From Coq Require Import String Bool Lists.List PeanoNat Wf_nat NArith PArith ZifyNat Lia.
From BusyCoq Require Import Individual62 Helper ES_v3.
Import ListNotations.

Set Default Goal Selector "!".

Module TM137.
Definition tm := Eval compute in (TM_from_str "1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE").
Arguments tm _ : simpl never.

Local Close Scope sym_scope.
Local Open Scope bool_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* Use the reflected tape throughout, without renumbering states. *)
Definition workTM := Eval compute in (flip tm).

Local Notation "c -->* c'" := (c -[ workTM ]->* c') (at level 40).

Local Notation ev_trans := (@evstep_trans workTM _ _ _).

Lemma evstep_halts {c c' : Q * tape} : c -->* c' -> halts workTM c' -> halts workTM c.
Proof. intros E H. exact (halts_evstep _ _ _ H E). Qed.

Lemma str_lpow_S {A} (u:list A) n s : (u^^(n+1)) *> s = u *> ((u^^n) *> s).
Proof. rewrite Nat.add_1_r;cbn [lpow];apply Str_app_assoc. Qed.

Lemma cons_zero_const0 : S0 >> const S0 = const S0.
Proof. rewrite <- const_unfold. reflexivity. Qed.

Local Arguments lpow : simpl never.

Lemma split2 (x:N) :
  N.to_nat x=2*N.to_nat(N.div2 x)+N.to_nat(if N.odd x then 1%N else 0%N).
Proof. pose proof (N.div2_odd x);unfold N.b2n in *;lia. Qed.

Local Ltac nat_norm :=
  rewrite ?N2Nat.inj_add, ?N2Nat.inj_sub, ?N2Nat.inj_mul in *;
  change (N.to_nat 0) with 0 in *;change (N.to_nat 1) with 1 in *;
  change (N.to_nat 2) with 2 in *;change (N.to_nat 3) with 3 in *.

Inductive Mode := go (d:dir) (q:Q) | mHalt.
Local Notation mC := (go R C).
Local Notation mB := (go L B).
Local Notation mE := (go L E).

(* Only compress Z=001 and T=011. Each run stores its length minus
   one. Literal zeros, even at the cut, need no boundary convention. *)
Inductive Tok := O0 | I1 | Zs (k:N) | Ts (k:N).
Definition State : Type := Mode * list Tok * list Tok.
Definition wZ : list sym := [S0; S0; S1].
Definition wT : list sym := [S0; S1; S1].

Fixpoint stack (l:list Tok) (h:side) : side :=
  match l with
  | [] => h
  | O0::t => S0 >> stack t h
  | I1::t => S1 >> stack t h
  | Zs k::t => (wZ ^^ (N.to_nat k+1)) *> stack t h
  | Ts k::t => (wT ^^ (N.to_nat k+1)) *> stack t h end.

Local Notation "'encR' x" := (stack x (const S0)) (at level 9, x at level 0).

Definition cfgC (l r : side) : Q * tape := r {{C}}> l.

Definition cfgB (l r : side) : Q * tape := r <{{B}} l.

Definition cfgE (l r : side) : Q * tape := r <{{E}} l.

Definition encodeCone (s : State) (l_H : side) : Q * tape :=
  let '(m, ls, rs) := s in
  match m with
  | go R q => encR rs {{q}}> stack ls l_H
  | go L q => encR rs <{{q}} stack ls l_H
  | mHalt => (S0 >> encR rs) <{{F}} stack ls l_H
  end.

Definition encode s := encodeCone s (const S0).

Local Open Scope N_scope.

Definition addZs k l :=
  match l with Zs n::t=>Zs (n+k+1)::t | _=>Zs k::l end.
Definition addTs k l :=
  match l with Ts n::t=>Ts (n+k+1)::t | _=>Ts k::l end.

Definition put x l :=
  match x,l with
  | S1,_=>I1::l
  | S0,_::I1::I1::_=>O0::l
  | S0,O0::I1::t=>addZs 0 t
  | S0,I1::I1::t=>addTs 0 t
  | S0,_=>O0::l end.

Definition popBit l :=
  match l with
  | []=>(S0,[])
  | O0::t=>(S0,t)
  | I1::t=>(S1,t)
  | Zs k::t=>(S0,O0::I1::if k=?0 then t else Zs(k-1)::t)
  | Ts k::t=>(S0,I1::I1::if k=?0 then t else Ts(k-1)::t) end.

Local Open Scope nat_scope.

Lemma stack_Z k t h : stack (addZs k t) h = (wZ ^^ (N.to_nat k+1)) *> stack t h.
Proof. destruct t as [|[] t];try reflexivity;cbn [addZs stack];rewrite lpow_add';f_equal;f_equal;lia. Qed.
Lemma stack_T k t h : stack (addTs k t) h = (wT ^^ (N.to_nat k+1)) *> stack t h.
Proof. destruct t as [|[] t];try reflexivity;cbn [addTs stack];rewrite lpow_add';f_equal;f_equal;lia. Qed.

Lemma stack_put x l h : stack (put x l) h = x >> stack l h.
Proof.
  destruct x,l as [|[] [|[] t]];try reflexivity;
    destruct t as [|[] t];cbn [put];rewrite ?stack_Z,?stack_T;reflexivity.
Qed.

Lemma stack_pop t h (H:t=[] -> h=const S0) :
  stack t h = fst (popBit t) >> stack (snd (popBit t)) h.
Proof.
  destruct t as [|[| |k|k] u];try reflexivity.
  1: rewrite (H eq_refl);symmetry;apply cons_zero_const0.
  all: cbn [stack popBit fst snd];rewrite str_lpow_S;destruct (N.eqb_spec k 0) as [->|E];
       [reflexivity|cbn [stack];replace (N.to_nat (k-1)+1) with (N.to_nat k) by lia;reflexivity].
Qed.

Local Ltac blocks :=
  intros; unfold cfgB,cfgC,cfgE,wZ,wT;
  rewrite ?Nat.mul_add_distr_l, ?(Nat.mul_comm 2), ?Str_app_assoc.

Lemma step_c_001_pow (k : nat) : forall (l r : side),
  cfgC ((wZ ^^ k) *> l) r -->* cfgC l ((wT ^^ k) *> r).
Proof. blocks; es' k & l r. Qed.

(* 11 T^k 0 is (110)^(k+1). Stop with 1 Z^k 00 on the other stack. *)
Lemma cross_run k : forall l r,
  cfgB l ([S1;S1] *> ((wT ^^ k) *> (S0 >> r))) -->*
  cfgB (S1 >> ((wZ ^^ k) *> ([S0;S0] *> l))) r.
Proof. blocks; es' k & l r. Qed.

Local Open Scope N_scope.

Definition cross l r : State :=
  match r with
  | I1::I1::Ts k::u =>
    match popBit u with
    | (S0,t)=>(mB,I1::addZs k (put S0 (put S0 l)),t)
    | _=>(mB,l,r) end
  | _=>(mB,l,r) end.

(* One raw transition. Only the initial stage may read beyond l. *)
Definition write q x l r : State :=
  match workTM (q,x) with
  | Some(y,R,p)=>(go R p,l,put y r)
  | Some(y,L,p)=>(go L p,put y l,r)
  | None=>(mHalt,l,r) end.

Definition edge (blank:bool) (s:State) :=
  let '(m,l,r):=s in match m with
  | go L q=>let '(x,u):=popBit r in write q x l u
  | go R q=>match l,blank with
    | [],false=>s
    | _,_=>let '(x,u):=popBit l in write q x u r end
  | mHalt=>s end.

Local Open Scope nat_scope.

(* Every two Zs reset C on 0011, without inspecting r. *)
Lemma pairs n : forall l r,
  cfgC ([S0;S0;S1;S1] *> ((wZ ^^ (2*n)) *> l)) r -->*
  cfgC ([S0;S0;S1;S1] *> l) ((wT ^^ (2*n)) *> r).
Proof.
  induction n;intros l r;[apply evstep_refl|].
  rewrite Nat.mul_succ_r. rewrite (Nat.add_comm _ 2) at 1.
  rewrite <- !lpow_add'. eapply ev_trans;[|apply IHn].
  unfold cfgC,wZ,wT;cbn [lpow app Str_app];execute.
Qed.

Lemma down_digit (m : nat) (l r : side) :
  cfgE l ((wT ^^ (m + 2)) *> ([S0; S1] *> r)) -->*
  cfgE ([S0; S1] *> ((wZ ^^ (m + 1)) *> ([S0; S1; S1] *> l))) r.
Proof. blocks; es' m & l r. Qed.

(* End a carry at the next request to the other stack. *)
Definition Carry r s := forall h,
  cfgE ([S0;S1] *> h) r -->* cfgC h ([S0;S1;S1;S1;S1] *> s).
Inductive Carries : nat -> side -> side -> Prop :=
| noCarry r : Carries 0 r r
| firstCarry n r s t : Carry r s -> Carries n s t -> Carries (S n) r t.

Definition digit1 k r := (wT ^^ k) *> ([S0;S1] *> r).
Definition digit4 k r := (wT ^^ k) *> ([S0;S1;S1;S1;S1] *> r).

Lemma reset_digit k t : Carry (digit4 k t) (digit1 k t).
Proof. unfold Carry,digit1,digit4;intro h;blocks;es' k & h t. Qed.

Lemma carry1 k r s : Carry r s -> Carry (digit1 (k+2) r) (digit4 (k+1) s).
Proof.
  intros H l. eapply ev_trans;[apply down_digit|]. eapply ev_trans;[apply H|].
  eapply ev_trans;[apply step_c_001_pow|].
  unfold digit4,cfgC,wT;cbn [Str_app];execute.
Qed.

(* A carry from farther right costs one T and causes two carries here. *)
Lemma double_carry a r s (C:Carries a r s) :
  forall k, a<=k -> Carries (2*a) (digit1 (k+1) r) (digit1 (k-a+1) s).
Proof.
  induction C as [r|a r t s H C J];intros k K.
  - rewrite Nat.sub_0_r;apply noCarry.
  - destruct k;[lia|]. rewrite Nat.sub_succ.
    replace (S k+1) with (k+2) by lia. replace (2*S a) with (S (S (2*a))) by lia.
    eapply firstCarry;[apply carry1,H|].
    eapply firstCarry;[apply reset_digit|apply J;lia].
Qed.

Local Open Scope N_scope.

(* E turns T^(k+1) 01 into 01 Z^k T on the other stack. *)
Definition down r l : option State :=
  match r with
  | Ts k::O0::I1::t =>
    if 1<=?k then Some(mE,O0::I1::Zs (k-1)::Ts 0::l,t) else None
  | _ => None end.

(* On Z^n T 01 the turn emits 2*(n/2)+1 copies of T.
   Otherwise scan just the even part of n. Both start in C on 0011. *)
Definition turn k l r : option State :=
  match l,r with
  | Ts 0::O0::I1::t,O0::I1::I1::I1::I1::v=>
    let ts:=Ts (2*N.div2(k+1)) in
    Some (if N.odd(k+1)
      then (mC,I1::O0::I1::t,O0::I1::I1::I1::I1::I1::ts::r)
      else (mC,O0::Ts 0::t,O0::I1::I1::I1::I1::ts::O0::I1::v))
  | _,_=>None end.

Definition up l r :=
  match l with
  | Zs k::t=>Some (mC,t,addTs k r)
  | O0::Ts 0::Zs k::t=>
    match turn k t r with
    | Some _ as z=>z
    | None=>if 1<=?k then
        let v:=if N.odd(k+1) then addZs 0 t else t in
        Some (mC,O0::Ts 0::v,addTs (2*N.div2(k+1)-1) r)
      else None end
  | _=>None end.

(* T^n 01111 -> T^n 01, including n=0 when a following 1
   allows us to reassemble the first T. *)
Definition reset r :=
  match r with
  | O0::I1::I1::I1::I1::I1::t=>Some (addTs 0 t)
  | Ts k::O0::I1::I1::I1::I1::t=>Some (Ts k::O0::I1::t)
  | _=>None end.

Fixpoint countR (fuel:nat) (lim:N) (r:list Tok) : N * list Tok :=
  match fuel with
  | O=>(0,r)
  | S n=>if lim=?0 then (0,r) else
    match reset r with
    | Some t=>let '(a,v):=countR n (lim-1) t in (a+1,v)
    | None=>match r with
      | Ts k::O0::I1::t=>let '(a,v):=countR n (N.min (N.div2 lim) k) t in
        (2*a,Ts (k-a)::O0::I1::v)
      | _=>(0,r) end
    end
  end.

Local Notation odometer := (countR 256%nat (N.shiftl 1 300)).

Local Open Scope nat_scope.

Local Opaque N.mul.

Lemma reset_ok r t : reset r=Some t -> Carry (encR r) (encR t).
Proof.
  destruct r as [|[| | |k] v];try discriminate;
    do 5 (destruct v as [|[] v];try discriminate);intros [= <-].
  - rewrite stack_T. exact (reset_digit 0 (S1 >> encR v)).
  - exact (reset_digit (N.to_nat k+1) (encR v)).
Qed.

Local Ltac skip_count := solve [intros [= <- <-];split;[lia|apply noCarry]].
Lemma countR_ok n lim r a out : countR n lim r=(a,out) ->
  (a<=lim)%N /\ Carries (N.to_nat a) (encR r) (encR out).
Proof.
  revert lim r a out. induction n as [|n IH];intros lim r a out;cbn [countR];[skip_count|].
  destruct (N.eqb_spec lim 0);[skip_count|].
  destruct (reset r) as [t|] eqn:F.
  - destruct (countR n (lim-1)%N t) as [x v] eqn:E. intros [= <- <-].
    destruct (IH _ _ _ _ E) as [W V];split;[lia|].
    nat_norm;rewrite Nat.add_1_r. eapply firstCarry;[apply reset_ok,F|exact V].
  - destruct r as [|[| | |k] t];try skip_count.
    do 2 (destruct t as [|[] t];try skip_count).
    destruct (countR n (N.min (N.div2 lim) k) t) as [x v] eqn:E.
    destruct (IH _ _ _ _ E) as [W C]. intros [= <- <-].
    split;[pose proof (split2 lim);lia|].
    cbn [stack];nat_norm;exact (double_carry _ _ _ C (N.to_nat k) ltac:(lia)).
Qed.

(* Each carry makes one call on the other tape. Before the cut
   the tape is pure Z, so that call simply adds three Zs. *)
Definition pureWall k := [S0;S1] *> ((wZ ^^ k) *> const S0).
Definition wall (k:N) (r:list Tok) : State := (mE,[O0;I1;Zs k],r).

Lemma wall_carries n r t (H:Carries n r t) : forall k,
  cfgE (pureWall k) r -->* cfgE (pureWall (k+3*n)) t.
Proof.
  induction H as [r|n r s t H C J];intro k.
  - rewrite Nat.add_0_r;apply evstep_refl.
  - replace (k+3*S n) with (k+3+3*n) by lia.
    eapply ev_trans;[exact (H ((wZ ^^ k) *> const S0))|]. eapply ev_trans;[|apply J].
    unfold pureWall. blocks;es' k & s.
Qed.

Definition cp_0 : State := (mB, [I1], []).

Lemma from_blank : halts workTM (encode cp_0) -> halts tm c0.
Proof.
  intro H. eapply halts_evstep.
  2: exact (evstep_one (@step_right tm A B S0 S1 (const S0) (const S0) eq_refl)).
  (* Transport pointwise, without equality of transition functions. *)
  refine (perm_halts (flip workTM) tm (fun q=>q) B _ _ (flip_halts _ _ H)).
  split;intros q s;destruct q,s;intros;assumption.
Qed.

Lemma stack_app (l1 l2 : list Tok) (l_H : side) :
  stack (l1 ++ l2) l_H = stack l1 (stack l2 l_H).
Proof.
  induction l1 as [|[] ts IH];cbn [app stack];now rewrite ?IH.
Qed.

Lemma down_ok l r s h : down r l=Some s ->
  encodeCone (mE,l,r) h -->* encodeCone s h.
Proof.
  destruct r as [|[| | |k] t];try discriminate.
  do 2 (destruct t as [|[] t];try discriminate).
  cbn [down]. destruct (1 <=? k)%N eqn:K;intros [= <-]. apply N.leb_le in K.
  cbn [encodeCone stack]. nat_norm.
  replace (N.to_nat k+1) with (N.to_nat k-1+2) by lia.
  apply down_digit.
Qed.

Lemma turn_ok k l r s h : turn k l r=Some s ->
  encodeCone (mC,O0::Ts 0::Zs k::l,r) h -->* encodeCone s h.
Proof.
  destruct l as [|[| | |[|]] t];try discriminate.
  do 2 (destruct t as [|[] t];try discriminate).
  do 5 (destruct r as [|[] r];try discriminate).
  pose proof (split2 (k+1)) as E. cbn [turn]. intros [= <-].
  remember (N.to_nat (N.div2 (k+1))) as a.
  destruct (N.odd (k+1));cbn [encodeCone stack];nat_norm;rewrite <-Heqa.
  1: replace (N.to_nat k+1) with (a*2+1) by lia.
  2: replace (N.to_nat k+1) with (a*2) by lia.
  all: rewrite (Nat.mul_comm 2); cbn [lpow app wT Str_app];blocks;es' a & (stack t h) (encR r).
Qed.

Lemma up_ok l r s h : up l r=Some s ->
  encodeCone (mC,l,r) h -->* encodeCone s h.
Proof.
  destruct l as [|[| |k|] l];try discriminate.
  2: { intros [= <-]. cbn [encodeCone stack]. rewrite stack_T. apply step_c_001_pow. }
  destruct l as [|[| | |[|]] l];try discriminate.
  destruct l as [|[| |k|] t];try discriminate.
  cbn [up]. destruct (turn k t r) eqn:E;[intros [= <-];apply turn_ok,E|].
  destruct (N.leb_spec 1 k);[|discriminate]. intros [= <-].
  pose proof (split2 (k+1)%N) as D.
  cbn [encodeCone stack]. rewrite stack_T. nat_norm.
  replace (2*N.to_nat (N.div2 (k+1))-1+1) with (2*N.to_nat (N.div2 (k+1))) by
    (destruct (N.odd (k+1));lia).
  rewrite D. destruct (N.odd (k+1));
    [rewrite stack_Z,<- (lpow_add' wZ)|rewrite (Nat.add_0_r (2*_))];apply pairs.
Qed.

Lemma cross_ok l r h : encodeCone (mB,l,r) h -->* encodeCone (cross l r) h.
Proof.
  do 2 (destruct r as [|[] r];try apply evstep_refl).
  destruct r as [|[| | |k] u];try apply evstep_refl.
  cbn [cross]. pose proof (stack_pop u (const S0) (fun _=>eq_refl)) as U.
  destruct (popBit u) as [[] r];try apply evstep_refl.
  cbn [encodeCone stack]. cbn [fst snd] in U.
  rewrite stack_Z,!stack_put,U. apply cross_run.
Qed.

Lemma write_ok q x l r h :
  (q;;encR r {{x}} stack l h) -->* encodeCone (write q x l r) h.
Proof.
  unfold write. destruct (workTM _) as [[[y [|]] p]|] eqn:E.
  1,2: cbn [encodeCone];rewrite stack_put;apply evstep_one.
  1: apply step_left,E.
  1: apply step_right,E.
  destruct q,x;try discriminate;apply evstep_refl.
Qed.

Lemma edge_ok b s h : (b=true -> h=const S0) ->
  encodeCone s h -->* encodeCone (edge b s) h.
Proof.
  intros F. destruct s as [[[[|] q|] l] r];[| |apply evstep_refl].
  - pose proof (stack_pop r (const S0) (fun _=>eq_refl)) as E.
    cbn [edge encodeCone]. destruct (popBit r) as [x u]. rewrite E. apply write_ok.
  - destruct l as [|a l].
    + destruct b;[rewrite (F eq_refl);apply (write_ok q S0 [] r)|apply evstep_refl].
    + pose proof (stack_pop (a::l) h ltac:(discriminate)) as E.
      cbn [edge encodeCone]. destruct (popBit (a::l)) as [x u]. rewrite E. apply write_ok.
Qed.

Definition hR (q : Q) (r l : side) : Q * tape := r {{q}}> l.

Definition hL (q : Q) (r l : side) : Q * tape := r <{{q}} l.

Lemma mod3_cases (n : nat) : n mod 3 = 0 \/ n mod 3 = 1 \/ n mod 3 = 2.
Proof.
  pose proof (Nat.mod_upper_bound n 3 ltac:(lia)). lia.
Qed.

Definition ones (k:nat) := [S1]^^k.

Definition w01 (n : nat) : list Sym := S0 :: ones n.

(* Keep the even run separate from 01. Two ones peel by conversion. *)
Definition pmWord k l := [S0;S1;S1] *> (ones (k*2) *> ([S0;S1] *> l)).

(* High tape. Instead of constructing the result of every excursion,
   bound its weight, with Z contributing zero. The tags refine this
   bound for each possible return state (A,B,E,F). *)
(* F k = 0 H k, H k = 1^(2k) 01. Thus Z = F 0 and PM(j) = F (j+1).
   A pair can be peeled by conversion. With the leading zero each
   pair costs three; without it, H 0 is the exceptional word 01. *)
Inductive WTok := Fp (k:nat) | Hp (k:nat) | W_z1 | W_b0 | W_p11.
Local Notation W_z := (Fp 0).

Definition tokBits t l :=
  match t with
  | Fp k => S0 >> (ones (k*2) *> ([S0;S1] *> l))
  | Hp k => ones (k*2) *> ([S0;S1] *> l)
  | W_z1 => [S0;S0;S1;S1] *> l
  | W_b0 => S0 >> l
  | W_p11 => [S1;S1] *> l
  end.

Definition tokWt t :=
  match t with
  | Fp k => 3*k
  | Hp 0 | W_p11 => 8
  | Hp k => 3*k+4
  | W_z1 | W_b0 => 4
  end.

Fixpoint encToks (ts : list WTok) : side :=
  match ts with
  | [] => const S0
  | t :: rest => tokBits t (encToks rest)
  end.

Fixpoint wt (ts : list WTok) : nat :=
  match ts with
  | [] => 0
  | t :: rest => tokWt t + wt rest
  end.

Lemma addZ ts k : exists t, encToks t = (wZ ^^ k) *> encToks ts /\ wt t = wt ts.
Proof.
  induction k as [|k [t [V W]]];[now exists ts|].
  exists (W_z::t). cbn [encToks tokBits wt tokWt]. now rewrite V,W.
Qed.

Definition bud01 (n : nat) : nat :=
  match n mod 3 with
  | 0 => 4
  | 1 => 3
  | _ => 0
  end.

Definition costBD k := 4 + bud01 (S k).

Inductive TagA := TA_pm | TA_st | TA_any.

Inductive TagB := TB_lt | TB_st.

(* At PM, C guarantees a strict B exit. For both other A tags it
   may leave a full B, but one T always restores strictness. *)
Definition afterC t := match t with TA_pm => TB_lt | _ => TB_st end.

(* Only tight returns require a particular prefix. Both languages
   ignore arbitrarily many Zs; the wider one admits three extra words. *)
Inductive Tail (wide:bool) (B:nat) : side -> Prop :=
| loose l : (exists ts,l=encToks ts /\ wt ts<B) -> Tail wide B l
| pad l : Tail wide B l -> Tail wide B (wZ *> l)
| pm j ts : 3*S j+wt ts<=B -> Tail wide B (pmWord j (encToks ts))
| t00 ts : wide=true -> 8+wt ts<=B -> Tail wide B ([S0;S0] *> encToks ts)
| t01 ts : wide=true -> 8+wt ts<=B -> Tail wide B ([S0;S1] *> encToks ts)
| t011 ts : wide=true -> 12+wt ts<=B -> Tail wide B ([S0;S1;S1] *> encToks ts).

Definition SatA (B : nat) (t : TagA) (l : side) : Prop :=
  match t with
  | TA_pm => Tail false B l
  | TA_st => Tail true B l
  | TA_any => exists ts : list WTok, l = encToks ts /\ wt ts <= B
  end.

Definition SatB (B : nat) (t : TagB) (l : side) : Prop :=
  match t with
  | TB_lt => exists ts : list WTok, l = S1 >> encToks ts /\ 4 + wt ts + 1 <= B
  | TB_st => exists l', l = S1 >> l' /\ 4 <= B /\ Tail true (B - 4) l'
  end.

Definition SatE (B : nat) (l : side) : Prop :=
  exists j ts, l = ones (j*2) *> ([S0;S1] *> encToks ts) /\ 3*S j+wt ts <= B.

Definition SatF (B : nat) (l : side) : Prop :=
  exists j ts, l = ones (1+j*2) *> ([S0;S1] *> encToks ts) /\ 3*j+7+wt ts <= B.

Definition GoodExit (p : nat) (ta : TagA) (tb : TagB) (qL : Q) (l : side) : Prop :=
  match qL with
  | A => SatA p ta l | B => SatB p tb l
  | E => SatE p l | F => SatF p l
  | _ => False
  end.

Lemma strict_or_B {w a b q l} (H:GoodExit w a b q l) :
  GoodExit w a TB_lt q l \/ (q=B /\ SatB w b l).
Proof. destruct q;auto. Qed.

(* Backwards contract: it is enough that every allowed exit halts.
   This covers an internal halt without an extra case at each use. *)
Definition Exits B ta tb c r :=
  (forall q l,GoodExit B ta tb q l -> halts workTM (hL q r l)) -> halts workTM c.

(* Read l with k ones stacked on r, or return across 01^k. *)
Definition Reads P a b q k l r := Exits P a b (hR q (ones k *> r) l) r.
Definition Returns P a b q k l r := Exits P a b (hL q (w01 k *> r) l) r.

Lemma tail_toks b B l (H:Tail b B l) : exists ts,l=encToks ts /\ wt ts<=B.
Proof.
  induction H as [l [ts [-> W]]|l _ [ts [-> W]]|j ts W|ts _ W|ts _ W|ts _ W].
  1: exists ts.
  2: exists (W_z::ts).
  3: exists (Fp (S j)::ts).
  4: exists (W_b0::W_b0::ts).
  5: exists (Hp 0::ts).
  6: exists (W_b0::W_p11::ts).
  all: split;[reflexivity|cbn [wt tokWt];lia].
Qed.

(* At the same budget the A languages form a chain PM < stable < any;
   a spare unit always puts the exit in the smallest language. *)
Class Forget {T:Type} (F:nat->T->side->Prop) (a b:T) : Prop :=
  forget : forall B l, F B a l -> F B b l.

#[local] Instance keep {T} (F:nat->T->side->Prop) a : Forget F a a := fun _ _ H => H.

#[local] Instance anyA t : Forget SatA t TA_any.
Proof.
  intros B l H. destruct t;[exact (tail_toks _ _ _ H)|exact (tail_toks _ _ _ H)|exact H].
Qed.

#[local] Instance fromPM t : Forget SatA TA_pm t.
Proof.
  destruct t;intros B l H;[exact H| |exact (tail_toks _ _ _ H)].
  change (Tail false B l) in H. induction H;try discriminate;[apply loose|apply pad|apply pm];auto.
Qed.

#[local] Instance strictB t : Forget SatB TB_lt t.
Proof.
  destruct t; intros B l H; [exact H|].
  destruct H as [ts [-> W]]. exists (encToks ts). split;[reflexivity|split;[lia|]].
  apply loose;exists ts;split;[reflexivity|lia].
Qed.

Lemma B_toks B t l (H:SatB B t l) : exists ts,l=S1 >> encToks ts /\ 4+wt ts<=B.
Proof.
  destruct t.
  - destruct H as [ts [-> W]]. exists ts;split;[reflexivity|lia].
  - destruct H as [v [-> [W G]]],(tail_toks _ _ _ G) as [ts [-> V]].
    exists ts;split;[reflexivity|lia].
Qed.

Lemma relax {B i j a b q l} (H:GoodExit B i j q l)
    {C:Forget SatA i a} {D:Forget SatB j b} :
  GoodExit B a b q l.
Proof.
  destruct q;cbn [GoodExit] in *;try contradiction;
    [exact (C B l H)|exact (D B l H)|exact H|exact H].
Qed.

Lemma spare B P (L:B<P) {i j q l} (V:GoodExit B i j q l) :
  GoodExit P TA_pm TB_lt q l.
Proof.
  destruct q;cbn [GoodExit] in *;try contradiction.
  1: apply loose; apply (anyA i) in V.
  2: apply B_toks in V.
  1,2: destruct V as [ts [-> W]];exists ts;split;[reflexivity|lia].
  all: destruct V as [m [ts [-> W]]];exists m,ts;split;[reflexivity|lia].
Qed.

Lemma weaken {B i j a b x r} (H:Exits B i j x r)
    {C:Forget SatA i a} {D:Forget SatB j b} :
  Exits B a b x r.
Proof. intros K. apply H;intros q l V. exact (K q l (relax V)). Qed.

Lemma Exits_of_lt B P (L:B<P) {i a j b x r} :
  Exits B i j x r -> Exits P a b x r.
Proof. intros H K. apply H;intros q l V. exact (K q l (relax (spare B P L V))). Qed.

Lemma Exits_of_ev {B ta tb c1 c2 r} :
  c1 -->* c2 -> Exits B ta tb c2 r -> Exits B ta tb c1 r.
Proof. intros T H K;exact (evstep_halts T (H K)). Qed.

Local Ltac small := unfold hR,hL; cbn [ones lpow w01 pmWord wZ wT tokBits encToks app Str_app]; execute.

Lemma Exits_of_exit B ta tb c r l' qL :
  c -->* hL qL r l' -> GoodExit B ta tb qL l' -> Exits B ta tb c r.
Proof. intros T V K;exact (evstep_halts T (K qL l' V)). Qed.

Lemma Exits_bind {B1 B2 ta ta' tb tb' c r1 r2} :
  Exits B1 ta tb c r1 ->
  (forall qL l', GoodExit B1 ta tb qL l' -> Exits B2 ta' tb' (hL qL r1 l') r2) ->
  Exits B2 ta' tb' c r2.
Proof. intros H F K. apply H;intros q l V;exact (F q l V K). Qed.

Local Tactic Notation "resume" uconstr(t) "as" ident(q) ident(l) ident(H) :=
  eapply Exits_bind; [exact t | intros q l H].

(* Small, nonrecursive cases: execute until the first return to r.
   The returned head and its tape are inferred by unification. *)
Local Ltac land :=
  eapply Exits_of_exit;
  [ solve [small]
  | cbn [GoodExit]; lazymatch goal with |- SatA _ TA_pm _ => apply loose | _ => idtac end ].

Local Tactic Notation "blanks" integer(n) :=
  cbn [encToks];do n rewrite <- cons_zero_const0 at 1.

Local Ltac digits :=
  unfold hR,w01,pmWord,ones;
  rewrite ?(Nat.mul_comm 2),?Nat.mul_succ_l,?(Nat.add_comm _ 2);cbn [Str_app].

Lemma A_Ts (a : nat) : forall (l r : side),
  hL A ((wT ^^ a) *> r) l -->* hL A r ((wZ ^^ a) *> l).
Proof. intros;unfold hL,wZ,wT;es' a & l r. Qed.

(* Only split residues actually occurring in a budget table. *)
Local Ltac tally :=
  cbn [wt tokWt] in *; unfold costBD,bud01 in *;
  repeat match goal with
  | |- context [match ?k mod 3 with O => _ | S _ => _ end] =>
      let H:=fresh in destruct (mod3_cases k) as [H|[H|H]]; rewrite H in *
  | G:context [match ?k mod 3 with O => _ | S _ => _ end] |- _ =>
      let H:=fresh in destruct (mod3_cases k) as [H|[H|H]]; rewrite H in *
  end; lia.

(* A stronger contract may always be used, including after a few
   ordinary transitions. The remaining side conditions are costs. *)
Local Tactic Notation "lift" uconstr(call) := refine (weaken call);tally.
Local Tactic Notation "via" uconstr(call) :=
  refine (Exits_of_ev _ (weaken call));[solve [small]|tally ..].

(* enter runs to a recursive call; resume starts right at it. *)
Local Tactic Notation "enter" uconstr(t) "as" ident(q) ident(l) ident(H) :=
  refine (Exits_of_ev _ (Exits_bind t _));[solve [small]|tally ..|intros q l H].

Local Tactic Notation "returnA" uconstr(ts) :=
  eapply Exits_of_exit with (qL:=A) (l':=encToks ts);
  [small|cbn [GoodExit];try apply loose; exists ts;split;[reflexivity|tally]].

Lemma hcost k : tokWt (Hp k)<=3*k+8.
Proof. destruct k;cbn [tokWt];lia. Qed.

(* B and D charge the same fee. D also covers k=1: we need its
   strict B exit, not a stable A exit, when B reads F(m+1). *)
Definition scan P k ts r :=
  Reads P TA_st (match k mod 3 with 0=>TB_lt | _=>TB_st end) B k (encToks ts) r /\
  Reads P TA_any (match k mod 3 with 2=>TB_st|_=>TB_lt end) D k (encToks ts) r.

(* Induct on the budget. Lemma order handles calls at equal weight. *)
Record MasterInv (P : nat) : Prop := mkMasterInv {
  mi_C : forall t l r, SatA P t l -> Exits P t (afterC t) (hR C r l) r;
  mi_BD : forall k ts r, 1<=k -> wt ts+costBD k<=P -> scan P k ts r;
  mi_T : forall t q l r, GoodExit P t (afterC t) q l ->
    Returns P t TB_lt q 2 l r
}.

Lemma read ts (I:MasterInv (wt ts)) r : Exits (wt ts) TA_any TB_st (hR C r (encToks ts)) r.
Proof. apply (mi_C _ I TA_any). now exists ts. Qed.

Section Layers.
Variable P : nat.
Hypothesis IH : forall p, p < P -> MasterInv p.

(* A cheaper recursive call gives the strongest return contract. *)
Lemma belowD k ts r (K:1<=k) (W:wt ts+costBD k<P) :
  Reads P TA_pm TB_lt D k (encToks ts) r.
Proof. exact (Exits_of_lt _ P W (proj2 (mi_BD _ (IH _ W) k ts r K (le_n _)))). Qed.

Lemma belowB k ts r (K:1<=k) (W:wt ts+costBD k<P) :
  Reads P TA_pm TB_lt B k (encToks ts) r.
Proof. exact (Exits_of_lt _ P W (proj1 (mi_BD _ (IH _ W) k ts r K (le_n _)))). Qed.

(* Three more ones in w01 give another call at the same credit B.
   In state A the left language t must be preserved by C followed
   by T. In E the same three ones leave C reading PM(j).
   B and F cannot recur. *)
Lemma return3 B t u i a b
    (hb : B + bud01 i <= P)
    (readC : forall l r, SatA B t l -> Exits B t u (hR C r l) r)
    (one : forall q v r, GoodExit B t u q v -> Returns B t TB_lt q 2 v r)
    (readPM : forall l r, Tail false B l -> Exits B TA_pm TB_lt (hR C r l) r)
    (stopA : forall l r, SatA B t l -> Returns P a b A i l r)
    (stopE : forall l r, SatE B l -> Returns P a b E i l r) :
  forall n q l r, n mod 3=i -> GoodExit B t TB_lt q l ->
    Returns P a b q n l r.
Proof.
  induction n as [n ih] using lt_wf_ind;intros q l r M H. subst i.
  destruct q;cbn [GoodExit] in H;try contradiction.
  2: { destruct H as [ts [-> W]].
       via (belowB (2+n) ts r _ _). }
  3: intros _;apply halted_halts;reflexivity.
  all: destruct (Nat.lt_ge_cases n 3);
       [rewrite Nat.mod_small in * by lia;auto|replace n with (3+(n-3)) at 1 by lia].
  - enter (readC l (wT *> (w01 (n-3) *> r)) H) as p y U.
    resume (one p y _ U) as q v V.
    refine (ih (n-3) _ q v r _ V);lia.
  - destruct H as [j [ts [-> W]]].
    enter (readPM _ (w01 (n-3) *> r) (pm false B j ts W)) as q v V.
    refine (ih (n-3) _ q v r _ (relax V));lia.
Qed.

Lemma strictT ta qL l r (Hg:GoodExit P ta TB_lt qL l) :
  Returns P ta TB_lt qL 2 l r.
Proof.
  destruct qL;cbn [GoodExit] in Hg;try contradiction.
  - land.
    destruct ta;try exact (pad _ _ _ Hg).
    destruct Hg as [ts [-> Hw]]. exists (W_z::ts);split;[reflexivity|tally].
  - destruct Hg as [ts [-> Hw]].
    via (belowB 4 ts r _ _).
  - destruct Hg as [j [ts [-> Hw]]].
    land.
    exact (fromPM ta P _ (pm false P j ts Hw)).
  - intros _. apply halted_halts;reflexivity.
Qed.

(* Crossing a run below P. The only terminal case that needs a
   stable tail is a full A at residue zero: it becomes a full B. *)
Lemma lower_run n B s b q l r (L:B<P) (W:B+bud01 n<=P)
    (Z:n mod 3=0 -> B+4=P -> s=TA_st /\ b=TB_st) :
  GoodExit B s TB_lt q l ->
  Returns P TA_pm b q n l r.
Proof.
  pose proof (IH B L) as I.
  refine (return3 B s _ (n mod 3) _ _ ltac:(tally) (mi_C B I s) (mi_T B I s)
            (mi_C B I TA_pm) _ _ n q l r eq_refl).
  - intros v u H. destruct (anyA _ _ _ H) as [ts [-> V]].
    unfold bud01 in W. destruct (mod3_cases n) as [M|[M|M]];rewrite M in *;land.
    + destruct (Nat.eq_dec (B+4) P).
      * destruct (Z eq_refl e) as [-> ->]. exists (encToks ts);split;[reflexivity|].
        split;[lia|replace (P-4) with B by lia;exact H].
      * apply (strictB b). exists ts;split;[reflexivity|lia].
    + exists 0,ts;split;[reflexivity|lia].
    + exists (W_z::ts);split;[reflexivity|tally].
  - intros v u [j [ts [-> V]]]. unfold bud01 in W.
    destruct (mod3_cases n) as [M|[M|M]];rewrite M in *;land.
    + exists j,ts;split;[reflexivity|lia].
    + exists (S j),ts;split;[reflexivity|lia].
    + exists (Fp (S j)::ts);split;[reflexivity|tally].
Qed.

Lemma spare_run n B q l r (L:B+bud01 n<P) (H:GoodExit B TA_any TB_st q l) :
  Returns P TA_pm TB_lt q n l r.
Proof.
  destruct (strict_or_B H) as [G|[-> U]].
  - apply (lower_run n B TA_any);[lia|lia|intros;tally|exact G].
  - destruct (B_toks _ _ _ U) as [ts [-> W]].
    via (belowB (2+n) ts r _ _).
Qed.

Lemma cheap n B x r (L:B+bud01 n<P)
    (call:MasterInv B -> Exits B TA_any TB_st x (w01 n *> r)) :
  Exits P TA_pm TB_lt x r.
Proof.
  resume (call (IH B ltac:(lia))) as q l G. exact (spare_run n B q l r L G).
Qed.

Lemma cheapC n ts r (L:wt ts+bud01 n<P) :
  Exits P TA_pm TB_lt (hR C (w01 n *> r) (encToks ts)) r.
Proof. exact (cheap n _ _ r L (fun M => read ts M _)). Qed.

(* The zero under A may equally be the first symbol of the return path. *)
Lemma A0 k ts r (L:wt ts+bud01 k<P) :
  Reads P TA_pm TB_lt A k (S0 >> encToks ts) r.
Proof.
  refine (spare_run k _ A _ r L _).
  exists ts;auto.
Qed.

(* A lone 1 never needs to be a digit: either it joins Z to form
   Z1, or C immediately consumes it and calls B with one 1. *)
Lemma A11 k ts r (W:wt ts+4+bud01 k<P) :
  Reads P TA_pm TB_lt A k ([S1;S1] *> encToks ts) r.
Proof.
  via (cheap k (wt ts+4) _ r W (fun M=>weaken (proj1 (mi_BD _ M 1 ts _ _ (le_n _))))).
Qed.

(* Only 01 and 011 under the initial zero may use the whole budget.
   Reassign that zero to the return path without taking a step. *)
Lemma tightA k l r a b (Hk:2<=k) (Hw:wt l+(8+bud01 k)<=P)
    (next:forall v,Tail true (P-bud01 k) v ->
      Returns P a b A k v r) :
  Reads P a b A k (encToks l) r.
Proof.
  destruct l as [|[[|m]|[|m]| | | ] ts];cbn [wt tokWt] in Hw.
  - lift (A0 k [] r _).
  - exact (next _ (t01 true (P-bud01 k) ts eq_refl ltac:(lia))).
  - lift (A0 k (Hp (S m)::ts) r _).
  - destruct k as [|[|[|k]]];try lia.
    + refine (weaken (i:=TA_pm) (j:=TB_lt) _). returnA (W_z1::ts).
    + via (cheapC k (W_z1::ts) r _).
  - exact (weaken (A11 k (Hp m::ts) r ltac:(cbn [wt];pose proof (hcost m);lia))).
  - exact (next _ (t011 true (P-bud01 k) ts eq_refl ltac:(lia))).
  - lift (A0 k ts r _).
  - lift (A11 k ts r _).
Qed.

Lemma A_two ts r (W:wt ts+8<=P) :
  Reads P TA_st TB_lt A 2 (encToks ts) r.
Proof.
  apply tightA;[lia|exact W|].
  change (bud01 2) with 0. rewrite Nat.sub_0_r. exact (fun v=>strictT TA_st A v r).
Qed.

(* After B on 11, D on a long digit, or a return in E or F,
   only the leading digits change. A consumes one 1 if possible. *)
Lemma A_run k ts r (W:wt ts+bud01 (k+2)<P) :
  Exits P TA_pm TB_lt (hL A (ones k *> r) (encToks ts)) r.
Proof. destruct k;[returnA ts|via (cheapC k ts r _)]. Qed.

Lemma B_zero k u r (K:1<=k) (L:wt u+8<=P) :
  Reads P TA_pm TB_lt B k (S0 >> encToks u) r.
Proof.
  enter (read u (IH _ _) (ones (S k) *> r)) as q v V.
  destruct q;cbn [GoodExit] in V;try contradiction.
  2: apply B_toks in V.
  1,2: destruct V as [ts [-> W]].
  3,4: destruct V as [j [ts [-> W]]].
  - via (cheapC k ts r _).
  - destruct k;[lia|via (A_run k (W_z::ts) r _)].
  - via (A_run k (Fp j::ts) r _).
  - destruct k;[lia|via (A_run k (Fp (S j)::ts) r _)].
Qed.

Definition noZ (l:list WTok) := forall u,l<>W_z::u.

(* On PM(0), Z1 and 0 the return lengths are k+1, k-2 and k+1.
   Thus the same continuation works for all three, paid or free. *)
Lemma readD k l r a b w (K:1<=k) (N:2<=k -> noZ l)
    (W:wt l+(4+bud01 (S k))<=P) (E:w=P-bud01 (S k)) (L:k=1 -> a=TA_any)
    (three:forall u v, wt u+7<=w -> Reads w TA_st TB_lt B 3 (encToks u) v)
    (next:forall n q v, n mod 3=S k mod 3 -> GoodExit w TA_st TB_lt q v ->
      Returns P a b q n v r) :
  Reads P a b D k (encToks l) r.
Proof.
  destruct l as [|[[|[|m]]|[|m]| | | ] ts];cbn [wt tokWt] in W.
  - blanks 2. via (A0 (S k) [] r _).
  - destruct (Nat.eq_dec k 1) as [->|H];[rewrite (L eq_refl);returnA (W_z1::ts)|].
    exfalso;exact (N ltac:(lia) ts eq_refl).
  - enter (three ts (w01 (S k) *> r) _) as q v G.
    apply next;[lia|exact G].
  - destruct k;[lia|]. pose proof (hcost m). via (A_run k (W_z::W_z::Hp m::ts) r _).
  - via (cheapC (S k) ts r _).
  - cbn [encToks tokBits]. refine (Exits_of_ev _ (weaken (cheapC (3+(2*m+k)) ts r _)));[|tally].
    digits;es' k m & (encToks ts) r.
  - destruct k as [|[|k]];[lia|rewrite (L eq_refl);returnA (W_z::W_p11::ts)|].
    via (next k A _ ltac:(lia) (pad _ _ _ (t00 true w ts eq_refl ltac:(lia)))).
  - refine (Exits_of_ev _ (tightA (S k) ts r a b _ _ _));[small|lia|lia|].
    subst w. intro v. exact (next (S k) A v eq_refl).
  - via (belowD (2+k) ts r _ _).
Qed.

Lemma first_Z (l:list WTok) : (exists u,l=W_z::u) \/ noZ l.
Proof. destruct l as [|[[|]| | | | ] u];try (right;unfold noZ;discriminate);left;now exists u. Qed.

(* For B(k) and D(k), residue 1 is free. Of the two paid residues,
   only k=2 mod 3 can leave a full B on the return path. *)
Lemma paidD k ts r b (Hk:2<=k) (M:k mod 3<>1) (W:wt ts+costBD k<=P)
    (Z:k mod 3=2 -> b=TB_st) :
  Reads P TA_pm b D k (encToks ts) r.
Proof.
  set (w:=P-bud01 (S k)).
  assert (L:w<P) by (unfold w;tally).
  pose proof (IH _ L) as I.
  assert (next:forall n q v, n mod 3=S k mod 3 -> GoodExit w TA_st TB_lt q v ->
    Returns P TA_pm b q n v r).
  { intros n q v E. apply (lower_run n w TA_st);[exact L|unfold w;tally|].
    intros;split;[reflexivity|apply Z;lia]. }
  destruct (first_Z ts) as [[u ->]|N].
  - cbn [wt tokWt] in W. destruct k as [|[|k]];try lia.
    enter (proj1 (mi_BD _ I 1 u (wT *> (w01 k *> r)) _ ltac:(unfold w;tally))) as q v G.
    resume (mi_T _ I TA_st q v _ G) as p y H.
    apply next;[lia|exact H].
  - apply (readD k ts r _ _ w);[lia|auto|exact W|reflexivity|lia| |exact next].
    intros u v H. exact (proj1 (mi_BD _ I 3 u v ltac:(lia) H)).
Qed.

(* Outside Z, B gives a strict return, except that Z1 may turn
   a residue-one call into a full D call at residue two. *)
Lemma nonZB k l r b (Hk:1<=k) (N:noZ l) (Hw:wt l+costBD k<=P)
    (Z:forall u,l=W_z1::u -> k mod 3=1 -> b=TB_st) :
  Reads P TA_pm b B k (encToks l) r.
Proof.
  destruct l as [|[[|m]|[|m]| | | ] ts];cbn [wt] in Hw.
  1: { blanks 4. via (cheapC k [W_z] r _). }
  1: exfalso;exact (N ts eq_refl).
  4: { refine (Exits_of_ev (c2:=hR D (ones (4+k) *> r) (encToks ts)) _ _);[small|].
       destruct (Nat.eq_dec (k mod 3) 1) as [M|M].
       - rewrite (Z ts eq_refl M). apply paidD;auto;tally.
       - refine (weaken (belowD (4+k) ts r _ _));tally. }
  all: refine (weaken (i:=TA_pm) (j:=TB_lt) _);cbn [encToks].
  - (* B on F(m+1) leaves D(1) on F(m) and a return across 01^k. *)
    pose proof (IH (wt (Fp m::ts)+4) ltac:(tally)) as I.
    enter (proj2 (mi_BD _ I 1 (Fp m::ts) (w01 k *> r) _ (le_n _))) as q v G.
    apply (lower_run k (wt (Fp m::ts)+4) TA_any);[tally|tally|intros;tally|exact G].
  - via (belowB (2+k) ts r _ _).
  - destruct k;[lia|]. pose proof (hcost m). via (A_run k (W_z::Hp m::ts) r _).
  - apply B_zero;tally.
  - destruct k;[lia|via (A_run k (W_z::ts) r _)].
Qed.

Lemma paidB k ts r b (K:1<=k) (M:k mod 3<>1) (W:wt ts+costBD k<=P)
    (Z:k mod 3=2 -> b=TB_st) :
  Reads P TA_pm b B k (encToks ts) r.
Proof.
  destruct (first_Z ts) as [[u ->]|N].
  - via (paidD (3+k) u r b _ _ _ ltac:(intros;apply Z;lia)).
  - apply nonZB;[lia|exact N|exact W|intros;lia].
Qed.

Lemma C_pm l r (H:Tail false P l) :
  Exits P TA_pm TB_lt (hR C r l) r.
Proof.
  revert r. induction H as [l [ts [-> W]]|l _ J|j ts W| | |];intro r;try discriminate.
  - exact (Exits_of_lt (wt ts) P W (read ts (IH _ W) r)).
  - enter (J (wT *> r)) as q v G.
    exact (strictT TA_pm q v r G).
  - refine (Exits_of_ev (c2:=hR C (w01 (4+2*j) *> r) (encToks ts)) _ _).
    + digits;es' j & (encToks ts) r.
    + destruct j;[|apply cheapC;tally].
      resume (read ts (IH (wt ts) ltac:(lia)) _) as q v G.
      destruct (strict_or_B G) as [V|[-> U]].
      * apply (lower_run 4 (wt ts) TA_any);[lia|tally|discriminate|exact V].
      * destruct (B_toks _ _ _ U) as [u [-> L]].
        via (paidB 6 u r TB_lt _ _ _ _).
Qed.

(* Stable tails at residue 1. Reading a Z alternates B(k) and D(k+3).
   The D leg emits T and 01^(k+1); both return with the same tag. *)
Definition BD a b l := forall k r, k mod 3 = 1 ->
  Reads P a b B k l r /\
  Reads P a TB_lt D (3+k) l r.

Section Free.
Variables (a:TagA) (b:TagB).
Hypothesis readC : forall l r, SatA P a l -> Exits P a b (hR C r l) r.
Hypothesis one : forall q v r, GoodExit P a b q v -> Returns P a TB_lt q 2 v r.

Lemma free_return : forall n q l r, n mod 3=2 -> GoodExit P a TB_lt q l ->
  Returns P a TB_lt q n l r.
Proof.
  exact (return3 P a b 2 a TB_lt ltac:(change (P+0<=P);lia)
           readC one C_pm (strictT a A) (strictT a E)).
Qed.

Lemma BD_Z l (I:BD a b l) : BD a b (wZ *> l).
Proof.
  intros k u Hk. split.
  - via (proj2 (I k u Hk)).
  - enter (proj1 (I 1 (wT *> (w01 (S k) *> u)) eq_refl)) as q v G.
    resume (one q v (w01 (S k) *> u) G) as q' v' G'.
    exact (free_return (S k) q' v' u ltac:(lia) G').
Qed.
End Free.

Local Ltac stable_pair t ts :=
  intros k u M; split;
  [ apply (nonZB k (t::ts));[lia|unfold noZ;discriminate|tally|discriminate] | ].

Lemma B_four
    (l' r : side) (H4 : 4 <= P) (Hst : Tail true (P - 4) l') :
  Reads P TA_pm TB_lt B 4 l' r.
Proof.
  enough (BD TA_pm TB_lt l') as J by exact (proj1 (J 4 r eq_refl)).
  induction Hst as [l [ts [-> W]] |l _ I|j ts Hw|ts _ Hw|ts _ Hw|ts _ Hw].
  - intros k u M;split;[apply belowB|apply belowD];tally.
  - exact (BD_Z TA_pm TB_lt C_pm (strictT TA_pm) l I).
  - stable_pair (Fp (S j)) ts.
    destruct j as [|j].
    2: { pose proof (hcost j). via (A_run (2+k) (W_z::W_z::Hp j::ts) u _). }
    enter (paidB 3 ts (w01 (4+k) *> u) TB_lt _ _ _ _) as q l G.
    exact (free_return TA_pm TB_lt C_pm (strictT TA_pm) (4+k) q l u ltac:(lia) G).
  - stable_pair W_b0 (W_b0::ts).
    via (A0 (S (3+k)) ts u _).
  - stable_pair (Hp 0) ts.
    via (cheapC (4+k) ts u _).
  - stable_pair W_b0 (W_p11::ts).
    via (A11 (S (3+k)) ts u _).
Qed.

Lemma fullT ta qL l r (Hg:GoodExit P ta TB_st qL l) :
  Returns P ta TB_lt qL 2 l r.
Proof.
  destruct (strict_or_B Hg) as [G|[-> [l' [-> [H4 Hst]]]]].
  - exact (strictT ta qL l r G).
  - via (B_four l' r H4 Hst).
Qed.

Lemma C_st l r (H:Tail true P l) :
  Exits P TA_st TB_st (hR C r l) r.
Proof.
  revert r. induction H as [l G|l _ J|j ts W|ts _ W|ts _ W|ts _ W];intro u.
  - lift (C_pm l u (loose false P _ G)).
  - enter (J (wT *> u)) as q v G.
    lift (fullT TA_st q v u G).
  - lift (C_pm _ u (pm false P j ts W)).
  - via (A_two ts u _).
  - via (paidD 2 ts u TB_st _ _ _ ltac:(auto)).
  - via (belowD 3 ts u _ _).
Qed.

(* D(1) on Z1 can return Z 11, so only require stability at k>=4. *)
Lemma freeD k (Hmod:k mod 3=1) ts (Hnz:2<=k -> noZ ts) r (Hw:wt ts+4<=P) :
  Reads P (if (2<=?k)%nat then TA_st else TA_any) TB_lt D k (encToks ts) r.
Proof.
  apply (readD k ts r _ _ P);[lia|exact Hnz|tally|tally|intros ->;reflexivity| |].
  - intros u v H;lift (paidB 3 u v TB_lt _ _ H _).
  - intros n q v M G. destruct (2<=?k)%nat;
      lift (free_return TA_st TB_st C_st (fullT TA_st) n q v r _ G).
Qed.

(* At residue 1 there is no spare budget. Each change of head consumes
   one Z, so mutual induction here needs only the length of the tape. *)
Lemma on_Z ts (W:wt ts+4<=P) : BD TA_st TB_st (encToks ts).
Proof.
  induction ts as [|t ts J].
  1: assert (N:noZ []) by (unfold noZ;discriminate).
  2: destruct (first_Z (t::ts)) as [[rest E]|N].
  2: { injection E as -> <-. exact (BD_Z TA_st TB_st C_st (fullT TA_st) _ (J W)). }
  all: intros k r M;split;
    [refine (weaken (nonZB k _ r TB_st _ N _ _));[lia|tally|auto]
    |exact (freeD (3+k) ltac:(lia) _ (fun _=>N) r W)].
Qed.

Lemma calls k ts r (K:1<=k) (W:wt ts+costBD k<=P) : scan P k ts r.
Proof.
  unfold scan. destruct (mod3_cases k) as [M|[M|M]];rewrite M;split.
  - lift (paidB k ts r TB_lt K _ W _).
  - lift (paidD k ts r TB_lt _ _ W _).
  - exact (proj1 (on_Z ts ltac:(tally) k r M)).
  - destruct (Nat.eq_dec k 1) as [->|L];[apply (freeD 1 eq_refl);[lia|tally]|].
    replace k with (3+(k-3)) by lia. lift (proj2 (on_Z ts _ (k-3) r _)).
  - lift (paidB k ts r TB_st K _ W ltac:(auto)).
  - lift (paidD k ts r TB_st _ _ W ltac:(auto)).
Qed.

Lemma callC ts r (Hw:wt ts <= P) :
  Exits P TA_any TB_st (hR C r (encToks ts)) r.
Proof.
  revert r Hw. induction ts as [|t rest J];intros r Hw.
  - blanks 3. returnA [W_z].
  - destruct t as [[|m]|[|m]| | | ].
    + enter (J (wT *> r) Hw) as q v G.
      lift (fullT TA_any q v r G).
    + lift (C_pm _ r (pm false P m rest _)).
    + lift (C_st _ r (t01 true P rest eq_refl Hw)).
    + returnA (W_b0::Fp m::rest).
    + enter (proj1 (calls 1 rest (wT *> r) _ _)) as q v G.
      lift (fullT TA_st q v r G).
    + via (proj2 (calls 1 rest r _ _)).
    + returnA (W_b0::W_b0::rest).
Qed.

End Layers.

Theorem master_theorem (P : nat) : MasterInv P.
Proof.
  induction P as [p IH] using lt_wf_ind.
  refine (mkMasterInv p _ (calls p IH) _).
  - intros [| |];[exact (C_pm p IH)|exact (C_st p IH)|].
    intros l r [ts [-> W]]. exact (callC p IH ts r W).
  - intros [| |];[apply (strictT p IH)|apply (fullT p IH)|apply (fullT p IH)].
Qed.

(* With B leading Zs and weight w beyond them, B - 2*w is available
   for calls from the low tape. UC costs 3; U0 costs 12. *)
Definition SafeM (M : nat) (l : side) : Prop :=
  exists B ts, M + 2 * wt ts <= B /\ l = (wZ ^^ B) *> encToks ts.

(* Use T twice per unit: the first guarantees a strict B,
   the second lowers the budget if that B actually occurs. *)
Lemma sweep M B r : forall w c,
  M + 2*w + 2 <= B -> Exits w TA_any TB_st c ((wT ^^ B) *> r) ->
  (forall l, SafeM M l -> halts workTM (hL A r l)) -> halts workTM c.
Proof.
  induction B as [n I] using lt_wf_ind;intros w c H G K;destruct n as [|[|b]];try lia.
  apply G. intros p y U. rewrite <- Nat.add_1_r,str_lpow_S.
  apply (mi_T w (master_theorem w) TA_any p y _ U).
  intros q l V. destruct q;cbn [GoodExit] in V;try contradiction.
  1,2: destruct V as [ts [-> W]].
  1: { eapply evstep_halts;[apply A_Ts|]. apply K. exists (S b),ts;split;[lia|reflexivity]. }
  all: rewrite <- Nat.add_1_r,str_lpow_S.
  - eapply (I b ltac:(lia) (w-1) _ ltac:(lia));[|exact K].
    via (proj1 (mi_BD _ (master_theorem (w-1)) 4 ts _ _ _)).
  - destruct V as [j [ts [-> W]]]. eapply evstep_halts;[|apply K].
    + eapply ev_trans;[|exact (A_Ts b (pmWord j (encToks ts)) r)]. small.
    + exists b,(Fp (S j)::ts). split;[tally|reflexivity].
  - apply halted_halts;reflexivity.
Qed.

(* Returning through 01111 starts a second sweep, with one extra T. *)
Lemma finish_safeM M w B c r :
  M + 3 + 2*w <= B ->
  Exits w TA_any TB_st c ((wT ^^ B) *> ([S0;S1;S1;S1;S1] *> r)) ->
  (forall l, SafeM M l -> halts workTM (cfgE ([S0;S1] *> l) r)) -> halts workTM c.
Proof.
  intros L G K. apply (sweep (M+1) B _ w _ ltac:(lia) G).
  intros v [b [ts [H ->]]].
  pose proof (step_c_001_pow b (encToks ts) (wT *> (w01 1 *> r))) as U.
  rewrite lpow_shift', <- str_lpow_S in U.
  eapply evstep_halts;[eapply ev_trans;[|exact U];small|].
  apply (sweep M (b+1) (w01 1 *> r) (wt ts) _ ltac:(lia)
    (read ts (master_theorem _) _)).
  intros v V;refine (evstep_halts _ (K v V));unfold cfgE;small.
Qed.

Definition fee (u:bool) := if u then 12 else 3.

Definition ask (u:bool) h r :=
  cfgC (if u then [S0;S0;S1;S1] *> h else h) ([S0;S1;S1;S1;S1] *> r).

Lemma pay_one u M h : SafeM (M+fee u) h -> forall r,
  (forall v, SafeM M v -> halts workTM (cfgE ([S0;S1] *> v) r)) -> halts workTM (ask u h r).
Proof.
  intros [B [ts [HB ->]]] r K. unfold ask;destruct u;cbn [fee] in HB.
  - (* Keep the unpaired Z in the suffix: it has zero weight. *)
    pose proof (Nat.div_mod B 2 ltac:(lia)) as H.
    destruct (addZ ts (B mod 2)) as [t [V W]].
    assert (D:(wZ^^B) *> encToks ts = (wZ^^(2*(B/2))) *> encToks t).
    { now rewrite V,lpow_add',<- H. }
    rewrite D.
    eapply finish_safeM with (M:=M) (r:=r) (w:=wt (W_z1::t)) (B:=2*(B/2));[tally| |exact K].
    eapply Exits_of_ev;[apply pairs|exact (read (W_z1::t) (master_theorem _) _)].
  - eapply finish_safeM with (M:=M) (r:=r) (w:=wt ts) (B:=B);[lia| |exact K].
    eapply Exits_of_ev;[apply step_c_001_pow|exact (read ts (master_theorem _) _)].
Qed.

Lemma pay_all k r t (C:Carries k r t) m
    (H:forall v, SafeM m v -> halts workTM (cfgE ([S0;S1] *> v) t)) :
  forall u h, SafeM (m+3*k+fee u) h -> halts workTM (ask u h r).
Proof.
  induction C as [r|k r s t F C J];intros u h G;
    apply (pay_one _ _ _ G r);intros v V.
  - rewrite Nat.add_0_r in V. exact (H _ V).
  - eapply evstep_halts;[exact (F v)|].
    apply (J H false v). unfold fee. replace (m+3*k+3) with (m+3*S k) by lia. exact V.
Qed.

(* Beyond the cut, a run of Z is free and a separator T 01 is
   precisely PM(0). Reject any other suffix. *)
Fixpoint tailCost (l:list Tok) : option N :=
  match l with
  | [] => Some 0%N
  | Zs _ :: t => tailCost t
  | Ts 0::O0::I1::t => option_map (fun w=>(w+3)%N) (tailCost t)
  | _=>None end.

Lemma tailCost_ok : forall l w, tailCost l=Some w ->
   exists ts, encR l=encToks ts /\ wt ts<=N.to_nat w.
Proof.
  fix I 1. intros [|[| |c|[|]] t] w H;try discriminate.
  - injection H as <-. exists (@nil WTok);split;[reflexivity|cbn;lia].
  - destruct (I t w H) as [ts [F W]].
    destruct (addZ ts (N.to_nat c+1)) as [u [T U]].
    exists u;split;[rewrite T,<-F;reflexivity|now rewrite U].
  - do 2 (destruct t as [|[] t];try discriminate).
    cbn [tailCost] in H. destruct (tailCost t) as [v|] eqn:E;[|discriminate].
    injection H as <-. destruct (I t v E) as [ts [F W]].
    exists (Fp 1::ts);split;[cbn [stack encToks tokBits];rewrite F;reflexivity|cbn [wt tokWt];lia].
Qed.

Local Open Scope N_scope.

Definition ordinary blank s :=
  let '(m,l,r):=s in match m with
  | mC=>match up l r with Some t=>t | _=>edge blank s end
  | mB=>edge blank (cross l r)
  | mE=>match down r l with Some t=>t | _=>edge blank s end
  | _=>edge blank s end.

Lemma ordinary_ok b s h : (b=true -> h=const S0) ->
  encodeCone s h -->* encodeCone (ordinary b s) h.
Proof.
  intro H. destruct s as [[[[|] [| | | | |]|] l] r];cbn [ordinary];try solve [apply edge_ok,H].
  - eapply ev_trans;[apply cross_ok|apply edge_ok,H].
  - destruct (down r l) eqn:E;[apply down_ok,E|apply edge_ok,H].
  - destruct (up l r) eqn:E;[apply up_ok,E|apply edge_ok,H].
Qed.

(* A call to the high tape starts with either no low prefix (UC)
   or a single 0011 (U0). All other steps leave the credit alone. *)
Definition quiet s (b:N) := (ordinary false s,b).

Definition call (u:bool) s r b :=
  match r with
  | O0::I1::I1::I1::I1::v=>let '(k,t):=odometer v in let c:=(if u then 12 else 3)+3*k in
    if c<=?b then ((mE,[O0;I1],t),b-c) else (s,b)
  | _=>quiet s b end.

Definition flow (w:State*N) :=
  let '(s,b):=w in match s with
  | (mC,[],r)=>call false s r b
  | (mC,[O0;Ts 0],r)=>call true s r b
  | _=>quiet s b end.

Definition live (w:State*N) := let '(s,b):=w in forall h,
  SafeM (N.to_nat b) h -> halts workTM (encodeCone s h).

Lemma quiet_ok s b : live (quiet s b) -> live (s,b).
Proof.
  intros H h W. exact (evstep_halts (ordinary_ok false s h ltac:(discriminate)) (H h W)).
Qed.

Lemma call_ok (u:bool) l r b (F:forall h,stack l h=if u then [S0;S0;S1;S1] *> h else h) :
  live (call u (mC,l,r) r b) -> live ((mC,l,r),b).
Proof.
  do 5 (destruct r as [|[] r];try apply quiet_ok). rename r into v. cbn [call].
  destruct (odometer v) as [k t] eqn:E.
  remember ((if u then 12 else 3)+3*k) as c.
  destruct (N.leb_spec c b) as [L|L];[|auto]. intros H h W.
  destruct (countR_ok 256%nat (N.shiftl 1 300) _ _ _ E) as [_ C].
  cbn [encodeCone]. rewrite F.
  apply (pay_all _ _ _ C (N.to_nat (b-c)) H u h).
  replace (N.to_nat(b-c)+3*N.to_nat k+fee u)%nat with (N.to_nat b)%nat
    by (destruct u;cbn [fee] in *;lia). exact W.
Qed.

Lemma flow_ok w : live (flow w) -> live w.
Proof.
  destruct w as [[[[[|] [| | | | |]|] l] r] b];try apply quiet_ok.
  destruct l as [|[] t];try apply quiet_ok;[apply call_ok;reflexivity|].
  destruct t as [|[| | |[|]] [|x t]];try apply quiet_ok;apply call_ok;reflexivity.
Qed.

(* A refused step leaves the input unchanged. Only mHalt succeeds. *)
Lemma backwards {X} (I:X->Prop) (f:X->X) (H:forall s,I (f s)->I s) n s :
  I (N.iter n f s) -> I s.
Proof. induction n using N.peano_ind;[auto|]. rewrite N.iter_succ;auto. Qed.

Definition begin137 (s:State):State:=match s with
  | (mE,[O0;I1;Zs k],r) =>
    let '(n,t):=odometer r in if n=?0 then ordinary true s else wall (k+3*n) t
  | _=>ordinary true s end.

Lemma begin137_ok s : halts workTM (encode(begin137 s)) -> halts workTM (encode s).
Proof.
  assert (step:forall u,halts workTM (encode (ordinary true u))->halts workTM (encode u))
    by (intro u;apply evstep_halts,ordinary_ok;auto).
  destruct s as [[[[|] [| | | | |]|] l] r];try apply step.
  do 2 (destruct l as [|[] l];try apply step).
  destruct l as [|[| |k|] [|x t]];try apply step.
  cbn [begin137]. destruct (odometer r) as [n t] eqn:E;destruct (n=?0);[apply step|].
  destruct (countR_ok 256%nat (N.shiftl 1 300) _ _ _ E) as [_ C].
  intro H. eapply evstep_halts;[exact (wall_carries _ _ _ C (N.to_nat k+1))|].
  replace (N.to_nat k+1+3*N.to_nat n)%nat with (N.to_nat (k+3*n)+1)%nat by lia. exact H.
Qed.

(* Cut the computed state, not a supplied tape. Charge the weight
   of the suffix against its leading Zs before simulating the rest. *)
Definition check n cut fuel :=
  let '(m,l,r):=N.iter n begin137 cp_0 in
  match skipn cut l with
  | Zs p::t=>match tailCost t with
    | Some w=>if 2*w<=?p+1 then
        match N.iter fuel flow ((m,firstn cut l,r),p+1-2*w) with
        | ((mHalt,_,_),_)=>true | _=>false end
      else false
    | None=>false end
  | _=>false end.

Lemma check_ok n cut fuel : check n cut fuel=true -> halts tm c0.
Proof.
  unfold check. intro H. apply from_blank,
    (backwards (fun s=>halts workTM (encode s)) begin137 begin137_ok n).
  destruct (N.iter n _ _) as [[m l] r].
  rewrite <- (firstn_skipn cut l) at 1.
  destruct (skipn cut l) as [|[| |p|] t];try discriminate.
  destruct (tailCost t) as [w|] eqn:E;[|discriminate].
  destruct (N.leb_spec (2*w) (p+1));[|discriminate].
  assert (G:live ((m,firstn cut l,r),p+1-2*w)).
  { apply (backwards live flow flow_ok fuel).
    destruct (N.iter fuel _ _) as [[[[d q|] u] v] b];[discriminate|].
    intros h W;apply halted_halts;reflexivity. }
  assert (V:SafeM (N.to_nat (p+1-2*w)) (encR (Zs p::t))).
  { destruct (tailCost_ok _ _ E) as [ts [T W]].
    exists (N.to_nat p+1)%nat,ts;split;[lia|rewrite <- T;reflexivity]. }
  specialize (G _ V). destruct m as [[|] q|];cbn [encode encodeCone];now rewrite stack_app.
Qed.

Local Transparent N.mul.

Theorem halt : halts tm c0.
Proof. apply (check_ok 137190 102%nat 426000000). native_check_eq. Qed.

End TM137.
