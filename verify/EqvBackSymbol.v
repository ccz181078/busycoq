From BusyCoq Require Import BBinf Individual62.
Require Import List PeanoNat NArith ZifyNat Lia.
From BusyCoq Require Import CTL.
Module TMinf := TM.TM BBinf.
Module Permute_inf := Permute.Permute BBinf.

Module CTLDecider_inf := CTLDecider BBinf.
Export CTLDecider_inf.

Section perm_inf.
Import Permute_inf.
Lemma Permute_halts_iff tm tm' f q t:
  Permute_inf.Perm tm tm' f ->
  TMinf.halts tm (q,t) <->
  TMinf.halts tm' (f q,t).
Proof.
  repeat rewrite TMinf.halts_halts'.
  repeat rewrite <-halts_halts'.
  intro H.
  split; intro.
  - eapply perm_halts; eauto.
  - eapply perm_halts'; eauto.
Qed.
End perm_inf.

(* Project the common machine onto one expanded machine. A missing
   common edge may differ only if the nonhalting guard excludes it. *)
Section eqv_inf.
Import TMinf.
Hypothesis tm0 tm1 tm2: TM.
Hypothesis mp:Q->Q.
Hypothesis qn:Q.
Hypothesis sn:Sym.

Open Scope N.
Hypothesis tm1_spec:
  forall q:Q,
  q<=qn ->
  forall s:Sym,
  s<=sn ->
  match tm1 (q,s) with
  | Some (s',d,q') =>
    tm0 (mp q,s) = Some (s',d,mp q') /\
    tm2 (q,s) = Some (s',d,q') /\
    q'<=qn /\ s'<=sn
  | None =>
    match tm0 (mp q,s) with
    | None => True
    | _ => tm2 (q,s) = None
    end
  end.

Inductive P0: tape->Prop :=
| P0_intro l m r:
  m<=sn ->
  (forall n, Str_nth n l <= sn) ->
  (forall n, Str_nth n r <= sn) ->
  P0 ((l,m,r)).

Inductive P: (Q*tape)->Prop :=
| P_intro q t:
  q<=qn ->
  P0 t ->
  P (q,t).

Definition move d (t:tape) :=
match d with
| L => move_left t
| R => move_right t
end.

Lemma move_step tm q l m r s' d q':
  tm (q,m) = Some (s',d,q') ->
  (q,(l,m,r)) -[ tm ]-> (q',move d (l,s',r)).
Proof.
  intros.
  destruct d; cbn; econstructor; eauto.
Qed.

Lemma step_P0 [tm q l m r c' m' d q']:
  P0 ((l,m,r)) ->
  (q,(l,m,r)) -[ tm ]-> c' ->
  tm (q,m) = Some (m',d,q') ->
  m'<=sn ->
  c'=(q',move d (l,m',r)) /\ P0 (move d (l,m',r)).
Proof.
  intros.
  inverts H.
  rewrite <-step_c_spec in H0.
  inverts H0.
  rewrite H1 in H3.
  destruct d.
  - destruct l as [l0 l].
    inverts H3.
    split.
    1: reflexivity.
    econstructor.
    + apply (H7 O).
    + intro n; apply (H7 (S n)).
    + intro n; destruct n; [cbn; assumption|apply H8].
  - destruct r as [r0 r].
    inverts H3.
    split.
    1: reflexivity.
    econstructor.
    + apply (H8 O).
    + intro n; destruct n; [cbn; assumption|apply H7].
    + intro n; apply (H8 (S n)).
Qed.

Lemma halts_iff_nh q0 t0:
  P (q0,t0) ->
  (~halts tm2 (q0,t0)) ->
  halts tm0 (mp q0,t0) <-> halts tm1 (q0,t0).
Proof.
  intros I1.
  split; intro I2.
  - destruct I2 as [n [c [I2 I3]]].
    gen q0 t0.
    induction n; intros.
    + inverts I2.
      inverts I1.
      inverts H3.
      cbn in I3.
      epose proof (tm1_spec _ H2 _ H0) as I4.
      remember (tm1 (q2,m)) as v1.
      unfold Q,Sym in *.
      rewrite I3 in I4.
      rewrite <-Heqv1 in I4.
      destruct v1 as [[[s' d] q']|]; subst.
      1: destruct I4; congruence.
      eapply halted_halts.
      unfold halted.
      unfold Q,Sym in *.
      congruence.
    + inverts I2.
      inverts I1.
      pose proof H5 as I1'.
      inverts H5.
      epose proof (tm1_spec _ H4 _ H0) as I4.
      remember (tm1 (q2,m)) as v1.
      unfold Q,Sym in *.
      rewrite <-Heqv1 in I4.
      destruct v1 as [[[s' d] q']|]; subst.
      * destruct I4 as [I4 [I4a [I4b I4c]]].
        epose proof (step_P0 I1' H1 I4 I4c) as [I5 I6].
        subst c'.
        eapply halts_step.
        1: eapply IHn.
        3: eapply H2.
        1: solve[econstructor; eauto].
        2: apply move_step; unfold Q,Sym in *; congruence.
        erewrite <-halts_step_iff.
        1: apply H.
        apply move_step,I4a.
      * destruct (tm0 (mp q2,m)) eqn:E.
        1:{
          assert False by (apply H,halted_halts,I4).
          tauto.
        }
        inverts H1; unfold Q,Sym in *; congruence.
  - destruct I2 as [n [c [I2 I3]]].
    gen q0 t0.
    induction n; intros.
    + inverts I2.
      inverts I1.
      inverts H3.
      cbn in I3.
      epose proof (tm1_spec _ H2 _ H0) as I4.
      rewrite I3 in I4.
      remember (tm0 (mp q2,m)) as v1.
      unfold Q,Sym in *.
      rewrite <-Heqv1 in I4.
      destruct v1.
      1:{
        assert False by (apply H,halted_halts,I4).
        tauto.
      }
      eapply halted_halts.
      cbn.
      unfold Q,Sym in *; congruence.
    + inverts I2.
      inverts I1.
      pose proof H5 as I1'.
      inverts H5.
      epose proof (tm1_spec _ H4 _ H0) as I4.
      remember (tm1 (q2,m)) as v1.
      unfold Q,Sym in *.
      rewrite <-Heqv1 in I4.
      destruct v1 as [[[s' d] q']|]; subst.
      * destruct I4 as [I4 [I4a [I4b I4c]]].
        symmetry in Heqv1.
        epose proof (step_P0 I1' H1 Heqv1 I4c) as [I5 I6].
        subst c'.
        eapply halts_step.
        1: eapply IHn.
        3: eapply H2.
        1: solve[econstructor; eauto].
        2: apply move_step; unfold Q,Sym in *; congruence.
        erewrite <-halts_step_iff.
        1: apply H.
        apply move_step,I4a.
      * destruct (tm0 (mp q2,m)) eqn:E.
        1:{
          assert False by (apply H,halted_halts,I4).
          tauto.
        }
        inverts H1; unfold Q,Sym in *; congruence.
Qed.

End eqv_inf.

(* A state stores the original state, direction, and n cells behind
   the head, nearest first. The remaining two sides are unchanged. *)
Section BackSymbol.
Hypothesis tm:TM.
Hypothesis tm':TMinf.TM.
Hypothesis n:nat.

Definition Config:Type := (list Sym)*(list Sym)*N.
Definition Config_WF(x:Config):Prop :=
  let '(l,r,q):=x in
  (q<=(N.of_nat (6*2*(2^n))%nat-1))%N.

Definition N_split(x:N)(len:nat):N*N :=
let d:=(2^N.of_nat len)%N in
(x/d,x mod d)%N.

Definition id_to_Q(x:N):Q:=
(match x with
| 0 => A
| 1 => B
| 2 => C
| 3 => D
| 4 => E
| _ => F
end)%N.

Definition id_to_dir(x:N):dir:=
(match x with
| 0 => R
| _ => L
end)%N.

Definition id_to_sym(x:N):Sym:=
(match x with
| 0 => S0
| _ => S1
end)%N.

Fixpoint id_to_list_Sym(x:N)(n:nat):list Sym :=
match n with
| O => []
| S n0 =>
  let (x1,x2):=N_split x 1 in
  id_to_sym x2 :: id_to_list_Sym x1 n0
end.

Definition id_to_back_symbol(x:N):Q*dir*(list Sym) :=
let (x1,x2):=N_split x n in
let (x3,x4):=N_split x1 1 in
(id_to_Q x3,id_to_dir x4,id_to_list_Sym x2 n).

Definition C(x:Config):Q*tape :=
  let '(l,r,q):=x in
  let '(q0,d,w):=id_to_back_symbol q in
  0inf <* l {{{ (q0,w,d) }}} r *> 0inf.

Definition to_sym'(x:Sym):BBinf.Sym :=
(match x with
| S0 => 0
| S1 => 1
end)%N.

Definition from_sym'(x:BBinf.Sym):Sym :=
match x with
| 0%N => S0
| _ => S1
end.

Definition to_side'(x:list Sym):TMinf.side := map to_sym' x *> const 0%N.

Definition C'(x:Config):BBinf.Q*TMinf.tape :=
  let '(l,r,q):=x in
  let '(q0,d,w):=id_to_back_symbol q in
  match d with
  | R => to_side' l {{q}}> to_side' r
  | L => to_side' l <{{q}} to_side' r
  end.

Definition f(x:Config):option Config :=
  let '(l,r,q):=x in
  let '(q0,d,w):=id_to_back_symbol q in
  match d with
  | R =>
    match tm' (q,to_sym' (hd 0 r)) with
    | None => None
    | Some (s',R,q') => Some (from_sym' s'::l,tl r,q')
    | Some (s',L,q') => Some (l,from_sym' s'::tl r,q')
    end
  | L =>
    match tm' (q,to_sym' (hd 0 l)) with
    | None => None
    | Some (s',L,q') => Some (tl l,from_sym' s'::r,q')
    | Some (s',R,q') => Some (from_sym' s'::tl l,r,q')
    end
  end.

Definition cfg0:Config := ([],[],0%N).

Lemma cfg0_WF: Config_WF cfg0.
Proof.
  unfold cfg0,Config_WF.
  lia.
Qed.

Hypothesis HC:
forall i : Config,
Config_WF i ->
match f i with
| Some i' => C i -[ tm ]->+ C i' /\ Config_WF i'
| None => halts tm (C i)
end.

Hypothesis HC':
forall i : Config,
Config_WF i ->
match f i with
| Some i' => TMinf.progress tm' (C' i) (C' i') /\ Config_WF i'
| None => TMinf.halts tm' (C' i)
end.

Lemma id_to_list_Sym_0 n0:
  id_to_list_Sym 0 n0 *> 0inf = 0inf.
Proof.
  induction n0.
  - reflexivity.
  - cbn.
    rewrite IHn0.
    solve_const0_eq.
Qed.

Lemma halts_iff_back_symbol:
  (halts tm c0 <-> TMinf.halts tm' TMinf.c0).
Proof.
  epose proof (halts_iff tm _ _ f C Config_WF _ cfg0_WF) as I1.
  cbn in I1.
  rewrite id_to_list_Sym_0 in I1.
  rewrite I1.
  epose proof (TMinf.halts_iff tm' _ _ f C' Config_WF _ cfg0_WF) as I2.
  cbn in I2.
  rewrite I2.
  tauto.
  Unshelve.
  all: assumption.
Qed.

End BackSymbol.

Module BC := BoundedConfig.

Fixpoint through (p:N->bool) (n:nat) :=
  match n with O => p N0 | S k => (p (N.of_nat n) && through p k)%bool end.

Lemma through_spec p m :
  through p (N.to_nat m)=true -> forall i, (i<=m)%N -> p i=true.
Proof.
  intros H i I. replace m with (N.of_nat (N.to_nat m)) in I by lia.
  induction (N.to_nat m) as [|n IH].
  - replace i with N0 by lia. exact H.
  - cbn [through] in H. apply Bool.andb_true_iff in H as [E H].
    destruct (N.eq_dec i (N.of_nat (S n))); [congruence|apply IH; auto; lia].
Qed.

Definition bc_eq (x y:BC.T) : {x=y}+{x<>y}.
Proof. repeat decide equality. Defined.

Definition limit n := (N.of_nat (6*2*2^n)%nat-1)%N.

(* Check one exit from the (n+1)-cell window. Exhausting fuel or
   stopping inside the window without a halting transition fails. *)
Definition back_cell (tm:TM) (big:TMinf.TM) n q m :=
  let '(p,d,w) := id_to_back_symbol n q in
  let z := BC.steps1 tm 1000 (BC.Build_T w [m] p d) in
  match big (q,to_sym' m) with
  | Some (b,d',k) => match z with
  | Some (x,true) =>
    let '(p',d0,w') := id_to_back_symbol n k in
    (N.leb k (limit n) && N.leb b 1 && dir_eqb d' d0 &&
     if bc_eq x (BC.Build_T (w'++[from_sym' b]) [] p' d') then true else false)%bool
  | _ => false end
  | None => match z with
  | Some (BC.Build_T _ (s::_) p0 _,_) =>
    match tm (p0,s) with None => true | _ => false end
  | _ => false end
  end.

Definition back_ok tm big n := through
 (fun q => (back_cell tm big n q S0 && back_cell tm big n q S1)%bool)
 (N.to_nat (limit n)).

Lemma back_spec tm big n q m :
  back_ok tm big n = true -> (q<=limit n)%N ->
  let '(p,d,w) := id_to_back_symbol n q in
  let u := BC.Build_T w [m] p d in
  match big (q,to_sym' m) with
  | Some (b,d',k) =>
    let '(p',d0,w') := id_to_back_symbol n k in
    (k<=limit n)%N /\ to_sym' (from_sym' b)=b /\ d'=d0 /\
    forall l r, BC.to_config u l r -[tm]->+
        BC.to_config (BC.Build_T (w'++[from_sym' b]) [] p' d') l r
  | None => forall l r, halts tm (BC.to_config u l r)
  end.
Proof.
  intros H I. unfold back_ok in H. apply (through_spec _ _ H) in I.
  apply Bool.andb_true_iff in I.
  assert (E:back_cell tm big n q m=true) by (destruct m; tauto).
  unfold back_cell in E. destruct (id_to_back_symbol n q) as [[p d] w].
  cbv zeta.
  pose proof (BC.steps1_spec tm 1000 (BC.Build_T w [m] p d)) as S.
  destruct (BC.steps1 tm _ _) as [[z f0]|]; [|destruct (big (q,to_sym' m)) as [[[? ?] ?]|]; discriminate].
  destruct (big (q,to_sym' m)) as [[[b d'] k]|] eqn:J.
  - destruct f0; [|discriminate].
    destruct (id_to_back_symbol n k) as [[p' d0] w'].
    repeat rewrite Bool.andb_true_iff in E.
    destruct E as [[[K B0] D0] Z].
    apply N.leb_le in K,B0. destruct (dir_eqb_spec d' d0); [|discriminate].
    destruct (bc_eq z (BC.Build_T (w'++[from_sym' b]) [] p' d')) as [->|]; [|discriminate].
    repeat split; auto.
    change (b<=1)%N in B0. assert (b=0%N \/ b=1%N) by lia.
    destruct H0; subst; reflexivity.
  - destruct z as [xs [|b ys] p0 d0]; destruct f0; try discriminate;
      destruct (tm (p0,b)) eqn:K; try discriminate;
      intros l r; (eapply halts_evstep; [|exact (S l r) || apply progress_evstep, S]);
      apply halted_halts; destruct d0; exact K.
Qed.

Lemma hd_side (l:list Sym) : l *> 0inf = hd 0 l >> (tl l *> 0inf).
Proof. destruct l; [apply const_unfold|reflexivity]. Qed.

Lemma hd_big (l:list Sym) : to_side' l =
  to_sym' (hd 0 l) >> to_side' (tl l).
Proof. destruct l; [apply const_unfold|reflexivity]. Qed.

Lemma to_cons b l: to_side' (b::l) = to_sym' b >> to_side' l.
Proof. reflexivity. Qed.

Lemma match_back tm big n :
  back_ok tm big n = true ->
  (halts tm c0 <-> TMinf.halts big TMinf.c0).
Proof.
  intro ok. apply (halts_iff_back_symbol tm big n);
    intros [[l r] q] I; cbn [C C' f]; unfold Config_WF in I;
    pose proof (back_spec tm big n q (hd 0 l) ok I) as X;
    pose proof (back_spec tm big n q (hd 0 r) ok I) as Y;
    destruct (id_to_back_symbol n q) as [[p d] w];
    destruct d; [clear Y|clear X; rename Y into X|clear Y|clear X; rename Y into X].
  all: cbv zeta in X.
  1: rewrite (hd_side l).
  2: rewrite (hd_side r).
  3: rewrite (hd_big l).
  4: rewrite (hd_big r).
  all: match type of X with context[match ?b0 ?a with Some _ => _ | None => _ end] => destruct (b0 a) as [[[b d] k]|] eqn:J end;
    try solve [apply X | apply TMinf.halted_halts; exact J].
  all: destruct d; split; cbn [C C']; destruct (id_to_back_symbol n k) as [[p' d0] w'];
    destruct X as [K [B0 [D0 X]]]; subst d0; try exact K.
  1-2: specialize (X (tl l *> 0inf) (r *> 0inf)).
  3-4: specialize (X (l *> 0inf) (tl r *> 0inf)).
  1-4: cbn [BC.to_config] in X; rewrite Str_app_assoc in X; exact X.
  all: rewrite to_cons,B0; eapply TMinf.progress_intro; [|apply TMinf.evstep_refl]; econstructor; exact J.
Qed.

Fixpoint digits (w:list Sym) : N :=
  match w with [] => N0 | m::t => (to_sym' m + 2*digits t)%N end.

Definition expand (tm:TM) n : TMinf.TM :=
 fun '(q,s) =>
  let '(p,d,w) := id_to_back_symbol n q in
  match BC.steps1 tm 1000 (BC.Build_T w [from_sym' s] p d) with
  | Some (BC.Build_T u [] p' d', true) =>
    let i := match p' with A=>0|B=>1|BB62.C=>2|D=>3|E=>4|F=>5 end%N in
    let k := ((2*i+match d' with L=>1|R=>0 end)*2^N.of_nat n+digits (firstn n u))%N in
    Some (to_sym' (nth n u S0),d',k)
  | _ => None
  end.

Lemma Str_nth_S{A}(h:A) t n:
  Str_nth (S n) (h>>t) = Str_nth n t.
Proof.
  reflexivity.
Qed.

Lemma Str_nth_const{A}(a:A) n:
  Str_nth n (const a) = a.
Proof.
  induction n.
  - reflexivity.
  - rewrite const_unfold.
    rewrite Str_nth_S.
    apply IHn.
Qed.

Definition TM_init_tape(tm:TMinf.TM)(ls:list N):TMinf.TM :=
(let n:=N.of_nat (length ls) in
fun '(q,s) =>
if q<?n then
Some (nth (N.to_nat q) ls N0,R,N.succ q)
else
match tm (q-n,s) with
| None => None
| Some (s',d,q') => Some (s',d,n+q')
end)%N.

Lemma TM_init_tape_halts_iff tm ls t:
  TMinf.halts tm (0,t)%N <->
  TMinf.halts (TM_init_tape tm ls) (N.of_nat (length ls),t).
Proof.
  erewrite (Permute_halts_iff tm _ (N.add (N.of_nat (length ls)))).
  1: rewrite N.add_0_r; reflexivity.
  split; intros; cbn.
  - remember (N.of_nat (length ls)) as n.
    destruct (N.ltb_spec (n+q) n)%N.
    1: lia.
    replace (n+q-n)%N with q by lia.
    unfold BBinf.Q,BBinf.Sym in *.
    rewrite H.
    reflexivity.
  - remember (N.of_nat (length ls)) as n.
    destruct (N.ltb_spec (n+q) n)%N.
    1: lia.
    replace (n+q-n)%N with q by lia.
    unfold BBinf.Q,BBinf.Sym in *.
    rewrite H.
    reflexivity.
Qed.

Definition tr_eq (a b:option (N*dir*N)) : {a=b}+{a<>b}.
Proof. repeat decide equality. Defined.

Definition same_tr a b := if tr_eq a b then true else false.
Lemma same_tr_spec a b : same_tr a b = true -> a=b.
Proof. unfold same_tr; destruct (tr_eq a b); congruence. Qed.

Definition agrees (big common guard:TMinf.TM) (mp:N->N) n :=
 through (fun q => through (fun s =>
  match common (q,s) with
  | Some (b,d,k) =>
    (same_tr (big (mp q,s)) (Some (b,d,mp k)) &&
     same_tr (guard (q,s)) (Some (b,d,k)) && N.leb k n && N.leb b 1)%bool
  | None => match big (mp q,s) with
            | None => true
            | _ => same_tr (guard (q,s)) None end
  end) (N.to_nat 1)) (N.to_nat n).

Definition initial (ls:list N) : TMinf.tape := (const 0<*(rev ls),0,const 0)%N.

Lemma valid_start n ls : forallb (fun a => N.leb a 1) (rev ls) = true ->
  P n 1%N (N0,initial ls).
Proof.
  unfold initial. intros H. constructor; [apply N.le_0_l|]. constructor.
  - easy.
  - induction (rev ls) as [|a l IH].
    + intro; cbn; rewrite Str_nth_const; easy.
    + apply Bool.andb_true_iff in H as [A0 B0]. intros [|i].
      * apply N.leb_le; exact A0.
      * exact (IH B0 i).
  - intro; rewrite Str_nth_const; easy.
Qed.

Definition runs (big:TMinf.TM) q ls t :=
  TMinf.multistep_c big t TMinf.c0 = Some (q,initial ls).

Lemma enters big q ls t : runs big q ls t ->
  (TMinf.halts big TMinf.c0 <-> TMinf.halts big (q,initial ls)).
Proof.
  intros H. apply TMinf.halts_evstep_iff.
  apply TMinf.without_counter with (n:=t), TMinf.multistep_c_spec; exact H.
Qed.

Lemma side_spec tm n common guard mp m ls t :
  back_ok tm (expand tm n) n = true ->
  agrees (expand tm n) common guard mp m = true ->
  runs (expand tm n) (mp N0) ls t ->
  P m 1%N (N0,initial ls) -> ~TMinf.halts guard (N0,initial ls) ->
  (halts tm c0 <-> TMinf.halts common (N0,initial ls)).
Proof.
  intros B A0 E0 V G.
  rewrite (match_back _ _ _ B), (enters _ _ _ _ E0).
  eapply (halts_iff_nh _ _ guard mp m 1%N); [|exact V|exact G].
  intros q H s I. unfold agrees in A0.
  pose proof (through_spec _ _ (through_spec _ _ A0 q H) s I) as J. cbv beta in J. unfold BBinf.Q,BBinf.Sym in *.
  destruct (common (q,s)) as [[[b d] k]|].
  - repeat rewrite Bool.andb_true_iff in J.
    destruct J as [[[X Y] K] D0]. repeat split; [apply same_tr_spec|apply same_tr_spec|apply N.leb_le|apply N.leb_le]; assumption.
  - destruct (expand tm n (mp q,s)); [apply same_tr_spec|]; auto.
Qed.

Theorem prove_pair n tm tm' common guard mp mp' m ls cert t t' :
  back_ok tm (expand tm n) n = true ->
  back_ok tm' (expand tm' n) n = true ->
  agrees (expand tm n) common guard mp m = true ->
  agrees (expand tm' n) common guard mp' m = true ->
  runs (expand tm n) (mp N0) ls t ->
  runs (expand tm' n) (mp' N0) ls t' ->
  forallb (fun a => N.leb a 1) (rev ls) = true ->
  runs (TM_init_tape guard ls) (N.of_nat (length ls)) ls (length ls) ->
  decide_nonhalt (TM_init_tape guard ls) cert = true ->
  (halts tm c0 <-> halts tm' c0).
Proof.
  intros B B' A A' E E' V0 I D.
  pose proof (valid_start m ls V0) as V.
  assert (G : ~TMinf.halts guard (N0,initial ls)).
  { rewrite (TM_init_tape_halts_iff _ ls), <-(enters _ _ _ _ I), TMinf.halts_halts'.
    exact (decide_nonhalt_spec _ _ D). }
  rewrite (side_spec _ _ _ _ _ _ _ _ B A E V G),
          (side_spec _ _ _ _ _ _ _ _ B' A' E' V G). reflexivity.
Qed.

(* Search the product along transitions that agree on symbol and
   direction. The guard loops on joint halts but stops on a mismatch.
   The proposals are checked independently by prove_pair. *)
Section Product.
Local Open Scope N_scope.
Variables x y : TMinf.TM.

Definition edge (p:N*N) s :=
  match x (fst p,s),y (snd p,s) with
  | Some (a,d,i),Some (b,e,j) =>
    if (N.eqb a b && dir_eqb d e)%bool then Some (a,d,(i,j)) else None
  | _,_ => None
  end.

Fixpoint locate p (ps:list (N*N)) i :=
  match ps with
  | [] => None
  | q::qs => if (N.eqb (fst p) (fst q) && N.eqb (snd p) (snd q))%bool
             then Some i else locate p qs (N.succ i)
  end.

Definition visit p s ps :=
  match edge p s with
  | Some (_,_,q) => match locate q ps 0 with
    | Some _ => ps | None => ps ++ [q] end
  | None => ps
  end.

Fixpoint explore (fuel i:nat) ps :=
  match fuel with
  | O => ps
  | S k => match nth_error ps i with
    | None => ps
    | Some p => explore k (S i) (visit p 1 (visit p 0 ps))
    end
  end.

Definition joint (ps:list (N*N)) (guard:bool) : TMinf.TM :=
  fun '(q,s) =>
  let loop := Some (1,R,N.of_nat (length ps)) in
  match nth_error ps (N.to_nat q) with
  | None => loop
  | Some p =>
    match edge p s with
    | Some (a,d,k) => option_map (fun i => (a,d,i)) (locate k ps 0)
    | None => match guard,x (fst p,s),y (snd p,s) with
              | true,None,None => loop | _,_,_ => None end
    end
  end.

Definition propose t width :=
  match TMinf.multistep_c x t TMinf.c0, TMinf.multistep_c y t TMinf.c0 with
  | Some (i,(l,_,_)),Some (j,_) =>
      (explore 32 O [(i,j)],rev (map (fun h => Str_nth h l) (seq O width)))
  | _,_ => ([],[])
  end.
End Product.

Definition at_pair (ps:list (N*N)) (q:N) := nth (N.to_nat q) ps (N0,N0).

(* t counts expanded steps. width is the size of the common left suffix. *)
Ltac solve_pair n t width cert :=
  match goal with
  | |- halts ?a c0 <-> halts ?b c0 =>
    let x := constr:(expand a n) in
    let y := constr:(expand b n) in
    let data := eval vm_compute in (propose x y t width) in
    lazymatch data with
    | (?ps,?ls) =>
      apply (prove_pair n a b (joint x y ps false) (joint x y ps true)
         (fun q => fst (at_pair ps q)) (fun q => snd (at_pair ps q))
         (N.pred (N.of_nat (length ps))) ls cert t t);
      vm_compute; reflexivity
    end
  end.
