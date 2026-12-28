(* Completed machines from cubic.txt: TM1, TM17, TM18, TM39, TM41, TM49.
   Five halt proofs and one nonhalt proof. TM17 and TM18 share their one
   long computation. Only BusyCoq and standard-library dependencies. *)
From BusyCoq Require Import Individual62 ES_v3 Eqb Helper.
From BusyCoq Require BigUint.
Require Import ZifyNat ZifyN ZifyUint63 ZArith Lia String List NArith.
Require Uint63.
Open Scope sym.

Module TM39.
Import BigUint.
Open Scope sym.
Definition tm := Eval compute in (TM_from_str "1LB0LB_1LC0LD_1RD1LC_1LF0RE_1RC1RE_---0LA").
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Fixpoint LC l := match l with []=>0inf | n::l=>LC l <* [1]^^n <* [0] end.
Fixpoint RC r := match r with []=>0inf | n::r=>[0;0;0] *> [1]^^n *> RC r end.
Definition S l a b r := LC l <* [1]^^a <{{B}} [0;0] *> [1]^^b *> RC r.
Close Scope sym.
Lemma Lblank l: LC l = LC (l++[0]).
Proof. induction l; cbn; [rewrite <- const_unfold; reflexivity|now rewrite <- IHl]. Qed.
Lemma Rblank r: RC r = RC (r++[0]).
Proof. induction r; cbn; [repeat rewrite <- const_unfold; reflexivity|now rewrite <- IHr]. Qed.
Lemma Spos l a b r: S l (2+a) b r -->* S (a::l) 0 (1+b) r.
Proof. es. Qed.
Lemma S12 l a b r: S ((2+a)::l) 1 b r -->* S l a 1 (b::r).
Proof. es. Qed.
Lemma HS10 l b r: halts tm (S (0::l) 1 b r).
Proof. destruct l; unfold S, LC; cbn; esx. Qed.
Lemma S110 l a b c r: S (1::0::a::b::l) 1 c r -->* S ((2+b)::l) (2+a) (1+c) r.
Proof. es. Qed.
Lemma S112 l a b r: S (1::(2+a)::l) 1 b r -->* S ((2+a)::l) 2 (1+b) r.
Proof. es. Qed.
Lemma S01 l a b c r: S (a::b::l) 0 1 (c::r) -->* S ((2+a)::(1+b)::l) 0 (1+c) r.
Proof. es. Qed.
Lemma S03 l a b c d r: S (a::b::l) 0 (3+c) (d::r) -->* S (c::(2+a)::(1+b)::l) 0 (2+d) r.
Proof. es. Qed.
Lemma S02 l a b c r: S (a::b::l) 0 2 (c::r) -->* S ((1+b)::l) a 1 ((1+c)::r).
Proof. es. Qed.
Lemma Inc l a b c r: S ((2+a)::b::l) 0 2 (c::r) -->* S (a::(1+b)::l) 0 2 ((1+c)::r).
Proof. es. Qed.
Lemma Incs n l a b c r: S ((a+n*2)::b::l) 0 2 (c::r) -->* S (a::(b+n)::l) 0 2 ((c+n)::r).
Proof.
  gen a b c. induction n; intros; [finish|].
  eapply evstep_trans; [applys_eq (Inc l (a+n*2) b c r); flia|].
  applys_eq (IHn a (1+b) (1+c)); flia.
Qed.
Lemma init: c0 -->* S [1] 1 1 [].
Proof. unfold S, LC, RC; cbn; esx. Qed.

Definition N2 := Eval compute in (of_nat 2).
Inductive State := cfg (l:list N') (a b:N') (r:list N').
Definition to_config x := match x with
| cfg l a b r => S (map to_nat l) (to_nat a) (to_nat b) (map to_nat r)
end.
Fixpoint pad k (l:list N') := match k with
| 0 => l
| Datatypes.S k => match l with []=>N0::pad k [] | a::l=>a::pad k l end
end.
Definition prep x := match x with cfg l a b r => cfg (pad 4 l) a b (pad 1 r) end.
Lemma LC_pad k l: LC (map to_nat (pad k l)) = LC (map to_nat l).
Proof. gen l. induction k; intros; cbn; [reflexivity|].
  destruct l; cbn; rewrite IHk; [rewrite <- const_unfold|]; reflexivity.
Qed.
Lemma RC_pad k l: RC (map to_nat (pad k l)) = RC (map to_nat l).
Proof. gen l. induction k; intros; cbn; [reflexivity|].
  destruct l; cbn; rewrite IHk; [repeat rewrite <- const_unfold|]; reflexivity.
Qed.
Lemma prep_eq x: to_config (prep x)=to_config x.
Proof. destruct x; cbn [prep to_config]. unfold S; rewrite LC_pad, RC_pad; reflexivity. Qed.

Definition edge x0 x1 x2 x3 l a b c r :=
let x:=cfg (x0::x1::x2::x3::l) a b (c::r) in
(match pred a with
| Some a1 => match pred a1 with
  | Some a2 => Some (cfg (a2::x0::x1::x2::x3::l) N0 (succ b) (c::r))
  | None => match pred x0 with
    | None => None
    | Some v1 => match pred v1 with
      | Some v2 => Some (cfg (x1::x2::x3::l) v2 N1 (b::c::r))
      | None => match pred x1 with
        | None => Some (cfg ((N2+x3)::l) (N2+x2) (succ b) (c::r))
        | Some w1 => match pred w1 with
          | None => Some x
          | Some _ => Some (cfg (x1::x2::x3::l) N2 (succ b) (c::r))
          end
        end
      end
    end
  end
| None => match pred b with
  | None => Some x
  | Some b1 => match pred b1 with
    | None => Some (cfg ((N2+x0)::succ x1::x2::x3::l) N0 (succ c) r)
    | Some b2 => match pred b2 with
      | Some b3 => Some (cfg (b3::(N2+x0)::succ x1::x2::x3::l) N0 (N2+c) r)
      | None => match pred x0 with
        | Some v1 => match pred v1 with
          | Some _ => match divmod_small x0 N2 with
            | Some (n,d) => Some (cfg (d::(x1+n)::x2::x3::l) N0 N2 ((c+n)::r))
            | None => Some x end
          | None => Some (cfg (succ x1::x2::x3::l) x0 N1 (succ c::r)) end
        | None => Some (cfg (succ x1::x2::x3::l) x0 N1 (succ c::r)) end
      end
    end
  end
end)%N'.
Definition tick x := match x with
| cfg (x0::x1::x2::x3::l) a b (c::r) => edge x0 x1 x2 x3 l a b c r
| _ => Some x
end.
Definition nxt x := tick (prep x).
Ltac des_pred := match goal with
| |- context[match pred ?a with _ => _ end] =>
  let H:=fresh "H" in pose proof (inj_pred a) as H; destruct (pred a)
end.
Ltac nums := rw_N';
  change (to_nat N0) with 0 in *; change (to_nat N1) with 1 in *;
  change (to_nat N2) with 2 in *;
  repeat match goal with H: to_nat ?a = _ |- context[to_nat ?a] => rewrite H end.
Lemma edge_spec x0 x1 x2 x3 l a b c r:
match edge x0 x1 x2 x3 l a b c r with
| Some y => to_config (cfg (x0::x1::x2::x3::l) a b (c::r)) -->* to_config y
| None => halts tm (to_config (cfg (x0::x1::x2::x3::l) a b (c::r)))
end.
Proof.
  unfold edge; repeat des_pred; cbn [to_config map]; nums; try solve [finish].
  all: try (destruct (divmod_small x0 N2) as [[n d]|] eqn:E; [|cbn [to_config map]; nums; finish];
    pose proof (inj_divmod_small _ _ _ _ E); cbn [to_config map]; nums;
    applys_eq (Incs (to_nat n) (map to_nat (x2::x3::l)) (to_nat d) (to_nat x1) (to_nat c) (map to_nat r)); flia).
  all: first [solve [applys_eq Spos; flia] | solve [applys_eq S12; flia] |
    solve [applys_eq HS10; flia] | solve [applys_eq S110; flia] |
    solve [applys_eq S112; flia] | solve [applys_eq S01; flia] |
    solve [applys_eq S02; flia] | solve [applys_eq S03; flia]].
Qed.
Lemma tick_spec x: match tick x with
| Some y => to_config x -->* to_config y | None => halts tm (to_config x) end.
Proof. destruct x as [l a b r]; unfold tick.
  do 4 (destruct l as [|? l]; [finish|]); destruct r; [finish|apply edge_spec].
Qed.
Lemma nxt_spec x: match nxt x with
| Some y => to_config x -->* to_config y | None => halts tm (to_config x) end.
Proof. unfold nxt. pose proof (tick_spec (prep x)) as H.
  destruct (tick (prep x)); rewrite prep_eq in H; exact H.
Qed.
Definition initial := cfg [N1] N1 N1 [].
Definition nxt' x := match nxt x with Some y=>inl y | None=>inr tt end.
Definition run fuel := N_iter_until nxt' (inl initial) fuel.
Definition check fuel := match run fuel with inr _=>true | _=>false end.
Lemma check_spec fuel: check fuel=true -> halts tm c0.
Proof.
  unfold check,run. intro H.
  assert (match N_iter_until nxt' (inl initial) fuel with
    | inl y => c0 -->* to_config y | inr _ => halts tm c0 end) as R.
  { apply N_iter_until_spec.
    - intros x Hx. unfold nxt'. pose proof (nxt_spec x) as E. destruct (nxt x).
      + eapply evstep_trans; eauto.
      + eapply halts_evstep; eauto.
    - apply init. }
  destruct (N_iter_until nxt' (inl initial) fuel); [discriminate|exact R].
Qed.
Theorem halt: halts tm c0.
Proof. apply (check_spec (10^8)%N). native_check_eq. Time Qed.
End TM39.

Module TM41.
Open Scope sym.
Definition tm := Eval compute in (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LA0LE_---0LF_0RC0LB").
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).
Fixpoint LC l := match l with []=>0inf | n::l=>LC l <* [1]^^n <* [0] end.
Fixpoint RC r := match r with []=>0inf | n::r=>[0] *> [1]^^n *> RC r end.
Definition S l a b r := LC l <* [1]^^a <{{F}} [0;0] *> [1]^^b *> RC r.
Definition U l a r := LC l <{{B}} [1]^^a *> RC r.
Definition T l a r := LC l <* [1]^^a {{A}}> RC r.
Close Scope sym.
Lemma Inc l v a b r: S (v::l) (2+a) b r -->* S ((1+v)::l) a (1+b) r.
Proof. es. Qed.
Lemma Incs n l v a b r: S (v::l) (n*2+a) b r -->* S ((v+n)::l) a (b+n) r.
Proof. gen v a b. ind n Inc. Qed.
Lemma Sblank a b r: S [] a b r = S [0] a b r.
Proof. unfold S; cbn; rewrite <- const_unfold; reflexivity. Qed.
Lemma S1 l b r: S l 1 b r -->* U l 0 (0::0::b::r).
Proof. es. Qed.
Lemma S0 l v b r: S ((1+v)::l) 0 b r -->* T l (3+v) (b::r).
Proof. es. Qed.
Lemma S00 l v b r: S (0::v::l) 0 b r -->* U l (3+v) (b::r).
Proof. es. Qed.
Lemma S00nil b r: S [0] 0 b r -->* U [] 3 (b::r).
Proof. es. Qed.
Lemma Upos l v a r: U (v::l) (1+a) r -->* T ((1+v)::l) a r.
Proof. es. Qed.
Lemma Uposnil a r: U [] (1+a) r -->* T [1] a r.
Proof. es. Qed.
Lemma U0 l v c r: U ((1+v)::l) 0 (c::r) -->* S l v (1+c) r.
Proof. es. Qed.
Lemma U0nil l v: U ((1+v)::l) 0 [] -->* S l v 1 [].
Proof. es. Qed.
Lemma HU0 l r: halts tm (U (0::l) 0 r).
Proof. destruct l, r; unfold U, LC, RC; cbn; esx. Qed.
Lemma HUnil r: halts tm (U [] 0 r).
Proof. destruct r; unfold U, LC, RC; cbn; esx. Qed.
Lemma Tpos_progress l a c r: T l a ((1+c)::r) -->+ U l (2+a+c) r.
Proof. es. Qed.
Lemma Tpos l a c r: T l a ((1+c)::r) -->* U l (2+a+c) r.
Proof. apply progress_evstep, Tpos_progress. Qed.
Lemma T0pos l a c r: T l a (0::(1+c)::r) -->* T ((2+a)::l) c r.
Proof. es. Qed.
Lemma T00 l a c r: T l a (0::0::c::r) -->* S l a (1+c) r.
Proof. es. Qed.
Lemma T00nil l a: T l a [0;0] -->* S l a 1 [].
Proof. es. Qed.
Lemma T0nil l a: T l a [0] -->* S l a 1 [].
Proof. es. Qed.
Lemma Tnil l a: T l a [] -->* S l a 1 [].
Proof. es. Qed.
Lemma init: c0 -->* U [] 3 [1].
Proof. unfold U, LC, RC; cbn. esx. Qed.

Definition cap k := U [] (4+k*2) [0;1+k*2].
Lemma cap_step k: cap k -->+ cap (3+k).
Proof.
  unfold cap.
  follow Uposnil. follow T0pos. follow Tnil.
  follow (Incs k [1] (5+k*2) 0 1 []). follow S0. follow Tpos. follow Upos. follow Tnil.
  fold Nat.add.
  follow (Incs (4+k*2) [] 2 0 1 []). follow S0. follow Tpos. follow Uposnil. follow Tnil.
  fold Nat.add. follow (Incs (6+k*2) [] 1 1 1 []). follow S1. follow U0.
  fold Nat.add. rewrite Sblank. follow (Incs (3+k) [] 0 0 1 [0;7+k*2]). follow S0.
  applys_eq (Tpos_progress [] (5+k) (3+k) [0;7+k*2]); flia.
Qed.
Lemma cap_nonhalt k: ~halts tm (cap k).
Proof. apply (progress_nonhalt_simple tm _ cap k). intro j. exists (3+j). apply cap_step. Qed.

(* Only the finite prefix is computed. These unbounded binary counters are
   independent of the int64 implementation used to discover the loop. *)
Inductive State :=
| qS (l:list N) (a b:N) (r:list N)
| qU (l:list N) (a:N) (r:list N)
| qT (l:list N) (a:N) (r:list N).
Definition to_config x := match x with
| qS l a b r => S (map N.to_nat l) (N.to_nat a) (N.to_nat b) (map N.to_nat r)
| qU l a r => U (map N.to_nat l) (N.to_nat a) (map N.to_nat r)
| qT l a r => T (map N.to_nat l) (N.to_nat a) (map N.to_nat r)
end.
Definition edge l v b r (odd:bool) := (if odd then qU (v::l) 0 (0::0::b::r)
else if v =? 0 then match l with
| [] => qU [] 3 (b::r) | w::l => qU l (3+w) (b::r) end
else qT l (2+v) (b::r))%N.
Definition nxt x := (match x with
| qS l a b r => let n:=N.div2 a in
  match l with
  | [] => edge [] n (b+n) r (N.odd a)
  | v::l => edge l (v+n) (b+n) r (N.odd a) end
| qU l a r => if a =? 0 then match l with
  | [] => x
  | v::l => if v =? 0 then x else match r with
    | [] => qS l (N.pred v) 1 []
    | b::r => qS l (N.pred v) (1+b) r end end
  else match l with
  | [] => qT [1] (N.pred a) r
  | v::l => qT ((1+v)::l) (N.pred a) r end
| qT l a r => match r with
  | [] => qS l a 1 []
  | v::r => if v =? 0 then match r with
    | [] => qS l a 1 []
    | b::r => if b =? 0 then match r with
      | [] => qS l a 1 []
      | c::r => qS l a (1+c) r end
      else qT ((2+a)::l) (N.pred b) r end
    else qU l (1+a+v) r end
end)%N.
Ltac nums := repeat rewrite ?N2Nat.inj_add, ?N2Nat.inj_mul, ?N2Nat.inj_pred;
  cbn [N.to_nat N.b2n].
Ltac des_eqb := match goal with
| |- context[N.eqb ?a ?b] => let H:=fresh "H" in destruct (N.eqb a b) eqn:H;
  [apply N.eqb_eq in H | apply N.eqb_neq in H]
end.
Lemma edge_spec l v b r (odd:bool):
  S (N.to_nat v::map N.to_nat l) (if odd then 1 else 0) (N.to_nat b) (map N.to_nat r)
  -->* to_config (edge l v b r odd).
Proof.
  destruct odd; cbn [edge to_config map]; [apply S1|].
  des_eqb; [subst v; destruct l; cbn [to_config map]; nums|cbn [to_config map]; nums].
  - apply S00nil.
  - apply S00.
  - applys_eq (S0 (map N.to_nat l) (Nat.pred (N.to_nat v)) (N.to_nat b) (map N.to_nat r)); flia.
Qed.
Lemma nxt_spec x: to_config x -->* to_config (nxt x).
Proof.
  destruct x as [l a b r|l a r|l a r]; cbn [nxt].
  - pose proof (f_equal N.to_nat (N.div2_odd a)) as E.
    rewrite N2Nat.inj_add, N2Nat.inj_mul in E.
    destruct l as [|v l]; cbn [to_config map]; [rewrite Sblank|];
      eapply evstep_trans; [|apply edge_spec| |apply edge_spec].
    + nums. applys_eq (Incs (N.to_nat (N.div2 a)) [] 0
        (if N.odd a then 1 else 0) (N.to_nat b) (map N.to_nat r));
        destruct (N.odd a); cbn [N.b2n N.to_nat] in *; flia.
    + nums. applys_eq (Incs (N.to_nat (N.div2 a)) (map N.to_nat l) (N.to_nat v)
        (if N.odd a then 1 else 0) (N.to_nat b) (map N.to_nat r));
        destruct (N.odd a); cbn [N.b2n N.to_nat] in *; flia.
  - des_eqb.
    + subst a; destruct l as [|v l]; [finish|]. des_eqb; [finish|].
      destruct r; cbn [to_config map]; nums;
        first [solve [applys_eq U0; flia] | solve [applys_eq U0nil; flia]].
    + destruct l; cbn [to_config map]; nums;
        first [solve [applys_eq Upos; flia] | solve [applys_eq Uposnil; flia]].
  - destruct r as [|v r]; [apply Tnil|]. des_eqb.
    + subst v; destruct r as [|b r]; [apply T0nil|]. des_eqb.
      * subst b; destruct r; cbn [to_config map]; nums; [apply T00nil|apply T00].
      * cbn [to_config map]; nums. applys_eq T0pos; flia.
    + cbn [to_config map]; nums.
      applys_eq (Tpos (map N.to_nat l) (N.to_nat a) (Nat.pred (N.to_nat v)) (map N.to_nat r)); flia.
Qed.
Definition capb x := match x with
| qU [] a [0%N;b] => if (a =? 3+b)%N then N.odd b else false
| _ => false end.
Lemma capb_spec x: capb x=true -> ~halts tm (to_config x).
Proof.
  destruct x as [l a b r|l a r|l a r]; cbn [capb]; try discriminate.
  destruct l; [|discriminate]. destruct r as [|v r]; [discriminate|].
  destruct v; [|discriminate]. destruct r as [|b r]; [discriminate|].
  destruct r; [|discriminate]. cbn [capb]. des_eqb; [|discriminate]. intro O.
  pose proof (f_equal N.to_nat (N.div2_odd b)) as E. rewrite O in E.
  rewrite N2Nat.inj_add, N2Nat.inj_mul in E. cbn [N.b2n N.to_nat] in E.
  applys_eq (cap_nonhalt (N.to_nat (N.div2 b))); unfold cap, to_config;
    cbn [map]; nums; flia.
Qed.
Definition initial := qU [] 3%N [1%N].
Definition check fuel := capb (N.iter fuel nxt initial).
Lemma check_spec fuel: check fuel=true -> ~halts tm c0.
Proof.
  intro H. eapply multistep_nonhalt; [|apply capb_spec; exact H].
  apply (N.iter_invariant fuel _ nxt (fun x=>c0 -->* to_config x)).
  - intros x Hx. eapply evstep_trans; [apply Hx|apply nxt_spec].
  - apply init.
Qed.
Theorem nonhalt: ~halts tm c0.
Proof. apply (check_spec 309460%N). native_check_eq. Qed.
End TM41.

Module TM49.
Import BigUint.
Open Scope sym.
Definition tm := Eval compute in (TM_from_str "1RB1LA_0RC1RD_1LC0LA_1LE1RE_0RB0LF_---0LD").
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Fixpoint LC ls := match ls with []=>0inf | n::t=>LC t <* [1]^^n <* [0] end.
Definition S l a b := LC l <* [1]^^a <{{C}} [1]^^b *> 0inf.
Definition T l a b c := LC l <* [1]^^a {{E}}> [1]^^b *> [0] *> [1]^^c *> 0inf.
Definition U l a b := LC l <* [1]^^a <{{D}} [0;0] *> [1]^^b *> 0inf.
Definition V l b c := LC l <{{A}} [1]^^b *> [0] *> [1]^^c *> 0inf.
Close Scope sym.
Open Scope nat_scope.
Lemma Inc l a b c: T l (2+a) (4+b) c -->* T l (4+a) b (2+c).
Proof. es. Qed.
Lemma Incs n l a b c: T l (2+a) (n*4+b) c -->* T l (2+a+n*2) b (c+n*2).
Proof. gen a b c. ind n Inc. Qed.
Lemma C3 l v a b: S (v::l) (3+a) b -->* T l (3+v) a b.
Proof. es. Qed.
Lemma C3nil a b: S [] (3+a) b -->* T [] 3 a b.
Proof. es. Qed.
Lemma C0 l v b: S (v::l) 0 b -->* S l v (1+b).
Proof. es. Qed.
Lemma T3 l a c: T l a 0 (3+c) -->* S (1::a::l) c 2.
Proof. es. Qed.
Lemma C1 l v b: S (v::l) 1 (2+b) -->* V l (2+v+b) 2.
Proof. es. Qed.
Lemma C2 l v b: S (v::l) 2 (2+b) -->* U l v (3+b).
Proof. es. Qed.
Lemma T2 l a: T l a 0 2 -->* U l a 4.
Proof. es. Qed.
Lemma Upos l a b: U l (1+a) (3+b) -->* T l (4+a) b 2.
Proof. es. Qed.
Lemma Vpos l v b c: V (v::l) (2+b) c -->* T l (3+v) b c.
Proof. es. Qed.
Lemma Vnil b c: V [] (2+b) c -->* T [] 3 b c.
Proof. es. Qed.
Lemma T1 l a c: T l (2+a) 1 c -->* V l a (3+c).
Proof. es. Qed.
Lemma T_2 l a c: T l (2+a) 2 c -->* V l (3+a+c) 2.
Proof. es. Qed.
Lemma T_3 l a c: T l (2+a) 3 c -->* T l (4+a) c 2.
Proof. es. Qed.
Lemma V1 l v c: V ((1+v)::l) 1 (3+c) -->* S ((3+v)::l) c 4.
Proof. es. Qed.
Lemma H1 c: halts tm (V [] 1 (3+c)).
Proof. unfold V; cbn. esx. Qed.
Lemma init: c0 -->* T [] 3 0 2.
Proof. unfold T; cbn. esx. Qed.

Definition N2 := Eval compute in (of_nat 2).
Definition N3 := Eval compute in (of_nat 3).
Definition N4 := Eval compute in (of_nat 4).
Inductive State :=
| qS (l:list N') (a b:N')
| qT (l:list N') (a b c:N')
| qU (l:list N') (a b:N')
| qV (l:list N') (b c:N').
(* qT stores a-2; the side condition needed by Inc is then automatic. *)
Definition to_config x := match x with
| qS l a b => S (map to_nat l) (to_nat a) (to_nat b)
| qT l a b c => T (map to_nat l) (2+to_nat a) (to_nat b) (to_nat c)
| qU l a b => U (map to_nat l) (to_nat a) (to_nat b)
| qV l b c => V (map to_nat l) (to_nat b) (to_nat c)
end.

Definition edge l a b c :=
let x:=qT l a b c in
(match pred b with
| None => match pred c with
  | Some c1 => match pred c1 with
    | Some c2 => match pred c2 with
      | Some c3 => Some (qS (N1::N2+a::l) c3 N2)
      | None => Some (qU l (N2+a) N4)
      end
    | None => Some x end
  | None => Some x end
| Some b1 => match pred b1 with
  | None => Some (qV l a (N3+c))
  | Some b2 => match pred b2 with
    | None => Some (qV l (N3+a+c) N2)
    | Some b3 => match pred b3 with
      | None => Some (qT l (N2+a) c N2)
      | Some _ => Some x end
    end
  end
end)%N'.

Definition nxt x := (match x with
| qS l a b => match pred a with
  | None => match l with
    | [] => Some x | v::l => Some (qS l v (succ b)) end
  | Some a1 => match pred a1 with
    | None => match l,pred b with
      | v::l,Some b1 => match pred b1 with
        | Some _ => Some (qV l (v+b) N2) | None => Some x end
      | _,_ => Some x end
    | Some a2 => match pred a2 with
      | None => match l,pred b with
        | v::l,Some b1 => match pred b1 with
          | Some _ => Some (qU l v (succ b)) | None => Some x end
        | _,_ => Some x end
      | Some a3 => match l with
        | [] => Some (qT [] N1 a3 b)
        | v::l => Some (qT l (succ v) a3 b) end
      end
    end
  end
| qT l a b c =>
  match divmod_small b N4 with
  | Some (n,r) => let d:=N2*n in edge l (a+d) r (c+d)
  | None => Some x end
| qU l a b => match pred a,pred b with
  | Some a1,Some b1 => match pred b1 with
    | Some b2 => match pred b2 with
      | Some b3 => Some (qT l (N2+a1) b3 N2)
      | None => Some x end
    | None => Some x end
  | _,_ => Some x end
| qV l b c => match pred b with
  | Some b1 => match pred b1 with
    | Some b2 => match l with
      | [] => Some (qT [] N1 b2 c)
      | v::l => Some (qT l (succ v) b2 c) end
    | None => match pred c with
      | Some c1 => match pred c1 with
        | Some c2 => match pred c2 with
          | Some c3 => match l with
            | [] => None
            | v::l => match pred v with
              | Some v1 => Some (qS (N3+v1::l) c3 N4)
              | None => Some x end
            end
          | None => Some x end
        | None => Some x end
      | None => Some x end
    end
  | None => Some x end
end)%N'.

Ltac des_pred := match goal with
| |- context[match pred ?a with _ => _ end] =>
  let H:=fresh "H" in pose proof (inj_pred a) as H; destruct (pred a)
end.
Ltac nums := rw_N';
  change (to_nat N0) with 0 in *; change (to_nat N1) with 1 in *;
  change (to_nat N2) with 2 in *; change (to_nat N3) with 3 in *;
  change (to_nat N4) with 4 in *;
  repeat match goal with H: to_nat ?a = _ |- context[to_nat ?a] => rewrite H end.

Lemma edge_spec l a b c:
match edge l a b c with
| Some y => to_config (qT l a b c) -->* to_config y
| None => halts tm (to_config (qT l a b c))
end.
Proof.
  unfold edge; repeat des_pred; cbn [to_config map]; nums; try solve [finish].
  all: first [solve [applys_eq T3; flia] | solve [applys_eq T2; flia] |
    solve [applys_eq T1; flia] | solve [applys_eq T_2; flia] |
    solve [applys_eq T_3; flia]].
Qed.

Lemma nxt_spec x:
match nxt x with
| Some y => to_config x -->* to_config y
| None => halts tm (to_config x)
end.
Proof.
  destruct x as [l a b|l a b c|l a b|l b c]; cbn [nxt].
  - repeat des_pred; destruct l; repeat des_pred; cbn [to_config map]; nums; try solve [finish].
    all: first [solve [applys_eq C0; flia] | solve [applys_eq C1; flia] |
      solve [applys_eq C2; flia] | solve [applys_eq C3; flia] |
      solve [applys_eq C3nil; flia]].
  - destruct (divmod_small b N4) as [[n r]|] eqn:E; [|finish].
    pose proof (inj_divmod_small _ _ _ _ E) as D.
    pose proof (edge_spec l (a+N2*n)%N' r (c+N2*n)%N') as H.
    destruct (edge l (a+N2*n)%N' r (c+N2*n)%N').
    + eapply evstep_trans; [|apply H]. cbn [to_config]; nums.
      applys_eq (Incs (to_nat n) (map to_nat l) (to_nat a) (to_nat r) (to_nat c)); flia.
    + eapply halts_evstep; [apply H|]. cbn [to_config]; nums.
      applys_eq (Incs (to_nat n) (map to_nat l) (to_nat a) (to_nat r) (to_nat c)); flia.
  - repeat des_pred; cbn [to_config map]; nums; try solve [finish].
    applys_eq Upos; flia.
  - repeat des_pred; destruct l; repeat des_pred; cbn [to_config map]; nums;
      try solve [finish].
    all: first [solve [applys_eq Vpos; flia] | solve [applys_eq Vnil; flia] |
      solve [applys_eq V1; flia] | solve [applys_eq H1; flia]].
Qed.

Definition initial := qT [] N1 N0 N2.
Definition nxt' x := match nxt x with Some y=>inl y | None=>inr tt end.
Definition run fuel := N_iter_until nxt' (inl initial) fuel.
Definition check fuel := match run fuel with inr _=>true | _=>false end.
Lemma check_spec fuel: check fuel=true -> halts tm c0.
Proof.
  unfold check,run. intro H.
  assert (match N_iter_until nxt' (inl initial) fuel with
    | inl y => c0 -->* to_config y | inr _ => halts tm c0 end) as R.
  { apply N_iter_until_spec.
    - intros x Hx. unfold nxt'. pose proof (nxt_spec x) as E. destruct (nxt x).
      + eapply evstep_trans; eauto.
      + eapply halts_evstep; eauto.
    - apply init. }
  destruct (N_iter_until nxt' (inl initial) fuel); [discriminate|exact R].
Qed.

Theorem halt: halts tm c0.
Proof. apply (check_spec (10^9)%N). native_check_eq. Time Qed.
End TM49.
