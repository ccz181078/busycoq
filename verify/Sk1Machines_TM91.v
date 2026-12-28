(* Sk1 Class1: TM17 nonhalts; TM91, TM94, TM104, TM105 halt.
   Self-contained except for BusyCoq and the Coq standard library. *)
From BusyCoq Require Import Individual62 Helper LongitudinalHalt Eqb FastRev.
Require Import ZifyNat Lia NArith PeanoNat String List.
Import BusyCoq.Eqb.
Open Scope sym_scope.

From BusyCoq Require Import Sk1Machines_Base.

Module TM91.
Import Sk1Tape.
Import BusyCoq.Eqb.

Open Scope sym_scope.
Definition tm := Eval compute in (TM_from_str "1RB0RC_1LC1RF_1RA1LD_1RD0LE_1LD1LC_0RE---").
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Definition h : list(DH0*DH0) := [((C,[0]),(C,[1]))].
Definition h' : list(DH0*DH0) := [((C,[0]),(D,[1]))].
Definition W : list Sym := [0;1].
Definition bval (p:bool) : nat := if p then 1 else 0.
Definition bit (p:bool) : list Sym := if p then [0] else [1].
Definition first {A} (xs:list(bool*A)) := match xs with
  | []=>false | (p,_)::_=>p end.
Fixpoint words (xs:list(bool*nat)) : list Sym := match xs with
  | []=>[] | (p,n)::xs=>bit p ++ W^^n ++ words xs end.
Open Scope nat_scope.

(* k calls into the next column must be safe before its last return.
   The guard uses both phases of that column; it never borrows a future gift. *)
Inductive Batch : nat -> list(bool*nat) -> nat -> list(bool*nat) -> Prop :=
| BNil : Batch 0 [] 0 []
| BCons t p n xs k p' f ys m :
    t+bval p=k*2+bval p' ->
    Batch k xs f ys ->
    (k=0 \/ k+2<=n+bval(first xs)+bval(first ys)) ->
    m+k*2=n+f ->
    Batch t ((p,n)::xs) (k*2) ((p',m)::ys).

Lemma batch_head t xs e ys : Batch t xs e ys ->
  t+bval(first xs)=e+bval(first ys).
Proof. intros H; destruct H; cbn [first bval]; lia. Qed.
Lemma batch_even t xs e ys : Batch t xs e ys -> exists k,e=k*2.
Proof. intros H; destruct H; [exists 0|exists k]; reflexivity. Qed.
Lemma batch_nil t e ys : Batch t [] e ys -> t=0 /\ e=0 /\ ys=[].
Proof. intros H; inverts H; auto. Qed.
Lemma batch_refl xs : Batch 0 xs 0 xs.
Proof.
  induction xs as [|[p n] xs IH]; [constructor|].
  apply BCons with (k:=0) (f:=0); cbn; auto.
Qed.
Lemma batch_zero xs e ys : Batch 0 xs e ys -> e=0 /\ ys=xs.
Proof.
  gen e ys. induction xs as [|[p n] xs IH]; intros e ys H.
  - apply batch_nil in H; tauto.
  - inversion H as [|t0 p0 n0 xs0 k p' f zs m Hcount HB HG Hgap]; subst.
    assert (k=0 /\ p'=p) as [E E'] by (destruct p,p'; cbn [bval] in *; intuition lia).
    subst k p'. apply IH in HB. destruct HB; subst. split; [reflexivity|f_equal; f_equal; lia].
Qed.
Lemma first_one xs f ys : Batch 1 xs f ys ->
  bval(first xs)+bval(first ys)=1 /\ f=bval(first xs)*2.
Proof.
  intros H. pose proof(batch_head _ _ _ _ H).
  destruct(batch_even _ _ _ _ H) as [k E].
  destruct(first xs), (first ys); cbn [bval] in *; lia.
Qed.
Lemma guard_positive k xs f ys n : 0<k -> Batch k xs f ys ->
  k+2<=n+bval(first xs)+bval(first ys) -> 2<=n.
Proof.
  intros H B G. pose proof(batch_head _ _ _ _ B).
  destruct(batch_even _ _ _ _ B) as [j E].
  destruct(first xs), (first ys); cbn [bval] in *; lia.
Qed.

Lemma batch_split t xs e ys : Batch (1+t) xs e ys ->
  exists f zs g, Batch 1 xs f zs /\ Batch t zs g ys /\ e=f+g.
Proof.
  gen t e ys. induction xs as [|[p n] xs IH]; intros t e ys H.
  - apply batch_nil in H; lia.
  - inversion H as [|t0 p0 n0 xs0 k p' f tail m Hcount HB HG Hgap]; subst.
    destruct p; cbn [bval] in Hcount.
    + assert (0<k) by (destruct p'; cbn [bval] in *; lia).
      destruct k as [|k]; [lia|].
      destruct (IH k f tail HB) as [f1 [zs [f2 [B1 [B2 E]]]]].
      pose proof(first_one _ _ _ B1) as [F1 F2].
      assert (2<=n) by (eapply guard_positive; eauto; destruct HG; lia).
      exists 2,((false,n-2+f1)::zs),(k*2).
      split; [eapply BCons with (k:=1); cbn [bval]; eauto; lia|].
      split; [|lia]. eapply BCons with (k:=k) (f:=f2); cbn [bval]; eauto; lia.
    + exists 0,((true,n)::xs),(k*2).
      split; [eapply BCons with (k:=0) (f:=0); cbn [bval]; eauto using batch_refl|].
      split; [eapply BCons; cbn [bval]; eauto; lia|lia].
Qed.

Open Scope sym_scope.
Lemma wall n : segRLs tm h h (W^^n) (W^^n).
Proof. esx. Qed.
Lemma wall' n : segRLs tm h' h' (W^^n) (W^^n).
Proof. esx. Qed.
Lemma inc : segRLs tm h [] [1] [0].
Proof. esx. Qed.
Lemma carry0 : segRLs tm h h [0;0;1;0;1] [0;1;0;1;1].
Proof. esx. Qed.
Lemma carry' : segRLs tm h' h' [0;0;1;0;1] [0;1;1;0;1].
Proof. esx. Qed.
Lemma leaf0 : segRLs tm h' [] [0;0;0] [0;1;1].
Proof. esx. Qed.
Lemma leaf1 : segRLs tm h' [] [0;0;1;0;0] [1;0;1;0;0].
Proof. esx. Qed.
Lemma stop l r : halts tm (l <* [0] {{C}}> [0;0;1;1] *> r).
Proof.
  eapply halts_evstep with (c':=l <* [0] <* [1;1;1] {{F}}> [1] *> r).
  2: es. apply halted_halts. reflexivity.
Qed.
Lemma carry n : segRLs tm h h (bit true ++ W^^(2+n))
  (W^^2 ++ bit false ++ W^^n).
Proof. apply (segRLs_concat carry0 (wall n)). Qed.
Open Scope nat_scope.

Lemma batch_one xs e ys : Batch 1 xs e ys ->
  segRLs tm h [] (words xs) (W^^e ++ words ys).
Proof.
  gen e ys. induction xs as [|[p n] xs IH]; intros e ys H.
  - apply batch_nil in H; lia.
  - inversion H as [|t0 p0 n0 xs0 k p' f tail m E HB HG F]; subst.
    assert (k=bval p /\ p'=negb p) as [Ek Ep]
      by (destruct p,p'; cbn [bval] in *; intuition lia).
    subst k p'. destruct p; cbn [bval negb] in *.
    + assert (2<=n) by (eapply guard_positive; eauto; destruct HG; lia).
      specialize (IH _ _ HB).
      replace m with (n-2+f) by lia.
      cbn [words]. rewrite lpow_add. repeat rewrite app_assoc.
      pose proof (segRLs_concat (carry (n-2)) IH) as I.
      repeat rewrite app_assoc in I. applys_eq I; flia.
    + apply batch_zero in HB. destruct HB; subst.
      assert (m=n) by lia. subst m.
      change (segRLs tm h [] (bit false++W^^n++words xs) (bit true++W^^n++words xs)).
      repeat rewrite <-app_assoc. eapply segRLs_concat; [exact inc|constructor].
Qed.
Lemma batch_spec t xs e ys : Batch t xs e ys ->
  segRLs tm (h^^t) [] (words xs) (W^^e ++ words ys).
Proof.
  gen xs e ys. induction t; intros xs e ys H.
  - apply batch_zero in H. destruct H; subst. constructor.
  - destruct (batch_split _ _ _ _ H) as [f [zs [g [B1 [B2 E]]]]].
    subst e. rewrite lpow_add,<-app_assoc.
    change (segRLs tm (h++h^^t) ([]++[]) (words xs) (W^^f++(W^^g++words ys))).
    eapply segRLs_trans; [apply batch_one,B1|].
    eapply segRLs_concat; [eapply segRLs_wall'',wall|apply IHt,B2].
Qed.

Definition bn (p:bool) : N := if p then 1%N else 0%N.
Definition half (n:N) : N*bool := match n with
  | N0=>(0%N,false) | Npos xH=>(0%N,true)
  | Npos (xO p)=>(Npos p,false) | Npos (xI p)=>(Npos p,true) end.
Lemma bn_spec p : N.to_nat(bn p)=bval p.
Proof. destruct p; reflexivity. Qed.
Lemma half_spec n :
  N.to_nat n = N.to_nat(fst(half n))*2+bval(snd(half n)).
Proof. destruct n as [|[p|p|]]; cbn [half fst snd bval]; lia. Qed.
Definition natcells (xs:list(bool*N)) := map (fun '(p,n)=>(p,N.to_nat n)) xs.
Lemma first_natcells xs : first (natcells xs)=first xs.
Proof. destruct xs as [|[]]; reflexivity. Qed.

Fixpoint batch (t:N) (xs:list(bool*N)) : option(N*list(bool*N)) := match xs with
  | []=>if (t=?0)%N then Some(0%N,[]) else None
  | (p,n)::xs=>
    let '(k,p'):=half (t+bn p)%N in
    match batch k xs with
    | None=>None
    | Some(f,ys)=>
      if (if (k=?0)%N then true else (k+2<=?n+bn(first xs)+bn(first ys))%N) then
      if (2*k<=?n+f)%N then Some((2*k)%N,(p',(n+f-2*k)%N)::ys) else None
      else None end end.
Lemma batch_correct t xs e ys : batch t xs=Some(e,ys) ->
  Batch (N.to_nat t) (natcells xs) (N.to_nat e) (natcells ys).
Proof.
  gen t e ys. induction xs as [|[p n] xs IH]; intros t e ys H; cbn [batch] in H.
  - destruct(N.eqb_spec t 0); inverts H; subst; constructor.
  - pose proof(half_spec (t+bn p)) as E.
    destruct(half (t+bn p)%N) as [k p']; cbn [fst snd] in E.
    destruct(batch k xs) as [[f zs]|] eqn:HB; try discriminate.
    destruct(N.eqb_spec k 0) as [Ek|Ek].
    + destruct(N.leb_spec (2*k) (n+f)); inverts H.
      change (Batch (N.to_nat t) (natcells ((p,n)::xs))
        (N.to_nat (2*k)) (natcells ((p',(n+f-2*k)%N)::zs))).
      rewrite (N.mul_comm 2 k).
      cbn [natcells map]. rewrite N2Nat.inj_mul. eapply BCons with (k:=N.to_nat k) (f:=N.to_nat f);
        rewrite ?N2Nat.inj_mul,?N2Nat.inj_add,?bn_spec in *; eauto; lia.
    + destruct(N.leb_spec (k+2) (n+bn(first xs)+bn(first zs))) as [Hg|Hg]; try discriminate.
      assert (Hg':N.to_nat(k+2)<=N.to_nat(n+bn(first xs)+bn(first zs))) by lia.
      rewrite !N2Nat.inj_add,!bn_spec in Hg'.
      destruct(N.leb_spec (2*k) (n+f)); inverts H.
      change (Batch (N.to_nat t) (natcells ((p,n)::xs))
        (N.to_nat (2*k)) (natcells ((p',(n+f-2*k)%N)::zs))).
      rewrite (N.mul_comm 2 k).
      cbn [natcells map]. rewrite N2Nat.inj_mul. eapply BCons with (k:=N.to_nat k) (f:=N.to_nat f);
        rewrite ?first_natcells,?N2Nat.inj_mul,?N2Nat.inj_add,?bn_spec in *; eauto; lia.
Qed.

Open Scope sym_scope.
Definition putbit (b:Sym) (r:Runs.t) := match b,r with
  | 0,[]=>[]
  | 0,_=>let '(c,s):=Runs.pop r in
    if eqb c 1 then Runs.push W 1 s else Runs.push [0] 1 r
  | 1,_=>Runs.push [1] 1 r end.
Lemma putbit_spec b r : Runs.denote(putbit b r)=b >> Runs.denote r.
Proof.
  destruct b.
  - destruct r as [|[w n] r]; [apply const_unfold|]. cbn [putbit].
    pose proof(Runs.pop_spec ((w,n)::r)) as E.
    destruct(Runs.pop ((w,n)::r)) as [b s].
    destruct b; cbn [fst snd] in E.
    + change (Runs.denote(Runs.push [0] 1 ((w,n)::r)) = 0 >> Runs.denote((w,n)::r)).
      rewrite Runs.push_spec. reflexivity.
    + change (Runs.denote(Runs.push W 1 s) = 0 >> Runs.denote((w,n)::r)).
      rewrite Runs.push_spec,E. reflexivity.
  - cbn [putbit]. rewrite Runs.push_spec. reflexivity.
Qed.
Fixpoint putword w r := match w with
  | []=>r | b::w=>putbit b (putword w r) end.
Lemma putword_spec w r : Runs.denote(putword w r)=w *> Runs.denote r.
Proof. induction w; cbn [putword]; [reflexivity|rewrite putbit_spec,IHw; reflexivity]. Qed.
Definition takeW r : N*Runs.t := match r with
  | (w,n)::r'=>if eqb w W then (n,r') else (0%N,r)
  | []=>(0%N,r) end.
Lemma takeW_spec r : Runs.denote r =
  W^^N.to_nat(fst(takeW r)) *> Runs.denote(snd(takeW r)).
Proof.
  destruct r as [|[w n] r]; [reflexivity|].
  cbn [takeW]. destruct(eqb_spec w W); subst; reflexivity.
Qed.
Fixpoint parse fuel r : list(bool*N)*Runs.t := match fuel,r with
  | O,_=>([],r) | _,[]=>([],r)
  | S fuel,_=>let '(b,s):=Runs.pop r in let '(n,s):=takeW s in
    let '(xs,s):=parse fuel s in ((eqb b 0,n)::xs,s) end.
Lemma parse_spec fuel r : Runs.denote r =
  words(natcells(fst(parse fuel r))) *> Runs.denote(snd(parse fuel r)).
Proof.
  gen r. induction fuel; intros r; [reflexivity|].
  destruct r as [|[w n] r]; [reflexivity|].
  cbn [parse]. pose proof(Runs.pop_spec ((w,n)::r)) as E.
  destruct(Runs.pop ((w,n)::r)) as [b s]; cbn [fst snd] in E.
  pose proof(takeW_spec s) as E'.
  destruct(takeW s) as [m s']; cbn [fst snd] in E'.
  specialize(IHfuel s'). destruct(parse fuel s') as [xs z]; cbn [fst snd] in *.
  rewrite E,E',IHfuel. destruct b; cbn [eqb natcells map words bit].
  all: rewrite !Str_app_assoc; reflexivity.
Qed.
Fixpoint putcells xs r := match xs with
  | []=>r | (p,n)::xs=>putword (bit p) (Runs.push W n (putcells xs r)) end.
Lemma putcells_spec xs r : Runs.denote(putcells xs r)=
  words(natcells xs) *> Runs.denote r.
Proof.
  induction xs as [|[p n] xs IH]; [reflexivity|].
  cbn [putcells natcells map words]. rewrite putword_spec,Runs.push_spec,IH,!Str_app_assoc.
  reflexivity.
Qed.

Local Opaque Runs.push Runs.pop Runs.remove.
Definition H (b:bool) := if b then h' else h.
Definition start (r:side) := 0inf <* [0] {{C}}> r.
Lemma single b r r' : sideRLs tm (H b) r r' ->
  sideRL tm (C,[0]) ((if b then D else C),[1]) r r'.
Proof.
  destruct b; intros I; inverts I;
    match goal with J:sideRLs _ [] _ _ |- _=>inverts J end; assumption.
Qed.
Lemma emit (b:bool) r :
  0inf <{{if b then D else C}} [1] *> r -->*
  start ((if b then [0;1;0] else W) *> r).
Proof. destruct b; es. Qed.
Lemma returned k r r' : sideRLs tm h r r' ->
  start (W^^k *> r) -->* start (W^^(1+k) *> r').
Proof.
  intros I. pose proof(segRLs_sideRLs_concat (wall k) I) as J.
  follow100 (single false _ _ J 0inf). follow (emit false (W^^k *> r')). finish.
Qed.
Lemma calls t r r' : sideRLs tm (h^^t) r r' ->
  forall k, start (W^^k *> r) -->* start (W^^(k+t) *> r').
Proof.
  gen r r'. induction t; intros r r' I k.
  - inverts I. replace (k+0) with k by lia. constructor.
  - cbn [lpow h app] in I. inverts I.
    match goal with J:sideRL _ _ _ _ _ |- _=>
      follow (returned k _ _ ltac:(econstructor; [exact J|constructor])) end.
    applys_eq (IHt _ _ ltac:(eassumption) (1+k)); flia.
Qed.
Lemma bulk_rule t xs e ys k r : batch t xs=Some(e,ys) ->
  start (W^^N.to_nat k *> words(natcells xs) *> r) -->*
  start (W^^N.to_nat(k+t+e) *> words(natcells ys) *> r).
Proof.
  intros I. pose proof(segRLs_sideRLs_concat
    (batch_spec _ _ _ _ (batch_correct _ _ _ _ I)) (sideRLseq_O tm r)) as J.
  rewrite Str_app_assoc in J.
  pose proof(calls _ _ _ J (N.to_nat k)) as K.
  repeat rewrite <-Str_app_assoc in K. rewrite <-lpow_add in K.
  repeat rewrite Str_app_assoc in K. applys_eq K; flia.
Qed.

(* This bound is only a proposal; batch checks the exact linear guard. *)
Fixpoint limit (xs:list(bool*N)) : N := match xs with
  | []=>0%N
  | (p,n)::xs=>
    let cap:=(2*limit xs+1-bn p)%N in
    match xs with
    | []=>cap
    | (q,_)::_=>N.min cap (2*N.max 1 (2*N.div2 n+bn q)-bn p-1)%N end end.
Definition bulk r := let '(k,s):=takeW r in
  let '(xs,z):=parse 4096 s in let t:=limit xs in
  if (t=?0)%N then None else match batch t xs with
  | Some(e,ys)=>Some(Runs.push W (k+t+e) (putcells ys z))
  | None=>None end.
Lemma bulk_correct r s : bulk r=Some s -> start(Runs.denote r) -->* start(Runs.denote s).
Proof.
  unfold bulk. pose proof(takeW_spec r) as E.
  destruct(takeW r) as [k r0]; cbn [fst snd] in E.
  pose proof(parse_spec 4096 r0) as E'.
  destruct(parse 4096 r0) as [xs z]; cbn [fst snd] in E'.
  destruct(N.eqb (limit xs) 0); try discriminate.
  destruct(batch (limit xs) xs) as [[e ys]|] eqn:I; intros J; [|discriminate].
  injection J as J. subst s.
  rewrite E,E',Runs.push_spec,putcells_spec. apply bulk_rule,I.
Qed.

Inductive outcome := Failed | Returned (b:bool) (r:Runs.t) | Stopped.
Definition outcome_spec (r:side) o := match o with
  | Failed=>True
  | Returned b s=>sideRLs tm (H b) r (Runs.denote s)
  | Stopped=>forall l,halts tm (l <* [0] {{C}}> r) end.
Definition resume (f:bool->Runs.t->Runs.t) o := match o with
  | Returned b s=>Returned b (f b s) | Failed=>Failed | Stopped=>Stopped end.
Lemma resume_correct w v f r o :
  (forall b,segRLs tm (H b) (H b) w (v b)) ->
  (forall b s,Runs.denote(f b s)=v b *> Runs.denote s) ->
  outcome_spec r o -> outcome_spec (w *> r) (resume f o).
Proof.
  intros R F I. destruct o; cbn [outcome_spec resume] in *; [trivial| |].
  - rewrite F. eapply segRLs_sideRLs_concat; eauto.
  - intros l. apply (sideRLs_halt_single tm (C,[0]) (C,[1]) (w *> r)).
    eapply segRLs_sideRLs_halt_concat; [apply (R false)|constructor; exact I].
Qed.
Lemma leaf_correct b w v r s :
  segRLs tm (H b) [] w v -> Runs.remove w r=Some s ->
  outcome_spec (Runs.denote r) (Returned b (putword v s)).
Proof.
  intros R E. cbn [outcome_spec]. rewrite (Runs.remove_spec _ _ _ E),putword_spec.
  exact (segRLs_sideRLs_concat R (sideRLseq_O tm _)).
Qed.
Fixpoint call fuel r : outcome := match fuel with
  | O=>Failed
  | S fuel=>let '(n,s):=takeW r in
    if (n=?0)%N then
      match Runs.remove [1] r with
      | Some s=>Returned false (putword [0] s)
      | None=>match Runs.remove [0;0;0] r with
        | Some s=>Returned true (putword [0;1;1] s)
        | None=>match Runs.remove [0;0;1;0;0] r with
          | Some s=>Returned true (putword [1;0;1;0;0] s)
          | None=>match Runs.remove [0;0;1;1] r with
            | Some _=>Stopped
            | None=>match Runs.remove [0;0;1;0;1] r with
              | Some s=>resume (fun b=>putword (if b then [0;1;1;0;1] else [0;1;0;1;1])) (call fuel s)
              | None=>Failed end end end end end
    else resume (fun _=>Runs.push W n) (call fuel s) end.
Lemma call_correct fuel r : outcome_spec (Runs.denote r) (call fuel r).
Proof.
  gen r. induction fuel; intros r; [exact I|].
  cbn [call]. pose proof(takeW_spec r) as E.
  destruct(takeW r) as [n s]; cbn [fst snd] in E.
  destruct(N.eqb n 0).
  - destruct(Runs.remove [1] r) as [s1|] eqn:E1.
    + eapply leaf_correct; [exact inc|exact E1].
    + destruct(Runs.remove [0;0;0] r) as [s1|] eqn:E1'.
      * eapply leaf_correct; [exact leaf0|exact E1'].
      * destruct(Runs.remove [0;0;1;0;0] r) as [s1|] eqn:E2.
        -- eapply leaf_correct; [exact leaf1|exact E2].
        -- destruct(Runs.remove [0;0;1;1] r) as [s1|] eqn:E3.
           ++ cbn [outcome_spec]. rewrite (Runs.remove_spec _ _ _ E3). intros l; apply stop.
           ++ destruct(Runs.remove [0;0;1;0;1] r) as [s1|] eqn:E4; [|exact I].
              rewrite (Runs.remove_spec _ _ _ E4).
              eapply resume_correct with
                (v:=fun b:bool=>if b then [0;1;1;0;1] else [0;1;0;1;1]).
              ** intros []; [exact carry'|exact carry0].
              ** intros; apply putword_spec.
              ** apply IHfuel.
  - rewrite E. eapply resume_correct with (v:=fun _=>W^^N.to_nat n).
    + intros []; [apply wall'|apply wall].
    + intros; apply Runs.push_spec.
    + apply IHfuel.
Qed.
Definition advance r : Runs.t+unit := match bulk r with
  | Some s=>inl s
  | None=>match call 4096 r with
    | Returned b s=>inl(putword (if b then [0;1;0] else W) s)
    | Stopped=>inr tt | Failed=>inl r end end.
Lemma advance_correct r : match advance r with
  | inl s=>start(Runs.denote r) -->* start(Runs.denote s)
  | inr _=>halts tm (start(Runs.denote r)) end.
Proof.
  unfold advance. destruct(bulk r) as [s|] eqn:E; [eapply bulk_correct; exact E|].
  pose proof(call_correct 4096 r) as I.
  destruct(call 4096 r); cbn [outcome_spec] in I; [constructor| |exact(I 0inf)].
  rewrite putword_spec. follow100 (single _ _ _ I 0inf). apply emit.
Qed.
Definition initial : Runs.t := [(W,2%N)].
Lemma init : c0 -->* start(Runs.denote initial).
Proof. unfold start,initial,Runs.denote,W. esx. Qed.
Definition check fuel := match N_iter_until advance (inl initial) fuel with
  | inl _=>false | inr _=>true end.
Theorem check_spec fuel : check fuel=true -> halts tm c0.
Proof.
  pose proof(@N_iter_until_spec Runs.t unit advance (inl initial) fuel
    (fun r=>c0 -->* start(Runs.denote r)) (fun _=>halts tm c0)) as I.
  assert (S:forall r,c0 -->* start(Runs.denote r) ->
    match advance r with
    | inl s=>c0 -->* start(Runs.denote s) | inr _=>halts tm c0 end).
  { intros r E. pose proof(advance_correct r) as J. destruct(advance r).
    - eapply evstep_trans; eauto.
    - eapply halts_evstep; eauto. }
  specialize(I S init).
  assert (F:forall x:Runs.t+unit,
    (match x with inl r=>c0 -->* start(Runs.denote r) | inr _=>halts tm c0 end) ->
    (match x with inl _=>false | inr _=>true end)=true -> halts tm c0).
  { intros [r|u]; cbn; [discriminate|tauto]. }
  exact (F _ I).
Qed.

Local Transparent Runs.push Runs.pop Runs.remove.
Theorem halt: halts tm c0.
Proof. apply (check_spec 100000%N). native_check_eq. Qed.
End TM91.

