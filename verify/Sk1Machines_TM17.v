(* Sk1 Class1: TM17 nonhalts; TM91, TM94, TM104, TM105 halt.
   Self-contained except for BusyCoq and the Coq standard library. *)
From BusyCoq Require Import Individual62 Helper LongitudinalHalt Eqb FastRev.
Require Import ZifyNat Lia NArith PeanoNat String List.
Import BusyCoq.Eqb.
Open Scope sym_scope.

From BusyCoq Require Import Sk1Machines_Base.

Module TM17.
Import Sk1CounterMixed Sk1Check Sk1Auto.
Import BusyCoq.Eqb.
Open Scope sym_scope.

Definition tm := Eval compute in (TM_from_str "1LB1LE_1RC1LB_1LA0RD_1LC0RB_0LF---_0RD1LA").
Definition glider l := l <* <[0;1;0;0] <{{A}}
  [1;0;1;1;0;1;1;1;1;1;0;1;1;1;1;1;1;0] *> 0inf.
Lemma glider_step l : glider l -[tm]->+ glider (l << 1).
Proof. unfold glider. step1. es. Qed.
Lemma glider_nonhalt l : ~halts tm (glider l).
Proof.
  apply (progress_nonhalt_simple tm side glider l).
  intros l'; exists (l' << 1); apply glider_step.
Qed.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Definition W : list Sym := [1;0;1;1;1;1;1;1;1].
Definition U : list Sym := [1;0;0;1;0;1;0;1;0;1;0].
Definition h : list(DH0*DH0) := [((D,rev [0;1;0;1;0;1;0;1;0]),(A,[1;0;1;1;1;1]))].
Inductive digit := D0 | D1 | D2 | D3 | D4 | D5 | D6 | D7 | D8 | D9 | D10 | D11 | D12 | D13 | D14 | D15 | D16 | D17 | D18 | D19 | D20 | D21.
Definition word p : list Sym := match p with
  | D0=>[1;0;1;1;1;1;1;0;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1]
  | D1=>[1;1;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1]
  | D2=>[1;0;1;1;1;1;1;0;1;1;1;1;1;1;1;1;0;1;1;1;1;1;0;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;1]
  | D3=>[1;1;1;1;1;1;1;1;1;1;0;1;1;1;1;1;0;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;1]
  | D4=>[1;0;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;1]
  | D5=>[1;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;1]
  | D6=>[1;0;1;1;1;1]
  | D7=>[1;1;1;1;1;1;1;1;1]
  | D8=>[1;0;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;1]
  | D9=>[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1]
  | D10=>[1;0;1;1;1;1;1;0;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;1]
  | D11=>[1;1;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;1]
  | D12=>[1;0;1;1;1;1;1;0;1;1;1;1;1;1;1;1;0;1;1;1;1]
  | D13=>[1;1;1;1;1;1;1;1;1;1;0;1;1;1;1]
  | D14=>[1;0;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1]
  | D15=>[1;1;1;1;1;1;1;1;1;1;1;1]
  | D16=>[1;0;1;1;1;1;1;0;1;1;1;1]
  | D17=>[1;1;1;1;1;1]
  | D18=>[1;0;1;1;1;1;1;0;1;1;1;1;1;0;1;1;1;1]
  | D19=>[1;1;1;1;1;1;1;0;1;1;1;1]
  | D20=>[1;0;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1]
  | D21=>[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1] end.
Definition next p := match p with
  | D0=>D1
  | D1=>D2
  | D2=>D3
  | D3=>D4
  | D4=>D5
  | D5=>D0
  | D6=>D7
  | D7=>D8
  | D8=>D9
  | D9=>D10
  | D10=>D11
  | D11=>D12
  | D12=>D13
  | D13=>D14
  | D14=>D15
  | D15=>D16
  | D16=>D17
  | D17=>D6
  | D18=>D19
  | D19=>D20
  | D20=>D21
  | D21=>D18 end.
Definition take p : nat := match p with
  | D0 | D2 | D3 | D4 | D5 | D8 | D10 | D11 | D12 | D13 | D14 | D15 | D16 | D17 | D18 | D20 | D21=>0
  | D1 | D6 | D7 | D9 | D19=>1 end.
Definition give p : nat := match p with
  | D0 | D2 | D4 | D6 | D8 | D10 | D12 | D14 | D16 | D18 | D20=>1
  | D1 | D3 | D5 | D7 | D9 | D11 | D13 | D15 | D17 | D19 | D21=>0 end.
Definition carry p : nat := match p with
  | D0 | D1 | D2 | D3 | D4 | D5 | D6 | D7 | D8 | D9 | D10 | D12 | D13 | D14 | D16 | D18 | D19 | D20=>0
  | D11 | D15 | D17 | D21=>1 end.

Definition period p : nat := match p with
  | D0 | D1 | D2 | D3 | D4 | D5=>6
  | D6 | D7 | D8 | D9 | D10 | D11 | D12 | D13 | D14 | D15 | D16 | D17=>12
  | D18 | D19 | D20 | D21=>4 end.
Definition cycle_used p : nat := match p with
  | D0 | D1 | D2 | D3 | D4 | D5 | D18 | D19 | D20 | D21=>1
  | D6 | D7 | D8 | D9 | D10 | D11 | D12 | D13 | D14 | D15 | D16 | D17=>3 end.
Definition cycle_given p : nat := match p with
  | D0 | D1 | D2 | D3 | D4 | D5=>3
  | D6 | D7 | D8 | D9 | D10 | D11 | D12 | D13 | D14 | D15 | D16 | D17=>6
  | D18 | D19 | D20 | D21=>2 end.
Definition cycle_sent p : nat := match p with
  | D0 | D1 | D2 | D3 | D4 | D5=>0
  | D6 | D7 | D8 | D9 | D10 | D11 | D12 | D13 | D14 | D15 | D16 | D17=>3
  | D18 | D19 | D20 | D21=>1 end.

Definition total := Sk1CounterMixed.total digit next take give carry.
Definition totalN := Sk1CounterMixed.totalN digit next take give carry
  period cycle_used cycle_given cycle_sent.
Definition batch := Sk1CounterMixed.batch digit next take give carry
  period cycle_used cycle_given cycle_sent.
Definition cell_word := Sk1CounterMixed.cell_word digit W word.
Lemma period_positive p : (0<period p)%nat.
Proof. destruct p; cbn [period]; lia. Qed.
Lemma cycle_ok p : total p (period p)=
  Sk1CounterMixed.Eff digit p (cycle_used p) (cycle_given p) (cycle_sent p).
Proof. destruct p; reflexivity. Qed.
Lemma wall n : segRLs tm h h (W^^n) (W^^n).
Proof. esx. Qed.
Lemma one0 p : segRLs tm h (h^^carry p) (word p ++ W^^take p)
  (W^^give p ++ word(next p)).
Proof. destruct p; cbn [word next take give carry]; esx. Qed.
Lemma one p n : segRLs tm h (h^^carry p) (word p ++ W^^(take p+n))
  (W^^give p ++ word(next p) ++ W^^n).
Proof.
  pose proof(segRLs_concat (one0 p) (segRLs_wall'' (n:=carry p) (wall n))) as I.
  rewrite lpow_add. repeat rewrite app_assoc in *; exact I.
Qed.
Definition start (r:side) := 0inf <* rev U {{D}}> r.
Lemma emit r : 0inf <* <[1;0] <{{A}} [1;0;1;1;1;1] *> r -->* start r.
Proof. unfold start,U. esx. Qed.
Lemma calls_spec t r r' : sideRLs tm (h^^t) r r' -> start r -->* start r'.
Proof.
  gen r r'. induction t; intros r r' H; cbn [lpow h app] in H.
  - inverts H. constructor.
  - inverts H.
    match goal with Hret : sideRL _ _ _ _ _ |- _ => follow100 Hret end.
    follow emit. apply IHt; assumption.
Qed.
Lemma batch_step t xs e ys k r : batch t xs=Some(e,ys) ->
  start(W^^N.to_nat k *> cell_word xs *> r) -->*
  start(W^^N.to_nat(k+e) *> cell_word ys *> r).
Proof.
  intros H. apply (calls_spec (N.to_nat t)).
  rewrite N2Nat.inj_add,lpow_add,Str_app_assoc.
  eapply segRLs_sideRLs_concat; [eapply segRLs_wall'',wall|].
  pose proof(segRLs_sideRLs_concat
    (Sk1CounterMixed.batch_spec digit W word next take give carry
      period cycle_used cycle_given cycle_sent period_positive cycle_ok
      tm h wall one t xs e ys H) (sideRLseq_O tm r)) as I.
  rewrite Str_app_assoc in I. exact I.
Qed.
(* The following functions only propose a batch. bulk_stacks checks it. *)
Fixpoint prefix_cap (f:digit->nat) fuel p (n:N) : N := match fuel with
  | O=>0%N
  | S fuel=>if (N.of_nat(f p)<=?n)%N
    then (1+prefix_cap f fuel (next p) (n-N.of_nat(f p)))%N else 0%N end.
Definition capacity p n :=
  (N.of_nat(period p)*(n/N.of_nat(cycle_used p))+
    prefix_cap take (period p) p (n mod N.of_nat(cycle_used p)))%N.
Definition inverse p n :=
  (N.of_nat(period p)*(n/N.of_nat(cycle_sent p))+
    prefix_cap carry (period p) p (n mod N.of_nat(cycle_sent p)))%N.
Definition order := [D2;D4;D0;D3;D5;D1;D10;D20;D8;D11;D12;D14;D18;D21;D9;D13;D15;D16;D19;D7;D6;D17].
Fixpoint propose fuel r cap : N*list(digit*N) := match fuel with
  | O=>(0%N,[])
  | S fuel=>match Sk1Auto.choose digit W word order r with
    | None=>(0%N,[])
    | Some(p,n,s)=>
      let t:=match cap with None=>capacity p n | Some c=>N.min (capacity p n) c end in
      let u:=Sk1CounterMixed.sentN digit (totalN p t) in
      if (u=?0)%N then (t,[(p,n)])
      else let '(v,xs):=propose fuel s (Some u) in
        (N.min t (if Nat.eqb (cycle_sent p) 0 then t else inverse p v),(p,n)::xs)
    end end.
Definition proposal c :=
  if eqb (RM.state c) D then
    let z:=orient R c in
    match RT.remove (fast_rev U) (RM.left z) with
    | Some l=>if zeros l then
      let '(k,r):=Sk1Auto.count_run 32 W (RM.right z) in
      let '(t,xs):=propose 256 r None in
      if (t=?0)%N then None else Some(t,k,xs)
      else None
    | None=>None end else None.
Definition auto_bulk c := match proposal c with
  | Some(t,k,xs)=>bulk_stacks digit word W batch D U t k xs c | None=>None end.
Lemma auto_bulk_spec c c' : auto_bulk c=Some c' -> RM.denote c -->* RM.denote c'.
Proof.
  unfold auto_bulk. destruct(proposal c) as [[[t k] xs]|]; try discriminate.
  eapply bulk_stacks_spec; exact batch_step.
Qed.

Definition scans : list Sk1Counter.scan := [
  Sk1Counter.Scan A L [0;0;1;0;1;0;1;0;1] [1;1;1;1;0;1;1;1;1] [];
  Sk1Counter.Scan B L [0;0;1;0;1;0;1;0;1] [1;1;1;1;1;0;1;1;1] [1;1;0];
  Sk1Counter.Scan A L [0;1;0;0;1;0;1;0;1] [1;0;1;1;1;1;1;1;1] [];
  Sk1Counter.Scan F L [0;1;0;0;1;0;1;0;1] [1;1;1;1;1;0;1;1;1] [0];
  Sk1Counter.Scan B L [0;1;0;1;0;0;1;0;1] [1;1;1;1;1;0;1;1;1] [1;1;0];
  Sk1Counter.Scan F L [0;1;0;1;0;0;1;0;1] [1;1;0;1;1;1;1;1;1] [0];
  Sk1Counter.Scan A L [0;1;0;1;0;1;0;0;1] [1;0;1;1;1;1;1;1;1] [];
  Sk1Counter.Scan B L [0;1;0;1;0;1;0;0;1] [1;1;0;1;1;1;1;1;1] [1;1;0];
  Sk1Counter.Scan A L [0;1;0;1;0;1;0;1;0] [1;1;1;1;1;0;1;1;1] [1;0];
  Sk1Counter.Scan F L [0;1;0;1;0;1;0;1;0] [1;1;0;1;1;1;1;1;1] [0];
  Sk1Counter.Scan B R [0;1;1;1;1;1;1;1;1] [1;0;1;0;1;0;1;0;0] [];
  Sk1Counter.Scan B L [0;1;1;1;1;1;1;1;1] [0;1;1;1;1;1;1;1;1] [1;1;1;0;1;1];
  Sk1Counter.Scan B L [1;0;0;1;0;1;0;1;0] [1;1;1;0;1;1;1;1;1] [1;1;1;0;1;1];
  Sk1Counter.Scan E L [1;0;0;1;0;1;0;1;0] [1;1;1;1;1;0;1;1;1] [];
  Sk1Counter.Scan A L [1;0;1;0;0;1;0;1;0] [1;1;1;1;1;0;1;1;1] [1;0];
  Sk1Counter.Scan E L [1;0;1;0;0;1;0;1;0] [1;1;0;1;1;1;1;1;1] [];
  Sk1Counter.Scan A L [1;0;1;0;1;0;0;1;0] [1;1;0;1;1;1;1;1;1] [1;0];
  Sk1Counter.Scan B L [1;0;1;0;1;0;0;1;0] [1;1;1;0;1;1;1;1;1] [1;1;1;0;1;1];
  Sk1Counter.Scan B L [1;0;1;0;1;0;1;0;0] [0;1;1;1;1;1;1;1;1] [1;1;1;0;1;1];
  Sk1Counter.Scan E L [1;0;1;0;1;0;1;0;0] [1;1;0;1;1;1;1;1;1] [];
  Sk1Counter.Scan D R [1;0;1;1;1;1;1;1;1] [0;1;0;1;0;1;0;1;0] [];
  Sk1Counter.Scan B R [1;1;0;1;1;1;1;1;1] [1;0;0;1;0;1;0;1;0] [0];
  Sk1Counter.Scan D R [1;1;1;0;1;1;1;1;1] [1;0;0;1;0;1;0;1;0] [];
  Sk1Counter.Scan B R [1;1;1;1;0;1;1;1;1] [1;0;1;0;0;1;0;1;0] [0];
  Sk1Counter.Scan D R [1;1;1;1;1;0;1;1;1] [1;0;1;0;0;1;0;1;0] [];
  Sk1Counter.Scan B R [1;1;1;1;1;1;0;1;1] [1;0;1;0;1;0;0;1;0] [0];
  Sk1Counter.Scan D R [1;1;1;1;1;1;1;0;1] [1;0;1;0;1;0;0;1;0] [];
  Sk1Counter.Scan C R [1;1;1;1;1;1;1;1;0] [0;1;0;1;0;1;0;0;1] [];
  Sk1Counter.Scan A L [0;1;0;1;0;1] [1;0;1;1;1;1] [];
  Sk1Counter.Scan B L [0;1;0;1;0;1] [1;1;0;1;1;1] [1;1;0];
  Sk1Counter.Scan F L [0;1;0;1;0;1] [1;1;0;1;1;1] [0];
  Sk1Counter.Scan A L [1;0;1;0;1;0] [1;1;0;1;1;1] [1;0];
  Sk1Counter.Scan B L [1;0;1;0;1;0] [0;1;1;1;1;1] [1;1;1;0;1;1];
  Sk1Counter.Scan E L [1;0;1;0;1;0] [1;1;0;1;1;1] [];
  Sk1Counter.Scan B R [1;1] [1;0] [0];
  Sk1Counter.Scan D R [1;1] [1;0] [];
  Sk1Counter.Scan B L [1] [1] []].
Lemma scans_valid : Forall (Sk1Counter.scan_valid tm) scans.
Proof.
  unfold scans. repeat (apply Forall_cons; [solve [unfold Sk1Counter.scan_valid;
    cbn [Sk1Counter.scan_q Sk1Counter.scan_dir Sk1Counter.scan_in
      Sk1Counter.scan_out Sk1Counter.scan_context rev app]; intros; shift_rule; es]|]).
  constructor.
Qed.

Definition glider_check c :=
  if eqb (RM.state c) A then
    let c:=orient L c in
    match RT.remove <[0;1;0;0] (RM.left c),
      RT.remove [1;0;1;1;0;1;1;1;1;1;0;1;1;1;1;1;1;0] (RM.right c) with
    | Some _,Some r=>zeros r | _,_=>false end
  else false.
Lemma glider_check_spec c : glider_check c=true -> ~halts tm (RM.denote c).
Proof.
  unfold glider_check. destruct(eqb_spec (RM.state c) A); [|discriminate].
  pose proof(orient_direction L c) as Hd. pose proof(orient_state L c) as Hq.
  rewrite <-(orient_spec L c). remember(orient L c) as z.
  destruct z as [l r q d]; cbn [RM.left RM.right RM.state RM.direction] in *; subst.
  destruct(RT.remove <[0;1;0;0] l) as [l0|] eqn:El; [|discriminate].
  destruct(RT.remove [1;0;1;1;0;1;1;1;1;1;0;1;1;1;1;1;1;0] r) as [r0|] eqn:Er; [|discriminate].
  intros E. cbn [RM.denote RM.left RM.right RM.state RM.direction].
  rewrite (RT.remove_spec _ _ _ El),(RT.remove_spec _ _ _ Er),(zeros_spec _ E).
  rewrite e. apply glider_nonhalt.
Qed.
Definition advance c : RM.config+unit :=
  if glider_check c then inr tt else
    match Sk1Auto.advance 1 auto_bulk tm scans c with
    | inl c'=>inl c' | inr _=>inl c end.
Lemma advance_spec c : match advance c with
  | inl c'=>RM.denote c -->* RM.denote c' | inr _=>~halts tm (RM.denote c) end.
Proof.
  unfold advance. destruct(glider_check c) eqn:E; [apply glider_check_spec,E|].
  pose proof(Sk1Auto.advance_spec 1 auto_bulk tm scans scans_valid auto_bulk_spec c) as I.
  destruct(Sk1Auto.advance 1 auto_bulk tm scans c); [exact I|constructor].
Qed.
Definition check fuel := match N_iter_until advance (inl initial) fuel with
  | inl _=>false | inr _=>true end.
Theorem check_spec fuel : check fuel=true -> ~halts tm c0.
Proof.
  pose proof(@N_iter_until_spec RM.config unit advance (inl initial) fuel
    (fun c=>c0 -->* RM.denote c) (fun _=>~halts tm c0)) as I.
  assert (S:forall c,c0 -->* RM.denote c ->
    match advance c with inl c'=>c0 -->* RM.denote c' | inr _=>~halts tm c0 end).
  { intros c E. pose proof(advance_spec c) as J. destruct(advance c).
    - eapply evstep_trans; eauto.
    - eapply multistep_nonhalt; eauto. }
  specialize(I S ltac:(constructor)). unfold check.
  destruct(N_iter_until advance (inl initial) fuel); [discriminate|intros _; exact I].
Qed.
Theorem nonhalt: ~halts tm c0.
Proof. apply (check_spec 300000%N). native_check_eq. Qed.
End TM17.

