(* Sk1-like class 1 (TM96--101, PRs #146--151). The interior rules are
   common to all six; one right-end carry distinguishes the two families.
   A clock batches ordinary carries. At the cut X3, every return triples the head
   parameter up to a translation and debits the gaps in powers of four.
   Arithmetic on the fifteen exceptional residues uses sparse powers of
   three. Only the checked return, not a trace or a large closed numeral,
   is used by the final induction. *)
From BusyCoq Require Import Individual62 Helper ES_v3.
From Coq Require Import Bool List Zpow_facts FSets.FMapPositive String ZArith NArith Lia.
Import ListNotations.
Local Unset Lia Cache. Local Unset Nia Cache.

(* Independent clock for the regular part of the Sk1 M5 word machine.
   false = digit 0, true = digit 2. The suffix is never inspected. *)
Local Open Scope Z_scope.

Module GapClock.
Inductive step : list bool -> list bool -> Prop :=
| hit r : step (false::r) (true::r)
| pass r s : step r s -> step (true::false::r) (true::false::s)
| split r s : step r s -> step (true::true::r) (true::false::false::s).

Fixpoint pads (n:nat) r := match n with O=>r | S k=>true::false::pads k r end.
Definition pad n := pads (Z.to_nat n).
Lemma pad_step n r s : step r s -> step (pad n r) (pad n s).
Proof. unfold pad. induction (Z.to_nat n); simpl; auto using pass. Qed.
Lemma pad_incr n r : 0<=n -> pad (n+1) r = true::false::pad n r.
Proof. intros. unfold pad. replace (Z.to_nat (n+1)) with (S (Z.to_nat n)) by lia. reflexivity. Qed.
Lemma pad_incr_r n r : 0<=n -> pad (n+1) r = pad n (true::false::r).
Proof. intro H. rewrite pad_incr by lia. unfold pad. induction (Z.to_nat n); simpl; congruence. Qed.

Definition cell := (Z*Z)%type. (* phase at the cut, reserve *)
Definition credit p t := Z.shiftr (p+t) 1-Z.shiftr p 1.
Definition spend p t := Z.shiftr (p+t+2) 2-Z.shiftr (p+2) 2.
Definition send p t := Z.shiftr (p+t) 2-Z.shiftr p 2.
Lemma half x : Z.shiftr x 1=x/2.
Proof. rewrite Z.shiftr_div_pow2 by lia; reflexivity. Qed.
Lemma quarter x : Z.shiftr x 2=x/4.
Proof. rewrite Z.shiftr_div_pow2 by lia; reflexivity. Qed.
Definition refund (cs:list cell) t := match cs with []=>0 | (p,_)::_=>credit p t end.
Definition face p r := match p with
  | 0=>false::r | 1=>true::r | 2=>false::true::r | _=>true::true::r end.

Ltac clock_lia :=
  rewrite ?half,?quarter in *;
  let parts a b :=
    lazymatch goal with
    | _ : a=b*(a/b)+a mod b |- _ => fail
    | _ => pose proof (Z.div_mod a b ltac:(discriminate));
           pose proof (Z.mod_pos_bound a b ltac:(reflexivity))
    end in
  repeat multimatch goal with
  | |- context [?a / ?b] => parts a b
  | _ : context [?a / ?b] |- _ => parts a b
  | |- context [?a mod ?b] => parts a b
  | _ : context [?a mod ?b] |- _ => parts a b
  end; lia.

Fixpoint tape (x t:Z) (cs:list cell) r := match cs with
  | [] => pad x r
  | (p,a)::ds => pad (x+credit p t)
      (face ((p+t) mod 4) (tape (a-spend p t) (send p t) ds r))
  end.
Lemma borrow x t cs r : 0 < x+refund cs t ->
  tape x t cs r = true::false::tape (x-1) t cs r.
Proof.
  destruct cs as [|[p a] cs]; simpl; intros; erewrite <- pad_incr by lia;
    f_equal; lia.
Qed.

(* No unbounded iteration is needed to test the guard. Last is the last input
   before T whose pre-state is phase 1. Its reserve is the smallest on that
   residue class: in four ticks one P is spent and at most one refunded. *)
Definition last1 p T := T-1-((p+T-2) mod 4).
Fixpoint safe T (cs:list cell) : Prop := match cs with
  | []=>T=0
  | (p,a)::ds =>
    0<=a /\ (0<=last1 p T -> spend p (last1 p T) < a+refund ds (send p (last1 p T))) /\
    safe (send p T) ds
  end.

(* Arbitrarily enlarge reserves without changing a chosen clock program.
   It is not necessary to preserve the time of the *next* collision. *)
Inductive extends : list cell -> list cell -> Prop :=
| ext_nil : extends [] []
| ext_cons p a b l r : a<=b -> extends l r -> extends ((p,a)::l) ((p,b)::r).
Lemma safe_extends l r (E:extends l r) : forall T, safe T l -> safe T r.
Proof.
  induction E; cbn [safe]; intros; [assumption|].
  assert (R:forall t, refund l t=refund r t) by (inversion E; reflexivity).
  destruct H0 as (A & G & S). repeat split; [lia| |auto].
  rewrite <- R. intros K. specialize (G K). lia.
Qed.
Lemma reserve p a ds T t : 0<=t<T -> (p+t) mod 4=1 ->
  (0<=last1 p T -> spend p (last1 p T) < a+refund ds (send p (last1 p T))) ->
  spend p t < a+refund ds (send p t).
Proof.
  intros R ph G. set (l:=last1 p T).
  assert (L:t<=l /\ (p+l) mod 4=1).
  { unfold l,last1. pose proof (Z.div_mod (p+t) 4 ltac:(lia)).
    pose proof (Z.div_mod (p+T-2) 4 ltac:(lia)).
    pose proof (Z.mod_pos_bound (p+T-2) 4 ltac:(lia)).
    split; [lia|]. symmetry. apply Z.mod_unique with (q:=(p+T-2)/4); lia. }
  fold l in G. specialize (G ltac:(lia)).
  set (k:=(p+l)/4-(p+t)/4).
  assert (K:l=t+4*k /\ 0<=k) by
    (unfold k; pose proof (Z.div_mod (p+l) 4 ltac:(lia));
     pose proof (Z.div_mod (p+t) 4 ltac:(lia)); lia).
  replace (spend p l) with (spend p t+k) in G by (unfold spend; clock_lia).
  replace (send p l) with (send p t+k) in G by (unfold send,k; rewrite !quarter; lia).
  destruct ds as [|[v b] ds]; cbn [refund] in *; unfold credit in *; clock_lia.
Qed.

Lemma one cs : forall x t T r, 0<=t<T -> safe T cs -> 0<=x+refund cs t ->
  step (tape x t cs r) (tape x (t+1) cs r).
Proof.
  induction cs as [|[p a] ds IH]; intros x t T r range G X; [cbn in G; lia|].
  destruct G as [A [G GD]]. cbn [refund] in X. cbn [tape].
  remember ((p+t) mod 4) as i eqn:E.
  assert (i=0 \/ i=1 \/ i=2 \/ i=3) as [-> | [-> | [-> | ->]]] by clock_lia;
    match goal with E : ?v = _ |- _ =>
     let v' := eval vm_compute in ((v+1) mod 4) in
     let cr := eval vm_compute in (v mod 2) in
     let sp := eval vm_compute in ((v+3)/4-(v+2)/4) in
     let se := eval vm_compute in ((v+1)/4) in
     replace ((p+(t+1)) mod 4) with v' by clock_lia;
     replace (credit p (t+1)) with (credit p t + cr) by (unfold credit; clock_lia);
     replace (spend p (t+1)) with (spend p t + sp) by (unfold spend; clock_lia);
     replace (send p (t+1)) with (send p t + se) by (unfold send; clock_lia)
    end; cbn [face]; rewrite ?Z.add_0_r.
  - apply pad_step, hit.
  - replace (x+(credit p t+1)) with ((x+credit p t)+1) by lia.
    rewrite pad_incr_r by lia.
    replace (a-(spend p t+1)) with ((a-spend p t)-1) by lia.
    rewrite (borrow (a-spend p t) (send p t) ds r) at 1 by
      (pose proof (reserve p a ds T t range (eq_sym E) G); lia).
    apply pad_step, split, hit.
  - apply pad_step, hit.
  - replace (x+(credit p t+1)) with ((x+credit p t)+1) by lia. rewrite pad_incr_r by lia.
    apply pad_step, split, IH with (T:=send p T).
    + unfold send; clock_lia.
    + exact GD.
    + (* Reading through a phase-3 cell only requires a nonnegative reserve.
         If phase 1 has already occurred, use its last tested draw. *)
      destruct (Z_lt_ge_dec t 2).
      * destruct ds as [|[v b] ds]; cbn [refund]; unfold spend,send,credit; clock_lia.
      * pose proof (reserve p a ds T (t-2) ltac:(lia) ltac:(clock_lia) G) as H.
        replace (send p (t-2)) with (send p t) in H by (unfold send; clock_lia).
        unfold spend in *; clock_lia.
Qed.

Inductive steps : nat -> list bool -> list bool -> Prop :=
| nilstep r : steps 0 r r
| snoc n r s u : steps n r s -> step s u -> steps (S n) r u.
Lemma advance n cs x r : safe (Z.of_nat n) cs -> 0<=x ->
  steps n (tape x 0 cs r) (tape x (Z.of_nat n) cs r).
Proof.
  intros G X. assert (aux : forall k, (k<=n)%nat ->
      steps k (tape x 0 cs r) (tape x (Z.of_nat k) cs r)).
  { induction k; intro K; [constructor|]. eapply snoc; [apply IHk; lia|].
    rewrite Nat2Z.inj_succ. apply one with (T:=Z.of_nat n); try lia; auto.
    destruct cs as [|[p a] cs]; cbn [refund]; unfold credit; clock_lia. }
  apply aux; lia.
Qed.
End GapClock.

(* Debit n r s: each of n calls first spends one P, then scans. P's
   appearing in front on return are already in the word; no separate
   stream of refunds or intermediate balances is part of the relation. *)
Module SixClock.
Import GapClock.
Local Open Scope nat_scope.
Local Notation P r := (true::false::r).
Definition B r := true::true::false::true::r.
Inductive debit : nat -> list bool -> list bool -> Prop :=
| stop r : debit 0 r r
| take n r s u : step r s -> debit n s u -> debit (S n) (P r) u.
Lemma pads_add n m r : pads n (pads m r)=pads (n+m) r.
Proof. induction n; simpl; congruence. Qed.
Lemma keep n r s : step r s -> step (pads n r) (pads n s).
Proof. induction n; simpl; auto using pass. Qed.
Lemma tick a j r s k u : step r (pads j s) -> debit k (pads (j+a) s) u ->
  debit (S k) (pads (S a) r) u.
Proof.
  intros H G; apply take with (s:=pads a (pads j s)); [apply keep,H|].
  rewrite pads_add,Nat.add_comm; assumption.
Qed.
Lemma seq n r s (H:debit n r s) : forall k u, debit k s u -> debit (n+k) r u.
Proof. induction H; cbn; eauto using take. Qed.
Lemma four h r s : step r s ->
  debit 4 (pads (3+h) (false::P r)) (pads (1+h) (false::s)).
Proof.
  intros H. eapply tick with (j:=0); [apply hit|].
  eapply tick with (j:=1); [apply split,hit|].
  eapply tick with (j:=0); [apply hit|].
  eapply tick with (j:=1); [apply split,H|apply stop].
Qed.
Lemma lift n r s (H:debit n r s) : forall h,
  debit (4*n) (pads (1+2*n+h) (false::r)) (pads (1+h) (false::s)).
Proof.
  induction H; intros h; [apply stop|].
  replace (4*S n) with (4+4*n) by lia.
  replace (1+2*S n+h) with (3+(2*n+h)) by lia.
  eapply seq; [apply four,H|]. replace (1+(2*n+h)) with (1+2*n+h) by lia. apply IHdebit.
Qed.
Lemma lap h r : debit 6 (pads (4+h) (B (P r))) (pads (1+h) (B r)).
Proof.
  unfold B. eapply tick with (j:=1); [apply split,hit|].
  eapply tick with (j:=0); [apply hit|].
  eapply tick with (j:=1); [apply split,split,hit|].
  eapply tick with (j:=0); [apply hit|].
  eapply tick with (j:=1); [apply split,hit|].
  eapply tick with (j:=0); [apply hit|apply stop].
Qed.
Lemma laps q : forall h r, debit (6*q) (pads (1+3*q+h) (B (pads q r))) (pads (1+h) (B r)).
Proof.
  induction q; intros; [apply stop|].
  replace (6*S q) with (6+6*q) by lia. replace (1+3*S q+h) with (4+(3*q+h)) by lia.
  eapply seq; [apply lap|]. replace (1+(3*q+h)) with (1+3*q+h) by lia. apply IHq.
Qed.
Fixpoint chain (k:nat) (bs:list nat) r := match bs with
 | []=>r | b::bs=>false::pads (1+k*4^List.length bs+b) (chain k bs r) end.
Lemma columns bs q : forall h r, let c:=3*q*4^List.length bs in
  debit (2*c) (pads (1+c+h) (chain (3*q) bs (B (pads q r))))
              (pads (1+h) (chain 0 bs (B r))).
Proof.
  induction bs as [|b bs IH]; intros h r; cbn [List.length chain Nat.pow].
  - replace (3*q*1) with (3*q) by lia. replace (2*(3*q)) with (6*q) by lia. apply laps.
  - set (k:=3*q*4^List.length bs) in *.
    replace (3*q*(4*4^List.length bs)) with (4*k) by (unfold k; nia).
    replace (2*(4*k)) with (4*(2*k)) by lia. replace (1+4*k+h) with (1+2*(2*k)+h) by lia.
    apply lift,IH.
Qed.
Lemma prepend n r s u : steps n s u -> step r s -> steps (S n) r u.
Proof. induction 1; eauto using snoc,nilstep. Qed.
Lemma paid n r s (H:debit n r s) : forall x, steps n (pads x r) (pads (n+x) s).
Proof.
  induction H; intros x; [apply nilstep|].
  replace (S n+x) with (n+S x) by lia. eapply prepend; [apply IHdebit|].
  change (step (pads x (pads 1 r)) (pads (1+x) s)).
  rewrite pads_add,Nat.add_comm. apply keep,H.
Qed.
Lemma peel n u v (H:steps n u v) : forall r, u=P r ->
  exists s, v=P s /\ steps n r s.
Proof.
  induction H; intros t E; [subst; eauto using nilstep|].
  destruct (IHsteps _ E) as (s' & -> & G). inversion H0; subst; eauto using snoc.
Qed.
Lemma cancel x : forall n r s, steps n (pads x r) (pads x s) -> steps n r s.
Proof.
  induction x; intros; [assumption|]. apply IHx. destruct (peel _ _ _ H _ eq_refl) as (v & E & G).
  cbn [pads] in E; inversion E; subst; assumption.
Qed.
Lemma extend n r s (H:steps n r s) : forall x, steps n (pads x r) (pads x s).
Proof. induction H; intros; eauto using snoc,nilstep,keep. Qed.
Theorem sweep bs q x r : let c:=3*q*4^List.length bs in
  steps (2*c) (pads x (chain (3*q) bs (B (pads q r))))
              (pads (x+c) (chain 0 bs (B r))).
Proof.
  set (c:=3*q*4^List.length bs). pose proof (paid _ _ _ (columns bs q 0 r) 0) as H.
  change (steps (2*c) (pads (1+c+0) (chain (3*q) bs (B (pads q r))))
                            (pads (2*c+0) (pads (1+0) (chain 0 bs (B r))))) in H.
  rewrite !Nat.add_0_r,pads_add in H. replace (2*c+1) with ((1+c)+c) in H by lia.
  rewrite <- (pads_add (1+c) c) in H. apply cancel in H.
  cbv zeta. rewrite <- pads_add. apply extend,H.
Qed.
End SixClock.

(* The common six raw-word laws, independent of the former macro evaluator. *)
Module M5Clock.
Inductive member := m97 | m100 | m96 | m101.
Definition table (edge:bool) family := if edge then
  TM_from_str "1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB" else
  match family with
  | m96  => TM_from_str "1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD"
  | m97  => TM_from_str "1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD"
  | m100 => TM_from_str "1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC"
  | m101 => TM_from_str "1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB"
  end.
Definition early (edge:bool) family := if edge then true else match family with | m97 | m100 => true | _ => false end.
Definition after edge family := if early edge family then B else A.

Import BusyCoq.ES_v3.
Local Close Scope Z_scope.
Section proof.
Variable edge : bool. Variable f : member.
Local Notation tm := (table edge f).
Notation "c -->+ c'" := (c -[tm]->+ c') (at level 40).
Notation z := [S1;S0].
Notation d := [S1;S1;S1;S0].
Notation p := [S1;S1;S1;S0;S1;S0].
Notation e := [S1;S1;S1;S1;S0].
Notation w4 := [S1;S1;S1;S1;S1;S0].
Notation w6 := [S1;S1;S1;S1;S1;S1;S1;S0].
Inductive tail : bool -> side -> side -> Prop :=
| stop_z r : tail false (z *> r) (d *> r)
| stop_blank : tail false 0inf (e *> 0inf)
| stop_e : tail edge (e *> 0inf) (p *> 0inf)
| stop_de : tail true (d *> e *> 0inf) (p *> z *> e *> 0inf)
| pass_p c r s : tail c r s -> tail c (p *> r) (p *> s)
| pass_dd c r s : tail c r s -> tail c (d *> d *> r) (p *> z *> s).

Definition back (c:bool) (l:side) := if c then l<<S1 else l.
Lemma tail_spec c r s : tail c r s -> forall l,
  l <* z {{after edge f}}> r -->+ back c l <{{D}} s.
Proof.
  induction 1; intro l.
  - destruct edge,f; cbn [after early back]; es' & l r.
  - destruct edge,f; cbn [after early back]; es' & l.
  - eapply multistep_progress with (n:=(if edge then 23 else 14)%nat); destruct edge,f,l; apply multistep_c_spec; vm_compute; repeat rewrite <- const_unfold; reflexivity.
  - destruct edge,f; destruct l; eapply multistep_progress with (n:=47); apply multistep_c_spec; vm_compute; repeat rewrite <- const_unfold; reflexivity.
  - eapply progress_trans with (c':=(l <* w4 <* z {{after edge f}}> r)).
    + destruct edge,f; cbn [after early]; es' & l r.
    + eapply progress_trans; [apply IHtail|].
      destruct edge,c,f; cbn [back]; es' & l s.
  - eapply progress_trans with (c':=(l <* w6 <* z {{after edge f}}> r)).
    + destruct edge,f; cbn [after early]; es' & l r.
    + eapply progress_trans; [apply IHtail|].
      destruct edge,c,f; cbn [back]; es' & l s.
Qed.

Definition first (h:bool) := if h then w4 else d.
Definition era h r := 0inf <{{D}} first h *> r.
Lemma blank_entry : c0 -[tm]->* era true (if early edge f then e *> 0inf else z *> 0inf).
Proof.
  assert (Z0:S0 >> 0inf=0inf) by (symmetry; apply const_unfold).
  apply evstep_c_spec. exists (if early edge f then 49 else 42)%nat.
  destruct edge,f; vm_compute; change Sym with sym; fold (@const sym S0); repeat rewrite Z0; reflexivity.
Qed.
Lemma era_rule h c r s : tail c r s ->
  era h r -->+ era c (if h then z *> s else s).
Proof.
  intro H. unfold era.
  eapply progress_trans with (c':=(0inf <* first h <* z {{after edge f}}> r)).
  - destruct edge,h,f; cbn [first after early]; es' & r.
  - eapply progress_trans; [apply tail_spec,H|].
    destruct edge,h,c,f; cbn [first back]; es' & s.
Qed.

Fixpoint word (ds:list bool) (r:side) := match ds with
  | []=>r | false::s=>z *> word s r | true::s=>d *> word s r end.
Lemma step_rule u v (H:GapClock.step u v) r : tail false (word u r) (word v r).
Proof. induction H; [apply stop_z|apply pass_p|apply pass_dd]; assumption. Qed.
Lemma path n u v (H:GapClock.steps n u v) r :
  era false (word u r) -[tm]->* era false (word v r).
Proof.
  induction H; [apply evstep_refl|].
  eapply evstep_trans; [exact IHsteps|].
  apply progress_evstep,(era_rule false false),step_rule,H0.
Qed.
Lemma positive n u v r (H:GapClock.steps n u v) : (0<n)%nat ->
  era false (word u r) -->+ era false (word v r).
Proof.
  destruct H; [lia|]. intros. eapply evstep_progress_trans; [eapply path; eassumption|].
  apply (era_rule false false),step_rule; assumption.
Qed.
Theorem regular_jump n cs x u r :
  GapClock.safe (Z.of_nat (S n)) cs -> (0<=x)%Z ->
  era false (word (GapClock.tape x 0 cs u) r) -->+
  era false (word (GapClock.tape x (Z.of_nat (S n)) cs u) r).
Proof.
  intros. eapply positive; [apply GapClock.advance; eassumption|lia].
Qed.
Import GapClock SixClock.
Theorem six_jump bs q x u r : (0<q)%nat ->
  era false (word (pads x (chain (3*q) bs (B (pads q u)))) r) -->+
  era false (word (pads (x+3*q*4^List.length bs) (chain 0 bs (B u))) r).
Proof. intros. eapply positive; [apply sweep|]. pose proof (Nat.pow_nonzero 4 (List.length bs) ltac:(lia)); nia. Qed.

(* At a collision scan the token list once. A P run is always nonempty;
   peel returns the remaining token list, or fails if its shape is undecided.
   The same code works on closed integers and on open affine lengths. *)
Section tokens.
Variable A : Type.
Inductive tok := zz | dd | ps (length:A).
Variable val : A -> nat.
Variable one : A.
Variable peelP : A -> option (option A).
Hypothesis unitP : val one=1.
Hypothesis splitP : forall a o, peelP a=Some o ->
  val a = S (match o with None=>0 | Some b=>val b end).
Fixpoint unpack (w:list tok) (r:side) := match w with
 | []=>r | zz::s=>z *> unpack s r | dd::s=>d *> unpack s r
 | ps n::s=>p^^(val n) *> unpack s r end.
Definition rhs w (end3:bool) := unpack w (if end3 then e *> 0inf else 0inf).
Definition prefix (v:list tok) (result:option (bool*list tok*bool)) :=
  match result with Some (c,s,k)=>Some (c,v++s,k) | None=>None end.
Fixpoint literal (pending:bool) (w:list tok) (end3:bool) : option (bool*list tok*bool) :=
  match w with
  | []=>if pending then (if end3 then Some (true,[ps one;zz],true) else None)
        else if end3 then Some (edge,[ps one],false) else Some (false,[],true)
  | zz::s=>if pending then prefix [ps one] (literal false s end3) else Some (false,dd::s,end3)
  | dd::s=>if pending then prefix [ps one;zz] (literal false s end3) else literal true s end3
  | ps a::s=>if pending then
       match peelP a with Some o=>Some (false,ps one::zz::dd::(match o with Some b=>ps b::s | _=>s end),end3)
                         | None=>None end
       else prefix [ps a] (literal false s end3)
  end.
Lemma pass_ps n c r s : tail c r s -> tail c (p^^n *> r) (p^^n *> s).
Proof. induction n; intros; [assumption|apply pass_p, IHn; assumption]. Qed.
Lemma literal_rule w : forall b k c s j, literal b w k=Some (c,s,j) ->
  tail c (if b then d *> rhs w k else rhs w k) (rhs s j).
Proof.
  induction w as [|t w IH]; intros b k c s j; cbn [literal].
  - destruct b,k; cbn; intro H; inversion H; subst; unfold rhs; cbn [unpack];
      rewrite ?unitP; constructor.
  - destruct t as [| |a],b; cbn [prefix].
    + destruct (literal false w k) as [[[c' v] k']|] eqn:L; inversion 1; subst.
      unfold rhs; cbn [unpack List.app]; rewrite unitP.
      apply pass_p,(IH false k _ _ _ L).
    + inversion 1; subst; apply stop_z.
    + destruct (literal false w k) as [[[c' v] k']|] eqn:L; inversion 1; subst.
      unfold rhs; cbn [unpack List.app]; rewrite unitP.
      apply pass_dd,(IH false k _ _ _ L).
    + apply (IH true k).
    + destruct (peelP a) as [[b|]|] eqn:J; inversion 1; subst; unfold rhs; cbn [unpack]; rewrite unitP,(splitP _ _ J);
        apply pass_dd,stop_z.
    + destruct (literal false w k) as [[[c' v] k']|] eqn:L; inversion 1; subst.
      apply pass_ps,(IH false k _ _ _ L).
Qed.
Variable plus : A -> A -> A.
Hypothesis plusP : forall a b, val (plus a b)=val a+val b.
Definition putP n w := match w with ps m::s=>ps (plus n m)::s | _=>ps n::w end.
Definition put t w := match t,w with dd,zz::s=>putP one s | ps n,s=>putP n s | _,_=>t::w end.
Definition normalize := fold_right put [].
Lemma unpack_putP n w r : unpack (putP n w) r=p^^(val n) *> unpack w r.
Proof.
  destruct w as [|[| |m] s]; try reflexivity. cbn [unpack putP]. rewrite plusP.
  symmetry; apply lpow_add'.
Qed.
Lemma unpack_normal w r : unpack (normalize w) r=unpack w r.
Proof.
  assert (P0:forall t s, unpack (put t s) r=unpack (t::s) r).
  { intros [| |a] s; [reflexivity| |apply unpack_putP].
    destruct s as [|[| |b] s]; try reflexivity. change (unpack (putP one s) r=p *> unpack s r).
    now rewrite unpack_putP,unitP. }
  induction w as [|t w IH]; [reflexivity|].
  change (unpack (put t (normalize w)) r=unpack (t::w) r).
  rewrite P0. destruct t; cbn [unpack]; rewrite IH; reflexivity.
Qed.
Theorem literal_jump h w k c s j : literal false w k=Some (c,s,j) ->
  era h (rhs w k) -->+ era c (rhs (normalize (if h then zz::s else s)) j).
Proof.
  intro H. unfold rhs at 2. rewrite unpack_normal.
  pose proof (era_rule h c _ _ (literal_rule w false k c s j H)) as G.
  destruct h; exact G.
Qed.
End tokens.
End proof.
End M5Clock.

(* A proposed cut is untrusted: print both ends of the rule as RLE words,
   normalize, and compare the input. No correctness theorem about finding
   the best cut, the first collision, or the largest repeat is necessary. *)
Module M5Replay.
Import ListNotations M5Clock.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope bool_scope.
Arguments zz {A}. Arguments dd {A}. Arguments ps {A} _.
Local Notation "'let?' x ':=' a 'in' b" := (match a with Some x=>b | None=>None end)
  (at level 200, x pattern, a at level 100, b at level 200, right associativity).
Record Ops A := Op {
  num: Z->A; add:A->A->A; mul:Z->A->A; minus:A->A->option A;
  same:A->A->bool; low:A->Z
}.
Arguments num {A}. Arguments add {A}. Arguments mul {A}. Arguments minus {A}.
Arguments same {A}. Arguments low {A}.
Record Model {A} (o:Ops A) (v:A->Z) := {
  nn:forall a, 0<=v a;
  vn:forall k, 0<=k -> v (num o k)=k;
  va:forall a b, v (add o a b)=v a+v b;
  vmul:forall k a, 0<=k -> v (mul o k a)=k*v a;
  vsub:forall a b c, minus o a b=Some c -> v c=v a-v b;
  veq:forall a b, same o a b=true -> v a=v b
}.
Section Checker.
Context {A:Type} (o:Ops A) (edge:bool).
Local Notation W := (list (tok A)).
Local Notation cells := (list (Z*A)).
Local Notation K := (num o). Local Notation plus := (add o).
Definition norm := normalize A (K 1) plus.
Definition runP a (w:W) := if same o a (K 0) then w else ps a::w.
Definition shift a k := if 0<=?k then Some (plus a (K k)) else minus o a (K (-k)).
Definition peel a := let? b:=minus o a (K 1) in
  Some (if same o b (K 0) then None else Some b).
Fixpoint eqw (w s:W) := match w,s with
  | [],[]=>true | zz::w,zz::s | dd::w,dd::s=>eqw w s
  | ps a::w,ps b::s=>same o a b && eqw w s | _,_=>false end.
Definition face p (w:W) := match p with
  | 0=>zz::w | 1=>dd::w | 2=>zz::dd::w | _=>dd::dd::w end.
Definition refund (cs:cells) t := match cs with
  | []=>0 | (p,_)::_=>GapClock.credit p t end.
Fixpoint guard t (cs:cells) := match cs with
  | []=>t=?0
  | (p,a)::ds=>let l:=GapClock.last1 p t in
    let k:=1+GapClock.spend p l-refund ds (GapClock.send p l) in
    ( (l<?0) || match shift a (-k) with Some _=>true | _=>false end)
    && guard (GapClock.send p t) ds end.
Fixpoint view (x:A) b t (cs:cells) : option W := match cs with
  | []=>let? u:=shift x b in Some (runP u [])
  | (p,a)::ds=>let? u:=shift x (b+GapClock.credit p t) in
    let? w:=view a (-GapClock.spend p t) (GapClock.send p t) ds in
    Some (runP u (face ((p+t) mod 4) w)) end.
Definition advance t x cs rest :=
  if (0<=?t) && guard t cs then
    let? s:=view x 0 t cs in Some (norm (s++rest)) else None.

(* Build both sides of a six-cycle from its right suffix and its reserves
   AFTER the cycle minus one. The input match is the entire word. *)
Fixpoint chainT k (bs:list A) (r:W) := match bs with
  | []=>r | b::ds=>zz::ps (plus (K 1) (plus (mul o (4^(Z.of_nat (List.length ds))) k) b))
      ::chainT k ds r end.
Definition Btok (u:W) := dd::ps (K 1)::dd::u.
Definition six (w:W) x q bs r :=
  let? _:=minus o q (K 1) in let k:=mul o 3 q in
  if eqw w (norm (runP x (chainT k bs (Btok (runP q r))))) then
    let c:=mul o (4^Z.of_nat (List.length bs)) k in
    Some (norm (runP (plus x c) (chainT (K 0) bs (Btok r)))) else None.
Definition state := (bool*W*bool)%type.
Definition scan (h:bool) w e : option state :=
  let? (c,s,j):=literal edge A (K 1) peel false w e in
  Some (c,norm (if h then zz::s else s),j).

(* Choose a time by running the clock at the lower corner. This is only a
   proposal: the clock guard and literal scan certify it. *)
Definition pop (w:W) := match w with ps a::s=>(a,s) | _=>(K 0,w) end.
Definition segment (w:W) := match w with
  | dd::dd::s=>Some (3,s) | zz::dd::s=>Some (2,s)
  | dd::s=>Some (1,s) | zz::s=>Some (0,s) | _=>None end.
Fixpoint columns fuel (w:W) : cells*W := match fuel,segment w with
  | S n,Some (p,s)=>
    let '(a,s):=pop s in if low o a <=? 2 then ([],w) else
    let '(cs,r):=columns n s in ((p,a)::cs,r)
  | _,_ => ([],w) end.
Fixpoint overflow (cs:cells) := match cs with []=>1 | (p,_)::ds=>4*overflow ds-p end.
Fixpoint bound (cs:cells) stride offset cap := match cs with []=>cap | (p,a)::ds=>
  let d:=(1-p) mod 4+1 in let g:=low o a in
  let j:=match ds with []=>g | (h,_)::_=>Z.max 0 (2*g+h mod 2+(p+d-1)/4-1) end in
  bound ds (4*stride) (offset+stride*p) (Z.min cap (stride*(d+4*j)-offset)) end.
Definition clockstep h w e := if h:bool then scan true w e else
  let '(x,s):=pop w in let '(cs,r):=columns (List.length s) s in
  let t:=bound cs 1 0 (overflow cs)-1 in
  if t=?0 then scan false w e else
  let? u:=advance t x cs r in scan false u e.

Fixpoint gaps (w:W) : list A*W := match w with zz::ps a::s=>
  let '(bs,r):=gaps s in (a::bs,r) | _=>([],w) end.
Definition rate (s:list A) := 3*4^Z.of_nat (List.length s).
Fixpoint cap6 (bs:list A) cap := match bs with []=>cap | b::ds=>
  cap6 ds (Z.min cap ((low o b-1)/rate ds)) end.
Fixpoint slacks (bs:list A) q := match bs with []=>Some [] | b::ds=>
  let? a:=minus o b (plus (K 1) (mul o (rate ds) q)) in
  let? rest:=slacks ds q in Some (a::rest) end.
Definition batch w := let '(x,s):=pop w in
  let '(bs,r):=gaps s in match r with dd::ps _::dd::ps a::tail=>
    let tryq q:=let? b:=minus o a q in let? _:=minus o b (K 1) in
      let? ds:=slacks bs q in six w x q ds (runP b tail) in
    match minus o a (K 1) with
    | Some q=>match tryq q with Some u=>Some u | None=>tryq (K (cap6 bs (low o a-1))) end
    | None=>None end
  | _=>None end.
Definition event (s:state) := let '(h,w,e):=s in
  match (if h then None else batch w) with
  | Some u=>Some (false,u,e) | None=>clockstep h w e end.
Fixpoint replay n s := match n with O=>Some s | S k=>
  let? u:=event s in replay k u end.

Section Sound.
Context (v:A->Z) (M:Model o v) (f:member).
Local Notation V := (fun a=>Z.to_nat (v a)).
Local Notation tm := (table edge f).
Local Notation U := (unpack A V).
Definition config (s:state) := let '(h,w,e):=s in era h (rhs A V w e).
Local Ltac ar := repeat match goal with
  | |- context [v (num o ?k)]=> rewrite (vn _ _ M k) by lia
  | |- context [v (add o ?a ?b)]=>rewrite (va _ _ M)
  end; try lia.
Lemma same_word w s : eqw w s=true -> forall r,U w r=U s r.
Proof.
  revert s; induction w as [|[| |a] w IH]; intros [|[| |b] s]; cbn; try discriminate;
    intros H r; try reflexivity; try solve [now rewrite (IH _ H)].
  apply andb_true_iff in H as [H E]. apply (veq _ _ M) in H. now rewrite H,(IH _ E).
Qed.
Lemma shift_ok a k u : shift a k=Some u -> v u=v a+k.
Proof.
  unfold shift. destruct (0<=?k) eqn:H; [inversion 1; subst; apply Z.leb_le in H; ar|].
  intros E. apply (vsub _ _ M) in E. apply Z.leb_gt in H. rewrite E; ar.
Qed.
Lemma flatnorm w r : U (norm w) r=U w r.
Proof.
  apply unpack_normal; [ar|]. intros a b. rewrite (va _ _ M),Z2Nat.inj_add; auto using (nn _ _ M).
Qed.
Lemma scan_ok h w e s : scan h w e=Some s ->
  config (h,w,e) -[tm]->+ config s.
Proof.
  unfold scan. destruct (literal edge A (K 1) peel false w e) as [[[c u] j]|] eqn:L; inversion 1; subst.
  eapply literal_jump with (peelP:=peel); [| | |exact L].
  - ar.
  - unfold peel. intros a b. destruct (minus o a (K 1)) as [d|] eqn:E; [|discriminate].
    apply (vsub _ _ M) in E. rewrite (vn _ _ M 1) in E by lia.
    pose proof (nn _ _ M d). destruct (same o d (K 0)) eqn:J; inversion 1; subst; cbn.
    + apply (veq _ _ M) in J. rewrite (vn _ _ M 0) in J by lia; lia.
    + lia.
  - intros a b. rewrite (va _ _ M),Z2Nat.inj_add; auto using (nn _ _ M).
Qed.
Local Notation pword := [S1;S1;S1;S0;S1;S0].
Lemma runP_ok a w r : U (runP a w) r=pword^^(V a) *> U w r.
Proof.
  unfold runP. destruct (same o a (K 0)) eqn:H; [|reflexivity].
  apply (veq _ _ M) in H; rewrite H,(vn _ _ M 0) by lia; reflexivity.
Qed.
Lemma wpads n ds r : word (GapClock.pads n ds) r=pword^^n *> word ds r.
Proof. induction n; cbn; congruence. Qed.
Definition vals (cs:cells) := List.map (fun c=>(fst c,v(snd c))) cs.
Lemma rf cs t : refund cs t=GapClock.refund (vals cs) t.
Proof. destruct cs as [|[] cs]; reflexivity. Qed.
Lemma guard_ok cs : forall t, guard t cs=true -> GapClock.safe t (vals cs).
Proof.
  induction cs as [|[p a] ds IH]; intros t H; [now apply Z.eqb_eq|].
  cbn [guard] in H; cbn [vals List.map fst snd GapClock.safe].
  apply andb_true_iff in H as [H G]; split; [apply (nn _ _ M)|]. split; [|auto].
  apply orb_true_iff in H as [H|H]; [apply Z.ltb_lt in H; lia|].
  destruct (shift _ _) as [b|] eqn:E; [|discriminate]. apply shift_ok in E.
  pose proof (nn _ _ M b); rewrite <- rf; lia.
Qed.
Lemma face_ok p0 s ds r r' : U s r=word ds r' ->
  U (face p0 s) r=word (GapClock.face p0 ds) r'.
Proof. destruct p0 as [|[[]|[]|]|[]]; cbn; intros ->; reflexivity. Qed.
Lemma view_ok cs : forall x b t w r, view x b t cs=Some w ->
  U w r=word (GapClock.tape (v x+b) t (vals cs) []) r.
Proof.
  induction cs as [|[p a] ds IH]; intros x b t w r; cbn [view vals List.map fst snd GapClock.tape].
  - destruct (shift _ _) as [u|] eqn:E; inversion 1; subst. apply shift_ok in E.
    unfold GapClock.pad; rewrite runP_ok,wpads,E; reflexivity.
  - destruct (shift _ _) as [u|] eqn:E; [|discriminate].
    destruct (view _ _ _ _) as [s|] eqn:J; inversion 1; subst.
    apply shift_ok in E. unfold GapClock.pad. rewrite runP_ok,wpads,E,Z.add_assoc.
    f_equal. apply face_ok. exact (IH _ _ _ _ _ J).
Qed.
Lemma unpack_app u w r : U (u++w) r=U u (U w r).
Proof. induction u as [|[] u IH]; cbn; now rewrite ?IH. Qed.
Lemma pop_ok w x s : pop w=(x,s) -> forall r,U w r=pword^^(V x) *> U s r.
Proof.
  destruct w as [|[| |a] w];cbn [pop];intros [= <- <-] r;try reflexivity;
    rewrite (vn _ _ M 0) by lia;reflexivity.
Qed.
Lemma segment_ok w p s : segment w=Some (p,s) -> forall r,U w r=U (face (p mod 4) s) r.
Proof. destruct w as [|[| |a] [|[| |b] w]];cbn [segment];intros [= <- <-] r;reflexivity. Qed.
Lemma columns_ok n : forall w x r, let '(cs,u):=columns n w in
  pword^^(Z.to_nat x) *> U w r=word (GapClock.tape x 0 (vals cs) []) (U u r).
Proof.
  induction n as [|n IH]; intros w x r; cbn [columns]; [symmetry; apply (wpads _ [] _)|].
  destruct (segment w) as [[p s]|] eqn:E; [|symmetry; apply (wpads _ [] _)].
  destruct (pop s) as [a u] eqn:P. destruct (low o a <=? 2); [symmetry; apply (wpads _ [] _)|].
  specialize (IH u (v a) r). destruct (columns n u) as [ds q].
  cbn [vals List.map fst snd GapClock.tape]. unfold GapClock.credit,GapClock.send,GapClock.spend.
  rewrite !Z.add_0_r,!Z.sub_diag,Z.sub_0_r,Z.add_0_r.
  unfold GapClock.pad at 1. rewrite wpads,(segment_ok _ _ _ E). f_equal.
  apply face_ok. rewrite (pop_ok _ _ _ P). exact IH.
Qed.
Lemma advance_ok w t x u cs rest s e : pop w=(x,u) -> columns (List.length u) u=(cs,rest) ->
  advance t x cs rest=Some s -> config (false,w,e) -[tm]->* config (false,s,e).
Proof.
  intros P C. unfold advance. destruct (_ && _) eqn:G; [|discriminate]. apply andb_true_iff in G as [T G].
  apply Z.leb_le in T. apply guard_ok in G.
  destruct (view x 0 t cs) as [z|] eqn:J; inversion 1; subst.
  unfold config,rhs. rewrite (pop_ok _ _ _ P),flatnorm,unpack_app,(view_ok _ _ _ _ _ _ J),Z.add_0_r.
  pose proof (columns_ok (List.length u) u (v x)) as I.
  rewrite C in I; rewrite I.
  specialize (GapClock.advance (Z.to_nat t) (vals cs) (v x) []) as D.
  rewrite Z2Nat.id in D by lia. eapply path,D; auto using (nn _ _ M).
Qed.
Fixpoint bits (w:W) : list bool := match w with
  | []=>[] | zz::s=>false::bits s | dd::s=>true::bits s
  | ps a::s=>GapClock.pads (V a) (bits s) end.
Lemma unpack_bits w r : U w r=word (bits w) r.
Proof. induction w as [|[| |a] w IH]; cbn [bits unpack word]; now rewrite ?wpads,?IH. Qed.
Lemma bits_run a w : bits (runP a w)=GapClock.pads (V a) (bits w).
Proof.
  unfold runP. destruct (same o a (K 0)) eqn:E; [|reflexivity].
  apply (veq _ _ M) in E; rewrite E,(vn _ _ M 0) by lia; reflexivity.
Qed.
Lemma bits_B w : bits (Btok w)=SixClock.B (bits w).
Proof. cbn [Btok bits]; rewrite (vn _ _ M 1) by lia; reflexivity. Qed.
Lemma plusV a b : V (plus a b)=(V a+V b)%nat.
Proof. cbv beta; rewrite (va _ _ M),Z2Nat.inj_add; auto using (nn _ _ M). Qed.
Lemma scaleV i a : V (mul o (4^Z.of_nat i) a)=(V a * 4^i)%nat.
Proof.
  cbv beta; assert (P:0<=4^Z.of_nat i) by (apply Z.pow_nonneg; lia).
  rewrite (vmul _ _ M) by exact P. rewrite Z2Nat.inj_mul by auto using (nn _ _ M).
  change 4 with (Z.of_nat 4) at 1. rewrite <- Nat2Z.inj_pow,Nat2Z.id; apply Nat.mul_comm.
Qed.
Lemma bits_chain k bs w : bits (chainT k bs w)=SixClock.chain (V k) (List.map V bs) (bits w).
Proof.
  induction bs as [|a bs IH]; cbn [chainT bits List.map SixClock.chain]; [reflexivity|].
  rewrite IH,List.length_map,!plusV,scaleV,(vn _ _ M 1) by lia. f_equal; f_equal; lia.
Qed.
Lemma six_ok w x q bs r s e : six w x q bs r=Some s ->
  config (false,w,e) -[tm]->+ config (false,s,e).
Proof.
  unfold six. destruct (minus _ _ _) as [b|] eqn:H; [|discriminate].
  apply (vsub _ _ M) in H. rewrite (vn _ _ M 1) in H by lia. pose proof (nn _ _ M b).
  destruct (eqw _ _) eqn:E; inversion 1; subst.
  unfold config,rhs. rewrite (same_word _ _ E),!flatnorm,!unpack_bits,!bits_run,!bits_chain,!bits_B,bits_run,plusV,scaleV.
  rewrite (vn _ _ M 0),(vmul _ _ M 3),Z2Nat.inj_mul by auto using (nn _ _ M),Z.le_refl with zarith.
  generalize (six_jump edge f (List.map V bs) (V q) (V x) (bits r)
    (if e then [S1;S1;S1;S1;S0] *> 0inf else 0inf)); rewrite List.length_map; intros J; apply J; lia.
Qed.
Lemma clockstep_ok h w e s : clockstep h w e=Some s ->
   config (h,w,e) -[tm]->+ config s.
Proof.
  destruct h; [apply scan_ok|]. unfold clockstep.
  destruct (pop w) as [x u] eqn:P, (columns _ u) as [cs r] eqn:C.
  destruct (_ =? 0); [apply scan_ok|]. destruct (advance _ _ _ _) eqn:J; [|discriminate].
  intro H; eapply evstep_progress_trans; [eapply advance_ok; eassumption|now apply scan_ok].
Qed.
Lemma batch_ok w u e : batch w=Some u ->
   config (false,w,e) -[tm]->+ config (false,u,e).
Proof.
  unfold batch; destruct (pop w) as [x s], (gaps s) as [bs r].
  repeat match goal with |- context [match ?l with nil=>_ | cons _ _=>_ end] => destruct l as [|[] l]; try discriminate end.
  repeat match goal with
  | |- context [minus o ?a ?b] => destruct (minus o a b) eqn:?; try discriminate
  | |- context [slacks ?l ?q] => destruct (slacks l q) eqn:?; try discriminate
  | |- context [match six ?w ?x ?q ?bs ?r with Some _=>_ | None=>_ end] =>
      destruct (six w x q bs r) eqn:?; try discriminate
  end; intros H; try (inversion H; subst); eapply six_ok; eassumption.
Qed.
Lemma event_ok s u : event s=Some u -> config s -[tm]->+ config u.
Proof.
  destruct s as [[[|] w] e]; [apply clockstep_ok|].
  cbn [event]. destruct (batch w) eqn:G; [inversion 1; subst; eapply batch_ok; exact G|apply clockstep_ok].
Qed.
Lemma replay_ok n : forall s u, replay n s=Some u -> config s -[tm]->* config u.
Proof.
  induction n; cbn; intros s u; [inversion 1; apply evstep_refl|].
  destruct (event s) eqn:J; [|discriminate]. intros H; eapply evstep_trans;
    [apply progress_evstep,event_ok,J|eapply IHn; exact H].
Qed.
Lemma replay_pos n s u : replay (S n) s=Some u -> config s -[tm]->+ config u.
Proof.
  cbn [replay]. destruct (event s) eqn:E; [|discriminate]. intro H.
  eapply progress_evstep_trans; [apply event_ok,E|eapply replay_ok; exact H].
Qed.
End Sound.
End Checker.
End M5Replay.

(* Compute a whole return symbolically: the extra length of every gap
   is an independent arbitrary natural number, not a test value. *)
Module M5Return.
Import ListNotations M5Clock M5Replay.
Local Open Scope N_scope.
Local Open Scope bool_scope.
Definition lin := list N.  (* constant, then coefficients; trim high zeros *)
Definition push a (u:lin) := match u with []=>if a=?0 then [] else [a] | _=>a::u end.
Definition konst k := push (Z.to_N k) [].
Fixpoint plus (u v:lin) := match u,v with
  | [],_=>v | _,[]=>u | a::u,b::v=>push (a+b) (plus u v) end.
Fixpoint times k (u:lin) : lin := match u with []=>[] | a::u=>push (k*a) (times k u) end.
Fixpoint sub (u v:lin) : option lin := match u,v with
  | _,[]=>Some u | [],_=>None | a::u,b::v=>if b<=?a then
    match sub u v with Some c=>Some (push (a-b) c) | _=>None end else None end.
Definition equal (u v:lin) := if list_eq_dec N.eq_dec u v then true else false.
Definition ops := Op lin konst plus (fun k=>times (Z.to_N k)) sub equal
  (fun u=>Z.of_N (hd 0 u)).
Fixpoint dot (ws u:lin) {struct u} := match u,ws with a::u,k::ws=>k*a+dot ws u | _,_=>0 end.
Lemma dot_push k ws a u : dot (k::ws) (push a u)=k*a+dot ws u.
Proof. destruct u; cbn [push]; [destruct (a=?0) eqn:E|]; cbn [dot]; try reflexivity.
  now apply N.eqb_eq in E; subst; rewrite N.mul_0_r. Qed.
Lemma dot_plus u : forall v ws, dot ws (plus u v)=dot ws u+dot ws v.
Proof.
  assert (Z0:forall s,dot [] s=0) by (destruct s; reflexivity).
  induction u as [|a u IH]; intros [|b v] [|k ws]; cbn [plus dot]; rewrite ?Z0; try nia.
  rewrite dot_push,IH; nia.
Qed.
Lemma dot_times u : forall ws k, dot ws (times k u)=k*dot ws u.
Proof.
  assert (Z0:forall s,dot [] s=0) by (destruct s; reflexivity).
  induction u as [|a u IH]; intros [|z ws] k; cbn [times dot]; rewrite ?Z0; try nia. rewrite dot_push,IH; nia.
Qed.
Lemma dot_sub u : forall v c ws, sub u v=Some c -> dot ws u=dot ws v+dot ws c.
Proof.
  induction u as [|a u IH]; intros [|b v] c ws; cbn [sub]; try discriminate;
    try (inversion 1; reflexivity).
  destruct (b<=?a) eqn:E, (sub u v) as [d|] eqn:D; inversion 1; subst.
  destruct ws as [|k ws]; [destruct (push _ _); reflexivity|]. cbn [dot]. rewrite dot_push,(IH _ _ ws D).
  apply N.leb_le in E; nia.
Qed.
Definition value (ws u:lin) := Z.of_N (dot (1::ws) u).
Lemma model ws : Model ops (value ws).
Proof.
  constructor; cbn [ops num add mul minus same]; unfold value,konst.
  - intros; lia.
  - intros k P; rewrite dot_push,N.mul_1_l,N.add_0_r,Z2N.id by lia; reflexivity.
  - intros; rewrite dot_plus; lia.
  - intros; rewrite dot_times; lia.
  - intros a b c H; pose proof (dot_sub _ _ _ (1::ws) H); lia.
  - unfold equal. intros a b; destruct (list_eq_dec _ a b); congruence.
Qed.
Local Open Scope Z_scope.
Local Notation K := konst.
Definition var (i:nat) : lin := List.repeat 0%N (S i) ++ [1%N].
Definition digits {A:Type} (one x:A) (gs:list A) : list (tok A) := match gs with
  | a::b::ds=>[ps x;dd;ps one;dd;ps one;zz;dd;ps a;dd;ps b] ++
      flat_map (fun c=>[zz;ps c]) ds ++ [zz] | _=>[] end.
Definition section x (g:list lin) : state (A:=lin) := (false,digits (K 1) x (rev g),true).
Definition base m := 4^Z.of_nat m.
Definition gaps_of {A} m (g:nat->A) := List.map g (seq 0 m).
Definition first m := plus (K (45*base m+10)) (var 0).
Definition source m := section (first m)
  (gaps_of m (fun i=>plus (K (15*base i+3)) (var (S i)))).
Definition target m := section (plus (times 3 (first m)) (K (24537*base m+3451166)))
  (gaps_of m (fun i=>plus (K 3) (var (S i)))).
Definition budget m := if Nat.eqb m 5 then 126%nat else 136%nat.
Definition check edge m := match replay ops edge (S (budget m)) (source m) with
  | Some (false,w,true)=>let '(_,u,_):=target m in eqw ops w u | _=>false end.
Lemma checked edge : forallb (check edge) (seq 5 38)=true.
Proof. destruct edge; vm_compute; reflexivity. Qed.
Theorem one_return edge f m ws : (5<=m<=42)%nat ->
  config (value ws) (source m) -[table edge f]->+ config (value ws) (target m).
Proof.
  intros B. pose proof (checked edge) as C. rewrite forallb_forall in C.
  specialize (C m ltac:(apply in_seq; lia)). unfold check in C.
  destruct (replay _ _ _ _) as [[[[|] w] [|]]|] eqn:J; try discriminate.
  pose proof (replay_pos ops edge _ (model ws) f (budget m) (source m) _ J) as P.
  unfold config,rhs in P |- *. cbn [target section] in C |- *.
  now rewrite (same_word ops _ (model ws) _ _ C) in P.
Qed.
(* State the result directly on integer gaps, independent of the checker
   representation. This is the interface used to iterate a large return. *)
Definition on_tok {A B} (v:A->B) (c:tok A) : tok B :=
  match c with zz=>zz | dd=>dd | ps a=>ps (v a) end.
Lemma mapped {A} v (w:list (tok A)) r :
  unpack A (fun a=>Z.to_nat (v a)) w r=unpack Z Z.to_nat (List.map (on_tok v) w) r.
Proof. induction w as [|[] w IH]; cbn [unpack List.map on_tok]; now rewrite ?IH. Qed.
Lemma map_digits {A B} (v:A->B) u x gs :
  List.map (on_tok v) (digits u x gs)=digits (v u) (v x) (List.map v gs).
Proof.
  destruct gs as [|a [|b ds]]; [reflexivity|reflexivity|].
  cbn [digits List.map List.app on_tok]; do 10 f_equal.
  induction ds; cbn [List.map flat_map List.app on_tok]; congruence.
Qed.
Definition frame m (x:Z) g := era false (rhs Z Z.to_nat (digits 1 x (rev (gaps_of m g))) true).
Lemma section_ok ws m x g : config (value ws) (section x (gaps_of m g)) =
  frame m (value ws x) (fun i=>value ws (g i)).
Proof.
  unfold section,config,frame,rhs,gaps_of. rewrite mapped,map_digits,map_rev,map_map.
  change (value ws (K 1)) with (value ws (num ops 1)); rewrite (vn _ _ (model ws)) by lia; reflexivity.
Qed.
Lemma dot_nth i : forall ws, dot ws (List.repeat 0%N i ++ [1%N])=nth i ws 0%N.
Proof.
  induction i; intros [|b ws]; cbn [List.repeat List.app nth dot]; try reflexivity.
  - now rewrite N.mul_1_r,N.add_0_r.
  - rewrite N.mul_0_r, IHi; reflexivity.
Qed.
Lemma value_var ws i : value ws (var i)=Z.of_N (nth i ws 0%N).
Proof. unfold value,var. rewrite dot_nth. reflexivity. Qed.
Definition width_step i := 15*base i.
Definition floorX m := 45*base m+10.
Definition bias m := 24537*base m+3451166.
Lemma base_pos m : 0<base m.
Proof. unfold base; apply Z.pow_pos_nonneg; lia. Qed.
Lemma gaps_ext {A} m (g h:nat->A) : (forall i, (i<m)%nat -> g i=h i) -> gaps_of m g=gaps_of m h.
Proof. intros E; apply map_ext_in; intros i I; apply in_seq in I; apply E; lia. Qed.
Lemma frame_ext m x y g h : x=y -> (forall i, (i<m)%nat -> g i=h i) -> frame m x g=frame m y h.
Proof. intros -> E; unfold frame; now rewrite (gaps_ext _ _ _ E). Qed.
Lemma read_gap m g i : (i<m)%nat -> nth i (gaps_of m g) 0%N=g i.
Proof.
  intro I. unfold gaps_of; rewrite (nth_indep _ _ (g 0%nat)) by (rewrite length_map,length_seq; lia).
  rewrite map_nth,seq_nth by lia; reflexivity.
Qed.
Theorem x3 edge f m x g : (5<=m<=42)%nat -> floorX m<=x ->
  (forall i, (i<m)%nat -> width_step i+3<=g i) ->
  frame m x g -[table edge f]->+ frame m (3*x+bias m) (fun i=>g i-width_step i).
Proof.
  intros B X G. set (ys:=gaps_of m (fun i=>Z.to_N (g i-(width_step i+3)))).
  set (ws:=Z.to_N (x-floorX m)::ys).
  pose proof (one_return edge f m ws B) as J. unfold source,target in J.
  rewrite !section_ok in J.
  assert (U:value ws (first m)=x).
  { unfold first,floorX in *. pose proof (base_pos m).
    change (value ws (add ops (num ops (45*base m+10)) (var 0))=x).
    rewrite (va _ _ (model ws)),(vn _ _ (model ws)),value_var by lia. unfold ws; cbn [nth]. lia. }
  assert (V:forall i, (i<m)%nat -> value ws (var (S i))=g i-(width_step i+3)).
  { intros i I; rewrite value_var. unfold ws; cbn [nth]; unfold ys; rewrite read_gap by lia.
    apply Z2N.id; specialize (G i I); lia. }
  match type of J with ?s -[_]->+ ?t => replace (frame m x g) with s;
    [replace (frame m (3*x+bias m) _) with t |] end; [exact J| |].
  - apply frame_ext.
    + change (value ws (add ops (mul ops 3 (first m)) (num ops (bias m)))=3*x+bias m).
      rewrite (va _ _ (model ws)),(vmul _ _ (model ws)),U,(vn _ _ (model ws)); unfold bias; pose proof (base_pos m); lia.
    + intros i I; change (value ws (add ops (num ops 3) (var (S i)))=g i-width_step i).
      rewrite (va _ _ (model ws)),(vn _ _ (model ws)),V by lia; lia.
  - apply frame_ext; [exact U|]. intros i I.
    change (value ws (add ops (num ops (width_step i+3)) (var (S i)))=g i).
    rewrite (va _ _ (model ws)),(vn _ _ (model ws)),V; unfold width_step; pose proof (base_pos i); lia.
Qed.
Definition half m := 24537*(base m/2)+1725583.
Lemma half_ok m : (0<m)%nat -> bias m=2*half m.
Proof.
  destruct m as [|m]; [lia|]. intros _. unfold bias,half,base.
  rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
  generalize (4^Z.of_nat m); intros k; lia.
Qed.
Definition nextX m q x := 3^q*(x+half m)-half m.
Definition remaining q g i := g i-q*width_step i.
Definition reach edge f n c d := match n with O=>c -[table edge f]->* d | S _=>c -[table edge f]->+ d end.
Lemma reach_star edge f n c d : reach edge f n c d -> c -[table edge f]->* d.
Proof. destruct n; auto using progress_evstep. Qed.
Lemma many edge f m : forall n x g, (5<=m<=42)%nat -> floorX m<=x ->
  (forall i, (i<m)%nat -> Z.of_nat n*width_step i+3<=g i) ->
  reach edge f n (frame m x g) (frame m (nextX m (Z.of_nat n) x) (remaining (Z.of_nat n) g)).
Proof.
  induction n as [|n IH]; intros x g B X G.
  - cbn [reach Z.of_nat]. replace (frame m (nextX m 0 x) (remaining 0 g)) with (frame m x g).
    + apply evstep_refl.
    + apply frame_ext; unfold nextX,remaining; intros; ring_simplify; reflexivity.
  - rewrite Nat2Z.inj_succ in *. pose proof (half_ok m ltac:(lia)) as H.
    assert (P:forall i, 0<width_step i) by (intro i; unfold width_step; pose proof (base_pos i); lia).
    cbn [reach]. eapply progress_evstep_trans; [apply x3; [exact B|exact X|intros i I; specialize (G i I); specialize (P i); nia]|].
    specialize (IH (3*x+bias m) (fun i=>g i-width_step i) B).
    assert (X':floorX m<=3*x+bias m) by (unfold floorX,bias in *; pose proof (base_pos m); lia).
    specialize (IH X' ltac:(intros i I; specialize (G i I); nia)).
    apply reach_star in IH. match type of IH with _ -[_]->* ?t =>
      replace (frame m (nextX m (Z.succ (Z.of_nat n)) x) (remaining (Z.succ (Z.of_nat n)) g)) with t; [exact IH|] end.
    apply frame_ext; unfold nextX,remaining; [rewrite Z.pow_succ_r,H by lia; ring|intros; ring].
Qed.
Theorem batch_x3 edge f m q x g : (5<=m<=42)%nat -> 0<q -> floorX m<=x ->
  (forall i, (i<m)%nat -> q*width_step i+3<=g i) ->
  frame m x g -[table edge f]->+ frame m (nextX m q x) (remaining q g).
Proof.
  intros B Q X G. pose proof (many edge f m (Z.to_nat q) x g B X) as J.
  rewrite Z2Nat.id in J by lia. specialize (J G).
  destruct (Z.to_nat q) eqn:E; [lia|exact J].
Qed.
End M5Return.

(* Modular arithmetic for sparse tower lengths. Periods and reduced moduli
   are proposals; check them with the standard library's binary powmod.
   No factorization or Euler-phi theorem is on the trusted path. *)
Module M5Window.
(* The largest reserved modulus is 45*2^190; its divisors can all
   use the same sixteen-entry windows. The table is generated once. *)
Definition width := 192.
Definition modulus := 2^width*45.
Lemma ml : 1<modulus. Proof. reflexivity. Qed.
Definition reduce x := Z.land x (Z.ones width)+Z.shiftl (Z.shiftr x width mod 45) width.
Lemma reduce_ok x : reduce x=x mod modulus.
Proof. unfold reduce,modulus;rewrite Z.land_ones,Z.shiftl_mul_pow2,Z.shiftr_div_pow2 by (unfold width;lia).
  assert (P:2^width<>0) by (unfold width;discriminate).
  rewrite (Z.rem_mul_r x (2^width) 45 P ltac:(lia));ring. Qed.
Definition row a := map (fun i=>Zpow_mod a (Z.of_nat i) modulus) (seq 0 16).
Fixpoint windows n a := match n with O=>[]|S k=>row a::windows k (Zpow_mod a 16 modulus) end.
Definition table := windows 84 3.
Fixpoint evaluate rs e := if e=?0 then Some 1 else match rs with
  | []=>None | a::tl=>match nth_error a (Z.to_nat (Z.land e 15)),evaluate tl (Z.shiftr e 4) with
    | Some x,Some y=>Some (if x=?1 then y else reduce (x*y)) | _,_=>None end end.
Lemma rid a e : nth_error (row a) (Z.to_nat (Z.land e 15)) = Some (a^(e mod 16) mod modulus).
Proof.
  change 15 with (Z.ones 4). rewrite Z.land_ones by lia. change (2^4) with 16.
  unfold row;rewrite nth_error_map,nth_error_seq. pose proof (Z.mod_pos_bound e 16 ltac:(lia)).
  destruct (Nat.ltb_spec (Z.to_nat (e mod 16)) 16);[|lia]. cbn [option_map Nat.add].
  rewrite Z2Nat.id,Zpow_mod_correct by (pose proof ml;lia). reflexivity.
Qed.
Lemma show_skip x y : 1<modulus ->
  (if x=?1 then y mod modulus else reduce (x*(y mod modulus))) = reduce (x*(y mod modulus)).
Proof.
  intros M;destruct (Z.eqb_spec x 1);[subst|reflexivity].
  rewrite Z.mul_1_l,reduce_ok,Z.mod_mod by lia; reflexivity.
Qed.
Lemma eval_ok n a e r : 0<=e -> evaluate (windows n a) e=Some r -> r=a^e mod modulus.
Proof.
  pose proof ml as M;revert a e r;induction n as [|n IH];intros a e r E.
  all: cbn [windows evaluate];destruct (Z.eqb_spec e 0) as [->|J];try (intros [= <-];rewrite Z.pow_0_r,Z.mod_small by lia;reflexivity).
  rewrite rid,Z.shiftr_div_pow2 by lia;change (2^4) with 16.
    destruct (evaluate _ (e/16)) as [y|] eqn:T;[|discriminate]. intros [= <-].
    rewrite (IH (Zpow_mod a 16 modulus) (e/16) y ltac:(apply Z.div_pos;lia) T), Zpow_mod_correct by lia.
    rewrite <-Zpower_mod by lia.
    rewrite show_skip by exact M.
    rewrite reduce_ok,<-Z.mul_mod by lia.
    assert (D:0<=e/16) by (apply Z.div_pos;lia). pose proof (Z.mod_pos_bound e 16 ltac:(lia)) as R.
    rewrite <-(Z.pow_mul_r a 16 (e/16)),<-(Z.pow_add_r a (e mod 16) (16*(e/16))) by lia.
    f_equal;f_equal;pose proof (Z.div_mod e 16 ltac:(lia));lia.
Qed.
Definition power e m := if (0<=?e)&&(0<?m)&&(modulus mod m=?0) then
    match evaluate table e with Some r=>r mod m | None=>Zpow_mod 3 e m end else Zpow_mod 3 e m.
Lemma power_ok e m : m<>0 -> power e m=3^e mod m.
Proof.
  intro M;unfold power. destruct (_ && _)%bool eqn:B;[|apply Zpow_mod_correct,M].
  apply Bool.andb_true_iff in B as [B D];apply Bool.andb_true_iff in B as [H K].
  apply Z.leb_le in H;apply Z.eqb_eq in D;apply Z.mod_divide in D as [v D];[|exact M].
  destruct (evaluate table e) as [r|] eqn:T;[|apply Zpow_mod_correct,M].
  rewrite (eval_ok 84 3 _ _ H T). generalize (3^e);intros x.
  rewrite (Z.div_mod x modulus ltac:(pose proof ml;lia)) at 2.
  replace (modulus*(x/modulus)+x mod modulus) with (x mod modulus+((x/modulus)*v)*m) by (rewrite D; ring).
  rewrite Z.mod_add by assumption;reflexivity.
Qed.
End M5Window.

Module M5Powers.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation "'let?' x ':=' a 'in' b" := (match a with Some x=>b | None=>None end)
  (at level 200, x pattern, a at level 100, b at level 200, right associativity).
Definition power := M5Window.power.
Lemma shift s t j m : 0<=s -> 0<=t -> 0<=j -> 0<m ->
  3^s mod m=3^t mod m -> 3^(s+j) mod m=3^(t+j) mod m.
Proof.
  intros. rewrite !Z.pow_add_r by lia.
  rewrite (Z.mul_mod (3^s)),(Z.mul_mod (3^t)) by lia. now rewrite H3.
Qed.
Lemma periodic s p e m : 0<=s<=e -> 0<p -> 0<m ->
  power (s+p) m=power s m -> 3^e mod m=3^(s+(e-s) mod p) mod m.
Proof.
  intros B P M C. unfold power in C; rewrite !M5Window.power_ok in C by lia.
  set (r:=(e-s) mod p). assert (R:0<=r<p) by (apply Z.mod_pos_bound; lia).
  assert (J:forall n, 3^(s+r+p*Z.of_nat n) mod m=3^(s+r) mod m).
  { induction n; [now rewrite Z.mul_0_r,Z.add_0_r|].
    rewrite Nat2Z.inj_succ. rewrite <- IHn.
    replace (s+r+p*Z.succ (Z.of_nat n)) with ((s+p)+(r+p*Z.of_nat n)) by ring.
    replace (s+r+p*Z.of_nat n) with (s+(r+p*Z.of_nat n)) by ring.
    apply shift; try nia; assumption. }
  specialize (J (Z.to_nat ((e-s)/p))).
  rewrite Z2Nat.id in J by (apply Z.div_pos; lia).
  pose proof (Z.div_mod (e-s) p ltac:(lia)) as D; fold r in D.
  now replace (s+r+p*((e-s)/p)) with e in J by lia.
Qed.
(* cut s = min(exponent,s); rem p = exponent mod p, whenever supplied. *)
Definition powres (cut rem:Z->option Z) m s p :=
  if (0<?m) && (0<=?s) && (0<?p) then
  let? b:=cut s in if b<?s then Some (power b m) else
  if power (s+p) m =? power s m then
    let? r:=rem p in Some (power (s+(r-s) mod p) m) else None else None.
Lemma powres_ok e cut rem m s p u :
  (forall k b, 0<=k -> cut k=Some b -> b=Z.min e k) ->
  (forall k r, 0<k -> rem k=Some r -> r=e mod k) ->
  powres cut rem m s p=Some u -> u=3^e mod m.
Proof.
  intros C R. unfold powres. destruct (_ && _) eqn:E; [|discriminate].
  repeat rewrite andb_true_iff in E; destruct E as [[M S] P].
  apply Z.ltb_lt in M,P. apply Z.leb_le in S.
  destruct (cut s) as [b|] eqn:J; [|discriminate]. specialize (C _ _ S J).
  destruct (b<?s) eqn:B; [inversion 1; subst; apply Z.ltb_lt in B; rewrite Z.min_l in * by lia;
    apply M5Window.power_ok; lia|]. apply Z.ltb_ge in B.
  destruct (_ =? _) eqn:H; [|discriminate]. apply Z.eqb_eq in H.
  destruct (rem p) as [r|] eqn:L; inversion 1; subst. rewrite (R _ _ P L).
  unfold power at 1. rewrite M5Window.power_ok by lia.
  replace ((e mod p-s) mod p) with ((e-s) mod p) by (rewrite Zminus_mod_idemp_l; reflexivity).
  symmetry; apply periodic; try lia; assumption.
Qed.
(* A sparse numerator may have shared factors with the modulus. In that
   case request only m/gcd(c,m) from a term's oracle, not the full m. *)
Definition terms := list (N*Z).
Fixpoint sum (a:N->Z) (ts:terms) := match ts with
  | []=>0 | (i,c)::us=>c*a i+sum a us end.
Fixpoint numres (rem:N->Z->option Z) (ts:terms) m := match ts with
 | []=>Some 0 | (i,c)::us=>
   let d:=m/Z.gcd c m in
   let? r:=(if d=?1 then Some 0 else rem i d) in
   let? b:=numres rem us m in Some ((c*r+b) mod m) end.
Lemma reduce_coeff c m x : 0<m -> let d:=m/Z.gcd c m in
  0<d /\ (c*(x mod d)) mod m=(c*x) mod m.
Proof.
  intros M d. set (g:=Z.gcd c m) in *.
  destruct (Z.gcd_divide_l c m) as [k K], (Z.gcd_divide_r c m) as [l L]; fold g in K,L.
  assert (G:0<g) by (unfold g; pose proof (Z.gcd_nonneg c m); pose proof (Z.gcd_eq_0_r c m); lia).
  assert (D:d=l) by (unfold d; rewrite L,Z.div_mul by lia; reflexivity).
  assert (P:0<d) by nia. split; [exact P|].
  pose proof (Z.div_mod x d ltac:(lia)).
  replace (c*x) with (c*(x mod d)+(k*(x/d))*m) by (clearbody g d; subst; nia).
  rewrite Z.mod_add by lia; reflexivity.
Qed.
Lemma numres_ok a rem ts m u : 0<m ->
  (forall i d r, 0<d -> rem i d=Some r -> r=a i mod d) ->
  numres rem ts m=Some u -> u=sum a ts mod m.
Proof.
  intros M R; revert u. induction ts as [|[i c] ts IH]; cbn [numres sum].
  - inversion 1; symmetry; apply Z.mod_0_l; lia.
  - set (d:=m/Z.gcd c m); destruct (reduce_coeff c m (a i) M) as [P J]; fold d in P,J.
    assert (H:forall r, (if d=?1 then Some 0 else rem i d)=Some r -> r=a i mod d).
    { destruct (d=?1) eqn:E; [apply Z.eqb_eq in E; rewrite E,Z.mod_1_r; congruence|eauto]. }
    destruct (if d=?1 then Some 0 else rem i d) as [r|] eqn:E; [|discriminate].
    specialize (H _ eq_refl). destruct (numres rem ts m) eqn:B; [|discriminate].
    intros u L; inversion L; subst. rewrite (IH _ eq_refl),Z.add_mod_idemp_r by lia.
    rewrite (Z.add_mod (c*(a i mod d))),(Z.add_mod (c*a i)) by lia; now rewrite J.
Qed.
Definition fraction d k ts (a:N->Z) := (k+sum a ts)/d.
Definition fracres rem d k ts m :=
  if (0<?d) && (0<?m) then let? b:=numres rem ts (d*m) in
     Some (((k+b) mod (d*m))/d) else None.
Lemma fracres_ok a rem d k ts m u :
  (forall i v r, 0<v -> rem i v=Some r -> r=a i mod v) ->
  fracres rem d k ts m=Some u -> u=fraction d k ts a mod m.
Proof.
  intros R. unfold fracres,fraction. destruct (_ && _) eqn:E; [|discriminate].
  apply andb_true_iff in E as [D M]; apply Z.ltb_lt in D,M.
  destruct (numres _ _ _) as [b|] eqn:J; inversion 1; subst.
  rewrite (numres_ok a rem ts (d*m) b ltac:(nia) R J),Z.add_mod_idemp_r by nia.
  rewrite Z.rem_mul_r by lia. rewrite (Z.mul_comm d),Z.div_add,Z.mod_div by lia; lia.
Qed.
(* Each atom is 3 raised to the value of a sparse quotient of earlier
   atoms (or to a literal). The fuel bounds recursion, not the exponent.
   'cut' is the only comparison query made by this residue algorithm. *)
Definition den := 45*2^64.
Lemma dpos : 0<den. Proof. reflexivity. Qed.
Local Opaque den.
Inductive exponent := Lit (e:Z) | Frac (ts:terms).
Definition exponent_value a e := match e with Lit k=>k | Frac ts=>fraction den 0 ts a end.
Fixpoint split3 n m s := match n with O=>(s,m) | S n=>
  if m mod 3=?0 then split3 n (m/3) (s+1) else (s,m) end.
Definition propose m := let '(s,t):=split3 (Z.to_nat (Z.log2 m+1)) m 0 in
  let u:=if Z.even t then t/2 else t in (s,if t mod 5=?0 then u/5*4 else u).
(* Compare a signed sparse numerator without expanding tower-sized powers.
   dist i j gives a lower bound on the exponent difference, and says
   whether the bound is exact. A wrong guess at a large enough cutoff can
   at worst give None. Sorting is by decreasing exponent. *)
Fixpoint mass (ts:terms) := match ts with []=>0 | (_,b)::us=>Z.abs b+mass us end.
Fixpoint ranked (e:N->Z) i (ts:terms) : Prop := match ts with []=>True
  | (j,_)::us=>e j<=e i /\ ranked e j us end.
(* Most comparisons are separated by many bits. Do not build a large
   power of three just to find out that it is bigger than the tail. *)
Definition dominates b a d :=
  if b<?a then true else if Z.log2 b <? Z.log2 a+d then true
  else b <? a*3^d.
Lemma dominates_ok b a d : 0<a -> 0<=d -> dominates b a d=true -> b<a*3^d.
Proof.
  intros A D; unfold dominates.
  destruct (Z.ltb_spec b a); [pose proof (Z.pow_pos_nonneg 3 d ltac:(lia) D); nia|].
  destruct (Z.ltb_spec (Z.log2 b) (Z.log2 a+d)); [|apply Z.ltb_lt].
  pose proof (Z.log2_spec b ltac:(lia)) as [B U].
  pose proof (Z.log2_spec a A) as [L T].
  pose proof (Z.pow_le_mono_r 2 (Z.succ (Z.log2 b)) (Z.log2 a+d) ltac:(lia) ltac:(lia)) as M.
  rewrite Z.pow_add_r in M by (pose proof (Z.log2_nonneg a); lia).
  pose proof (Z.pow_le_mono_l 2 3 d ltac:(lia)) as P.
  intros _. eapply Z.lt_le_trans; [exact U|]. eapply Z.le_trans; [exact M|].
  apply Z.mul_le_mono_nonneg; try assumption; apply Z.pow_nonneg; lia.
Qed.
Fixpoint orient (dist:N->N->Z*bool) i c budget (ts:terms) :=
  match ts with []=>Some (Z.sgn c) | (j,b)::us=>
  let keep c:=orient dist j c (budget-Z.abs b) us in
  if c=?0 then keep b else let '(d,exact):=dist i j in
  if dominates budget (Z.abs c) d then Some (Z.sgn c)
  else if exact then keep (c*3^d+b) else None end.
Section Ordering.
Variable e:N->Z. Hypothesis E:forall i, 0<=e i.
Local Notation val := (sum (fun i=>3^e i)).
Lemma mag i ts : ranked e i ts -> Z.abs (val ts)<=mass ts*3^e i.
Proof.
  revert i. induction ts as [|[j b] ts IH]; cbn [mass sum ranked]; intros i H; [lia|].
  destruct H as [B H]. specialize (IH _ H).
  pose proof (Z.pow_le_mono_r 3 (e j) (e i) ltac:(lia) B).
  pose proof (Z.pow_pos_nonneg 3 (e j) ltac:(lia) (E j)).
  pose proof (Z.abs_triangle (b*3^e j) (val ts)).
  rewrite Z.abs_mul,(Z.abs_eq (3^e j)) in * by lia. nia.
Qed.
Variable dist:N->N->Z*bool.
Variable seen:N->Prop.
Hypothesis gap:forall i j, seen i -> seen j -> e j<=e i -> let '(d,ex):=dist i j in
  0<=d<=e i-e j /\ (ex=true -> d=e i-e j).
Lemma orient_ok ts : forall i c s, seen i -> Forall (fun t=>seen (fst t)) ts -> ranked e i ts ->
   orient dist i c (mass ts) ts=Some s -> s=Z.sgn (c*3^e i+val ts).
Proof.
  induction ts as [|[j b] us IH]; intros i c s I All; cbn [orient ranked sum mass]; intros H.
  - inversion 1; subst. rewrite Z.add_0_r,Z.sgn_mul,(Z.sgn_pos (3^e i)) by (apply Z.pow_pos_nonneg; auto; lia).
    now rewrite Z.mul_1_r.
  - destruct H as [B H]; inversion All as [|? ? Jj Ju]; subst. cbn [fst] in Jj.
    replace (Z.abs b+mass us-Z.abs b) with (mass us) by ring.
    destruct (c=?0) eqn:C; [apply Z.eqb_eq in C; subst; apply IH; assumption|].
    specialize (gap i j I Jj B) as D. destruct (dist i j) as [d ex]; destruct D as [D X].
    assert (N:3^d<=3^(e i-e j)) by (apply Z.pow_le_mono_r; lia).
    assert (P:0<3^e j) by (apply Z.pow_pos_nonneg; auto; lia).
    assert (F:3^e i=3^(e i-e j)*3^e j).
    { rewrite <- Z.pow_add_r by (pose proof (E j); lia). now rewrite Z.sub_add. }
    destruct (dominates _ _ _) eqn:T.
    + apply dominates_ok in T; [|apply Z.abs_pos,Z.eqb_neq,C|lia].
      pose proof (mag j ((j,b)::us) (conj (Z.le_refl _) H)) as M.
      cbn [sum mass] in M. inversion 1; subst. rewrite F.
      apply Z.eqb_neq in C.
      assert (L0:Z.abs b+mass us < Z.abs c*3^(e i-e j)) by nia.
      apply (Z.mul_lt_mono_pos_r (3^e j) _ _ P) in L0.
      destruct (Z.lt_ge_cases c 0) as [L|L].
      * rewrite (Z.abs_neq c) in L0 by lia; rewrite !Z.sgn_neg; try lia; nia.
      * rewrite (Z.abs_eq c) in L0 by lia; rewrite !Z.sgn_pos; try lia; nia.
    + destruct ex; [|discriminate]. specialize (X eq_refl); subst d. intro J.
      rewrite F. replace (c*(3^(e i-e j)*3^e j)+(b*3^e j+val us))
        with ((c*3^(e i-e j)+b)*3^e j+val us) by ring. eapply IH; eassumption.
Qed.
End Ordering.

(* Once all atoms are discovered, use their final compressed coordinates
   even at earlier stages. To insert a new atom, verify just its distances
   to the two nearest OLD atoms. No relocation or proof of the search that
   proposed the coordinates is needed; non-neighbor distances compose. *)
Section Coordinates.
Variable cap:Z. Hypothesis poscap:0<cap.
Variables pos exp:N->Z.
Definition span i j := pos i<=pos j /\ exp i<=exp j /\
  Z.min cap (pos j-pos i)=Z.min cap (exp j-exp i).
Lemma span_trans i j k : span i j -> span j k -> span i k.
Proof. unfold span; lia. Qed.
Definition neighbor l i := match l with Some j=>span j i | None=>True end.
Fixpoint links l (xs:list N) : Prop := match xs with
  | []=>True | i::s=>neighbor l i /\ links (Some i) s end.
Lemma later i xs : links (Some i) xs -> forall j, In j xs -> span i j.
Proof.
  revert i; induction xs as [|k xs IH]; cbn; [tauto|].
  intros i [A B] j [<-|J]; [exact A|eapply span_trans; [exact A|eapply IH; eauto]].
Qed.
Lemma pairs xs : forall l, links l xs -> forall i j, In i xs -> In j xs -> pos i<=pos j -> span i j.
Proof.
  induction xs as [|k xs IH]; cbn; [tauto|].
  intros l [_ B] i j [<-|I] [<-|J] P.
  - unfold span; lia.
  - exact (later _ _ B _ J).
  - specialize (later _ _ B _ I) as S; unfold span in *; lia.
  - eapply IH; eauto.
Qed.
Definition clipped i j := let d:=pos i-pos j in (Z.min cap d, d<?cap).
Lemma distance_ok xs i j : links None xs -> In i xs -> In j xs -> exp j<=exp i ->
  let '(d,ex):=clipped i j in 0<=d<=exp i-exp j /\ (ex=true -> d=exp i-exp j).
Proof.
  intros L I J E; cbn [clipped]. destruct (Z_le_gt_dec (pos j) (pos i)).
  - specialize (pairs _ _ L _ _ J I l) as P.
    unfold span in P; split; [lia|intro T; apply Z.ltb_lt in T; lia].
  - specialize (pairs _ _ L _ _ I J ltac:(lia)) as P; unfold span in P; lia.
Qed.
(* The caller may hand us a sorted numerator or simply sort and retry;
   check its order here, and never prove a fact about the sorting code. *)
Fixpoint downward i (ts:terms) := match ts with []=>true
  | (j,_)::us=>(pos j<=?pos i) && downward j us end.
Definition sign ts := match ts with []=>Some 0 | (i,c)::us=>
  if downward i us then orient clipped i c (mass us) us else None end.
Lemma sign_ok xs ts s : links None xs -> (forall i, 0<=exp i) ->
  Forall (fun t=>In (fst t) xs) ts -> sign ts=Some s ->
  s=Z.sgn (sum (fun i=>3^exp i) ts).
Proof.
  intros L E V. destruct ts as [|[i c] us]; [inversion 1; reflexivity|].
  inversion V as [|? ? I U]; subst; cbn [fst] in I. cbn [sign sum].
  destruct (downward i us) eqn:D; [|discriminate].
  apply (orient_ok exp E clipped (fun j=>In j xs) ltac:(intros; eapply distance_ok; eassumption)); auto.
  clear V. revert i D I. induction U as [|[j b] us J U IH]; cbn; intros; [trivial|].
  apply andb_true_iff in D as [P D]; apply Z.leb_le in P.
  split; [eapply (pairs xs None L); eauto|auto].
Qed.
Definition cut_from_zero i k := if k<=?cap then Some (Z.min (pos i-pos 0%N) k) else None.
Lemma cut_ok xs i k b : links None xs -> In 0%N xs -> In i xs -> pos 0%N<=pos i -> exp 0%N=0 ->
  cut_from_zero i k=Some b -> b=Z.min (exp i) k.
Proof.
  intros L O I P E; specialize (pairs _ _ L _ _ O I P) as B.
  unfold cut_from_zero,span in *; destruct (_ <=? _) eqn:C; inversion 1; apply Z.leb_le in C; lia.
Qed.
Variable agree:N->N->bool.
Definition after l i := match l with Some j=>agree j i | None=>true end.
Fixpoint insert i l xs := match xs with
  | []=>if after l i then Some [i] else None
  | j::us=>if pos i<=?pos j then
    if after l i && agree i j then Some (i::xs) else None
    else let? ys:=insert i (Some j) us in Some (j::ys) end.
Lemma insert_ok i xs : forall l ys, links l xs ->
  (forall j, (In j xs \/ l=Some j) -> (agree i j=true -> span i j) /\ (agree j i=true -> span j i)) ->
  insert i l xs=Some ys -> links l ys /\ forall j, In j ys <-> i=j \/ In j xs.
Proof.
  induction xs as [|j xs IH]; intros l ys L G; cbn [insert].
  - destruct (after l i) eqn:A; inversion 1; subst. split; [|cbn; tauto].
    split; [|exact I]. destruct l as [k|]; [apply (proj2 (G k (or_intror eq_refl))),A|exact I].
  - destruct L as [Lj L]. destruct (_ <=? _) eqn:E.
    + destruct (_ && _) eqn:C; inversion 1; subst; apply andb_true_iff in C as [A B].
      split; [|cbn; tauto]. split.
      * destruct l as [k|]; [apply (proj2 (G k (or_intror eq_refl))),A|exact I].
      * split; [apply (proj1 (G j (or_introl (or_introl eq_refl)))),B|exact L].
    + destruct (insert i (Some j) xs) eqn:I; inversion 1; subst.
      assert (G':forall k, In k xs \/ Some j=Some k ->
        (agree i k=true -> span i k) /\ (agree k i=true -> span k i)).
      { intros k [K|K]; apply G; left; cbn; [tauto|inversion K; tauto]. }
      destruct (IH _ _ L G' I) as [V W]. split; [now split|].
      intro k; cbn; rewrite W; tauto.
Qed.
End Coordinates.
End M5Powers.

(* A finite acyclic vocabulary of powers of three. The index of 3^0 is 0.
   Neither the proposed coordinates nor divisibility of the input fractions
   is trusted. Equal rational differences imply equal floor differences. *)
Module M5Atlas.
Import ListNotations M5Powers.
Local Open Scope Z_scope.
Definition cap := 65536.
Definition put i c (s:terms) := if c=?0 then s else (i,c)::s.
Lemma sum_put a i c s : sum a (put i c s)=c*a i+sum a s.
Proof. unfold put; destruct (c=?0) eqn:E; [apply Z.eqb_eq in E; subst|]; reflexivity. Qed.
Definition times k (s:terms) := List.map (fun t=>(fst t,k*snd t)) s.
Lemma sum_times a k s : sum a (times k s)=k*sum a s.
Proof. unfold times. induction s as [|[i c] s IH]; cbn [sum List.map fst snd]; [ring|rewrite IH; ring]. Qed.
Section Atlas.
Variable pos:N->Z.
Fixpoint merge (u:terms) : terms -> terms := match u with []=>fun v=>v | (i,c)::s=>
  fix drain v := match v with []=>u | (j,b)::r=>
    if N.eqb i j then put i (c+b) (merge s r)
    else if pos j<=?pos i then (i,c)::merge s v else (j,b)::drain r end end.
Lemma sum_merge a u : forall v, sum a (merge u v)=sum a u+sum a v.
Proof.
  induction u as [|[i c] s IH]; [reflexivity|].
  induction v as [|[j b] r J]; [cbn; ring|]. cbn [merge].
  destruct (N.eqb i j) eqn:E; [apply N.eqb_eq in E; subst; rewrite sum_put,IH; cbn; ring|].
  destruct (_ <=? _); cbn [sum]; [rewrite IH; cbn; ring|].
  change (b*a j+sum a (merge ((i,c)::s) r)=c*a i+sum a s+(b*a j+sum a r)). rewrite J; cbn; ring.
Qed.
Definition parts e := match e with Lit k=>[(0%N,k*den)] | Frac ts=>ts end.
Definition ev (es:N->Z) := exponent_value (fun i=>3^es i).
Lemma numerator es e : es 0%N=0 -> ev es e=sum (fun i=>3^es i) (parts e)/den.
Proof.
  intros E; destruct e; [|reflexivity]. cbn [parts ev exponent_value sum].
  rewrite E,Z.pow_0_r,Z.mul_1_r,Z.add_0_r,Z.div_mul by (pose proof dpos; lia); reflexivity.
Qed.
Definition bounded n (ts:terms) := forallb (fun t=>N.ltb (fst t) n) ts.
Lemma sum_ext a b ts : (forall i c, In (i,c) ts -> a i=b i) -> sum a ts=sum b ts.
Proof. induction ts as [|[i c] s IH]; cbn; intros E; [reflexivity|]. rewrite (E i c),IH; eauto. Qed.
Definition scoped n e := match e with Lit _=>true | Frac ts=>bounded n ts end.
Lemma ev_ext n e a b : scoped n e=true -> (forall i, (i<n)%N -> a i=b i) -> ev a e=ev b e.
Proof.
  intros B E; destruct e; [reflexivity|]. unfold ev,exponent_value,fraction. f_equal; f_equal.
  apply sum_ext; intros i c I; rewrite E; [reflexivity|].
  unfold scoped,bounded in B. rewrite forallb_forall in B; exact (proj1 (N.ltb_lt _ _) (B _ I)).
Qed.
Variable get:N->exponent.
(* Denotations are never computed by the checker. The max makes every
   power nonnegative on ill-formed input, too; checking a node removes it. *)
Fixpoint env n : N->Z := match n with O=>fun _=>0 | S k=>
  fun i=>if N.eqb i (N.of_nat k) then Z.max 0 (ev (env k) (get i)) else env k i end.
Definition exp i := env (S (N.to_nat i)) i.
Lemma unfold_exp i : exp i=Z.max 0 (ev (env (N.to_nat i)) (get i)).
Proof. unfold exp; cbn [env]; rewrite N2Nat.id,N.eqb_refl; reflexivity. Qed.
Lemma nonneg i : 0<=exp i.
Proof. rewrite unfold_exp; lia. Qed.
Lemma stable n i : (i<N.of_nat n)%N -> env n i=exp i.
Proof.
  induction n; [lia|]. intros B. destruct (N.eq_dec i (N.of_nat n)) as [->|D].
  - unfold exp. rewrite Nat2N.id; reflexivity.
  - cbn [env]; rewrite (proj2 (N.eqb_neq i _) D); apply IHn; lia.
Qed.
Lemma equation i : scoped i (get i)=true -> exp i=Z.max 0 (ev exp (get i)).
Proof. intro S0; rewrite unfold_exp; f_equal; eapply ev_ext; [exact S0|intros;apply stable;lia]. Qed.
Definition checked_sign n ts := if bounded n ts then sign cap pos ts else None.
Definition layout n xs := links cap pos exp None xs /\ forall i, In i xs <-> (i<n)%N.
Lemma checked_sign_ok n xs ts s : layout n xs -> checked_sign n ts=Some s ->
  s=Z.sgn (sum (fun i=>3^exp i) ts).
Proof.
  intros [L I]; unfold checked_sign; destruct (bounded _ _) eqn:B; [|discriminate].
  eapply sign_ok; [unfold cap; lia|exact L|apply nonneg|].
  apply Forall_forall; intros [i c] J; apply I,N.ltb_lt.
  unfold bounded in B; rewrite forallb_forall in B; exact (B _ J).
Qed.
(* Compare hi-lo with an INTEGER displacement k; no division or residue
   is required. For a close pair demand exact equality, for a far pair
   only a lower bound. *)
Definition cmp n hi lo k := checked_sign n
    (merge (merge (parts hi) (times (-1) (parts lo))) [(0%N,-k*den)]).
Lemma cmp_ok n xs hi lo k s : layout n xs -> exp 0%N=0 -> cmp n hi lo k=Some s ->
 (0<=s -> k<=ev exp hi-ev exp lo) /\ (s=0 -> k=ev exp hi-ev exp lo).
Proof.
  intros L E C. apply (checked_sign_ok _ _ _ _ L) in C.
  rewrite !sum_merge,sum_times in C; cbn [sum] in C; rewrite E,Z.pow_0_r in C.
  rewrite !(numerator exp _ E).
  set (x:=sum (fun i=>3^exp i) (parts hi)) in *; set (y:=sum (fun i=>3^exp i) (parts lo)) in *.
  pose proof dpos. pose proof (Z.sgn_spec (x+ -1*y+(-k*den*1+0))).
  assert (P:(y+k*den)/den=y/den+k) by (rewrite Z.div_add by lia; reflexivity).
  split; intros.
  - assert ((y+k*den)/den<=x/den) by (apply Z.div_le_mono; lia). lia.
  - replace x with (y+k*den) by lia. lia.
Qed.
Definition agrees n i j := let k:=pos j-pos i in
  if k<?0 then false else match cmp n (get j) (get i) (Z.min cap k) with
  | None=>false | Some s=>if k<?cap then s=?0 else 0<=?s end.
Definition sound_at i := exp i=ev exp (get i).
Lemma agrees_ok n xs i j : layout n xs -> exp 0%N=0 -> sound_at i -> sound_at j ->
  agrees n i j=true -> span cap pos exp i j.
Proof.
  intros L E I J; unfold agrees; destruct (_ <? 0) eqn:N; [discriminate|apply Z.ltb_ge in N].
  destruct (cmp _ _ _ _) as [s|] eqn:C; [|discriminate]. apply (cmp_ok _ _ _ _ _ _ L E) in C.
  unfold sound_at in *; unfold span. destruct (_ <? cap) eqn:D; intros H;
    [apply Z.ltb_lt in D; apply Z.eqb_eq in H|apply Z.ltb_ge in D; apply Z.leb_le in H]; unfold cap in *; lia.
Qed.
Definition valid n xs := layout n xs /\ exp 0%N=0 /\ forall i, (i<n)%N -> sound_at i /\ scoped i (get i)=true.
Fixpoint build m := match m with
 | O=> match get 0%N with Lit 0=>Some [0%N] | _=>None end
 | S k=>let i:=N.of_nat (S k) in match build k with None=>None | Some xs=>
   if scoped i (get i) && (pos 0%N<=?pos i) then
   match cmp i (get i) (Lit 0) 0 with Some s=>if 0<=?s then
     insert pos (agrees i) i None xs else None | None=>None end else None end end.
Theorem build_ok m xs : build m=Some xs -> valid (N.of_nat (S m)) xs.
Proof.
  revert xs. induction m as [|k IH]; cbn [build]; intros xs.
  - destruct (get 0%N) as [[|p|p]|] eqn:E; inversion 1; subst. assert (Z0: exp 0%N=0).
    { unfold exp; cbn [env]; rewrite E; reflexivity. }
    split; [split; [now split|cbn; intros; lia]|]. split; [exact Z0|].
    intros i I; replace i with 0%N by lia. unfold sound_at; rewrite E,Z0; split; reflexivity.
  - destruct (build k) as [us|] eqn:J; [|discriminate].
    destruct (scoped _ _ && _) eqn:B; [|discriminate]; apply andb_true_iff in B as [B P].
    destruct (cmp _ _ _ _) as [s|] eqn:C; [|discriminate]. destruct (0<=?s) eqn:S0; [|discriminate].
    destruct (IH _ eq_refl) as [L [Z0 F]]; apply Z.leb_le in S0.
    apply (cmp_ok _ _ _ _ _ _ L Z0) in C; destruct C as [C _]; specialize (C S0).
    assert (K:sound_at (N.of_nat (S k))) by (unfold sound_at; rewrite (equation _ B); change (0<=ev exp (get (N.of_nat (S k)))-0) in C; lia).
    intros Ins. eapply insert_ok in Ins as [Links Mem]; [|apply L|].
    + split; [split; [exact Links|]|split; [exact Z0|]].
      * intros i; rewrite Mem,(proj2 L i); lia.
      * intros i I; destruct (N.eq_dec i (N.of_nat (S k))); [subst; auto|apply F; lia].
    + intros j [InJ|D]; [|discriminate]. apply L in InJ; destruct (F j InJ).
      split; apply (agrees_ok _ _ _ _ L Z0); auto.
Qed.
Definition cut m i k := if N.leb i (N.of_nat m) && (pos 0%N<=?pos i) then cut_from_zero cap pos i k else None.
End Atlas.

(* Cache one checked power per atom. Smaller moduli can reuse it
   exactly when they divide the stored modulus. *)
Module Map := PositiveMap.
Definition key := N.succ_pos.
Definition cache := Map.t (Z*Z).
Definition ask (t:cache) i k := if k=?1 then Some 0 else
  match Map.find (key i) t with Some (m,r)=>if m mod k=?0 then Some (r mod k) else None | None=>None end.
Definition good es (t:cache) := forall i m r, Map.find (key i) t=Some (m,r) -> r=3^es i mod m.
Lemma ask_ok es t i k r : good es t -> 0<k -> ask t i k=Some r -> r=3^es i mod k.
Proof.
  intros G K; unfold ask. destruct (k=?1) eqn:E; [apply Z.eqb_eq in E; subst; rewrite Z.mod_1_r; congruence|].
  destruct (Map.find _ _) as [[m u]|] eqn:L; [|discriminate]. destruct (_ =? 0) eqn:D; inversion 1; subst.
  rewrite (G _ _ _ L). apply Z.eqb_eq in D. apply Z.mod_divide in D as [v V] ; [|lia].
  generalize (3^es i); intro a. destruct (Z.eq_dec m 0) as [->|N]; [now rewrite Zmod_0_r|].
  symmetry; rewrite (Z.div_mod a m N) at 1.
  replace (m*(a/m)+a mod m) with (a mod m+((a/m)*v)*k) by (rewrite V; ring).
  now rewrite Z.mod_add by lia.
Qed.
Definition power_at (get:N->exponent) cut (t:cache) i m := if m=?1 then Some 0 else match get i with
  | Lit k=>Some (power k m) | Frac ts=>let '(s,p):=propose m in
    powres (cut i) (fracres (ask t) den 0 ts) m s p end.
Fixpoint fill get cut mods n : option cache := match n with
  | O=>Some (Map.empty _) | S k=>match fill get cut mods k with None=>None | Some t=>
    let k:=N.of_nat k in let m:=mods t k in if 0<?m then match power_at get cut t k m with
    | None=>None | Some r=>Some (Map.add (key k) (m,r) t) end else None end end.
Lemma fill_ok es get cut mods n t :
  (forall i,(i<N.of_nat n)%N -> ev es (get i)=es i) ->
  (forall i k b,(i<N.of_nat n)%N -> 0<=k -> cut i k=Some b -> b=Z.min (es i) k) ->
  fill get cut mods n=Some t -> good es t.
Proof.
  revert t. induction n as [|n IH]; intros t F C; cbn [fill].
  - inversion 1; subst. intros i m r; rewrite Map.gempty; discriminate.
  - destruct (fill _ _ _ _) as [u|] eqn:L; [|discriminate]. specialize (IH u ltac:(intros; apply F; lia) ltac:(intros; eapply C; eauto; lia) eq_refl).
    set (j:=N.of_nat n). set (d:=mods u j). destruct (0<?d) eqn:D; [apply Z.ltb_lt in D|discriminate].
    destruct (power_at _ _ _ _ _) as [b|] eqn:P; inversion 1; subst.
    assert (B:b=3^es j mod d).
    { specialize (F j ltac:(lia)). unfold power_at in P. destruct (d=?1) eqn:J.
      { apply Z.eqb_eq in J. rewrite J,Z.mod_1_r; congruence. }
      destruct (get j); [inversion P; subst; cbn [ev exponent_value] in F; rewrite <- F; unfold power; apply M5Window.power_ok; lia|].
      destruct (propose d) as [s p]; eapply powres_ok; [intros; eapply (C j); eauto; lia| |exact P].
      intros q r K Q; rewrite <- F; eapply fracres_ok; [intros; eapply ask_ok; eauto|exact Q]. }
    intros i m r. destruct (N.eq_dec i j); [subst; rewrite Map.gss; congruence|].
    rewrite Map.gso; [apply IH|intros X; unfold key in X; lia].
Qed.
Theorem atlas_cache pos get m xs mods t : build pos get m=Some xs ->
  fill get (cut pos m) mods (S m)=Some t ->
  forall i k r, 0<k -> ask t i k=Some r -> r=3^exp get i mod k.
Proof.
  intros H Q. destruct (build_ok _ _ _ _ H) as [L [Z0 F]].
  intros i k r K; apply ask_ok; [|exact K]. eapply fill_ok; [intros j I; symmetry; apply (F _ I)| |exact Q].
  intros j d b I D. unfold cut. destruct (_ && _) eqn:P; [|discriminate].
  apply andb_true_iff in P as [_ P]. apply cut_ok with (xs:=xs);
    [unfold cap; lia|apply L|apply L; lia|apply L; lia|now apply Z.leb_le|exact Z0].
Qed.
(* If the numerator term is c*3^e in a fraction of denominator d,
   only the uncancelled binary part of d costs precision. One further
   bit suffices for our period proposal modulo 45*2^k. In particular
   a plain tower loses one bit, not 27, at each level. The reservation
   is only a performance hint: every modular lookup checks divisibility. *)
Definition top := 45*2^190. Definition bottom := 45*2^64.
Definition reserve (t:cache) e := match e with Lit _=>top | Frac ts=>
  Z.max bottom (fold_left (fun z u=> match Map.find (key (fst u)) t with
    | None=>1 | Some (m,_)=>let k:=den/Z.gcd den (snd u) in
      Z.min z (m/(2*Z.land k (-k))) end) ts top) end.
Definition booked get cut n := fill get cut (fun t i=>reserve t (get i)) n.

(* Discover coordinates online. This is a hint generator: its results
   are checked by build; neither bisection nor suffix relocation needs
   to enter the soundness theorem. Equal exponents reuse the old atom. *)
Record book := Book { count:nat; order:list N; defs:Map.t exponent; points:Map.t Z }.
Definition start := Book 1 [0%N] (Map.add (key 0) (Lit 0) (Map.empty _))
  (Map.add (key 0) 0 (Map.empty _)).
Definition def b i := match Map.find (key i) (defs b) with Some x=>x | None=>Lit 0 end.
Definition point b i := match Map.find (key i) (points b) with Some x=>x | None=>0 end.
Local Notation "'let?' x ':=' a 'in' b" := (match a with Some x=>b | None=>None end)
  (at level 200, x pattern, a at level 100, b at level 200, right associativity).
Inductive site := Old (id:N) | At (index:nat).
(* Find the insertion point in a half-open interval. *)
Fixpoint seek (compare:N->option Z) xs fuel lo hi := if Nat.ltb lo hi then match fuel with
  | O=>None | S k=>let mid:=Nat.div2 (lo+hi) in let i:=nth mid xs 0%N in
    let? s:=compare i in match s with
    | 0=>Some (Old i) | Zneg _=>seek compare xs k lo mid
    | _=>seek compare xs k (S mid) hi end end else Some (At lo).
(* Largest offset k<=cap such that hi-lo>=k; test cap first since most
   long gaps exceed it. A final exact-distance check is made by build. *)
Fixpoint bisect (test:Z->option Z) fuel a b := match fuel with O=>Some a | S k=>
  if b<=?a+1 then Some a else let mid:=(a+b)/2 in let? s:=test mid in
  if s<?0 then bisect test k a mid else bisect test k mid b end.
Definition gap_hint (test:Z->option Z) := let? s:=test cap in
  if s<?0 then bisect test 16 0 cap else Some cap.
Definition intern b x : option (N*book) :=
  let n:=count b in let p:=point b in let compare:=cmp p (N.of_nat n) in
  let? where_:=seek (fun i=>compare x (def b i) 0) (order b) (S (Nat.log2 n)) 0%nat n in
  match where_ with Old i=>Some (i,b) | At O=>None | At (S k)=>
    let i:=nth k (order b) 0%N in let? d:=gap_hint (compare x (def b i)) in
    let new:=p i+d in let us:=skipn (S k) (order b) in
    let? shift:=match us with []=>Some 0 | j::_=> let? z:=gap_hint (compare (def b j) x) in Some (new+z-p j) end in
    let ps:=if shift=?0 then points b else
      fold_left (fun t j=>Map.add (key j) (p j+shift) t) us (points b) in
    let j:=N.of_nat n in Some (j,Book (S n) (firstn (S k) (order b)++j::us) (Map.add (key j) x (defs b)) (Map.add (key j) new ps))
  end.
Definition check_book b := build (point b) (def b) (Nat.pred (count b)).
End M5Atlas.

(* A length is an affine expression in the independent excesses over the
   common floor. Its closed numerator uses ONE denominator for the entire
   run. Thus addition and equality need neither gcd nor rational arithmetic.
   A division that cannot be represented exactly is rejected. *)
Module M5Numbers.
Import ListNotations M5Powers M5Atlas M5Replay.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Record raw := R { marks:M5Return.lin; poly:terms }.
Local Opaque den.
Section Backend.
Variable pos:N->Z.
Definition scalar k ts := if k=?0 then [] else times k ts.
Definition con k := R [] (put 0%N (k*den) []).
Definition addR a b := R (M5Return.plus (marks a) (marks b)) (merge pos (poly a) (poly b)).
Definition mulR k a := R (M5Return.times (Z.to_N k) (marks a)) (scalar k (poly a)).
Definition pair_eq (p q:N*Z) : {p=q}+{p<>q}.
Proof. decide equality; auto using N.eq_dec,Z.eq_dec. Defined.
Definition eqR (a b:raw) := if list_eq_dec N.eq_dec (marks a) (marks b) then
  if list_eq_dec pair_eq (poly a) (poly b) then true else false else false.
Definition subR (sgn:terms->option Z) a b := match M5Return.sub (marks a) (marks b) with None=>None
  | Some ms=>let ts:=merge pos (poly a) (scalar (-1) (poly b)) in
    match sgn ts with Some s=>if 0<=?s then Some (R ms ts) else None | _=>None end end.
Fixpoint quot_terms k (ts:terms) : option terms := match ts with []=>Some []
 | (i,c)::us=>if c mod k=?0 then match quot_terms k us with
   | Some v=>Some ((i,c/k)::v) | None=>None end else None end.
Definition divideR (rem:N->Z->option Z) a k := match marks a with []=>
  if k=?1 then Some a else if 0<?k then match fracres rem den 0 (poly a) k with Some r=>
    match quot_terms k (merge pos (poly a) (poly (con (-r)))) with Some ts=>Some (R [] ts)
    | None=>None end | None=>None end else None | _=>None end.

Section Meaning.
Variable es:N->Z. Hypothesis E0:es 0%N=0.
Local Notation total := (sum (fun i=>3^es i)).
Definition closed a := total (poly a)/den.
Definition wf a := (0<=?total (poly a)) && (total (poly a) mod den=?0).
Lemma has a : wf a=true <-> 0<=closed a /\ total (poly a)=den*closed a.
Proof.
  unfold wf,closed; rewrite andb_true_iff,Z.leb_le,Z.eqb_eq. pose proof dpos.
  pose proof (Z.div_mod (total (poly a)) den ltac:(lia)). split; intros [P D]; split; nia.
Qed.
Lemma represents a v : 0<=v -> total (poly a)=den*v -> wf a=true /\ closed a=v.
Proof.
  intros P D. assert (C:closed a=v) by (unfold closed; rewrite D,Z.mul_comm,Z.div_mul; pose proof dpos; lia).
  split; [apply has|]; lia.
Qed.
Lemma scalar_ok k ts : total (scalar k ts)=k*total ts.
Proof. unfold scalar. destruct (k=?0) eqn:E; [apply Z.eqb_eq in E; subst; reflexivity|apply sum_times]. Qed.
Lemma con_total k : total (poly (con k))=den*k.
Proof. unfold con; cbn [poly]; rewrite sum_put,E0,Z.pow_0_r; cbn [sum]; ring. Qed.
Lemma con_ok k : 0<=k -> wf (con k)=true /\ closed (con k)=k.
Proof. intros; apply represents; auto using con_total. Qed.
Lemma add_ok a b : wf a=true -> wf b=true ->
  wf (addR a b)=true /\ closed (addR a b)=closed a+closed b.
Proof.
  intros A B; apply has in A as [A U]; apply has in B as [B V].
  apply represents; [lia|]. cbn [addR poly]; rewrite sum_merge,U,V; ring.
Qed.
Lemma mul_ok k a : 0<=k -> wf a=true ->
  wf (mulR k a)=true /\ closed (mulR k a)=k*closed a.
Proof.
  intros P W; apply has in W as [A V]. apply represents; [nia|]. cbn [mulR poly]; rewrite scalar_ok,V; ring.
Qed.
Variable signum:terms->option Z.
Hypothesis signum_ok:forall ts s, signum ts=Some s -> s=Z.sgn (total ts).
Lemma sub_ok a b c : wf a=true -> wf b=true -> subR signum a b=Some c ->
  wf c=true /\ closed c=closed a-closed b /\
  forall ws, (M5Return.dot ws (marks a)=M5Return.dot ws (marks b)+M5Return.dot ws (marks c))%N.
Proof.
  intros A B; apply has in A as [_ A]; apply has in B as [_ B]. unfold subR.
  destruct (M5Return.sub _ _) as [ms|] eqn:J; [|discriminate].
  destruct (signum _) as [s|] eqn:S0; [|discriminate]. destruct (0<=?s) eqn:P; inversion 1; subst.
  apply signum_ok in S0; apply Z.leb_le in P. rewrite sum_merge,scalar_ok,A,B in S0.
  assert (D:0<=closed a-closed b) by (pose proof dpos; pose proof (Z.sgn_spec (den*closed a+ -1*(den*closed b))); nia).
  assert (T:total (poly (R ms (merge pos (poly a) (scalar (-1) (poly b)))))=den*(closed a-closed b))
    by (cbn [poly]; rewrite sum_merge,scalar_ok,A,B; ring).
  destruct (represents _ _ D T); repeat split; auto. intros; eapply M5Return.dot_sub; exact J.
Qed.
Lemma quot_ok k v ts : 0<k -> quot_terms k ts=Some v -> total ts=k*total v.
Proof.
  revert v. induction ts as [|[i c] ts IH]; intros v K; cbn [quot_terms].
  - inversion 1; cbn; ring.
  - destruct (c mod k=?0) eqn:E, (quot_terms k ts) eqn:Q; inversion 1; subst.
    apply Z.eqb_eq in E. specialize (IH _ K eq_refl).
    pose proof (Z.div_mod c k ltac:(lia)) as D; rewrite E,Z.add_0_r in D.
    cbn [sum]; rewrite IH; rewrite D at 1; ring.
Qed.
Variable rem:N->Z->option Z.
Hypothesis rem_ok:forall i k r, 0<k -> rem i k=Some r -> r=3^es i mod k.
Lemma divide_ok a k b : wf a=true -> divideR rem a k=Some b ->
  wf b=true /\ closed b=closed a/k /\ marks a=[] /\ marks b=[].
Proof.
  intros W. unfold divideR;destruct (marks a) eqn:A;[|discriminate].
  destruct (Z.eqb_spec k 1) as [->|K1];[intros [= <-]; rewrite Z.div_1_r,A;auto|]. apply has in W as [N V].
  destruct (0<?k) eqn:P; [apply Z.ltb_lt in P|discriminate].
  destruct (fracres _ _ _ _ _) as [r|] eqn:C; [|discriminate]. apply (fracres_ok _ _ _ _ _ _ _ rem_ok) in C.
  change (r=closed a mod k) in C. destruct (quot_terms _ _) as [ts|] eqn:T; inversion 1; subst.
  apply (quot_ok _ _ _ P) in T. rewrite sum_merge,con_total,V in T.
  assert (J:total (poly (R [] ts))=den*(closed a/k)).
  { cbn [poly]; pose proof (Z.div_mod (closed a) k ltac:(lia)); nia. }
  destruct (represents _ _ (Z.div_pos _ _ N P) J); auto.
Qed.

Definition length := {a:raw | wf a=true}.
Definition integer (a:length) ws := closed (proj1_sig a)+Z.of_N (M5Return.dot ws (marks (proj1_sig a))).
(* Project conjunctions under Qed: in a transparent program the implicit
   type arguments of proj1 would mention closed/wf of tower-sized values. *)
Lemma const_wf k : wf (con (Z.max 0 k))=true. Proof. apply con_ok,Z.le_max_l. Qed.
Definition constant k : length := exist _ (con (Z.max 0 k)) (const_wf k).
End Meaning.
End Backend.
End M5Numbers.

(* Shared executable for the two blank entries and the fifteen boundary
   residues. The only events changing the exponent vocabulary are powers
   in an X3 return. No table of states, exponents, or traces is an input. *)
Module M5Outer.
Section Family.
Variable edge:bool.
Definition depth := if edge then 9%nat else 6%nat.
Import ListNotations M5Clock M5Replay M5Powers M5Atlas M5Numbers.
Local Open Scope Z_scope.
Local Notation "'let?' x ':=' a 'in' b" := (match a with Some x=>b | None=>None end)
  (at level 200, x pattern, a at level 100, b at level 200, right associativity).
Record world := W { bk:book; memo:cache; locked:bool }.
Definition empty := W start (Map.add (key 0) (top,1) (Map.empty _)) false.
Definition cp w := point (bk w).
Definition test w := checked_sign (cp w) (N.of_nat (count (bk w))).
Definition plus w := addR (cp w).
Definition sub w := subR (cp w) (test w).
Definition quotient w := divideR (cp w) (ask (memo w)).
Definition literal (a:raw) := match marks a,poly a with
  | [],[]=>Some 0 | [],[(N0,c)]=>Some (c/den) | _,_=>None end.
Definition lookup b x := let n:=count b in let c:=cmp (point b) (N.of_nat n) x in
  let? s:=seek (fun i=>c (def b i) 0) (order b) (S (Nat.log2 n)) 0%nat n in
  match s with Old i=>if N.ltb i (N.of_nat n) then match c (def b i) 0 with Some 0=>Some i | _=>None end
    else None | _=>None end.
Definition atom w x := if locked w then let? i:=lookup (bk w) x in Some (i,w) else
  let? (i,b):=intern (bk w) x in
  if N.eqb i (N.of_nat (count (bk w))) then let m:=reserve (memo w) x in
  let? r:=power_at (def b) (cut (point b) (count (bk w))) (memo w) i m in
  Some (i,W b (Map.add (key i) (m,r) (memo w)) false) else Some (i,w).
Definition node a := match literal a with Some k=>Lit k | None=>Frac (poly a) end.
Definition unnode x := match x with Lit k=>con k | Frac ts=>R [] ts end.
Fixpoint translate w q (ts:terms) : option (terms*world) := match ts with []=>Some ([],w)
  | (i,c)::us=>if N.ltb i (N.of_nat (count (bk w))) then
    let e:=unnode (def (bk w) i) in let? (j,v):=atom w (node (plus w e q)) in
    let? (out,t):=translate v q us in Some ((j,c)::out,t) else None end.
Definition big w q x := match marks q,marks x with [],[]=>
  let? (ts,t):=translate w q (poly x) in Some (R [] ts,t) | _,_=>None end.
Definition scale3 w q x := match literal q with Some k=>if k<?0 then None else
  if k<=?512 then Some (mulR (3^k) x,w) else big w q x | _=>big w q x end.
Fixpoint tower w n a := match n with O=>Some (a,w) | S k=>
  let? (z,t):=scale3 w a (con 1) in tower t k z end.
Definition heights_from start := let? (lo,w):=tower start depth (con 4500) in
  let? (hi,t):=tower w depth (con 3600) in Some (lo,hi,t).
Definition heights := heights_from empty.
Section Moves.
Context {A:Type} (o:Ops A) (choose:list (A*Z)->option A).
Local Notation K := (num o). Local Notation minus := (M5Replay.minus o).
Fixpoint allowances (us:list A) k offset : option (list (A*Z)) := match us with []=>Some []
  | b::bs=>let? a:=minus b (K offset) in let? tail:=allowances bs (4*k) offset in Some ((a,k)::tail) end.
Definition six_event (s:list (tok A)) :=
  let '(x,v):=pop o s in let '(bs,r):=gaps v in match r with dd::ps _::dd::ps a::tail=>
  let? l:=allowances (rev bs) 3 1 in let? s0:=minus a (K 1) in let? q:=choose ((s0,1)::l) in
  let? b:=minus a q in let? _:=minus b (K 1) in let? ds:=slacks o bs q in
  six o s x q ds (runP o b tail) | _=>None end.
Fixpoint suffix (s:list (tok A)) := match s with [zz]=>Some []
  | zz::ps a::us=>let? v:=suffix us in Some (a::v) | _=>None end.
Definition cut_state (s:@state A) := match s with
  | (false,ps x::dd::ps a::dd::ps b::zz::dd::ps g::dd::ps h::us,true)=>
    if same o a (K 1) && same o b (K 1) then let? v:=suffix us in Some (x,rev (g::h::v)) else None
  | _=>None end.
Definition section x gs : @state A := (false,M5Return.digits (K 1) x (rev gs),true).
Fixpoint drain q k us := match us with []=>Some [] | a::ts=>
  let? b:=minus a (mul o k q) in let? _:=minus b (K 3) in
  let? bs:=drain q (4*k) ts in Some (b::bs) end.
Definition x3 {B} (jump:A->A->A->option (A*B)) x gs := let m:=List.length gs in
  if (Nat.leb 5 m) && (Nat.leb m 42) then let? _:=minus x (K (M5Return.floorX m)) in
  let? ds:=allowances gs 15 3 in let? q:=choose ds in let? _:=minus q (K 1) in
  let? bs:=drain q 15 gs in let? (y,t):=jump q x (K (M5Return.half m)) in Some (section y bs,t) else None.
Definition regular (s:@state A) := let '(h,u,e):=s in
  match (if h then None else six_event u) with Some v=>Some (false,v,e) | _=>clockstep o edge h u e end.
(* A proposed cut is accepted only if its printed word matches the input.
   A soundness proof for the implementation of the parser is unnecessary. *)
Definition checked_cut (s:@state A) := let? (x,gs):=cut_state s in match s with
  | (false,u,true)=>let '(_,z,_):=section x gs in if eqw o u z then Some (x,gs) else None
  | _=>None end.
Definition step (j:A->A->A->option (A*unit)) s :=
  match (let? (x,gs):=checked_cut s in x3 j x gs) with Some (u,_)=>Some u | _=>regular s end.
Section Meaning.
Context (v:A->Z) (M:Model o v) (f:member).
Lemma six_event_ok w u e : six_event w=Some u ->
  config v (false,w,e) -[table edge f]->+ config v (false,u,e).
Proof.
  unfold six_event; destruct (pop o w) as [x s], (gaps s) as [bs r].
  repeat match goal with |- context [match ?l with nil=>_ | cons _ _=>_ end] => destruct l as [|[] l]; try discriminate end.
  repeat match goal with |- context [match ?a with Some _=>_ | None=>None end] => destruct a eqn:?; try discriminate end.
  intros E; inversion E; subst; eapply six_ok; eauto.
Qed.
Theorem regular_ok s t : regular s=Some t -> config v s -[table edge f]->+ config v t.
Proof.
  destruct s as [[[|] us] e]; [now apply clockstep_ok|]. unfold regular.
  destruct (six_event us) eqn:E; [inversion 1; subst; now apply six_event_ok|now apply clockstep_ok].
Qed.
Lemma reserve_ok a b c : minus a b=Some c -> v b<=v a /\ v c=v a-v b.
Proof. intros D; apply (vsub _ _ M) in D; pose proof (nn _ _ M c); lia. Qed.
Lemma drain_ok q k us bs : 0<=k -> drain q k us=Some bs ->
  List.length bs=List.length us /\ forall i, (i<List.length us)%nat ->
    let debit:=k*M5Return.base i*v q in
    debit+3<=v (nth i us (K 0)) /\ v (nth i bs (K 0))=v (nth i us (K 0))-debit.
Proof.
  revert k bs. induction us as [|a us IH]; intros k bs K0; cbn [drain].
  - inversion 1; subst; cbn; split; [reflexivity|lia].
  - destruct (minus _ _) as [b|] eqn:B; [|discriminate].
    destruct (minus b _) as [c|] eqn:C; [|discriminate].
    destruct (drain _ _ _) as [ds|] eqn:D; inversion 1; subst.
    destruct (IH (4*k) ds ltac:(lia) D) as [Len Hs]. apply reserve_ok in B as [_ B].
    apply reserve_ok in C as [C _]. rewrite (vmul _ _ M) in B by lia; rewrite (vn _ _ M) in C by lia.
    split; [cbn; now rewrite Len|]. intros [|i] I; cbn [nth]; unfold M5Return.base.
    + change (4^Z.of_nat 0) with 1. split; nia.
    + cbn [List.length] in I. specialize (Hs i ltac:(lia)); unfold M5Return.base in Hs.
      rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. split; nia.
Qed.
Lemma readback gs : List.map (fun i=>v (nth i gs (K 0))) (seq 0 (List.length gs))=List.map v gs.
Proof.
  induction gs as [|a ds IH]; [reflexivity|]. cbn [List.map List.length seq nth]; f_equal.
  rewrite <-seq_shift,map_map. exact IH.
Qed.
Lemma frame_list x gs : config v (section x gs)=
  M5Return.frame (List.length gs) (v x) (fun i=>v (nth i gs (K 0))).
Proof.
  unfold section,config,M5Return.frame,M5Return.gaps_of,rhs.
  rewrite M5Return.mapped,M5Return.map_digits,map_rev,(vn _ _ M) by lia.
  now rewrite readback.
Qed.
Theorem x3_ok {B} (j:A->A->A->option (A*B)) x gs u t :
  (forall q x k y s, j q x k=Some (y,s) -> v y=3^v q*(v x+v k)-v k) ->
  x3 j x gs=Some (u,t) -> config v (section x gs) -[table edge f]->+ config v u.
Proof.
  intros J; unfold x3; set (m:=List.length gs).
  destruct (_ && _) eqn:I; [|discriminate]; apply andb_true_iff in I as [I U]; apply Nat.leb_le in I,U.
  destruct (minus _ _) as [tmp|] eqn:X; [|discriminate].
  destruct (allowances _ _ _) as [ds|]; [|discriminate]. destruct (choose _) as [q|]; [|discriminate].
  destruct (minus q _) as [tmp'|] eqn:Q; [|discriminate]. destruct (drain _ _ _) as [bs|] eqn:D; [|discriminate].
  destruct (j _ _ _) as [[y s]|] eqn:Y; inversion 1; subst.
  apply reserve_ok in Q as [Q _]; apply reserve_ok in X as [X _].
  rewrite (vn _ _ M) in Q by lia. rewrite (vn _ _ M) in X by (unfold M5Return.floorX; pose proof (M5Return.base_pos m); lia).
  apply J in Y. rewrite (vn _ _ M) in Y by (unfold M5Return.half; pose proof (M5Return.base_pos m); lia).
  destruct (drain_ok q 15 gs bs ltac:(lia) D) as [Len G]. rewrite !frame_list,Len; fold m.
  erewrite M5Return.frame_ext with (x:=v y) (y:=M5Return.nextX m (v q) (v x))
    (h:=M5Return.remaining (v q) (fun i=>v (nth i gs (K 0)))).
  - apply M5Return.batch_x3; try lia. intros i Hi; specialize (G i Hi); unfold M5Return.width_step; nia.
  - exact Y.
  - intros i Hi; specialize (G i Hi); unfold M5Return.remaining,M5Return.width_step; nia.
Qed.
Lemma checked_cut_ok s x gs : checked_cut s=Some (x,gs) -> config v s=config v (section x gs).
Proof.
  unfold checked_cut. destruct (cut_state s) as [[a us]|]; [|discriminate].
  destruct s as [[[|] u] [|]]; try discriminate. cbn [section].
  destruct (eqw o u (M5Return.digits (K 1) a (rev us))) eqn:E; inversion 1; subst.
  unfold config,rhs; cbn [section];now rewrite (same_word o v M _ _ E).
Qed.
Theorem step_ok j s t :
  (forall q x k y u,j q x k=Some (y,u) -> v y=3^v q*(v x+v k)-v k) ->
  step j s=Some t -> config v s -[table edge f]->+ config v t.
Proof.
  intro J; unfold step; destruct (checked_cut s) as [[x gs]|] eqn:C; [|apply regular_ok].
  destruct (x3 j x gs) as [[u []]|] eqn:D; [|apply regular_ok].
  inversion 1; subst; rewrite (checked_cut_ok _ _ _ C). eapply x3_ok; eauto.
Qed.
End Meaning.
End Moves.
Definition jump w q x k := let? (z,t):=scale3 w q (plus w x k) in let? y:=sub t z k in Some (y,t).
Definition anchor lo i := R (List.repeat 0%N i++[1%N]) (poly lo).
Definition initial lo r : @state raw := if r=?0 then (true,[],true) else
  if r<?0 then (if edge then (false,[],false) else (true,[zz],false)) else (false,M5Return.digits (con 1) (anchor lo 4) (rev (con r::List.map (anchor lo) (seq 0 4))),true).
Definition diff w u v := merge (cp w) u (scalar (-1) v).
Definition ge w u v := match test w (diff w u v) with Some s=>0<=?s | _=>false end.
Definition closedb a := match marks a with []=>true | _=>false end.
Definition offset w lo i k a := if list_eq_dec N.eq_dec (marks a) (marks (mulR k (anchor lo i)))
  then Some (diff w (poly a) (scalar k (poly lo))) else None.
Definition near w lo hi i k a := match offset w lo i k a with Some u=>
  ge w (poly hi) u && ge w u (scalar (-1) (poly hi)) | _=>false end.
Definition last_near w lo hi e := existsb (fun k=>near w lo hi 4 k e) [1;3;9].
Definition exit_cut w lo hi r x gs := match gs with [a;b;c;d;e]=>
  if closedb x && ge w (poly x) (poly (con 92170)) then
    if 0<?r then
      if ge w (poly hi) (poly x) && near w lo hi 0 1 a && near w lo hi 1 1 b &&
        near w lo hi 2 1 c && near w lo hi 3 1 d && last_near w lo hi e
      then Some w else None
    else let spaced:=fun j k=>ge w (poly k) (scalar (3^100) (poly j)) in
      if forallb closedb gs && ge w (poly a) (poly x) && ge w (poly a) (poly lo)
        && spaced a b && spaced b c && spaced c d && spaced d e then
        let? q:=quotient w a 20 in let? (ub,t):=scale3 w q (con 1) in
        if ge t (poly ub) (poly e) then Some t else None else None
    else None | _=>None end.
Definition band L H (ws:list N) i k t :=
  let z:=k*(L+Z.of_N (nth i ws 0%N)) in z-H<=t<=z+H.
Definition result L H r ws x gs := match gs with [a;b;c;d;e]=>
  92170<=x /\ (if 0<?r then x<=H /\ band L H ws 0 1 a /\ band L H ws 1 1 b /\
    band L H ws 2 1 c /\ band L H ws 3 1 d /\ (exists k, 1<=k<=9 /\ band L H ws 4 k e)
  else x<=a /\ L<=a /\ 3^100*a<=b /\ 3^100*b<=c /\ 3^100*c<=d /\
    3^100*d<=e /\ e<=3^(a/20)) | _=>False end.
Definition zframe x gs := era false (rhs Z Z.to_nat (M5Return.digits 1 x (rev gs)) true).
Definition parameter L ws i := L+Z.of_N (nth i ws 0%N).
Definition source L r ws := if r=?0 then era true (rhs Z Z.to_nat [] true) else
  if r<?0 then (if edge then era false 0inf else era true (rhs Z Z.to_nat [zz] false)) else
  zframe (parameter L ws 4) (r::List.map (parameter L ws) (seq 0 4)).
Definition lock b := let n:=Nat.pred (count b) in
  if Nat.eqb (count b) (S n) then let? _:=check_book b in
    let? t:=booked (def b) (cut (point b) n) (S n) in Some (W b t true) else None.
(* The first run proposes a book; only the second, frozen run matters.
   A successful lookup verifies the identity of the exponent it returns.
   There is no soundness obligation for how the binary search chose it. *)
Definition validw w xs := valid (cp w) (def (bk w)) (N.of_nat (count (bk w))) xs.
Definition ex w := exp (def (bk w)).
Lemma lock_ok b w : lock b=Some w -> bk w=b /\ locked w=true /\ exists xs,validw w xs /\
  forall i k r, 0<k -> ask (memo w) i k=Some r -> r=3^ex w i mod k.
Proof.
  unfold lock,check_book. set (n:=Nat.pred (count b)).
  destruct (Nat.eqb _ _) eqn:E; [apply Nat.eqb_eq in E|discriminate].
  destruct (build _ _ _) as [xs|] eqn:B; [|discriminate].
  destruct (booked _ _ _) as [t|] eqn:T; inversion 1; subst.
  split; [reflexivity|split; [reflexivity|]]. exists xs; split.
  - unfold validw,cp; cbn [bk]. rewrite E; now apply build_ok.
  - eapply atlas_cache; eassumption.
Qed.
Section Frozen.
Variables (w:world) (xs:list N). Hypotheses (F:locked w=true) (V:validw w xs).
Local Notation es := (ex w).
Local Notation total := (sum (fun i=>3^es i)).
Lemma e0 : es 0%N=0. Proof. apply V. Qed.
Lemma lookup_ok x i : lookup (bk w) x=Some i -> ev es x=es i.
Proof.
  unfold lookup. destruct (seek _ _ _ _ _) as [[j|j]|]; try discriminate.
  destruct (N.ltb _ _) eqn:I; [apply N.ltb_lt in I|discriminate].
  destruct (cmp _ _ _ _ _) as [[|p|p]|] eqn:C; inversion 1; subst.
  destruct V as [L [E Facts]]. specialize (Facts _ I) as [T _].
  apply (cmp_ok _ _ _ _ _ _ _ _ L E) in C. unfold sound_at in T; unfold ex; lia.
Qed.
Lemma lit_ok a k : literal a=Some k -> closed es a=k /\ marks a=[].
Proof.
  destruct a as [[|m ms] [|[[|i] c] ts]]; cbn [literal marks poly]; try discriminate.
  - inversion 1; subst. unfold closed; cbn [sum poly]; rewrite Zdiv_0_l; auto.
  - destruct ts; [|discriminate]. inversion 1; subst; split; [|reflexivity].
    unfold closed; cbn [poly sum]; now rewrite e0,Z.pow_0_r,Z.mul_1_r,Z.add_0_r.
Qed.
Lemma node_ok a : ev es (node a)=closed es a.
Proof.
  unfold node. destruct (literal a) eqn:E; [symmetry; now apply lit_ok|].
  unfold ev,exponent_value,fraction,closed; reflexivity.
Qed.
Lemma unnode_ok e : closed es (unnode e)=ev es e.
Proof.
  destruct e; [|reflexivity]. cbn [unnode]. unfold closed; rewrite con_total by apply e0.
  rewrite Z.mul_comm,Z.div_mul; [reflexivity|pose proof dpos; lia].
Qed.
Lemma plus_int a q : wf es q=true -> closed es (plus w a q)=closed es a+closed es q.
Proof.
  intros H; apply has in H as [_ Q]. unfold plus,closed at 1; cbn [addR poly].
  rewrite sum_merge,Q,Z.mul_comm,Z.div_add by (pose proof dpos; lia). reflexivity.
Qed.
Lemma translate_ok q ts us t : wf es q=true -> translate w q ts=Some (us,t) ->
  t=w /\ total us=3^closed es q*total ts.
Proof.
  intros Q. revert us t. induction ts as [|[i c] ts IH]; intros us t; cbn [translate].
  - inversion 1; cbn; rewrite Z.mul_0_r; auto.
  - destruct (N.ltb _ _) eqn:I; [apply N.ltb_lt in I|discriminate].
    unfold atom at 1; rewrite F.
    destruct (lookup _ _) as [j|] eqn:J; [|discriminate].
    destruct (translate _ _ _) as [[vs v]|] eqn:B; inversion 1; subst.
    destruct (IH _ _ eq_refl) as [-> Tail]. split; [reflexivity|]. cbn [sum]; rewrite Tail.
    apply lookup_ok in J. rewrite node_ok,plus_int, unnode_ok in J by assumption.
    destruct (proj2 (proj2 V) i I) as [D _]. change (es i=ev es (def (bk w) i)) in D.
    rewrite <-D in J; rewrite <-J,Z.pow_add_r; [ring|apply M5Atlas.nonneg; exact (cp w)|apply (proj1 (proj1 (has es q) Q))].
Qed.
Definition amount ws a := closed es a+Z.of_N (M5Return.dot ws (marks a)).
Lemma flat ws a : marks a=[] -> amount ws a=closed es a.
Proof. unfold amount; intros ->; destruct ws; cbn [M5Return.dot]; lia. Qed.
Lemma big_ok q x y t : wf es q=true -> wf es x=true -> big w q x=Some (y,t) ->
  t=w /\ wf es y=true /\ forall ws,amount ws y=3^amount ws q*amount ws x.
Proof.
  intros Q X; unfold big. destruct (marks q) eqn:Q0, (marks x) eqn:X0; try discriminate.
  destruct (translate _ _ _) as [[us v]|] eqn:T; inversion 1; subst.
  destruct (translate_ok _ _ _ _ Q T) as [-> U]; split; [reflexivity|].
  apply has in X as [P D]. assert (K:0<3^closed es q) by (apply Z.pow_pos_nonneg; [lia|apply has in Q; lia]).
  destruct (represents es (R [] us) (3^closed es q*closed es x)) as [W Y].
  - nia.
  - cbn [poly]. rewrite U,D; ring.
  - split; [exact W|]. intros; now rewrite !flat by auto.
Qed.
Theorem scale3_ok q x y t : wf es q=true -> wf es x=true -> scale3 w q x=Some (y,t) ->
  t=w /\ wf es y=true /\ forall ws,amount ws y=3^amount ws q*amount ws x.
Proof.
  intros Q X. unfold scale3. destruct (literal q) as [k|] eqn:C; [|now apply big_ok].
  destruct (k<?0) eqn:N; [discriminate|apply Z.ltb_ge in N].
  destruct (k<=?512); [|now apply big_ok]. inversion 1; subst.
  destruct (lit_ok q k C) as [L E]. pose proof (Z.pow_pos_nonneg 3 k ltac:(lia) N) as P.
  destruct (mul_ok es (3^k) x ltac:(lia) X) as [W Y].
  split; [reflexivity|split; [exact W|]]. intros; rewrite (flat _ q E),L.
  unfold amount. rewrite Y; cbn [mulR marks]; rewrite M5Return.dot_times,N2Z.inj_mul,Z2N.id by lia; ring.
Qed.
End Frozen.

(* Pack the single invariant "nonnegative integer" once. Looking at
   a proposal, at a scheduler hint, or at its cost requires no proof. *)
Definition seal {A} (p:A->Prop) (a:option A) (ok:forall x,a=Some x -> p x) : option {x|p x} :=
  match a as a' return (forall x,a'=Some x -> p x) -> option {x|p x} with
  | None=>fun _=>None | Some x=>fun f=>Some (exist _ x (f x eq_refl)) end ok.
Lemma unseal {A} p (a:option A) H b : seal p a H=Some b -> a=Some (proj1_sig b).
Proof. destruct a; inversion 1; reflexivity. Qed.
Definition safe w := locked w=true /\ (exists xs,validw w xs) /\
  forall i k r,0<k -> ask (memo w) i k=Some r -> r=3^ex w i mod k.
Lemma lock_safe b w : lock b=Some w -> safe w.
Proof. intros H; destruct (lock_ok _ _ H) as [_ [F [xs [V R]]]]; split; [exact F|]; split; eauto. Qed.
Section Verified.
Context (w:world) (S0:safe w).
Local Notation es := (ex w). Local Notation len := (M5Numbers.length es).
Local Notation repr := (@proj1_sig raw (fun a=>wf es a=true)).
Lemma root_zero : es 0%N=0. Proof. destruct S0 as [_ [[xs V] _]]; apply V. Qed.
Lemma sign_valid ts s : test w ts=Some s -> s=Z.sgn (sum (fun i=>3^es i) ts).
Proof. destruct S0 as [_ [[xs [L _]] _]]. apply (checked_sign_ok _ _ _ xs _ _ L). Qed.
Definition val ws (a:len) := integer es a ws.
Definition seed := constant es root_zero.
Lemma seed_val ws k:0<=k -> val ws (seed k)=k.
Proof.
  intro K;unfold val,integer,seed,constant;cbn [proj1_sig]. rewrite (proj2 (con_ok es root_zero _ (Z.le_max_l 0 k))).
  cbn [con marks M5Return.dot];lia.
Qed.
Definition rawpow (q x:len) := option_map fst (scale3 w (repr q) (repr x)).
Lemma rawpow_ok q x y : rawpow q x=Some y -> wf es y=true /\
  forall ws,amount w ws y=3^val ws q*val ws x.
Proof.
  destruct S0 as [L [[xs V] _]]. unfold rawpow.
  destruct (scale3 _ _ _) as [[a t]|] eqn:D; inversion 1; subst.
  now destruct (scale3_ok w xs L V _ _ _ _ (proj2_sig q) (proj2_sig x) D) as [_ H0].
Qed.
Lemma pow_wf q x y : rawpow q x=Some y -> wf es y=true.
Proof. intros; now apply (rawpow_ok q x y). Qed.
Definition pow q x := seal _ _ (pow_wf q x).
Fixpoint up n x := match n with O=>Some x | S k=>let? y:=pow x (seed 1) in up k y end.
Definition labelled (lo:len) i : len := exist _ (anchor (repr lo) i) (proj2_sig lo).
Fixpoint towerZ n k := match n with O=>k | S i=>towerZ i (3^k) end.
Lemma up_value ws n a b : up n a=Some b -> val ws b=towerZ n (val ws a).
Proof.
  revert a. induction n as [|n IH]; intros a; cbn [up towerZ]; [congruence|].
  destruct (pow _ _) as [y|] eqn:P; [|discriminate]. intros H; rewrite (IH _ H).
  apply unseal in P. destruct (rawpow_ok _ _ _ P) as [_ Y].
  change (val ws y) with (amount w ws (repr y)); now rewrite Y,(seed_val ws 1),Z.mul_1_r by lia.
Qed.
Local Notation total := (sum (fun i=>3^es i)).
Lemma ge_ok a b : ge w a b=true -> total b<=total a.
Proof.
  unfold ge. destruct (test _ _) as [s|] eqn:T; [|discriminate]. intro H; apply Z.leb_le in H.
  apply sign_valid in T. unfold diff in T; rewrite sum_merge,scalar_ok in T.
  pose proof (Z.sgn_spec (total a+ -1*total b)); lia.
Qed.
Lemma near_ok (a lo hi:len) i k ws : 0<=k -> near w (repr lo) (repr hi) i k (repr a)=true ->
  let center:=k*(closed es (repr lo)+Z.of_N (nth i ws 0%N)) in
  center-closed es (repr hi)<=val ws a<=center+closed es (repr hi).
Proof.
  intros K; unfold near,offset. destruct (list_eq_dec _ _ _) as [E|]; [|discriminate].
  rewrite andb_true_iff; intros [U L]. cbv zeta. apply ge_ok in U,L.
  unfold diff in U,L; rewrite sum_merge,!scalar_ok in U,L.
  pose proof (proj2_sig lo) as T; apply has in T as [_ T].
  pose proof (proj2_sig hi) as H; apply has in H as [_ H].
  pose proof (proj2_sig a) as A0; apply has in A0 as [_ A0].
  repeat rewrite scalar_ok in L. rewrite T,H,A0 in U. rewrite T,H,A0 in L.
  unfold val,integer; rewrite E.
  cbn [mulR marks anchor]; rewrite M5Return.dot_times,M5Return.dot_nth,N2Z.inj_mul,Z2N.id by lia.
  pose proof dpos; nia.
Qed.
Local Opaque towerZ.
Local Notation corner a := (closed es (repr a)).
Lemma num_den (a:len) : total (poly (repr a))=den*corner a.
Proof. apply has,proj2_sig. Qed.
Lemma ge_den u v a b : total u=den*a -> total v=den*b -> ge w u v=true -> b<=a.
Proof. intros U V H; apply ge_ok in H; rewrite U,V in H; pose proof dpos; nia. Qed.
Lemma ge_scaled (a b:len) k : ge w (poly (repr b)) (scalar k (poly (repr a)))=true -> k*corner a<=corner b.
Proof. eapply ge_den; [apply num_den|rewrite scalar_ok,num_den; ring]. Qed.
Lemma no_marks ws (a:len) : closedb (repr a)=true -> val ws a=corner a.
Proof. unfold closedb; destruct (marks _) eqn:E; [intros; apply flat; exact E|discriminate]. Qed.
Lemma amount0 a : amount w [] a=closed es a.
Proof. unfold amount; destruct (marks a); cbn [M5Return.dot]; lia. Qed.
Lemma upper_cap (a e:len) q ub t : quotient w (repr a) 20=Some q -> scale3 w q (con 1)=Some (ub,t) ->
  ge t (poly ub) (poly (repr e))=true -> corner e<=3^(corner a/20).
Proof.
  intros D J. destruct S0 as [F [[xs V] R]].
  destruct (divide_ok (cp w) es (proj1 (proj2 V)) _ R _ _ _ (proj2_sig a) D) as [W [Q _]].
  destruct (con_ok es (proj1 (proj2 V)) 1 ltac:(lia)) as [C One].
  destruct (scale3_ok _ _ F V _ _ _ _ W C J) as [-> [G T]].
  specialize (T []); rewrite !amount0,Q,One,Z.mul_1_r in T.
  apply has in G as [_ G]. eapply ge_den; [now rewrite <-T|apply num_den].
Qed.
Theorem exit_ok lo hi r x gs t ws :
  exit_cut w (repr lo) (repr hi) r (repr x) (List.map repr gs)=Some t ->
  result (corner lo) (corner hi) r ws (val ws x) (List.map (val ws) gs).
Proof.
  destruct gs as [|a [|b [|c [|d [|e [|h rest]]]]]]; try discriminate.
  cbn [List.map exit_cut result]. destruct (closedb _ && _) eqn:X; [|discriminate].
  apply andb_true_iff in X as [X P]. rewrite (no_marks ws x X).
  assert (LB:92170<=corner x) by (eapply ge_den; [apply num_den|apply con_total,root_zero|exact P]).
  destruct (0<?r); [|clear P X].
  - destruct (_ && _) eqn:T; [|discriminate]. intros _. repeat rewrite andb_true_iff in T.
    destruct T as [[[[[H A] B] C] D] E]. split; [exact LB|]. split.
    + eapply ge_den; [apply num_den|apply num_den|exact H].
    + unfold last_near in E;apply existsb_exists in E as (k & K & E).
      assert (V:1<=k<=9) by (cbn in K;intuition lia).
      unfold band; repeat apply conj; try solve [eapply near_ok;[lia|eassumption]].
      exists k;split;[exact V|eapply near_ok;[lia|exact E]].
  - destruct (_ && _) eqn:T; [|discriminate]. repeat rewrite andb_true_iff in T.
    destruct T as [[[[[[N A] B] C] D] E] G]. cbn [forallb] in N; repeat rewrite andb_true_iff in N.
    destruct N as [Na [Nb [Nc [Nd [Ne _]]]]].
    rewrite (no_marks ws a Na),(no_marks ws b Nb),(no_marks ws c Nc),(no_marks ws d Nd),(no_marks ws e Ne).
    destruct (quotient _ _ _) as [q|] eqn:Q; [|discriminate].
    destruct (scale3 _ _ _) as [[ub v]|] eqn:J; [|discriminate].
    destruct (ge v _ _) eqn:Cap; [|discriminate]. intros _. repeat split; try exact LB.
    all: try (eapply ge_den; [apply num_den|apply num_den|eassumption]).
    all: try (apply ge_scaled; assumption).
    eapply upper_cap; eassumption.
Qed.
Lemma labelled_val lo i ws : val ws (labelled lo i)=parameter (corner lo) ws i.
Proof. unfold val,integer,parameter,labelled; cbn [proj1_sig marks anchor].
  now rewrite M5Return.dot_nth. Qed.
End Verified.
End Family.
End M5Outer.

Module M5Fast.
Import ListNotations M5Clock M5Replay M5Numbers M5Atlas.
Local Open Scope Z_scope.
Local Notation "'let?' x ':=' a 'in' b" := (match a with Some x=>b | None=>None end)
  (at level 200, x pattern, a at level 100, b at level 200, right associativity).

(* Only the exponent book is exported to the certified checker. No tape,
   lower bound, concrete value or return decision from this pass is trusted. *)
Module O := M5Outer.
Inductive gap := C (n:Z) | B (base:raw) (offset room:Z).
Definition credit := Eval vm_compute in (2^256).
Definition bump w a k := if k=?0 then a else O.plus w a (con k).
Definition raw_of w a := match a with C k=>con k | B b k _=>bump w b k end.
Definition pack w a := match O.literal a with
 | Some k=>C k | None=>B a 0 (match O.sub w a (con credit) with Some _=>credit |None=>0 end) end.
Definition shift a k := match a with C v=>C (v+k) | B b d l=>B b (d+k) l end.
Definition plus w a b := match a,b with C k,t|t,C k=>shift t k
 | _,_=>pack w (O.plus w (raw_of w a) (raw_of w b)) end.
Definition scale k a := match a with C v=>C (k*v) | B b d l=>
 if k=?0 then C 0 else if k=?1 then a else B (mulR k b) (k*d) (k*l) end.
Definition minus w a b := match a,b with
 | C n,C k=>if k<=?n then Some (C (n-k)) else None
 | B _ d l,C k=>if k<=?l+d then Some (shift a (-k))
   else option_map (pack w) (O.sub w (raw_of w a) (con k))
 | _,_=>option_map (pack w) (O.sub w (raw_of w a) (raw_of w b)) end.
Definition same w a b := match a,b with C x,C y=>x=?y
 | B x k _,B y j _=>if k=?j then eqR x y else eqR (raw_of w a) (raw_of w b)
 | _,_=>false end.
Definition ops w := Op gap C (plus w) scale (minus w) (same w)
  (fun a=>match a with C k=>k | _=>credit end).
Definition div w a k := match a with C n=>if 0<?k then Some (C (n/k)) else None
 | _=>option_map (pack w) (O.quotient w (raw_of w a) k) end.
Definition marked a := match a with B b _ _=>match marks b with []=>false|_=>true end | _=>false end.
Definition before w a k b j := match a,b with
 | C x,C y=>Some (j*x <? k*y)
 | C x,B _ d l=>if j*x <? k*(l+d) then Some true else None
 | B _ d l,C y=>if k*y <=? j*(l+d) then Some false else None
 | B x _ _,B y _ _=>match poly x,poly y with
   | (i,_)::_,(h,_)::_=>let d:=O.cp w i-O.cp w h in
       if cap<=?Z.abs d then Some (d<?0) else None
   | _,_=>None end end.
Definition earlier w a k b j := match before w a k b j with Some r=>Some r | None=>
   let? s:=O.test w (merge (O.cp w) (scalar j (poly (raw_of w a)))
                              (scalar (-k) (poly (raw_of w b)))) in Some (s<?0) end.
Fixpoint best w ds cur := match ds with []=>Some cur | (a,k)::us=>
  if marked a then best w us cur else match cur with None=>best w us (Some (a,k))
  | Some (b,j)=>let? lt:=earlier w a k b j in best w us (if lt then Some (a,k) else cur) end end.
Definition limit w ds := let? c:=best w ds None in match c with Some (a,k)=>div w a k
  | None=>match ds with [(a,1)]=>Some a | _=>None end end.
Definition jump w q x k := let? (a,t):=O.jump w (raw_of w q) (raw_of w x) (raw_of w k) in
  Some (pack t a,t).
Definition move edge w (s:@state gap) :=
  let cut:=O.cut_state (ops w) s in
  match (match cut with Some(x,gs)=>O.x3 (ops w) (limit w) (jump w) x gs | _=>None end) with
  | Some u=>Some u | _=>let? u:=O.regular edge (ops w) (limit w) s in Some (u,w) end.
Definition start edge w lo r := let '(h,ts,e):=O.initial edge lo r in
  (h,List.map (M5Return.on_tok (pack w)) ts,e).
Definition finish w lo hi r (s:@state gap) := let? (x,gs):=O.cut_state (ops w) s in
  match gs with [_;_;_;_;_]=>O.exit_cut w lo hi r (raw_of w x) (List.map (raw_of w) gs) | _=>None end.
Fixpoint walk edge fuel w lo hi r s := match fuel with O=>None | S n=>
  match finish w lo hi r s with Some t=>Some (O.bk t) | _=>
    let? (v,t):=move edge w s in walk edge n t lo hi r v end end.
Definition discover edge r fuel := let? (lo,hi,w):=O.heights edge in
  walk edge fuel w lo hi r (start edge w lo r).
End M5Fast.

Module CacheLaws.
Import ListNotations M5Powers M5Numbers M5Atlas M5Fast.
Local Open Scope Z_scope.
Local Unset Lia Cache. Local Unset Nia Cache.
Module O:=M5Outer.
Section Frozen.
Variable w:O.world. Hypothesis S:O.safe w.
Local Notation es:=(O.ex w).
Local Notation total:=(M5Powers.sum (fun i=>3^es i)).
(* A length is a constant or a linear form plus a signed offset.
   Only the constant part needs to cover outstanding debits. *)
Definition good a:=match a with C n=>0<=n |B b d l=>wf es b=true /\ 0<=l<=closed es b /\ 0<=l+d end.
Lemma zero:es 0%N=0. Proof. exact (O.root_zero w S). Qed.
Variable ws:M5Return.lin.
Local Notation amt:=(O.amount w ws).
Definition value a:=match a with C n=>n|B b d _=>amt b+d end.
Lemma raw_spec a : good a -> wf es (raw_of w a)=true /\ amt (raw_of w a)=value a.
Proof.
  destruct a as [n|b d l];cbn [good raw_of value].
  - rewrite O.flat by reflexivity; apply con_ok,zero.
  - intros (W & L & D);unfold bump;destruct (Z.eqb_spec d 0) as [->|E];[now rewrite Z.add_0_r|].
    apply has in W as [_ T].
    destruct (represents es (O.plus w b (con d)) (closed es b+d) ltac:(lia)) as [A B].
    { cbn [O.plus addR poly];rewrite sum_merge,con_total,T by apply zero;ring. }
    split;[assumption|]. unfold O.amount;rewrite B. replace (marks (O.plus w b (con d))) with (marks b) by
      (cbn [O.plus addR marks con];destruct (marks b);reflexivity). lia.
Qed.
Lemma diff_spec a b c : wf es a=true -> wf es b=true -> O.sub w a b=Some c ->
  wf es c=true /\ amt c=amt a-amt b.
Proof.
  intros A B E. destruct (sub_ok (O.cp w) es (O.test w) (O.sign_valid w S) _ _ _ A B E) as [W [D T]].
  specialize (T ws); unfold O.amount; split;[assumption|lia].
Qed.
Lemma pack_spec a : wf es a=true -> good (pack w a) /\ value (pack w a)=amt a.
Proof.
  intros A. pose proof (proj1 (proj1 (has es a) A)) as N. unfold pack.
  destruct (O.literal a) as [k|] eqn:C.
  { destruct S as [_ [[xs V] _]]. destruct (O.lit_ok w xs V _ _ C) as [E M].
    cbn [good value];rewrite O.flat by exact M;lia. }
  destruct (O.sub w a (con credit)) as [b|] eqn:E; cbn [good value];[|intuition lia].
  assert (P:0<=credit) by discriminate.
  destruct (con_ok es zero _ P) as [B T].
  destruct (sub_ok _ _ _ (O.sign_valid w S) _ _ _ A B E) as [W [D _]].
  apply has in W; intuition lia.
Qed.
Lemma add_amt a b : wf es a=true -> wf es b=true ->
  wf es (O.plus w a b)=true /\ amt (O.plus w a b)=amt a+amt b.
Proof.
  intros A B;destruct (add_ok (O.cp w) es _ _ A B) as [W T].
  split;[assumption|]. unfold O.amount,O.plus;rewrite T;cbn [addR marks];rewrite M5Return.dot_plus;lia.
Qed.
Lemma add_spec a b : good a -> good b -> good (plus w a b) /\ value (plus w a b)=value a+value b.
Proof.
  destruct a as [i|a d l],b as [j|b e h];cbn [plus shift good value];try (intuition lia).
  intros A H. destruct (raw_spec (B a d l) A) as [W D],(raw_spec (B b e h) H) as [Y E].
  destruct (add_amt _ _ W Y) as [Q T]. destruct (pack_spec _ Q) as [G V].
  split;[exact G|]. now rewrite V,T,D,E.
Qed.
Lemma nonneg a : good a -> 0<=value a.
Proof. destruct a;cbn [good value];unfold O.amount;intuition lia. Qed.
Lemma scale_spec k a : 0<=k -> good a -> good (scale k a) /\ value (scale k a)=k*value a.
Proof.
  intros K;destruct a as [n|b d l];cbn [scale good value];[intros;split;nia|].
  intros (W & P & Q). destruct (Z.eqb_spec k 0) as [->|];[cbn [good value];lia|].
  destruct (Z.eqb_spec k 1) as [->|];[cbn [good value];intuition lia|].
  destruct (mul_ok es k b K W) as [H V]. cbn [good value];unfold O.amount;rewrite V.
  cbn [mulR marks];rewrite M5Return.dot_times,N2Z.inj_mul,Z2N.id by lia;intuition nia.
Qed.
Lemma slow_minus a b c : good a -> good b ->
  option_map (pack w) (O.sub w (raw_of w a) (raw_of w b))=Some c ->
  good c /\ value c=value a-value b.
Proof.
  intros A B. destruct (raw_spec a A) as [U D],(raw_spec b B) as [V E].
  destruct (O.sub _ _ _) as [t|] eqn:F;inversion 1;subst.
  destruct (diff_spec _ _ _ U V F) as [G T].
  destruct (pack_spec _ G) as [J V0];split;[exact J|lia].
Qed.
Lemma minus_spec a b c : good a -> good b -> minus w a b=Some c ->
  good c /\ value c=value a-value b.
Proof.
  destruct a as [x|a d l],b as [y|b e h];try apply slow_minus.
  - cbn [minus];destruct (Z.leb_spec y x);try discriminate;intros A B [= <-];cbn [good value];lia.
  - cbn [minus];destruct (Z.leb_spec y (l+d));[|apply (slow_minus (B a d l) (C y))].
    intros A B [= <-];cbn [good shift value] in *;intuition lia.
Qed.
Lemma eq_raw a b : eqR a b=true -> a=b.
Proof. destruct a as [m u],b as [n v];unfold eqR;cbn [marks poly].
  destruct (list_eq_dec N.eq_dec m n),(list_eq_dec pair_eq u v);congruence. Qed.
Lemma same_spec a b : good a -> good b -> same w a b=true -> value a=value b.
Proof.
  intros A G;destruct a as [x|a d l],b as [y|b e h];cbn [same value];try discriminate.
  - apply Z.eqb_eq.
  - destruct (Z.eqb_spec d e) as [->|N]. { intro E;apply eq_raw in E;now subst. }
    intro E;apply eq_raw in E; destruct (raw_spec _ A) as [_ U],(raw_spec _ G) as [_ V].
    rewrite E in U;cbn [value] in U,V;lia.
Qed.
Lemma quotient_spec a k b : good a -> div w a k=Some b -> good b.
Proof.
  intros G;destruct a as [x|a d l];cbn [div].
  - destruct (Z.ltb_spec 0 k);try discriminate;intros [= <-];apply Z.div_pos;auto.
  - destruct (O.quotient _ _ _) as [q|] eqn:Q;intros H;inversion H;subst.
    destruct (raw_spec _ G) as [W D].
    destruct (divide_ok (O.cp w) es zero _ (proj2 (proj2 S)) _ _ _ W Q) as [A [_ [_ E]]].
    exact (proj1 (pack_spec _ A)).
Qed.
Lemma jump_spec q x k y t : good q -> good x -> good k -> jump w q x k=Some (y,t) ->
  good y /\ value y=3^value q*(value x+value k)-value k.
Proof.
  intros Q X K;destruct (raw_spec _ Q) as [W D],(raw_spec _ X) as [U E],(raw_spec _ K) as [H I].
  destruct (add_amt _ _ U H) as [G T]. unfold jump,O.jump.
  destruct (O.scale3 _ _ _) as [[a v]|] eqn:P;[|discriminate].
  pose proof S as [L [[xs V] _]].
  destruct (O.scale3_ok w xs L V _ _ _ _ W G P) as [-> [A F]].
  destruct (O.sub _ _ _) as [b|] eqn:C;inversion 1;subst.
  destruct (diff_spec _ _ _ A H C) as [B R]. destruct (pack_spec _ B) as [Y Z].
  split;[exact Y|]. now rewrite Z,R,F,T,D,E,I.
Qed.
End Frozen.
End CacheLaws.

Module M5Frozen.
Import ListNotations M5Clock M5Replay M5Numbers CacheLaws.
Local Open Scope Z_scope.
Local Notation "'let?' x ':=' a 'in' b" := (match a with Some x=>b | None=>None end)
  (at level 200, x pattern, a at level 100, b at level 200, right associativity).
Module O:=M5Outer. Module F:=M5Fast.
Section Readback.
Variable w:O.world. Hypothesis S0:O.safe w.
Local Notation es:=(O.ex w). Definition item:={x|good w x}.
Local Notation get:=(@proj1_sig F.gap (good w)).
Local Notation ok:=(@proj2_sig F.gap (good w)).
Definition V ws (a:item):=value w ws (get a).
Definition K k:item:=exist _ (F.C (Z.max 0 k)) (Z.le_max_l 0 k).
(* These projections belong inside opaque proofs. In native reduction
   the implicit arguments of proj1 include the INTEGER VALUE equations,
   which can otherwise demand a literal evaluation of an exponential tower. *)
Lemma plus_good (a b:item):good w (F.plus w (get a) (get b)).
Proof. exact (proj1 (add_spec w S0 [] _ _ (ok a) (ok b))). Qed.
Lemma scale_good k (a:item):good w (F.scale (Z.max 0 k) (get a)).
Proof. exact (proj1 (scale_spec w [] _ _ (Z.le_max_l 0 k) (ok a))). Qed.
Lemma minus_good (a b:item) c:F.minus w (get a) (get b)=Some c -> good w c.
Proof. intro E;exact (proj1 (minus_spec w S0 [] _ _ c (ok a) (ok b) E)). Qed.
Definition plus (a b:item):item:=exist _ _ (plus_good a b).
Definition scale k (a:item):item:=exist _ _ (scale_good k a).
Definition minus (a b:item):=O.seal _ _ (minus_good a b).
Definition ops:=Op item K plus scale minus (fun a b=>F.same w (get a) (get b))
  (fun a=>match get a with F.C n=>n | _=>F.credit end).
Lemma model ws:Model ops (V ws).
Proof.
  constructor;cbn [ops num add mul M5Replay.minus same V].
  - intros;apply nonneg,ok.
  - intros;unfold V,K;cbn [proj1_sig value];lia.
  - intros;apply (proj2 (add_spec w S0 ws _ _ (ok _) (ok _))).
  - intros k a H;unfold V,scale;cbn [proj1_sig];rewrite (proj2 (scale_spec _ ws _ _ (Z.le_max_l 0 k) (ok a))),Z.max_r by lia;reflexivity.
  - intros a b c E;apply O.unseal in E;exact (proj2 (minus_spec w S0 ws _ _ _ (ok a) (ok b) E)).
  - intros a b;apply same_spec;apply S0 || apply ok.
Qed.
(* The chooser need not prove its proposal is maximal: the actual
   batch checks each debit, including the last one, before proceeding. *)
Fixpoint best (ds:list (item*Z)) (cur:option (item*Z)):=match ds with []=>Some cur | (a,k)::ts=>
  if F.marked (get a) then best ts cur else match cur with None=>best ts (Some (a,k)) | Some (b,j)=>
  let? lt:=F.earlier w (get a) k (get b) j in best ts (if lt then Some (a,k) else cur) end end.
Definition choose ds:=let? cand:=best ds None in match cand with
  | Some (a,k)=>O.seal _ _ (fun b=>quotient_spec w S0 [] _ k b (ok a))
  | None=>match ds with [(a,1)]=>Some a | _=>None end end.
Definition jump q x k:=option_map fst (F.jump w (get q) (get x) (get k)).
Lemma jump_ok q x k y : jump q x k=Some y ->
  good w y /\ forall ws,value w ws y=3^V ws q*(V ws x+V ws k)-V ws k.
Proof.
  unfold jump;destruct (F.jump _ _ _ _) as [[z t]|] eqn:D;intros [= <-].
  split;[exact (proj1 (jump_spec w S0 [] _ _ _ _ _ (ok q) (ok x) (ok k) D))|].
  intros ws;exact (proj2 (jump_spec w S0 ws _ _ _ _ _ (ok q) (ok x) (ok k) D)).
Qed.
Lemma jump_good q x k y:jump q x k=Some y -> good w y.
Proof. apply jump_ok. Qed.
Definition leap q x k:=let? y:=O.seal _ _ (jump_good q x k) in Some (y,tt).
Definition step edge:=O.step edge ops choose leap.
Lemma step_ok edge f ws s t:step edge s=Some t -> config (V ws) s -[table edge f]->+ config (V ws) t.
Proof.
  eapply O.step_ok;[apply model|]. intros q x k y u;unfold leap.
  destruct (O.seal _ _ _) eqn:D;[|discriminate]. intros [= <- <-].
  apply O.unseal in D;apply (proj2 (jump_ok _ _ _ _ D)).
Qed.
Lemma old_wf (a:item):wf es (F.raw_of w (get a))=true.
Proof. exact (proj1 (raw_spec w S0 [] _ (ok a))). Qed.
Definition old (a:item):length es:=exist _ _ (old_wf a).
Lemma old_val ws a:O.val w ws (old a)=V ws a.
Proof. exact (proj2 (raw_spec w S0 ws _ (ok a))). Qed.
Lemma bring_good (a:length es):good w (F.pack w (proj1_sig a)).
Proof. exact (proj1 (pack_spec w S0 [] _ (proj2_sig a))). Qed.
Definition bring (a:length es):item:=exist _ _ (bring_good a).
Lemma bring_val ws a:V ws (bring a)=O.val w ws a.
Proof. exact (proj2 (pack_spec w S0 ws _ (proj2_sig a))). Qed.
Local Notation corner a:=(closed es (proj1_sig a)).
Definition finish (lo hi:length es) r s :=
  let? (x,gs):=O.checked_cut ops s in
  O.exit_cut w (proj1_sig lo) (proj1_sig hi) r (proj1_sig (old x))
    (List.map (fun a=>proj1_sig (old a)) gs).
Lemma finish_ok ws lo hi r s t:finish lo hi r s=Some t ->
  exists x gs,config (V ws) s=O.zframe x gs /\ O.result (corner lo) (corner hi) r ws x gs.
Proof.
  unfold finish;destruct (O.checked_cut ops s) as [[x gs]|] eqn:C;[|discriminate].
  intro H;exists (V ws x),(List.map (V ws) gs);split.
  - rewrite (O.checked_cut_ok _ _ (model ws) _ _ _ C).
    unfold O.section,config,O.zframe,rhs;rewrite M5Return.mapped,M5Return.map_digits,map_rev.
    rewrite (vn _ _ (model ws)) by lia;reflexivity.
  - pose proof (O.exit_ok w S0 lo hi r (old x) (List.map old gs) t ws ) as R.
    rewrite !map_map in R. specialize (R H);rewrite old_val in R. exact (eq_ind _ (O.result _ _ r ws (V ws x)) R _ (map_ext _ _ (old_val ws) gs)).
Qed.
(* Every few thousand steps replace proofs of nonnegativity by fresh
   witnesses referring only to the current data, so earlier states can
   be collected even under native_compute. *)
Definition verify a := match a with
  | F.C k => 0<=?k
  | F.B b d l => (0<=?l) && (0<=?l+d) && O.ge w (poly b) (poly (con l)) &&
    match M5Powers.numres (M5Atlas.ask (O.memo w)) (poly b) M5Powers.den with Some 0=>true | _=>false end
  end.
Lemma verify_ok a:verify a=true -> good w a.
Proof.
  destruct a as [k|b d l];cbn [verify good];[apply Z.leb_le|].
  rewrite !andb_true_iff,!Z.leb_le; intros [[[P D] T] E].
  destruct (M5Powers.numres _ _ _) as [[|p|p]|] eqn:R;try discriminate.
  apply (O.ge_ok w S0) in T. rewrite con_total in T by apply (O.root_zero w S0).
  apply (M5Powers.numres_ok (fun i=>3^es i) _ _ _ _ M5Powers.dpos (proj2 (proj2 S0))) in R.
  pose proof M5Powers.dpos. split;[unfold wf;rewrite andb_true_iff,Z.leb_le,Z.eqb_eq;nia|].
  unfold closed;split;[split;[exact P|apply Z.div_le_lower_bound;nia]|exact D].
Qed.
Definition fresh a:item:=match Bool.bool_dec (verify (get a)) true with
  | Specif.left pf=>exist _ (get a) (verify_ok _ pf) | _=>a end.
Lemma fresh_val ws a:V ws (fresh a)=V ws a.
Proof. unfold fresh;destruct (Bool.bool_dec _ _);reflexivity. Qed.
Definition refresh (s:@state item) := let '(h,u,e):=s in (h,List.map (M5Return.on_tok fresh) u,e).
Lemma refresh_val ws s:config (V ws) (refresh s)=config (V ws) s.
Proof.
  destruct s as [[h u] e];unfold refresh,config,rhs;rewrite (M5Return.mapped (V ws) _ _),(M5Return.mapped (V ws) u _),map_map.
  assert (H:List.map (fun x=>M5Return.on_tok (V ws) (M5Return.on_tok fresh x)) u =
    List.map (M5Return.on_tok (V ws)) u).
  { apply map_ext;intros [| |a];cbn [M5Return.on_tok];now rewrite ?fresh_val. }
  now rewrite H.
Qed.
Definition chunk := Z.to_nat 4095.
Fixpoint run edge n j lo hi r s:=match n with O=>false | S k=>
  match finish lo hi r s with Some _=>true | None=>match step edge s with
    Some u=>match j with O=>run edge k chunk lo hi r (refresh u)
                        | S i=>run edge k i lo hi r u end | _=>false end end end.
Lemma run_ok edge f ws n j lo hi r s:run edge n j lo hi r s=true ->
  exists x gs,config (V ws) s -[table edge f]->* O.zframe x gs /\ O.result (corner lo) (corner hi) r ws x gs.
Proof.
  revert j s;induction n as [|n IH];[discriminate|];intros j s;cbn [run].
  destruct (finish lo hi r s) eqn:E.
  - intros _;destruct (finish_ok ws _ _ _ _ _ E) as (x & gs & T & R).
    exists x,gs;split;[rewrite T;apply evstep_refl|exact R].
  - destruct (step edge s) as [u|] eqn:J;[|discriminate]. intro H.
    destruct j;specialize (IH _ _ H);try rewrite refresh_val in IH.
    all: destruct IH as (x & gs & T & R);exists x,gs;split;[|exact R];
      eapply evstep_trans;[apply progress_evstep;eapply step_ok;exact J|exact T].
Qed.
Definition begin_at (edge:bool) lo (r:Z):@state item:=if r=?0 then (true,[],true) else
  if r<?0 then (if edge then (false,[],false) else (true,[zz],false))
  else let param i:=bring (O.labelled w lo i) in
    O.section ops (param 4%nat) (K r::List.map param (seq 0 4)).
Lemma begin_val edge lo r ws : config (V ws) (begin_at edge lo r)=O.source edge (corner lo) r ws.
Proof.
  unfold begin_at,O.source. destruct (r=?0); [reflexivity|]. destruct (r<?0) eqn:E;[destruct edge;reflexivity|].
  apply Z.ltb_ge in E. unfold O.section,config,O.zframe,rhs.
  rewrite M5Return.mapped,M5Return.map_digits,map_rev.
  cbn [seq List.map]. change K with (num ops).
  rewrite !bring_val,!O.labelled_val,!(vn _ _ (model ws)) by lia;reflexivity.
Qed.
Local Notation seed:=(O.seed w S0).
Definition accepts edge r n:=match O.up w S0 (O.depth edge) (seed 4500),O.up w S0 (O.depth edge) (seed 3600) with
  |Some lo,Some hi=>run edge n chunk lo hi r (begin_at edge lo r)|_,_=>false end.
Lemma floor_value edge k a:0<=k -> O.up w S0 (O.depth edge) (seed k)=Some a ->
  corner a=O.towerZ (O.depth edge) k.
Proof. intros K0 U;pose proof (O.up_value w S0 [] _ _ _ U) as E.
  change (O.amount w [] (proj1_sig a)=O.towerZ (O.depth edge) (O.val w [] (seed k))) in E.
  now rewrite O.amount0,(O.seed_val w S0 []) in E by lia.
Qed.
Lemma accepts_ok edge f ws r n: accepts edge r n=true ->
  exists x gs,O.source edge (O.towerZ (O.depth edge) 4500) r ws -[table edge f]->* O.zframe x gs /\
    O.result (O.towerZ (O.depth edge) 4500) (O.towerZ (O.depth edge) 3600) r ws x gs.
Proof.
  unfold accepts;destruct (O.up w S0 (O.depth edge) (seed 4500)) as [lo|] eqn:L;[|discriminate].
  destruct (O.up w S0 (O.depth edge) (seed 3600)) as [hi|] eqn:H;[|discriminate]. intro C.
  pose proof (run_ok edge f ws _ _ _ _ _ _ C) as R.
  rewrite (begin_val _ _ _ ws),(floor_value edge 4500 lo ltac:(lia) L),(floor_value edge 3600 hi ltac:(lia) H) in R.
  exact R.
Qed.
End Readback.
Definition check edge r n:=match F.discover edge r n with None=>false | Some b=>
  match O.seal _ _ (O.lock_safe b) with Some (exist _ w p)=>accepts w p edge r n | _=>false end end.
Lemma sound edge f ws r n: check edge r n=true ->
  exists x gs,O.source edge (O.towerZ (O.depth edge) 4500) r ws -[table edge f]->* O.zframe x gs /\
    O.result (O.towerZ (O.depth edge) 4500) (O.towerZ (O.depth edge) 3600) r ws x gs.
Proof.
  unfold check;destruct (F.discover _ _ _);[|discriminate].
  destruct (O.seal _ _ _) as [[w p]|];[now apply accepts_ok|discriminate].
Qed.
End M5Frozen.

(* The infinite part needs just five gaps. Old gaps lose q times
   successive powers of four and rotate one place to the left. *)
Module M5Cycle.
Section Family.
Variable edge:bool.
Import ListNotations M5Clock M5Outer.
Local Open Scope Z_scope.
Local Unset Lia Cache. Local Unset Nia Cache.
Definition L:=towerZ (depth edge) 4500. Definition H:=towerZ (depth edge) 3600.
Definition K:=3^100. Definition bias:=14288527.
Lemma exp_gap a b : 0<=a -> a+10<=b -> 1000*3^a<=3^b.
Proof.
  intros A B. pose proof (Z.pow_le_mono_r 3 _ _ ltac:(lia) B) as T.
  rewrite Z.pow_add_r in T by lia. change (3^10) with 59049 in T.
  pose proof (Z.pow_pos_nonneg 3 a ltac:(lia) A); lia.
Qed.
Lemma keep n a b : 1000000000<=a -> 1000*a<=b ->
  1000000000<=towerZ n a /\ 1000*towerZ n a<=towerZ n b.
Proof.
  revert a b. induction n as [|n IH]; intros a b A B; cbn [towerZ]; [lia|].
  apply IH; [pose proof (Z.pow_gt_lin_r 3 a ltac:(lia) ltac:(lia)); lia|apply exp_gap; lia].
Qed.
Lemma sizes_gen n a b : 20<=a -> a+10<=b ->
  1000000000<=towerZ (S n) a /\ 1000*towerZ (S n) a<=towerZ (S n) b.
Proof.
  intros A B. change (1000000000<=towerZ n (3^a) /\ 1000*towerZ n (3^a)<=towerZ n (3^b)).
  refine (keep n (3^a) (3^b) _ _).
  - refine (Z.le_trans _ (3^20) _ _ _).
    + apply Z.leb_le. vm_compute. reflexivity.
    + exact (Z.pow_le_mono_r 3 20 a ltac:(lia) A).
  - apply exp_gap; lia.
Qed.
Local Opaque towerZ.
Lemma sizes : 1000000000<=H /\ 1000*H<=L.
Proof. unfold H,L,depth;destruct edge;apply sizes_gen;lia. Qed.
Lemma Kbig : 1000<=K. Proof. apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma checked f ws r n : M5Frozen.check edge r n=true -> exists x gs,
  source edge L r ws -[table edge f]->* zframe x gs /\ result L H r ws x gs.
Proof. apply M5Frozen.sound. Qed.
Lemma shape l h r ws x gs : result l h r ws x gs -> exists a b c d e,gs=[a;b;c;d;e].
Proof. destruct gs as [|a [|b [|c [|d [|e [|i tail]]]]]]; cbn [result]; intros T; try contradiction.
  exists a,b,c,d,e; reflexivity. Qed.
Local Opaque L H K bias towerZ.
Definition invariant x n a b c d :=
  92170<=x<=n /\ L<=n /\ K*n<=a /\ K*a<=b /\ K*b<=c /\ K*c<=d /\ d<=3^(n/20).
Definition live st := exists x n a b c d,st=zframe x [n;a;b;c;d] /\ invariant x n a b c d.
Lemma chain k n a b c d : 1000<=k -> 0<=n -> k*n<=a -> k*a<=b -> k*b<=c -> k*c<=d ->
  1000*n<=a /\ 1000*a<=b /\ 1000*b<=c /\ 1000*c<=d.
Proof.
  intros P N A B C D. assert (S:forall u v,0<=u -> k*u<=v -> 1000*u<=v).
  { intros u v U V; transitivity (k*u); [apply Z.mul_le_mono_nonneg_r; lia|exact V]. }
  specialize (S _ _ N A) as A1. specialize (S a b ltac:(lia) B) as B1.
  specialize (S b c ltac:(lia) C) as C1. specialize (S c d ltac:(lia) D) as D1. tauto.
Qed.
Lemma left_step f x n a b c d q r : invariant x n a b c d -> 0<q -> n=q*15+r -> 3<=r<=17 ->
  zframe x [n;a;b;c;d] -[table edge f]->+
  zframe (3^q*(x+bias)-bias) [r;a-q*60;b-q*240;c-q*960;d-q*3840].
Proof.
  intros [[X Xn] [N0 [A [B [C [D Cap]]]]]] Q Eq R.
  clear Cap N0. pose proof (chain K n a b c d Kbig ltac:(lia) A B C D) as I.
  set (g:=fun i=>nth i [n;a;b;c;d] 0).
  assert (guard:forall i,(i<5)%nat -> q*M5Return.width_step i+3<=g i).
  { intros [|[|[|[|[|i]]]]] F; try lia; unfold g; cbn [nth];
    first [change (q*15+3<=n)|change (q*60+3<=a)|change (q*240+3<=b)|
      change (q*960+3<=c)|change (q*3840+3<=d)]; lia. }
  pose proof (M5Return.batch_x3 edge f 5 q x g ltac:(lia) Q ltac:(change (46090<=x); lia) guard) as J.
  change (zframe x [n;a;b;c;d] -[table edge f]->+
    zframe (3^q*(x+bias)-bias) [n-q*15;a-q*60;b-q*240;c-q*960;d-q*3840]) in J.
  now replace r with (n-q*15) by lia.
Qed.
Lemma grow x n d q : 92170<=x<=n -> 1000000000<=n -> n<=q*15+17 ->
  d<=3^(n/20) -> 2*(K*d)<=3^q*(x+bias)-bias.
Proof.
  intros X N0 Q D. pose proof (Z.div_mod n 20 ltac:(lia)); pose proof (Z.mod_pos_bound n 20 ltac:(lia)).
  assert (T:3^(n/20+101)<=3^q) by (apply Z.pow_le_mono_r; lia).
  rewrite Z.pow_add_r in T by lia. change (3^101) with (3*K) in T.
  assert (P:0<3^(n/20)) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.pow_pos_nonneg 3 q ltac:(lia) ltac:(lia)).
  assert (B0:0<=bias) by (change (0<=14288527); lia). pose proof Kbig; nia.
Qed.
Lemma last_cap n q x y e a h v : 1000000000<=n -> 0<=q<=n -> x<=n -> h<=n ->
  0<=v<=9 -> y=3^q*(x+bias)-bias -> e<=v*y+h -> 100*n<=a -> e<=3^(a/20).
Proof.
  intros N0 Q X H0 V -> E A. assert (B0:0<=bias<=n) by (change (0<=14288527<=n); lia).
  pose proof (Z.pow_le_mono_r 3 q n ltac:(lia) (proj2 Q)) as P.
  pose proof (Z.pow_gt_lin_r 3 n ltac:(lia) ltac:(lia)) as N1.
  assert (Y:3^q*(x+bias)<=3^n*(2*3^n)).
  { pose proof (Z.pow_pos_nonneg 3 q ltac:(lia) ltac:(lia)).
    transitivity (3^q*(2*3^n)); [apply Z.mul_le_mono_nonneg_l|apply Z.mul_le_mono_nonneg_r]; lia. }
  transitivity (3^(n+n+4)); [|apply Z.pow_le_mono_r; [lia|apply Z.div_le_lower_bound; lia]].
  rewrite !Z.pow_add_r by lia. change (3^4) with 81. nia.
Qed.
Lemma adjacent k h s a b a' b' : 9<=k -> 2*h<=s -> 0<=h -> k*a<=b ->
  a'+s<=a+h -> b<=b'+4*s+h -> k*a'<=b'.
Proof.
  intros. assert (P:k*(a'+(s-h))<=k*a) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (9*(s-h)<=k*(s-h)) by (apply Z.mul_le_mono_nonneg_r; lia).
  rewrite Z.mul_add_distr_l in P; lia.
Qed.
Lemma far_tail k h c d y v e : 1<=k -> 0<=h<=d -> c<=d -> 2*(k*d)<=y ->
  1<=v -> v*y-h<=e -> k*c<=e.
Proof.
  intros K0 H0 C Y V E. assert (B:k*c<=k*d) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (D:1*d<=k*d) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (Y0:1*y<=v*y) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
Qed.
Definition fuel := Z.to_nat 100000.
Definition tests := forall r,3<=r<=17 -> M5Frozen.check edge r fuel=true.
(* The arithmetic solver must see indeterminates, not closed power towers. *)
Ltac freeze := let h:=fresh "hi" in set (h:=H) in *; clearbody h;
  let l:=fresh "lo" in set (l:=L) in *; clearbody l;
  let k:=fresh "radix" in set (k:=K) in *; clearbody k.
Ltac lin := freeze; lia.
Ltac nonlin := freeze; nia.
Section Induction.
Variable ok:tests.
Lemma round f st : live st -> exists st',live st' /\ st -[table edge f]->+ st'.
Proof.
  intros (x & n & a & b & c & d & -> & Inv).
  destruct Inv as [X [NL [A [B [C [D Cap]]]]]]. pose proof sizes as [H0 L0]; pose proof Kbig as Kg.
  set (q:=(n-3)/15); set (r:=(n-3) mod 15+3).
  assert (Qr:n=q*15+r /\ 3<=r<=17 /\ 0<q).
  { clear -X. pose proof (Z.div_mod (n-3) 15 ltac:(clear;lia)); pose proof (Z.mod_pos_bound (n-3) 15 ltac:(clear;lia)).
    unfold q,r; lia. }
  set (y:=3^q*(x+bias)-bias).
  assert (Raw:zframe x [n;a;b;c;d] -[table edge f]->+ zframe y [r;a-q*60;b-q*240;c-q*960;d-q*3840])
    by (apply left_step; [unfold invariant; tauto|clear -Qr;lia|clear -Qr;lia|clear -Qr;lia]).
  assert (YY:2*(K*d)<=y) by (apply (grow x n d q); lin).
  pose proof (chain K n a b c d Kg ltac:(clear -X; lia) A B C D) as Size.
  set (ws:=List.map (fun z=>Z.to_N (z-L)) [a-q*60;b-q*240;c-q*960;d-q*3840;y]).
  assert (Inputs:forall j, parameter L ws j=nth j [a-q*60;b-q*240;c-q*960;d-q*3840;y] 0 \/ (5<=j)%nat).
  { intros [|[|[|[|[|j]]]]]; try (right; clear; lia); left; unfold parameter,ws; cbn [List.map nth]; rewrite Z2N.id; nonlin. }
  assert (I0:forall j,(j<5)%nat -> parameter L ws j=nth j [a-q*60;b-q*240;c-q*960;d-q*3840;y] 0)
    by (intros j J; destruct (Inputs j); [assumption|clear -J H1; lia]). clear Inputs.
  assert (Rp:(0<?r)=true) by (apply Z.ltb_lt; clear -Qr; lia).
  destruct (checked f ws r fuel (ok r ltac:(tauto))) as [u [gs [Path T]]].
  unfold source in Path. rewrite (proj2 (Z.eqb_neq r 0)),(proj2 (Z.ltb_ge r 0)) in Path by (clear -Qr;lia).
  cbn [seq List.map] in Path; repeat rewrite I0 in Path by (clear;lia); cbn [nth] in Path.
  exists (zframe u gs); split; [|eapply progress_evstep_trans; [exact Raw|exact Path]].
  destruct (shape _ _ _ _ _ _ T) as (n' & a' & b' & c' & d' & ->).
  exists u,n',a',b',c',d'; split; [reflexivity|]. cbn [result] in T; rewrite Rp in T.
  destruct T as (Ulo & Uhi & N1 & A1 & B1 & C1 & D1).
  destruct D1 as (v & V & D1). unfold band in N1,A1,B1,C1,D1; fold (parameter L ws 0) in N1; fold (parameter L ws 1) in A1;
    fold (parameter L ws 2) in B1; fold (parameter L ws 3) in C1; fold (parameter L ws 4) in D1.
  rewrite I0 in N1,A1,B1,C1,D1 by (clear;lia); cbn [nth] in N1,A1,B1,C1,D1.

  assert (HH:0<=H /\ 2*H<=q*60) by lin.
  assert (NN:100*n<=n') by lin.
  assert (Dc:c'<=d /\ 0<=d) by lin.
  unfold invariant. refine (conj (conj Ulo _) (conj _ (conj _ (conj _ (conj _ (conj _ _)))))); try lin.
  - eapply adjacent with (s:=q*60) (h:=H) (a:=a) (b:=b); lin.
  - eapply adjacent with (s:=q*240) (h:=H) (a:=b) (b:=c); lin.
  - eapply adjacent with (s:=q*960) (h:=H) (a:=c) (b:=d); lin.
  - eapply far_tail with (h:=H) (d:=d) (y:=y) (v:=v); lin.
  - refine (last_cap n q x y d' n' H v _ _ (proj2 X) _ _ eq_refl (proj2 D1) NN).
    + clear -NL H0 L0; lin.
    + clear -X Qr; lia.
    + clear -NL H0 L0; lin.
    + clear -V; lia.
Qed.
Theorem sound f r : (r=0 \/ r=(-1)) ->
  (exists x gs, source edge L r [] -[table edge f]->* zframe x gs /\ result L H r [] x gs) ->
  ~halts (table edge f) (source edge L r []).
Proof.
  intros P (x & gs & Path & T). eapply multistep_nonhalt;[exact Path|].
  eapply progress_nonhalt;[apply (round f)|].
  destruct (shape _ _ _ _ _ _ T) as (n & a & b & c & d & ->).
  exists x,n,a,b,c,d; split; [reflexivity|]. unfold result in T; unfold invariant.
  assert (N:(0<?r)=false) by (clear -P;destruct P as [->| ->];reflexivity).
  rewrite N in T;change (92170<=x /\ x<=n /\ L<=n /\ K*n<=a /\
    K*a<=b /\ K*b<=c /\ K*c<=d /\ d<=3^(n/20)) in T;tauto.
Qed.
End Induction.
End Family.
End M5Cycle.


(* The canonical #151 is the mirror of #150 under renaming, but starts
   from a different state in that table. Only carry and blank-entry
   checks for the second family are new. *)
Module M5Entry.
Import M5Clock.
Local Open Scope Z_scope.
Definition case edge r:=M5Frozen.check edge r M5Cycle.fuel.
Definition boundaries edge:=forallb (fun i=>case edge (Z.of_nat i)) (seq 3 15).
Local Opaque M5Frozen.check.
Lemma boundaries_ok edge : boundaries edge=true -> M5Cycle.tests edge.
Proof.
  unfold boundaries,M5Cycle.tests. intros T r B.
  apply forallb_forall with (x:=Z.to_nat r) in T;
    [now rewrite Z2Nat.id in T by lia|apply in_seq;lia].
Qed.
Definition rotated := Eval compute in
  (TM_from_str "1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC").
Definition rename q:=match q with A=>B|B=>C|C=>A|D=>E|E=>D|F=>F end.
Lemma same : Perm (table true m97) (flip rotated) rename.
Proof.
  split;[intros [] [] H|intros [] [] s d q H]; cbn in H; try discriminate;
    try reflexivity;inversion H;reflexivity.
Qed.
Definition entry98:=era false 0inf.
Lemma start98 : c0 -[rotated]->* flip_conf (rename D,snd entry98).
Proof.
  assert (Z0:S0 >> 0inf=0inf) by (symmetry;apply const_unfold).
  apply evstep_c_spec;exists 9%nat;vm_compute;change Sym with sym;fold (@const sym S0);
    repeat rewrite Z0;reflexivity.
Qed.
End M5Entry.

Module M5Finish.
Import M5Clock M5Cycle M5Entry.
Local Opaque L H K M5Frozen.check boundaries.
Lemma source_nonhalt edge f r n : boundaries edge=true -> (r=0 \/ r=(-1)) ->
  M5Frozen.check edge r n=true -> ~halts (table edge f) (M5Outer.source edge (L edge) r []).
Proof.
  intros B R C. apply (M5Cycle.sound edge (boundaries_ok edge B) f r R).
  exact (M5Frozen.sound edge f [] r n C).
Qed.
Lemma direct edge f n : boundaries edge=true ->
  M5Frozen.check edge (if early edge f then 0 else -1) n=true -> ~halts (table edge f) c0.
Proof.
  intros B E; eapply multistep_nonhalt;[apply blank_entry|].
  pose proof (source_nonhalt edge f (if early edge f then 0 else -1) n B
    ltac:(destruct (early edge f);auto) E) as N.
  unfold M5Outer.source in N;destruct edge,f;exact N.
Qed.
Lemma mirrored n : boundaries true=true -> M5Frozen.check true (-1) n=true -> ~halts rotated c0.
Proof.
  intros B E;eapply multistep_nonhalt;[apply start98|].
  intro T;apply flip_halts in T;rewrite flip_conf_involutive in T.
  apply (source_nonhalt true m97 (-1) n B (or_intror eq_refl) E).
  exact (perm_halts' _ _ _ D (snd entry98) same T).
Qed.
End M5Finish.

(* One set of fifteen boundary checks per carry, and one computation per
   distinct blank entry. The bounds are fuel, not certificates of a run. *)
Module M5Checks.
Lemma bounds0 : M5Entry.boundaries false=true. Proof. native_check_eq. Qed.
Lemma bounds1 : M5Entry.boundaries true=true. Proof. native_check_eq. Qed.
Lemma entry99 : M5Frozen.check true 0 (Z.to_nat 178081)=true. Proof. native_check_eq. Qed.
Lemma entry98 : M5Frozen.check true (-1) (Z.to_nat 230220)=true. Proof. native_check_eq. Qed.
Lemma early0 : M5Frozen.check false 0 (Z.to_nat 100000)=true. Proof. native_check_eq. Qed.
Lemma late0 : M5Frozen.check false (-1) (Z.to_nat 100000)=true. Proof. native_check_eq. Qed.
End M5Checks.

Import M5Clock M5Checks.
Local Opaque M5Entry.boundaries M5Frozen.check.

Module TM96.
Definition tm := Eval compute in (TM_from_str "1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD").
Theorem nonhalt: ~halts tm c0.
Proof. exact (M5Finish.direct false m96 _ bounds0 late0). Qed.
End TM96.

Module TM97.
Definition tm := Eval compute in (TM_from_str "1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD").
Theorem nonhalt: ~halts tm c0.
Proof. exact (M5Finish.direct false m97 _ bounds0 early0). Qed.
End TM97.

Module TM98.
Definition tm := Eval compute in (TM_from_str "1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC").
Theorem nonhalt: ~halts tm c0.
Proof. exact (M5Finish.mirrored _ bounds1 entry98). Qed.
End TM98.

Module TM99.
Definition tm := Eval compute in (TM_from_str "1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB").
Theorem nonhalt: ~halts tm c0.
Proof. exact (M5Finish.direct true m97 _ bounds1 entry99). Qed.
End TM99.

Module TM100.
Definition tm := Eval compute in (TM_from_str "1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC").
Theorem nonhalt: ~halts tm c0.
Proof. exact (M5Finish.direct false m100 _ bounds0 early0). Qed.
End TM100.

Module TM101.
Definition tm := Eval compute in (TM_from_str "1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB").
Theorem nonhalt: ~halts tm c0.
Proof. exact (M5Finish.direct false m101 _ bounds0 late0). Qed.
End TM101.
