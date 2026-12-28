(* Sk1 Class1: TM17 nonhalts; TM91, TM94, TM104, TM105 halt.
   Self-contained except for BusyCoq and the Coq standard library. *)
From BusyCoq Require Import Individual62 Helper LongitudinalHalt Eqb FastRev.
Require Import ZifyNat Lia NArith PeanoNat String List.
Import BusyCoq.Eqb.
Open Scope sym_scope.

Module Sk1Counter.
Definition W : list Sym := [1;1;1;1;0;1;1;1;1;1].
Inductive digit := D0 | D1 | D2 | D3 | D4 | D5.
Definition word p : list Sym :=
  match p with
  | D0 => [0;1] | D1 => [1;1;1;1]
  | D2 => [0;1;1;1;1;1] | D3 => [1;1;1;1;1;1;1;1]
  | D4 => [0;1;1;1;1;1;1;1;1;1]
  | D5 => [1;1;1;1;1;1;1;1;1;1;1;1]
  end.

Definition next p := match p with
  | D0=>D1 | D1=>D2 | D2=>D3 | D3=>D4 | D4=>D5 | D5=>D0 end.
Definition take p : nat := match p with D1 | D3=>1 | _=>0 end.
Definition give p : nat := match p with D1 | D3 | D5=>1 | _=>0 end.
Definition carry p : nat := match p with D5=>1 | _=>0 end.

(* The batch rule deliberately requires all consumed W to be initially
   available. Right-neighbour gifts are retained, but not anticipated. *)
Section Counter.
Variable tm : TM.
Variable h : list (DH0*DH0).
Hypothesis wall : forall n, segRLs tm h h (W^^n) (W^^n).
Hypothesis one : forall p n,
  segRLs tm h (h^^carry p) (word p ++ W^^(take p+n))
    (W^^give p ++ word (next p) ++ W^^n).

Lemma walls t n : segRLs tm (h^^t) (h^^t) (W^^n) (W^^n).
Proof. apply segRLs_wall'', wall. Qed.

Lemma prefix_rule t u a p b q c :
  segRLs tm (h^^t) (h^^u) (word p ++ W^^b) (W^^a ++ word q ++ W^^c) ->
  forall k, segRLs tm (h^^t) (h^^u)
    (W^^k ++ word p ++ W^^b) (W^^(k+a) ++ word q ++ W^^c).
Proof.
  intros H k. rewrite lpow_add, <-app_assoc.
  eapply segRLs_concat; [apply walls|exact H].
Qed.

Record effect := Eff { phase : digit; used : nat; given : nat; sent : nat }.
Fixpoint total (p:digit) (t:nat) : effect :=
  match t with
  | O => Eff p 0 0 0
  | S t => let a := total (next p) t in
      Eff (phase a) (take p+used a) (give p+given a) (carry p+sent a)
  end.

Lemma total_spec t p n :
  let a := total p t in
  segRLs tm (h^^t) (h^^sent a) (word p ++ W^^(used a+n))
    (W^^given a ++ word (phase a) ++ W^^n).
Proof.
  gen p n. induction t; intros p n; cbn [total phase used given sent].
  - constructor.
  - cbn [lpow]. rewrite <-Nat.add_assoc.
    rewrite (lpow_add _ (carry p)).
    eapply segRLs_trans.
    + apply one.
    + apply prefix_rule, IHt.
Qed.
End Counter.

Lemma total_add p t u :
  total p (t+u) =
  let a := total p t in let b := total (phase a) u in
  Eff (phase b) (used a+used b) (given a+given b) (sent a+sent b).
Proof.
  gen p. induction t; intros p; cbn [Nat.add total phase used given sent].
  - destruct (total p u); reflexivity.
  - rewrite IHt. cbn. f_equal; lia.
Qed.

Lemma total_six p : total p 6 = Eff p 2 3 1.
Proof. destruct p; reflexivity. Qed.

Lemma total_period p k r :
  total p (k*6+r) = let a := total p r in
    Eff (phase a) (k*2+used a) (k*3+given a) (k+sent a).
Proof.
  induction k; [cbn [Nat.mul Nat.add]; destruct (total p r); reflexivity|].
  replace (S k*6+r) with (6+(k*6+r)) by lia.
  rewrite total_add,total_six. cbn [phase used given sent].
  rewrite IHk. cbn. f_equal; lia.
Qed.

Record effectN := EffN { phaseN : digit; usedN : N; givenN : N; sentN : N }.
Definition denote_effect a :=
  Eff (phaseN a) (N.to_nat (usedN a)) (N.to_nat (givenN a)) (N.to_nat (sentN a)).
Definition totalN p t : effectN :=
  let k := (t/6)%N in
  let a := total p (N.to_nat (t mod 6)) in
  EffN (phase a) (k*2+N.of_nat (used a))
    (k*3+N.of_nat (given a)) (k+N.of_nat (sent a)).

Lemma totalN_spec p t : denote_effect (totalN p t) = total p (N.to_nat t).
Proof.
  unfold totalN,denote_effect; cbn [phaseN usedN givenN sentN].
  rewrite !N2Nat.inj_add, !N2Nat.inj_mul, !Nat2N.id.
  replace (N.to_nat t) with (N.to_nat (t/6)*6+N.to_nat (t mod 6)).
  - apply eq_sym, total_period.
  - pose proof (N.div_mod t 6 ltac:(lia)). nia.
Qed.

Definition cells := list (digit*N).
Fixpoint cell_word (xs:cells) : list Sym := match xs with
  | [] => []
  | (p,n)::xs => word p ++ W^^N.to_nat n ++ cell_word xs
  end.

Fixpoint batch (t:N) (xs:cells) : option (N*cells) :=
  match xs with
  | [] => if (t=?0)%N then Some (0%N,[]) else None
  | (p,n)::xs =>
    let a := totalN p t in
    if (usedN a<=?n)%N then
      match batch (sentN a) xs with
      | Some (e,ys) => Some (givenN a,(phaseN a,(n-usedN a+e)%N)::ys)
      | None => None
      end
    else None
  end.

Section BatchCorrect.
Variable tm : TM.
Variable h : list (DH0*DH0).
Hypothesis wall : forall n, segRLs tm h h (W^^n) (W^^n).
Hypothesis one : forall p n,
  segRLs tm h (h^^carry p) (word p ++ W^^(take p+n))
    (W^^give p ++ word (next p) ++ W^^n).

Lemma totalN_rule p t n :
  (usedN (totalN p t)<=n)%N ->
  segRLs tm (h^^N.to_nat t) (h^^N.to_nat (sentN (totalN p t)))
    (word p ++ W^^N.to_nat n)
    (W^^N.to_nat (givenN (totalN p t)) ++ word (phaseN (totalN p t)) ++
      W^^N.to_nat (n-usedN (totalN p t))).
Proof.
  intros H.
  pose proof (total_spec tm h wall one (N.to_nat t) p
    (N.to_nat (n-usedN (totalN p t)))) as I.
  rewrite <-totalN_spec in I. cbn [denote_effect phase used given sent] in I.
  applys_eq I; flia.
Qed.

Lemma batch_spec t xs e ys :
  batch t xs = Some (e,ys) ->
  segRLs tm (h^^N.to_nat t) [] (cell_word xs)
    (W^^N.to_nat e ++ cell_word ys).
Proof.
  gen t e ys. induction xs as [|[p n] xs IH]; intros t e ys H; cbn [batch] in H.
  - destruct (N.eqb_spec t 0); inverts H. subst t. constructor.
  - destruct (N.leb_spec (usedN (totalN p t)) n); try discriminate.
    destruct (batch (sentN (totalN p t)) xs) as [[e' ys']|] eqn:E; inverts H.
    specialize (IH _ _ _ E).
    pose proof (totalN_rule p t n H0) as I.
    change (segRLs tm (h^^N.to_nat t) [] (cell_word ((p,n)::xs))
      (W^^N.to_nat (givenN (totalN p t)) ++
       cell_word ((phaseN (totalN p t),(n-usedN (totalN p t)+e')%N)::ys'))).
    remember (totalN p t) as a in *.
    cbn [cell_word]. rewrite N2Nat.inj_add, lpow_add.
    repeat rewrite app_assoc.
    applys_eq (segRLs_concat I IH); repeat rewrite app_assoc; reflexivity.
Qed.
End BatchCorrect.

Record scan := Scan { scan_q : Q; scan_dir : dir;
  scan_in : list Sym; scan_out : list Sym; scan_context : list Sym }.
Definition scan_valid tm s := forall n l r,
  match scan_dir s with
  | R =>
    l <* (rev (scan_context s)) {{scan_q s}}> (scan_in s)^^n *> r -[tm]->*
    l <* (rev (scan_out s))^^n <* (rev (scan_context s)) {{scan_q s}}> r
  | L =>
    l <* (rev (scan_in s))^^n <{{scan_q s}} (scan_context s) *> r -[tm]->*
    l <{{scan_q s}} (scan_context s) *> (scan_out s)^^n *> r
  end.

Definition head q : list (DH0*DH0) := [((q,<[1;0;1]),(q,[1]))].
Definition start (q:Q) (r:side) := 0inf <* <[1;0;1] {{q}}> r.

Section RootCorrect.
Variable tm : TM.
Variable q : Q.
Hypothesis emit : forall r,
  0inf <{{q}} [1] *> r -[tm]->* start q r.

Lemma calls_spec t r r' : sideRLs tm ((head q)^^t) r r' ->
  start q r -[tm]->* start q r'.
Proof.
  gen r r'. induction t; intros r r' H; cbn [lpow head app] in H.
  - inverts H. constructor.
  - inverts H.
    match goal with
    | Hret : sideRL _ _ _ _ _ |- _ => follow100 Hret
    end.
    follow emit. apply IHt; assumption.
Qed.

Hypothesis wall : forall n, segRLs tm (head q) (head q) (W^^n) (W^^n).
Hypothesis one : forall p n,
  segRLs tm (head q) ((head q)^^carry p) (word p ++ W^^(take p+n))
    (W^^give p ++ word (next p) ++ W^^n).

Lemma batch_root t xs e ys k r : batch t xs=Some (e,ys) ->
  start q (W^^N.to_nat k *> cell_word xs *> r) -[tm]->*
  start q (W^^N.to_nat (k+e) *> cell_word ys *> r).
Proof.
  intros H. apply (calls_spec (N.to_nat t)).
  rewrite N2Nat.inj_add,lpow_add,Str_app_assoc.
  eapply segRLs_sideRLs_concat; [apply walls,wall|].
  pose proof (segRLs_sideRLs_concat
    (batch_spec tm (head q) wall one t xs e ys H) (sideRLseq_O tm r)) as I.
  rewrite Str_app_assoc in I. exact I.
Qed.
End RootCorrect.
End Sk1Counter.

Module Sk1Counter7.
Definition W : list Sym := [0;1;0;1;1;1].
Inductive digit := D0 | D1 | D2 | D3 | D4 | D5 | D6.
Definition word p : list Sym :=
  match p with
  | D0 => [0;1;0;1;0;1] | D1 => [1;1] | D2 => [0;1;1;1]
  | D3 => [0;1;0;1;0;1;1;1;0;1;1;1] | D4 => [1;1;1;1;0;1;1;1]
  | D5 => [0;1;0;1;0;1;1;1;1;1] | D6 => [1;1;1;1;1;1]
  end.
Definition next p := match p with
  | D0=>D1 | D1=>D2 | D2=>D3 | D3=>D4 | D4=>D5 | D5=>D6 | D6=>D0 end.
Definition take p : nat := match p with D1 | D2=>1 | _=>0 end.
Definition give p : nat := match p with D0 | D1 | D3 | D5=>1 | _=>0 end.
Definition carry p : nat := match p with D6=>1 | _=>0 end.

(* The batch rule deliberately requires all consumed W to be initially
   available. Right-neighbour gifts are retained, but not anticipated. *)
Section Counter.
Variable tm : TM.
Variable h : list (DH0*DH0).
Hypothesis wall : forall n, segRLs tm h h (W^^n) (W^^n).
Hypothesis one : forall p n,
  segRLs tm h (h^^carry p) (word p ++ W^^(take p+n))
    (W^^give p ++ word (next p) ++ W^^n).

Lemma walls t n : segRLs tm (h^^t) (h^^t) (W^^n) (W^^n).
Proof. apply segRLs_wall'', wall. Qed.

Lemma prefix_rule t u a p b q c :
  segRLs tm (h^^t) (h^^u) (word p ++ W^^b) (W^^a ++ word q ++ W^^c) ->
  forall k, segRLs tm (h^^t) (h^^u)
    (W^^k ++ word p ++ W^^b) (W^^(k+a) ++ word q ++ W^^c).
Proof.
  intros H k. rewrite lpow_add, <-app_assoc.
  eapply segRLs_concat; [apply walls|exact H].
Qed.

Record effect := Eff { phase : digit; used : nat; given : nat; sent : nat }.
Fixpoint total (p:digit) (t:nat) : effect :=
  match t with
  | O => Eff p 0 0 0
  | S t => let a := total (next p) t in
      Eff (phase a) (take p+used a) (give p+given a) (carry p+sent a)
  end.

Lemma total_spec t p n :
  let a := total p t in
  segRLs tm (h^^t) (h^^sent a) (word p ++ W^^(used a+n))
    (W^^given a ++ word (phase a) ++ W^^n).
Proof.
  gen p n. induction t; intros p n; cbn [total phase used given sent].
  - constructor.
  - cbn [lpow]. rewrite <-Nat.add_assoc.
    rewrite (lpow_add _ (carry p)).
    eapply segRLs_trans.
    + apply one.
    + apply prefix_rule, IHt.
Qed.
End Counter.

Lemma total_add p t u :
  total p (t+u) =
  let a := total p t in let b := total (phase a) u in
  Eff (phase b) (used a+used b) (given a+given b) (sent a+sent b).
Proof.
  gen p. induction t; intros p; cbn [Nat.add total phase used given sent].
  - destruct (total p u); reflexivity.
  - rewrite IHt. cbn. f_equal; lia.
Qed.

Lemma total_seven p : total p 7 = Eff p 2 4 1.
Proof. destruct p; reflexivity. Qed.

Lemma total_period p k r :
  total p (k*7+r) = let a := total p r in
    Eff (phase a) (k*2+used a) (k*4+given a) (k+sent a).
Proof.
  induction k; [cbn [Nat.mul Nat.add]; destruct (total p r); reflexivity|].
  replace (S k*7+r) with (7+(k*7+r)) by lia.
  rewrite total_add,total_seven. cbn [phase used given sent].
  rewrite IHk. cbn. f_equal; lia.
Qed.

Record effectN := EffN { phaseN : digit; usedN : N; givenN : N; sentN : N }.
Definition denote_effect a :=
  Eff (phaseN a) (N.to_nat (usedN a)) (N.to_nat (givenN a)) (N.to_nat (sentN a)).
Definition totalN p t : effectN :=
  let k := (t/7)%N in
  let a := total p (N.to_nat (t mod 7)) in
  EffN (phase a) (k*2+N.of_nat (used a))
    (k*4+N.of_nat (given a)) (k+N.of_nat (sent a)).

Lemma totalN_spec p t : denote_effect (totalN p t) = total p (N.to_nat t).
Proof.
  unfold totalN,denote_effect; cbn [phaseN usedN givenN sentN].
  rewrite !N2Nat.inj_add, !N2Nat.inj_mul, !Nat2N.id.
  replace (N.to_nat t) with (N.to_nat (t/7)*7+N.to_nat (t mod 7)).
  - apply eq_sym, total_period.
  - pose proof (N.div_mod t 7 ltac:(lia)). nia.
Qed.

Definition cells := list (digit*N).
Fixpoint cell_word (xs:cells) : list Sym := match xs with
  | [] => []
  | (p,n)::xs => word p ++ W^^N.to_nat n ++ cell_word xs
  end.

Fixpoint batch (t:N) (xs:cells) : option (N*cells) :=
  match xs with
  | [] => if (t=?0)%N then Some (0%N,[]) else None
  | (p,n)::xs =>
    let a := totalN p t in
    if (usedN a<=?n)%N then
      match batch (sentN a) xs with
      | Some (e,ys) => Some (givenN a,(phaseN a,(n-usedN a+e)%N)::ys)
      | None => None
      end
    else None
  end.

Section BatchCorrect.
Variable tm : TM.
Variable h : list (DH0*DH0).
Hypothesis wall : forall n, segRLs tm h h (W^^n) (W^^n).
Hypothesis one : forall p n,
  segRLs tm h (h^^carry p) (word p ++ W^^(take p+n))
    (W^^give p ++ word (next p) ++ W^^n).

Lemma totalN_rule p t n :
  (usedN (totalN p t)<=n)%N ->
  segRLs tm (h^^N.to_nat t) (h^^N.to_nat (sentN (totalN p t)))
    (word p ++ W^^N.to_nat n)
    (W^^N.to_nat (givenN (totalN p t)) ++ word (phaseN (totalN p t)) ++
      W^^N.to_nat (n-usedN (totalN p t))).
Proof.
  intros H.
  pose proof (total_spec tm h wall one (N.to_nat t) p
    (N.to_nat (n-usedN (totalN p t)))) as I.
  rewrite <-totalN_spec in I. cbn [denote_effect phase used given sent] in I.
  applys_eq I; flia.
Qed.

Lemma batch_spec t xs e ys :
  batch t xs = Some (e,ys) ->
  segRLs tm (h^^N.to_nat t) [] (cell_word xs)
    (W^^N.to_nat e ++ cell_word ys).
Proof.
  gen t e ys. induction xs as [|[p n] xs IH]; intros t e ys H; cbn [batch] in H.
  - destruct (N.eqb_spec t 0); inverts H. subst t. constructor.
  - destruct (N.leb_spec (usedN (totalN p t)) n); try discriminate.
    destruct (batch (sentN (totalN p t)) xs) as [[e' ys']|] eqn:E; inverts H.
    specialize (IH _ _ _ E).
    pose proof (totalN_rule p t n H0) as I.
    change (segRLs tm (h^^N.to_nat t) [] (cell_word ((p,n)::xs))
      (W^^N.to_nat (givenN (totalN p t)) ++
       cell_word ((phaseN (totalN p t),(n-usedN (totalN p t)+e')%N)::ys'))).
    remember (totalN p t) as a in *.
    cbn [cell_word]. rewrite N2Nat.inj_add, lpow_add.
    repeat rewrite app_assoc.
    applys_eq (segRLs_concat I IH); repeat rewrite app_assoc; reflexivity.
Qed.
End BatchCorrect.
End Sk1Counter7.

Module Sk1CounterMixed.
(* Finite cycles may have different lengths, consumptions and carry counts,
   including zero carries. Their shared head permits horizontal composition. *)
Section Mixed.
Variable digit : Type.
Variable W : list Sym.
Variable word : digit -> list Sym.
Variable next : digit -> digit.
Variable take give carry : digit -> nat.

Section Counter.
Variable tm : TM.
Variable h : list (DH0*DH0).
Hypothesis wall : forall n, segRLs tm h h (W^^n) (W^^n).
Hypothesis one : forall p n,
  segRLs tm h (h^^carry p) (word p ++ W^^(take p+n))
    (W^^give p ++ word (next p) ++ W^^n).

Lemma walls t n : segRLs tm (h^^t) (h^^t) (W^^n) (W^^n).
Proof. apply segRLs_wall'', wall. Qed.

Lemma prefix_rule t u a p b q c :
  segRLs tm (h^^t) (h^^u) (word p ++ W^^b) (W^^a ++ word q ++ W^^c) ->
  forall k, segRLs tm (h^^t) (h^^u)
    (W^^k ++ word p ++ W^^b) (W^^(k+a) ++ word q ++ W^^c).
Proof.
  intros H k. rewrite lpow_add, <-app_assoc.
  eapply segRLs_concat; [apply walls|exact H].
Qed.

Record effect := Eff { phase : digit; used : nat; given : nat; sent : nat }.
Fixpoint total (p:digit) (t:nat) : effect :=
  match t with
  | O => Eff p 0 0 0
  | S t => let a := total (next p) t in
      Eff (phase a) (take p+used a) (give p+given a) (carry p+sent a)
  end.

Lemma total_spec t p n :
  let a := total p t in
  segRLs tm (h^^t) (h^^sent a) (word p ++ W^^(used a+n))
    (W^^given a ++ word (phase a) ++ W^^n).
Proof.
  gen p n. induction t; intros p n; cbn [total phase used given sent].
  - constructor.
  - cbn [lpow]. rewrite <-Nat.add_assoc.
    rewrite (lpow_add _ (carry p)).
    eapply segRLs_trans.
    + apply one.
    + apply prefix_rule, IHt.
Qed.
End Counter.

Lemma total_add p t u :
  total p (t+u) =
  let a := total p t in let b := total (phase a) u in
  Eff (phase b) (used a+used b) (given a+given b) (sent a+sent b).
Proof.
  gen p. induction t; intros p; cbn [Nat.add total phase used given sent].
  - destruct (total p u); reflexivity.
  - rewrite IHt. cbn. f_equal; lia.
Qed.

Variable period cycle_used cycle_given cycle_sent : digit -> nat.
Hypothesis period_positive : forall p, 0<period p.
Hypothesis cycle_ok : forall p,
  total p (period p) = Eff p (cycle_used p) (cycle_given p) (cycle_sent p).

Lemma total_period p k r :
  total p (k*period p+r) = let a := total p r in
    Eff (phase a) (k*cycle_used p+used a)
      (k*cycle_given p+given a) (k*cycle_sent p+sent a).
Proof.
  induction k; [cbn [Nat.mul Nat.add]; destruct (total p r); reflexivity|].
  replace (S k*period p+r) with (period p+(k*period p+r)) by lia.
  rewrite total_add,cycle_ok. cbn [phase used given sent].
  rewrite IHk. cbn. f_equal; lia.
Qed.

Record effectN := EffN { phaseN : digit; usedN : N; givenN : N; sentN : N }.
Definition denote_effect a :=
  Eff (phaseN a) (N.to_nat (usedN a)) (N.to_nat (givenN a)) (N.to_nat (sentN a)).
Definition totalN p t : effectN :=
  let b := N.of_nat (period p) in let k := (t/b)%N in
  let a := total p (N.to_nat (t mod b)) in
  EffN (phase a) (N.of_nat(cycle_used p)*k+N.of_nat (used a))
    (N.of_nat(cycle_given p)*k+N.of_nat (given a))
    (N.of_nat(cycle_sent p)*k+N.of_nat (sent a)).

Lemma totalN_spec p t : denote_effect (totalN p t) = total p (N.to_nat t).
Proof.
  unfold totalN,denote_effect; cbn [phaseN usedN givenN sentN].
  rewrite !N2Nat.inj_add, !N2Nat.inj_mul, !Nat2N.id.
  replace (N.to_nat t) with
    (N.to_nat(t/N.of_nat(period p))*period p+N.to_nat(t mod N.of_nat(period p))).
  - rewrite total_period. destruct(total p (N.to_nat(t mod N.of_nat(period p)))).
    cbn. f_equal; lia.
  - pose proof(period_positive p).
    pose proof(N.div_mod t (N.of_nat(period p)) ltac:(lia)). nia.
Qed.

Definition cells := list (digit*N).
Fixpoint cell_word (xs:cells) : list Sym := match xs with
  | [] => []
  | (p,n)::xs => word p ++ W^^N.to_nat n ++ cell_word xs
  end.

Fixpoint batch (t:N) (xs:cells) : option (N*cells) :=
  match xs with
  | [] => if (t=?0)%N then Some (0%N,[]) else None
  | (p,n)::xs =>
    let a := totalN p t in
    if (usedN a<=?n)%N then
      match batch (sentN a) xs with
      | Some (e,ys) => Some (givenN a,(phaseN a,(n-usedN a+e)%N)::ys)
      | None => None
      end
    else None
  end.

Section BatchCorrect.
Variable tm : TM.
Variable h : list (DH0*DH0).
Hypothesis wall : forall n, segRLs tm h h (W^^n) (W^^n).
Hypothesis one : forall p n,
  segRLs tm h (h^^carry p) (word p ++ W^^(take p+n))
    (W^^give p ++ word (next p) ++ W^^n).

Lemma totalN_rule p t n :
  (usedN (totalN p t)<=n)%N ->
  segRLs tm (h^^N.to_nat t) (h^^N.to_nat (sentN (totalN p t)))
    (word p ++ W^^N.to_nat n)
    (W^^N.to_nat (givenN (totalN p t)) ++ word (phaseN (totalN p t)) ++
      W^^N.to_nat (n-usedN (totalN p t))).
Proof.
  intros H.
  pose proof (total_spec tm h wall one (N.to_nat t) p
    (N.to_nat (n-usedN (totalN p t)))) as I.
  rewrite <-totalN_spec in I. cbn [denote_effect phase used given sent] in I.
  applys_eq I; flia.
Qed.

Lemma batch_spec t xs e ys :
  batch t xs = Some (e,ys) ->
  segRLs tm (h^^N.to_nat t) [] (cell_word xs)
    (W^^N.to_nat e ++ cell_word ys).
Proof.
  gen t e ys. induction xs as [|[p n] xs IH]; intros t e ys H; cbn [batch] in H.
  - destruct (N.eqb_spec t 0); inverts H. subst t. constructor.
  - destruct (N.leb_spec (usedN (totalN p t)) n); try discriminate.
    destruct (batch (sentN (totalN p t)) xs) as [[e' ys']|] eqn:E; inverts H.
    specialize (IH _ _ _ E).
    pose proof (totalN_rule p t n H0) as I.
    change (segRLs tm (h^^N.to_nat t) [] (cell_word ((p,n)::xs))
      (W^^N.to_nat (givenN (totalN p t)) ++
       cell_word ((phaseN (totalN p t),(n-usedN (totalN p t)+e')%N)::ys'))).
    remember (totalN p t) as a in *.
    cbn [cell_word]. rewrite N2Nat.inj_add, lpow_add.
    repeat rewrite app_assoc.
    applys_eq (segRLs_concat I IH); repeat rewrite app_assoc; reflexivity.
Qed.
End BatchCorrect.

End Mixed.
End Sk1CounterMixed.

Module Sk1Tape.
(* Both stacks are stored near-to-far. Repeated words never expand during
   computation; the nat expansion below is only the specification. *)
Module Runs.
Lemma nil_power {A} n : (@nil A)^^n = [].
Proof. induction n; cbn; assumption || reflexivity. Qed.
Definition t := list (list Sym*N).
Fixpoint denote (xs:t) : side := match xs with
  | [] => 0inf
  | (w,n)::xs => w^^N.to_nat n *> denote xs
  end.

Definition push (w:list Sym) (n:N) (xs:t) : t :=
  match w,n with
  | [],_ | _,N0 => xs
  | _,_ => match xs with
    | (v,m)::ys => if eqb w v then (w,(n+m)%N)::ys else (w,n)::xs
    | [] => [(w,n)] end
  end.

Lemma push_spec w n xs : denote (push w n xs) = w^^N.to_nat n *> denote xs.
Proof.
  destruct w as [|b w].
  - cbn [push]. rewrite nil_power. reflexivity.
  - destruct n as [|n]; [reflexivity|].
    destruct xs as [|[v m] xs]; cbn [push denote]; [reflexivity|].
    destruct (eqb_spec (b::w) v); subst; cbn [denote]; [|reflexivity].
    rewrite N2Nat.inj_add,lpow_add,Str_app_assoc. reflexivity.
Qed.

Fixpoint pop (xs:t) : Sym*t := match xs with
  | [] => (0,[])
  | ([],_)::xs | (_,N0)::xs => pop xs
  | ((b::w),Npos n)::xs =>
    (b,push w 1 (push (b::w) (N.pred (Npos n)) xs))
  end.

Lemma pop_spec xs : denote xs = fst (pop xs) >> denote (snd (pop xs)).
Proof.
  induction xs as [|[[|b w] [|n]] xs IH]; cbn [pop denote].
  - apply const_unfold.
  - exact IH.
  - rewrite nil_power. exact IH.
  - exact IH.
  - cbn [fst snd]. rewrite !push_spec. change (N.to_nat 1) with 1%nat. cbn [lpow app Str_app].
    replace (N.to_nat (Npos n)) with (1+N.to_nat (N.pred (Npos n))) by lia.
    cbn [Nat.add lpow app Str_app]. rewrite app_nil_r,Str_app_assoc. reflexivity.
Qed.

Fixpoint remove (w:list Sym) (xs:t) : option t := match w with
  | [] => Some xs
  | b::w => let '(c,ys) := pop xs in
    if eqb b c then remove w ys else None
  end.

Lemma remove_spec w xs ys : remove w xs=Some ys -> denote xs=w *> denote ys.
Proof.
  gen xs. induction w; intros xs H; cbn [remove] in H.
  - inverts H. reflexivity.
  - pose proof (pop_spec xs) as E. destruct (pop xs) as [b zs]; cbn in E.
    destruct (eqb_spec a b); try discriminate. subst.
    rewrite E,(IHw _ H). reflexivity.
Qed.

Lemma commute_power (x v w:list Sym) a b k :
  x++v^^a=w^^b++x -> x++v^^(k*a)=w^^(k*b)++x.
Proof.
  intros H. induction k.
  - cbn. rewrite !app_nil_r. reflexivity.
  - cbn [Nat.mul]. rewrite !lpow_add,app_assoc,H,<-app_assoc,IHk,app_assoc.
    reflexivity.
Qed.

(* Check one short periodic identity, then move an arbitrary number of
   groups. This also handles rotated and differently sized RLE words. *)
Definition skip_block w limit x v m ys : option (N*t) :=
  let a := N.of_nat (length w) in let b := N.of_nat (length v) in
  let k := N.min (limit/b) (m/a) in
  if (0<?k)%N then
  if (k*b<=?limit)%N then if (k*a<=?m)%N then
  if eqb (x++v^^length w) (w^^length v++x) then
    Some ((k*b)%N,push x 1 (push v (m-k*a) ys))
  else None else None else None else None.

Lemma skip_block_spec w limit x v m ys n zs :
  skip_block w limit x v m ys=Some (n,zs) ->
  (n<=limit)%N /\ x *> v^^N.to_nat m *> denote ys = w^^N.to_nat n *> denote zs.
Proof.
  unfold skip_block.
  generalize (N.min (limit/N.of_nat (length v)) (m/N.of_nat (length w))) as k.
  intros k H. destruct (N.ltb_spec 0 k); try discriminate.
  destruct (N.leb_spec (k*N.of_nat (length v)) limit); try discriminate.
  destruct (N.leb_spec (k*N.of_nat (length w)) m); try discriminate.
  destruct (eqb_spec (x++v^^length w) (w^^length v++x)); inverts H.
  split; [assumption|]. rewrite !push_spec.
  change (N.to_nat 1) with 1%nat. cbn [lpow]. rewrite app_nil_r.
  rewrite N2Nat.inj_mul,Nat2N.id.
  replace (N.to_nat m) with
    (N.to_nat k*length w+N.to_nat (m-k*N.of_nat (length w))) by lia.
  rewrite lpow_add,!Str_app_assoc.
  rewrite <-Str_app_assoc,(commute_power x v w _ _ _ e),!Str_app_assoc.
  reflexivity.
Qed.

Definition skip_periodic w n xs := match xs with
  | (x,Npos xH)::(v,m)::ys => skip_block w n x v m ys
  | (v,m)::ys => skip_block w n [] v m ys
  | [] => None end.

Lemma skip_periodic_spec w n xs k ys : skip_periodic w n xs=Some (k,ys) ->
  (k<=n)%N /\ denote xs=w^^N.to_nat k *> denote ys.
Proof.
  unfold skip_periodic. destruct xs as [|[x [|[p|p|]]] xs]; try discriminate;
    try (apply skip_block_spec).
  destruct xs as [|[v m] xs]; [apply skip_block_spec|].
  cbn [denote]. change (N.to_nat 1) with 1%nat.
  cbn [lpow]. rewrite app_nil_r. apply skip_block_spec.
Qed.

(* The common aligned case needs no division or periodic-word comparison. *)
Definition skip w n xs := match xs with
  | (v,m)::ys=>if eqb w v then
      let k:=N.min n m in Some(k,push v (m-k) ys)
    else skip_periodic w n xs
  | []=>None end.
Lemma skip_spec w n xs k ys : skip w n xs=Some(k,ys) ->
  (k<=n)%N /\ denote xs=w^^N.to_nat k *> denote ys.
Proof.
  destruct xs as [|[v m] xs]; cbn [skip]; [discriminate|].
  destruct(eqb_spec w v); subst; [|apply skip_periodic_spec].
  intros H; inverts H. split; [apply N.le_min_l|].
  cbn [denote]. rewrite push_spec,<-Str_app_assoc,<-lpow_add.
  f_equal; f_equal; lia.
Qed.

Fixpoint remove_fast fuel w n xs : option t :=
  if (n=?0)%N then Some xs else match fuel with
  | O => None
  | S fuel => match skip w n xs with
    | Some (k,ys) => remove_fast fuel w (n-k)%N ys
    | None => match remove w xs with
      | Some ys => remove_fast fuel w (N.pred n) ys
      | None => None end
    end
  end.

Lemma remove_fast_spec fuel w n xs ys : remove_fast fuel w n xs=Some ys ->
  denote xs=w^^N.to_nat n *> denote ys.
Proof.
  gen n xs ys. induction fuel; intros n xs ys H; cbn [remove_fast] in H;
    destruct (N.eqb_spec n 0); try discriminate; subst; try solve [inverts H; reflexivity].
  destruct (skip w n xs) as [[k zs]|] eqn:E.
  - destruct (skip_spec _ _ _ _ _ E) as [Hk E1].
    rewrite E1,(IHfuel _ _ _ H),<-Str_app_assoc,<-lpow_add.
    f_equal; f_equal; lia.
  - destruct (remove w xs) as [zs|] eqn:E1; try discriminate.
    rewrite (remove_spec _ _ _ E1),(IHfuel _ _ _ H).
    replace (N.to_nat n) with (1+N.to_nat (N.pred n)) by lia.
    cbn [Nat.add lpow]. rewrite Str_app_assoc. reflexivity.
Qed.

Fixpoint size (xs:t) : N := match xs with
  | []=>0%N | (w,n)::xs=>(N.of_nat (length w)*n+size xs)%N end.

End Runs.

Module RunMachine.
Record config := Cfg { left : Runs.t; right : Runs.t; state : Q; direction : dir }.
Definition denote c := match direction c with
  | L => Runs.denote (left c) <{{state c}} Runs.denote (right c)
  | R => Runs.denote (left c) {{state c}}> Runs.denote (right c)
  end.

Definition raw tm c : option config :=
  let '(b,l,r) := match direction c with
    | L => let '(b,l) := Runs.pop (left c) in (b,l,right c)
    | R => let '(b,r) := Runs.pop (right c) in (b,left c,r)
    end in
  match tm (state c,b) with
  | None => None
  | Some (b',L,q) => Some (Cfg l (Runs.push [b'] 1 r) q L)
  | Some (b',R,q) => Some (Cfg (Runs.push [b'] 1 l) r q R)
  end.

Lemma raw_spec tm c : match raw tm c with
  | None => halted tm (denote c)
  | Some c' => denote c -[tm]-> denote c'
  end.
Proof.
  destruct c as [l r q []]; unfold raw; cbn [left right state direction denote].
  - pose proof (Runs.pop_spec l) as H. destruct (Runs.pop l) as [b l']; cbn in H.
    rewrite H. destruct (tm (q,b)) as [[[b' []] q']|] eqn:E;
      cbn [denote left right state direction]; try rewrite Runs.push_spec;
      cbn [N.to_nat Pos.to_nat lpow app Str_app];
      first [solve [unfold halted; cbn; exact E] | solve [econstructor; exact E]].
  - pose proof (Runs.pop_spec r) as H. destruct (Runs.pop r) as [b r']; cbn in H.
    rewrite H. destruct (tm (q,b)) as [[[b' []] q']|] eqn:E;
      cbn [denote left right state direction]; try rewrite Runs.push_spec;
      cbn [N.to_nat Pos.to_nat lpow app Str_app];
      first [solve [unfold halted; cbn; exact E] | solve [econstructor; exact E]].
Qed.
End RunMachine.
End Sk1Tape.

Module Sk1Check.
Import Sk1Tape Sk1Counter.
Module RT := Runs.
Module RM := RunMachine.
Import RM.
Local Opaque RT.remove_fast RT.remove RT.push.

Definition orient d c := match d,direction c with
  | L,R => let '(b,r) := RT.pop (right c) in
      Cfg (RT.push [b] 1 (left c)) r (state c) L
  | R,L => let '(b,l) := RT.pop (left c) in
      Cfg l (RT.push [b] 1 (right c)) (state c) R
  | _,_ => c end.

Lemma orient_spec d c : denote (orient d c)=denote c.
Proof.
  destruct c as [l r q []],d; unfold orient; cbn [left right state direction]; try reflexivity.
  - pose proof (RT.pop_spec l) as H. destruct (RT.pop l) as [b l']; cbn in H.
    cbn [denote left right state direction]. rewrite RT.push_spec,H. reflexivity.
  - pose proof (RT.pop_spec r) as H. destruct (RT.pop r) as [b r']; cbn in H.
    cbn [denote left right state direction]. rewrite RT.push_spec,H. reflexivity.
Qed.
Lemma orient_direction d c : direction (orient d c)=d.
Proof. destruct c as [l r q []],d; cbn [orient direction left right state]; try reflexivity;
  first [solve [destruct (RT.pop l); reflexivity] | solve [destruct (RT.pop r); reflexivity]]. Qed.
Lemma orient_state d c : state (orient d c)=state c.
Proof. destruct c as [l r q []],d; cbn [orient direction left right state]; try reflexivity;
  first [solve [destruct (RT.pop l); reflexivity] | solve [destruct (RT.pop r); reflexivity]]. Qed.

(* 32 is only a matching-work budget. Exhaustion rejects the certificate. *)
Definition remove_run := RT.remove_fast 32.

Definition scan_stacks s n l r : option (RT.t*RT.t) :=
  match scan_dir s with
  | L => match RT.remove (scan_context s) r,
                 remove_run (fast_rev (scan_in s)) n l with
    | Some r,Some l => Some (l,RT.push (scan_context s) 1 (RT.push (scan_out s) n r))
    | _,_ => None end
  | R => match RT.remove (fast_rev (scan_context s)) l,
                 remove_run (scan_in s) n r with
    | Some l,Some r => Some (RT.push (fast_rev (scan_context s)) 1
        (RT.push (fast_rev (scan_out s)) n l),r)
    | _,_ => None end
  end.

Lemma scan_stacks_spec tm s n l r l' r' : scan_valid tm s ->
  scan_stacks s n l r=Some (l',r') ->
  denote (Cfg l r (scan_q s) (scan_dir s)) -[tm]->*
  denote (Cfg l' r' (scan_q s) (scan_dir s)).
Proof.
  destruct s as [q d w v x]. unfold scan_valid,scan_stacks,remove_run.
  destruct d; cbn [scan_q scan_dir scan_in scan_out scan_context]; intros H E.
  - destruct (RT.remove x r) as [r0|] eqn:Er; try discriminate.
    destruct (RT.remove_fast 32 (fast_rev w) n l) as [l0|] eqn:El; inverts E.
    cbn [denote left right state direction].
    rewrite !RT.push_spec,(RT.remove_spec _ _ _ Er),(RT.remove_fast_spec _ _ _ _ _ El).
    rewrite fast_rev_spec. change (N.to_nat 1) with 1%nat.
    cbn [lpow]. rewrite app_nil_r. apply H.
  - destruct (RT.remove (fast_rev x) l) as [l0|] eqn:El; try discriminate.
    destruct (RT.remove_fast 32 w n r) as [r0|] eqn:Er; inverts E.
    cbn [denote left right state direction].
    rewrite !RT.push_spec,(RT.remove_spec _ _ _ El),(RT.remove_fast_spec _ _ _ _ _ Er).
    rewrite !fast_rev_spec. change (N.to_nat 1) with 1%nat.
    cbn [lpow]. rewrite app_nil_r. apply H.
Qed.

Definition use_scan s n c : option config :=
  if eqb (state c) (scan_q s) then
    let c := orient (scan_dir s) c in
    match scan_stacks s n (left c) (right c) with
    | Some (l,r) => Some (Cfg l r (scan_q s) (scan_dir s))
    | None => None end
  else None.

Lemma use_scan_spec tm s n c c' : scan_valid tm s -> use_scan s n c=Some c' ->
  denote c -[tm]->* denote c'.
Proof.
  intros H. unfold use_scan. destruct (eqb_spec (state c) (scan_q s)); try discriminate.
  pose proof (orient_direction (scan_dir s) c) as Hd.
  pose proof (orient_state (scan_dir s) c) as Hq.
  rewrite <-(orient_spec (scan_dir s) c).
  remember (orient (scan_dir s) c) as z.
  destruct z as [l r q d]; cbn [left right state direction] in *; subst.
  destruct (scan_stacks s n l r) as [[l' r']|] eqn:E; intros Hc; inverts Hc.
  rewrite e. eapply scan_stacks_spec; eauto.
Qed.

Fixpoint zeros (xs:RT.t) := match xs with
  | [] => true
  | (w,_)::xs => if forallb (fun b=>eqb b 0) w then zeros xs else false end.
Lemma zero_word w : forallb (fun b=>eqb b 0) w=true -> w *> 0inf=0inf.
Proof.
  induction w as [|b w IH]; cbn; intros H; [reflexivity|].
  destruct b; cbn in H; try discriminate. rewrite IH by exact H. symmetry; apply const_unfold.
Qed.
Lemma zeros_spec xs : zeros xs=true -> RT.denote xs=0inf.
Proof.
  induction xs as [|[w n] xs IH]; cbn [zeros RT.denote]; intros H; [reflexivity|].
  destruct (forallb (fun b=>eqb b 0) w) eqn:E; try discriminate.
  rewrite IH by exact H. apply lpow_all0,zero_word,E.
Qed.

Section Cells.
Variable digit : Type.
Variable word : digit -> list Sym.
Variable W : list Sym.
Fixpoint cells_word (xs:list(digit*N)) : list Sym := match xs with
  | []=>[]
  | (p,n)::xs=>word p ++ W^^N.to_nat n ++ cells_word xs end.
Variable batch : N -> list(digit*N) -> option(N*list(digit*N)).

Fixpoint remove_cells xs r := match xs with
  | [] => Some r
  | (p,n)::xs => match RT.remove (word p) r with
    | None => None
    | Some r => match remove_run W n r with
      | Some r => remove_cells xs r | None => None end end end.
Fixpoint push_cells xs r := match xs with
  | [] => r
  | (p,n)::xs => RT.push (word p) 1 (RT.push W n (push_cells xs r)) end.

Lemma remove_cells_spec xs r r' : remove_cells xs r=Some r' ->
  RT.denote r=cells_word xs *> RT.denote r'.
Proof.
  gen r. induction xs as [|[p n] xs IH]; intros r H; cbn [remove_cells] in H.
  - inverts H; reflexivity.
  - destruct (RT.remove (word p) r) as [s|] eqn:E; try discriminate.
    destruct (remove_run W n s) as [s'|] eqn:E'; try discriminate.
    rewrite (RT.remove_spec _ _ _ E),(RT.remove_fast_spec _ _ _ _ _ E'),(IH _ H).
    cbn [cells_word]; rewrite !Str_app_assoc; reflexivity.
Qed.
Lemma push_cells_spec xs r : RT.denote (push_cells xs r)=cells_word xs *> RT.denote r.
Proof.
  induction xs as [|[p n] xs IH]; cbn [push_cells cells_word]; [reflexivity|].
  rewrite !RT.push_spec,IH. change (N.to_nat 1) with 1%nat.
  cbn [lpow]. rewrite app_nil_r,!Str_app_assoc. reflexivity.
Qed.

Definition bulk_stacks q (u:list Sym) t k xs c :=
  if eqb (state c) q then
    let c := orient R c in
    match RT.remove (fast_rev u) (left c),remove_run W k (right c),batch t xs with
    | Some l,Some r,Some (e,ys) => if zeros l then
      match remove_cells xs r with
      | Some r => Some (Cfg (left c) (RT.push W (k+e) (push_cells ys r)) q R)
      | None => None end else None
    | _,_,_ => None end
  else None.

Section BulkCorrect.
Variable tm : TM.
Variable q : Q.
Variable u : list Sym.
Hypothesis rule : forall t xs e ys k r, batch t xs=Some (e,ys) ->
  0inf <* rev u {{q}}> (W^^N.to_nat k *> cells_word xs *> r) -[tm]->*
  0inf <* rev u {{q}}> (W^^N.to_nat (k+e) *> cells_word ys *> r).

Lemma bulk_stacks_spec t k xs c c' : bulk_stacks q u t k xs c=Some c' ->
  denote c -[tm]->* denote c'.
Proof.
  unfold bulk_stacks. destruct (eqb_spec (state c) q); try discriminate.
  pose proof (orient_direction R c) as Hd. pose proof (orient_state R c) as Hq.
  rewrite <-(orient_spec R c). remember (orient R c) as z.
  destruct z as [l r q' d]; cbn [left right state direction] in *; subst.
  destruct (RT.remove (fast_rev u) l) as [l0|] eqn:El; try discriminate.
  destruct (remove_run W k r) as [r0|] eqn:Er; try discriminate.
  destruct (batch t xs) as [[e ys]|] eqn:Eb; try discriminate.
  destruct (zeros l0) eqn:Ez; try discriminate.
  destruct (remove_cells xs r0) as [r1|] eqn:Ec; intros H; inverts H.
  cbn [denote left right state direction].
  rewrite !RT.push_spec,push_cells_spec,(RT.remove_spec _ _ _ El),
    (zeros_spec _ Ez),(RT.remove_fast_spec _ _ _ _ _ Er),(remove_cells_spec _ _ _ Ec).
  rewrite fast_rev_spec. eapply rule; exact Eb.
Qed.
End BulkCorrect.
End Cells.


Definition initial := Cfg [] [] A R.
Lemma initial_spec : denote initial=c0.
Proof. reflexivity. Qed.
End Sk1Check.

Module Sk1Auto.
Import Sk1Check.
Import RM.
Local Opaque RT.remove_fast RT.remove RT.push.

(* Proposals need not be complete: the bulk/scan checkers certify each use. *)
Definition front_size (r:RT.t) := RT.size (firstn 2 r).
Definition periodic (w:list Sym) (r:RT.t) :=
  let '(x,v):=match r with
    | (x,Npos xH)::(v,_)::_=>(x,v)
    | (v,_)::_=>([],v) | []=>([],[]) end in
  eqb (x++v^^length w) (w^^length v++x).
Fixpoint count_run fuel w r : N*RT.t := match fuel with
  | O=>(0%N,r)
  | S fuel=>match (if periodic w r then RT.skip w (front_size r) r else None) with
    | Some(k,s)=>let '(n,s):=count_run fuel w s in ((k+n)%N,s)
    | None=>match RT.remove w r with
      | Some s=>let '(n,s):=count_run fuel w s in ((1+n)%N,s)
      | None=>(0%N,r) end end end.

Section Proposal.
Variable digit : Type.
Variable W : list Sym.
Variable word : digit -> list Sym.
Variable next : digit -> digit.
Variable take : digit -> nat.
Variable index : digit -> N.
Variable period : nat.
Variable order : list digit.
Fixpoint first_bad fuel p n : N := match fuel with
  | O=>1%N
  | S fuel=>if (N.of_nat(take p)<=?n)%N
    then (1+first_bad fuel (next p) (n-N.of_nat(take p)))%N else 1%N end.
Definition unsafe p n := (N.of_nat period*(n/2)+first_bad period p (n mod 2))%N.
Definition better (a b:option(digit*N*RT.t)) := match a,b with
  | Some(p,n,r),Some(q,m,s)=>if (n<?m)%N then b else a
  | None,_=>b | _,None=>a end.
Fixpoint choose ps r : option(digit*N*RT.t) := match ps with
  | []=>None
  | p::ps=>let cand:=match RT.remove (word p) r with
    | None=>None
    | Some r=>let '(n,r):=count_run 32 W r in Some(p,n,r) end in
    better cand (choose ps r) end.
Fixpoint propose_cells fuel r cap : N*list(digit*N) := match fuel with
  | O=>(0%N,[])
  | S fuel=>match choose order r with
    | None=>(0%N,[])
    | Some(p,n,r)=>
      let t:=N.pred(unsafe p n) in
      let t:=match cap with None=>t | Some u=>N.min t u end in
      let child:=((t+index p)/N.of_nat period)%N in
      if (child=?0)%N then (t,[(p,n)]) else
        let '(u,xs):=propose_cells fuel r (Some child) in
        (N.min t (N.of_nat period*u+N.of_nat (Nat.pred period)-index p)%N,(p,n)::xs)
    end end.
Definition proposal q (u:list Sym) c : option(N*N*list(digit*N)) :=
  if eqb (state c) q then
    let c:=orient R c in
    match RT.remove (fast_rev u) (left c) with
    | Some l=>if zeros l then
      let '(k,r):=count_run 32 W (right c) in
      let '(t,xs):=propose_cells 256 r None in
      if (t=?0)%N then None else Some(t,k,xs)
      else None
    | None=>None end
  else None.

End Proposal.

Fixpoint drop n r := match n with O=>r | S n=>drop n (snd(RT.pop r)) end.
Definition scan_count (s:Sk1Counter.scan) c : N :=
  if eqb (state c) (Sk1Counter.scan_q s) then
    let c:=orient (Sk1Counter.scan_dir s) c in
    if zeros (drop 11 (left c)) then 0%N else
    let '(ctx,dst,w,src):=match Sk1Counter.scan_dir s with
      | L=>(Sk1Counter.scan_context s,right c,fast_rev(Sk1Counter.scan_in s),left c)
      | R=>(fast_rev(Sk1Counter.scan_context s),left c,Sk1Counter.scan_in s,right c) end in
    match RT.remove ctx dst with
    | None=>0%N
    | Some _=>let '(n,tail):=count_run 32 w src in
      match Sk1Counter.scan_dir s with
      | L=>if zeros (drop 11 tail) then (n-6)%N else n | R=>n end end
  else 0%N.
Section Scan.
Variable min_scan : N.
Definition auto_scan s c :=
  let n:=scan_count s c in
  if (n<?min_scan)%N then None else use_scan s n c.
Fixpoint try_scans scans c := match scans with
  | []=>None | s::scans=>match auto_scan s c with
    | Some c=>Some c | None=>try_scans scans c end end.
Section Run.
Variable auto_bulk : config -> option config.
Definition advance tm scans c : config+unit := match auto_bulk c with
  | Some c=>inl c
  | None=>match try_scans scans c with
    | Some c=>inl c
    | None=>match RM.raw tm c with Some c=>inl c | None=>inr tt end end end.
Definition check tm scans fuel := match N_iter_until (advance tm scans) (inl initial) fuel with
  | inl _=>false | inr _=>true end.

Section Correct.
Variable tm:TM.
Variable scans:list Sk1Counter.scan.
Hypothesis scans_ok:Forall (Sk1Counter.scan_valid tm) scans.
Hypothesis bulk_ok:forall c c', auto_bulk c=Some c' -> denote c -[tm]->* denote c'.

Lemma auto_scan_spec s c c': Sk1Counter.scan_valid tm s -> auto_scan s c=Some c' ->
  denote c -[tm]->* denote c'.
Proof.
  intros H. unfold auto_scan. destruct (N.ltb (scan_count s c) min_scan); try discriminate.
  apply use_scan_spec,H.
Qed.
Lemma try_scans_spec ss c c':Forall(Sk1Counter.scan_valid tm) ss -> try_scans ss c=Some c' ->
  denote c -[tm]->* denote c'.
Proof.
  intros H. induction H; cbn [try_scans]; [discriminate|].
  destruct (auto_scan x c) as [c''|] eqn:E; [intros H'; inverts H'|apply IHForall].
  eapply auto_scan_spec; eauto.
Qed.
Lemma advance_spec c:match advance tm scans c with
  | inl c'=>denote c -[tm]->* denote c' | inr _=>halted tm (denote c) end.
Proof.
  unfold advance. destruct (auto_bulk c) as [c'|] eqn:E; [eapply bulk_ok; eauto|].
  destruct (try_scans scans c) as [c'|] eqn:Es; [eapply try_scans_spec; eauto|].
  pose proof(RM.raw_spec tm c) as H. destruct(RM.raw tm c); [apply evstep_one,H|exact H].
Qed.
Theorem check_spec fuel:check tm scans fuel=true -> halts tm c0.
Proof.
  rewrite <-initial_spec.
  pose proof (@N_iter_until_spec config unit (advance tm scans) (inl initial) fuel
    (fun c=>denote initial -[tm]->* denote c)
    (fun _=>halts tm (denote initial))) as H.
  assert (Hstep:forall c,denote initial -[tm]->* denote c ->
    match advance tm scans c with
    | inl c'=>denote initial -[tm]->* denote c' | inr _=>halts tm (denote initial) end).
  { intros c E. pose proof(advance_spec c) as I. destruct(advance tm scans c).
    - eapply evstep_trans; eauto.
    - eapply halts_evstep; [apply halted_halts,I|exact E]. }
  specialize (H Hstep ltac:(constructor)). unfold check.
  destruct(N_iter_until (advance tm scans) (inl initial) fuel); [discriminate|].
  intros _. exact H.
Qed.
End Correct.
End Run.
End Scan.
End Sk1Auto.

Module Sk1Auto6.
Import Sk1Counter Sk1Check Sk1Auto.
Import RM.

Definition index p : N := match p with
  | D0=>0 | D1=>1 | D2=>2 | D3=>3 | D4=>4 | D5=>5 end%N.
Definition proposal q := Sk1Auto.proposal digit W word next take index 6
  [D5;D4;D3;D2;D1;D0] q [1;0;1].
Definition auto_bulk q c := match proposal q c with
  | Some(t,k,xs)=>bulk_stacks digit word W batch q [1;0;1] t k xs c | None=>None end.
Lemma auto_bulk_spec tm q
  (rule:forall t xs e ys k r, batch t xs=Some(e,ys) ->
    start q (W^^N.to_nat k *> Sk1Counter.cell_word xs *> r) -[tm]->*
    start q (W^^N.to_nat(k+e) *> Sk1Counter.cell_word ys *> r)) c c':
  auto_bulk q c=Some c' -> denote c -[tm]->* denote c'.
Proof.
  unfold auto_bulk. destruct(proposal q c) as [[[t k] xs]|]; try discriminate.
  eapply bulk_stacks_spec; exact rule.
Qed.
End Sk1Auto6.

Module Sk1Auto94.
Import Sk1Check Sk1Counter7 Sk1Auto.
Import RM.

Definition entry (r:side) := 0inf <* <[1;1;1;1;1;0] {{D}}> r.
Definition index p : N := match p with
  | D0=>0 | D1=>1 | D2=>2 | D3=>3 | D4=>4 | D5=>5 | D6=>6 end%N.

Definition proposal := Sk1Auto.proposal digit W word next take index 7
  [D3;D5;D4;D0;D6;D2;D1] D [1;1;1;1;1;0].
Definition auto_bulk c := match proposal c with
  | Some(t,k,xs)=>bulk_stacks digit word W batch D [1;1;1;1;1;0] t k xs c | None=>None end.
Lemma auto_bulk_spec tm
  (rule:forall t xs e ys k r, batch t xs=Some(e,ys) ->
    entry (W^^N.to_nat k *> Sk1Counter7.cell_word xs *> r) -[tm]->*
    entry (W^^N.to_nat(k+e) *> Sk1Counter7.cell_word ys *> r)) c c':
  auto_bulk c=Some c' -> denote c -[tm]->* denote c'.
Proof.
  unfold auto_bulk. destruct(proposal c) as [[[t k] xs]|]; try discriminate.
  eapply bulk_stacks_spec; exact rule.
Qed.
End Sk1Auto94.
