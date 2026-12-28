(* Common diagonal counter proof for L66_30 through L66_33. *)
From Coq Require String List Lia ZifyNat NArith PArith ZArith Bool QArith Lqa Qpower PeanoNat.
From BusyCoq Require Individual62 Longitudinal ES_v3 DivModCases Helper.

Module Diagonal.
Import Individual62 Longitudinal ES_v3 DivModCases.
Import String List Lia ZifyNat NArith.
Import ListNotations.
Open Scope nat.
Open Scope list.

Inductive letter := sep | d0 | d1.
Definition bit b := if b : bool then d1 else d0.
Definition val b := if b : bool then 1 else 0.
Module Export Map52.
Import List ListNotations ZArith PArith PeanoNat Bool.
Local Open Scope list_scope.

Local Open Scope nat_scope.

(* Positive, little-endian: p stores G-1 in K, the whole number in J. *)
Definition low p := match p with xO _ => false | _ => true end.
Fixpoint bits p :=
  match p with
  | xH => [d1]
  | xI q => d1 :: bits q
  | xO q => d0 :: bits q
  end.
Definition large p := match p with xH => false | _ => true end.
Definition put (c:letter) := option_map (cons c).
Fixpoint odd1 x :=
  match x with d1::w => negb (odd1 w) | _ => false end.
Fixpoint sweep x p j : option (list letter) :=
  if large p then
    match x with
    | [] => Some (if j : bool then bits p else sep :: bits p)
    | sep::w =>
      if j then put (bit (low p)) (sweep w (xI (Pos.div2 p)) false)
      else put sep (sweep w (xI p) false)
    | d0::w =>
      if j then put (bit (low p)) (sweep w (Pos.div2 p) true)
      else put sep (sweep w p true)
    | d1::w =>
      if j then sweep w (Pos.pred_double p) false
      else if odd1 w then
        match w with d1::v => put sep (sweep v (xO p) false) | _ => None end
      else match p with
           | xI q => put (bit (negb (low q))) (sweep w (xO (Pos.div2_up q)) false)
           | _ => None
           end
    end
  else None.

Lemma large_spec p : large p = true -> 2 <= Pos.to_nat p.
Proof. destruct p; try discriminate; lia. Qed.

Lemma halves p : large p = true ->
  Pos.to_nat p = val (low p) + Pos.to_nat (Pos.div2 p)*2.
Proof. destruct p; try discriminate; cbn [Pos.div2 low val]; lia. Qed.

Lemma sweep_large {x p j y} : sweep x p j = Some y -> large p = true.
Proof. destruct x; cbn [sweep]; destruct (large p); auto; discriminate. Qed.

Ltac pull H :=
  lazymatch type of H with
  | put _ ?q = Some _ =>
    let W := fresh in destruct q eqn:W; [inversion H; subst; clear H|discriminate]
  end.

Local Open Scope Z_scope.
Definition level c := match c with sep => 1 | _ => -1 end.
Fixpoint height (x:list letter) :=
  match x with [] => 0 | c::w => level c + height w end.
Lemma height_app x y : height (x++y) = height x+height y.
Proof. induction x; cbn [app height]; lia. Qed.

Definition proper h (x:list letter) :=
  forall a c b, x = a++c::b -> -1 <= h+height a.
Fixpoint guard h (x:list letter) :=
  match x with
  | [] => true
  | c::w => (-1 <=? h) && guard (h+level c) w
  end.
Lemma guard_ok x h : guard h x = true <-> proper h x.
Proof.
  revert h. induction x as [|c x IH]; intros h.
  - split; [intros _ [|] ? ?; discriminate|reflexivity].
  - cbn [guard]; rewrite Bool.andb_true_iff, Z.leb_le, IH. split.
    + intros [P B] [|d a] u v E; cbn [height]; [lia|].
      inversion E; subst. specialize (B a u v eq_refl); lia.
    + intro P; split.
      * specialize (P [] c x eq_refl); cbn [height] in P; lia.
      * intros a d b ->. specialize (P (c::a) d b eq_refl); cbn [height] in P; lia.
Qed.

Definition F x := sweep x 3%positive false.
Inductive history x : nat -> list letter -> Prop :=
| h_start : history x 0 x
| h_next n u v : history x n u -> proper 0 u -> F u = Some v -> history x (S n) v.

Definition forever x := exists P : list letter -> Prop,
  P x /\ forall u, P u -> exists v, F u=Some v /\ P v.
Lemma forever_from x y : F x=Some y -> forever y -> forever x.
Proof.
  intros E [P [I H]]. exists (fun u => x=u \/ P u); split; auto.
  intros u [<-|B].
  - exists y; auto.
  - destruct (H u B) as [v [G S]]. exists v; auto.
Qed.

Lemma history_forever {x n y} : history x n y -> forever y -> forever x.
Proof. induction 1; eauto using forever_from. Qed.

Fixpoint iterate n x :=
  match n with
  | O => Some x
  | S k =>
    match iterate k x with
    | Some w => if guard 0 w then F w else None
    | None => None
    end
  end.
Lemma iterate_spec n x y : iterate n x = Some y -> history x n y.
Proof.
  revert y; induction n; intros y H; cbn [iterate] in H.
  - inversion H; constructor.
  - destruct (iterate n x) as [w|]; [|discriminate].
    destruct (guard 0 w) eqn:G; [|discriminate].
    eapply h_next with (u:=w); [apply IHn; reflexivity|now apply guard_ok|exact H].
Qed.

Inductive seed : list letter -> Prop :=
| seed52 : seed [d1]
| seed53 : seed [sep;d0;d0;d1]
| seed54 : seed []
| seed55 : seed [d0;d1].

(* The guard inspects strict prefixes; no bound on zero runs is needed. *)
Definition trimmed x := forall u, x <> u++[d0].
Lemma trimmed_tail {c x} : trimmed (c::x) -> trimmed x.
Proof. intros T u H; apply (T (c::u)); now rewrite H. Qed.

Lemma proper_cons h c x : proper h (c::x) <-> -1 <= h /\ proper (h+level c) x.
Proof. rewrite <-!guard_ok. cbn [guard]. now rewrite Bool.andb_true_iff, Z.leb_le. Qed.

Lemma power_step h : -1 <= h -> 2^(h+2)=2*2^(h+1) /\ 2^(h+3)=2*2^(h+2).
Proof.
  intro H; split; [replace (h+2) with (Z.succ (h+1))|replace (h+3) with (Z.succ (h+2))];
    try lia; apply Z.pow_succ_r; lia.
Qed.
Lemma put_ok c w : w <> None -> put c w <> None.
Proof. destruct w; [discriminate|auto]. Qed.
Lemma large_of_Z p : 2 <= Z.pos p -> large p = true.
Proof. destruct p; auto; lia. Qed.

Lemma sweep_success : forall x h p (j:bool), trimmed x -> proper h x ->
  2 <= Z.pos p -> 2^(h+(if j then 3 else 2)) <= Z.pos p+1 ->
  (j=false -> low p=false -> odd1 x=false) -> sweep x p j <> None.
Proof.
  fix IH 1. intros x h p j D P L W A.
  pose proof (large_of_Z p L) as E.
  destruct x as [|c w]; cbn [sweep]; rewrite E; [discriminate|].
  apply proper_cons in P as [H P]. pose proof (power_step h H) as [U V].
  pose proof (trimmed_tail D) as T.
  destruct c; cbn [level] in P; destruct j.
  - apply put_ok, (IH w (h+1)); [assumption|assumption|lia| |cbn [low]; congruence].
    replace (h+1+2) with (h+3) by lia. destruct p; cbn [Pos.div2]; lia.
  - apply put_ok, (IH w (h+1)); [assumption|assumption|lia| |cbn [low]; congruence]. replace (h+1+2) with (h+3) by lia. lia.
  - assert (0<=h) as B.
    { destruct w; [exfalso; apply (D []); reflexivity|apply proper_cons in P; lia]. }
    assert (8<=2^(h+3)) by (change (2^3<=2^(h+3)); apply Z.pow_le_mono_r; lia).
    apply put_ok, (IH w (h+ -1)); [assumption|assumption| | |congruence];
      replace (h+ -1+3) with (h+2) by lia; destruct p; cbn [Pos.div2]; lia.
  - apply put_ok, (IH w (h+ -1)); [assumption|assumption|lia| |congruence]. replace (h+ -1+3) with (h+2) by lia. assumption.
  - assert (Z.pos (Pos.pred_double p)+1 = 2*Z.pos p) as R.
    { change (Z.succ (Z.pos (Pos.pred_double p)) = 2*Z.pos p).
      rewrite <-Pos2Z.inj_succ, Pos.succ_pred_double. reflexivity. }
    apply (IH w (h+ -1)); [assumption|assumption| | |].
    + lia.
    + replace (h+ -1+2) with (h+1) by lia. lia.
    + intros _; destruct p; cbn [Pos.pred_double low]; discriminate.
  - destruct (odd1 w) eqn:O.
    + destruct w as [|[| |] v]; try discriminate.
      apply proper_cons in P as [R P]. cbn [level] in P.
      apply put_ok, (IH v (h+ -1+ -1)); [exact (trimmed_tail T)|assumption| | |].
      * lia.
      * replace (h+ -1+ -1+2) with h by lia. pose proof (power_step (h-1) ltac:(lia)).
        replace (h-1+1) with h in H0 by lia. replace (h-1+2) with (h+1) in H0 by lia. lia.
      * cbn [odd1] in O. now apply negb_true_iff in O.
    + destruct p as [q|q|]; [|specialize (A eq_refl eq_refl); cbn [odd1] in A; rewrite O in A; discriminate|lia].
      apply put_ok, (IH w (h+ -1)); [assumption|assumption| | |auto].
      * lia.
      * replace (h+ -1+2) with (h+1) by lia. destruct q; cbn [Pos.div2_up]; lia.
Qed.

Lemma next x : trimmed x -> proper 0 x -> exists y, F x = Some y.
Proof.
  intros T P. pose proof (sweep_success x 0 3%positive false T P
    ltac:(lia) ltac:(now compute) ltac:(discriminate)) as H.
  unfold F. destruct (sweep x 3%positive false); [eauto|contradiction].
Qed.

Lemma bits_last p : exists w, bits p = w++[d1].
Proof.
  induction p; [| |exists (@nil letter); reflexivity];
    destruct IHp as [w E].
  - exists (d1::w); cbn [bits app]; congruence.
  - exists (d0::w); cbn [bits app]; congruence.
Qed.

(* Walk before the terminal T; the last index counts gains. *)
Inductive walk : list letter -> positive -> bool ->
                 list letter -> positive -> bool -> nat -> Prop :=
| wNil p j : large p = true -> walk [] p j [] p j O
| wT p x y q k u : large p = true -> walk x (xI p) false y q k u ->
    walk (sep::x) p false (sep::y) q k u
| w11 p x y q k u : large p = true -> walk x (xO p) false y q k u ->
    walk (d1::d1::x) p false (sep::y) q k (S u)
| w1 p x y q k u : walk x (xO (Pos.div2_up p)) false y q k u ->
    walk (d1::x) (xI p) false (bit (negb (low p))::y) q k u
| w0 p x y q k u : large p = true -> walk x p true y q k u ->
    walk (d0::x) p false (sep::y) q k u
| wJT p x y q k u : large p = true -> walk x (xI (Pos.div2 p)) false y q k u ->
    walk (sep::x) p true (bit (low p)::y) q k u
| wJ1 p x y q k u : large p = true -> walk x (Pos.pred_double p) false y q k u ->
    walk (d1::x) p true y q k (S u)
| wJ0 p x y q k u : large p = true -> walk x (Pos.div2 p) true y q k u ->
    walk (d0::x) p true (bit (low p)::y) q k u.
Definition finish q k := if k : bool then bits q else sep::bits q.

Lemma sweep_walk : forall x p j y, sweep x p j = Some y ->
  exists v q k u, walk x p j v q k u /\ y=v++finish q k.
Proof.
  fix IH 1; intros x p j y H. pose proof (sweep_large H) as G.
  destruct x as [|[| |] w]; cbn [sweep] in H; rewrite G in H; destruct j.
  1,2: inversion H; subst; eexists [], p, _, O; split; [apply wNil,G|reflexivity].
  all: try pull H.
  6: destruct (odd1 w) eqn:L.
  6: destruct w as [|[| |] v]; try discriminate; pull H.
  7: destruct p; try discriminate; pull H.
  all: match goal with
  | I : sweep ?x ?p ?j = Some ?y |- _ =>
      destruct (IH x p j y I) as [a [q [k [u [W ->]]]]]
  end.
  all: eexists _, q, k, _; split;
    [solve [econstructor; eassumption]
    |reflexivity].
Qed.

Definition extra j := if j : bool then 2 else 0.
Lemma walk_height {x p j y q k u} : walk x p j y q k u ->
  height y + extra j = height x + 3*Z.of_nat u + extra k.
Proof.
  induction 1; cbn [extra height level] in *;
    try (destruct (low p); cbn [bit negb level]); lia.
Qed.
Lemma large_start {x p j y q k u} : walk x p j y q k u -> large p=true.
Proof. destruct 1; auto. Qed.
Lemma end_large {x p j y q k u} : walk x p j y q k u -> large q=true.
Proof. induction 1; auto. Qed.

Lemma end_K {x p j y q k u} : walk x p j y q k u ->
  trimmed x -> (x=[] -> j=false) -> k=false.
Proof.
  induction 1; intros T A; [now apply A|..];
    apply IHwalk; try (eapply trimmed_tail; eassumption); auto.
  all: try exact (trimmed_tail (trimmed_tail T)).
  all: intro R; subst; exfalso; apply (T []); reflexivity.
Qed.

Lemma F_walk {x z} : trimmed x -> F x = Some z ->
  exists y q u, walk x 3%positive false y q false u /\ z=y++sep::bits q.
Proof.
  intros T H. destruct (sweep_walk _ _ _ _ H) as [y [q [k [u [W ->]]]]].
  pose proof (end_K W T (fun _ => eq_refl)); subst k.
  exists y,q,u; auto.
Qed.

End Map52.

Notation t := [S1;S1;S0;S0].
Notation z := [S0;S0].
Notation o := [S1;S0].
Definition dig b := if b : bool then o else z.
Definition left r : DH0 := (r,[S0]).
Definition send q : DH0 := (q,<[S1;S1;S0;S1]).

Section Sound.
Variable tm : TM.
Variables q p r : Q.
Local Notation h := [((p,[S1]),left r)].
Local Notation a := [(send q,left r)].
Local Notation u := [((q,<[S0;S1;S0;S1]),left r)].
Local Notation j := [((q,[S1;S1]),left r)].

Inductive budget z0 : bool -> list (DH0*DH0) -> Prop :=
| ba n : Pos.to_nat z0=3+n*2 -> budget z0 false (a++h^^n)
| bu n : Pos.to_nat z0=2+n*2 -> budget z0 false (u++h^^n)
| bj n : Pos.to_nat z0=2+n -> budget z0 true (j++h^^n).

Inductive view : side -> list letter -> Prop :=
| vBlank : view 0inf []
| v0 s x : view s x -> view (z*>s) (d0::x)
| v1 s x : view s x -> view (o*>s) (d1::x)
| vT s s' x : sideRLs tm h s s' -> view s' x -> view (t*>s) (sep::x).

Record rules : Prop := {
  emit : forall s, 0inf {{{(left r,L)}}} s -[tm]->+ 0inf {{{(send q,R)}}} s;
  atT n : segRLs tm (a++h^^n) (h++a++h^^(1+n*2)) t t;
  pcT n : segRLs tm (u++h^^n) (h++a++h^^(n*2)) t t;
  at11 n : segRLs tm (a++h^^n) (u++h^^(1+n*2)) (o++o) t;
  pc11 n : segRLs tm (u++h^^n) (u++h^^(n*2)) (o++o) t;
  at1 n b : segRLs tm (a++h^^(val b+n*2)) (u++h^^n) o (dig b);
  at0 n : segRLs tm (a++h^^n) (j++h^^(n*2)) z t;
  pc0 n : segRLs tm (u++h^^(1+n)) (j++h^^(1+n*2)) z t;
  pcEnd : segRLs tm u [] z (t++[S1]);
  join1 : segRLs tm h j [S1] [];
  jT n b : segRLs tm (j++h^^(val b+n*2)) (h++a++h^^n) t (dig b);
  j1 n : segRLs tm (j++h^^n) (a++h^^n) o [];
  j0 n b : segRLs tm (j++h^^(2+val b+n*2)) (j++h^^n) z (dig b);
  jEnd b : sideRLs tm (j++h^^(val b)) 0inf (dig b*>o*>0inf)
}.

Hypothesis Laws : rules.
Definition run hs s x := exists s', sideRLs tm hs s s' /\ view s' x.

Lemma putT {hs ks} w s y :
  segRLs tm hs ks w t -> run (ks++h) s y -> run hs (w*>s) (sep::y).
Proof.
  intros G [s' [H V]]; apply sideRLs_split in H as [v [L M]].
  exists (t*>v); split; [eapply segRLs_sideRLs_concat|eapply vT]; eauto.
Qed.

Lemma putD {hs ks w s y b} :
  segRLs tm hs ks w (dig b) -> run ks s y -> run hs (w*>s) (bit b::y).
Proof.
  intros G [s' [H V]]; exists (dig b*>s'); split.
  - eapply segRLs_sideRLs_concat; eauto.
  - destruct b; constructor; assumption.
Qed.

Lemma readT hs s v y :
  sideRLs tm h s v -> run hs v y -> run (h++hs) s y.
Proof.
  intros G [s' [H V]]; exists s'; split; [eapply sideRLs_trans|]; eauto.
Qed.

Lemma run_hash hs n s y : run (hs++h^^(1+n)) s y -> run ((hs++h^^n)++h) s y.
Proof. replace (1+n) with (n+1) by lia; rewrite lpow_add, app_assoc; auto. Qed.

Import PArith.
Definition step v b x y :=
  forall hs s, budget v b hs -> view s x -> run hs s y.
Lemma fromK v x y : step v true x y -> step v false (d0::x) (sep::y).
Proof.
  intros I hs s B V. inverts V. inverts B.
  - eapply (putT _ _ _ (at0 Laws _)),run_hash,I; [eapply bj;lia|assumption].
  - destruct n.
    + destruct (I _ _ (bj v 0 ltac:(lia)) ltac:(eassumption)) as [w [Act U]].
      exists (t*>[S1]*>s2); split.
      * apply (segRLs_sideRLs_concat (pcEnd Laws)); constructor.
      * eapply vT; [apply (segRLs_sideRLs_concat (join1 Laws) Act)|assumption].
    + eapply (putT _ _ _ (pc0 Laws _)),run_hash,I; [eapply bj;lia|assumption].
Qed.

Lemma half v : large v=true ->
  exists n, Pos.to_nat (Pos.div2 v)=1+n /\ Pos.to_nat v=2+val (low v)+n*2.
Proof.
  intro G. pose proof (halves v G).
  pose proof (Pos2Nat.is_pos (Pos.div2 v)).
  exists (Pos.to_nat (Pos.div2 v)-1); lia.
Qed.
Lemma fromJ v x y : large v=true -> large (Pos.div2 v)=true ->
  step (Pos.div2 v) true x y ->
  step v true (d0::x) (bit (low v)::y).
Proof.
  intros A B I hs s H V. inverts V. inverts H.
  destruct (half v A) as [k [K D]]. apply large_spec in B.
  destruct k as [|k]; [lia|].
  replace n with (2+val (low v)+k*2) by lia.
  eapply (putD (j0 Laws _ _)), I; [eapply bj;lia|assumption].
Qed.

Lemma bits_end v : large v=true -> step v true [] (bits v).
Proof.
  induction v; intro G; [| |discriminate].
  all: destruct (large v) eqn:H; intros hs s B V; inverts V.
  1,3: match type of B with budget ?p0 _ _=>apply (fromJ p0 [] (bits v) eq_refl H (IHv eq_refl) hs 0inf B) end;
        replace 0inf with (z*>0inf) by solve_const0_eq; repeat constructor.
  all: destruct v; try discriminate; inverts B.
  - replace n with (val true) by (cbn [val];lia).
    eexists; split; [apply (jEnd Laws)|repeat constructor].
  - replace n with (val false) by (cbn [val];lia).
    eexists; split; [apply (jEnd Laws)|repeat constructor].
Qed.

Lemma walk_sound {x v b y e f m} : walk x v b y e f m ->
  step v b x (y++finish e f).
Proof.
  induction 1; cbn [app].
  { match goal with j1:bool |- _ => destruct j1 end; [now apply bits_end|].
    intros hs s B V. inverts V.
    apply (fromK _ [] _ (bits_end _ H) _ 0inf B).
    replace 0inf with (z*>0inf) by solve_const0_eq. repeat constructor. }
  4: now apply fromK.
  6: apply fromJ; [assumption|eapply large_start;eassumption|assumption].
  all: intros hs s B V; inverts V; inverts B.
  - eapply (putT _ _ _ (atT Laws _)). rewrite <-app_assoc.
    eapply readT; [eassumption|]. apply run_hash.
    eapply IHwalk; [eapply ba;lia|assumption].
  - eapply (putT _ _ _ (pcT Laws _)). rewrite <-app_assoc.
    eapply readT; [eassumption|]. apply run_hash.
    eapply IHwalk; [eapply ba;lia|assumption].
  - match goal with H : view _ (d1::_) |- _ => inverts H end.
    eapply (putT (o++o) _ _ (at11 Laws _)),run_hash,IHwalk; [eapply bu;lia|eassumption].
  - match goal with H : view _ (d1::_) |- _ => inverts H end.
    eapply (putT (o++o) _ _ (pc11 Laws _)),run_hash,IHwalk; [eapply bu;lia|eassumption].
  - pose (k0:=Pos.to_nat (Pos.div2_up p0)-1).
    replace n with (val (negb (low p0))+k0*2)
      by (unfold k0; destruct p0; cbn [val low negb Pos.div2_up];lia).
    eapply (putD (at1 Laws _ _)),IHwalk; [apply bu; unfold k0; lia|assumption].
  - lia.
  - destruct (half _ H) as [k0 [K D]]. replace n with (val (low p0)+k0*2) by lia.
    eapply (putD (jT Laws _ _)),readT; [eassumption|].
    eapply IHwalk; [eapply ba;lia|assumption].
  - destruct (IHwalk _ _ (ba (Pos.pred_double p0) n ltac:(pose proof (Pos2Nat.inj_succ (Pos.pred_double p0)) as Y; rewrite Pos.succ_pred_double in Y;lia)) ltac:(eassumption)) as [w [I G]].
    exists w;split;[apply (segRLs_sideRLs_concat (j1 Laws n) I)|assumption].
Qed.

Definition start s := 0inf {{{(send q,R)}}} s.

Lemma reduction s x : c0 -[tm]->* start s -> view s x -> forever x -> ~halts tm c0.
Proof.
  intros Init V [P [H Step]]; eapply multistep_nonhalt; [apply Init|].
  eapply progress_nonhalt_cond with (P:=fun w => exists X, view w X /\ P X).
  2: eauto.
  intros w [X [I M]]; destruct (Step X M) as [y [G Y]].
  destruct (sweep_walk _ _ _ _ G) as (d&e&f&m&W&->).
  destruct (walk_sound W _ _ (ba 3%positive 0 eq_refl) I) as [w' [ES N]].
  exists w'; split; [|eauto].
  eapply progress_trans; [apply (sideRLs_1 _ _ _ _ _ ES)|].
  apply (emit Laws).
Qed.

End Sound.
Lemma segRLs_phase_addmul tm h s1 s2 a a' n b b' w1 w2:
  segRLs tm (s1++h^^b) (s2++h^^b') w1 w2 ->
  segRLs tm (h^^a) (h^^a') w2 w2 ->
  segRLs tm (s1++h^^(b+n*a)) (s2++h^^(b'+n*a')) w1 w2.
Proof.
  intros H0 H1.
  do 2 rewrite lpow_add; do 2 rewrite app_assoc.
  eapply segRLs_trans; [apply H0|].
  applys_eq (segRLs_addmul_v2 a a' n 0 0); try flia.
  - constructor.
  - apply H1.
Qed.

Ltac check_side :=
  lazymatch goal with
  | |- sideRLs _ _ 0inf (?x*>?y*>0inf) =>
    apply BoundedConfig.sideRLs_c_spec with (T:=1000) (r:=[]) (r':=x++y)
  end; reflexivity.
Ltac check_seg := apply BoundedConfig.segRLs_c_spec with (T:=1000); reflexivity.
Ltac phase n b b' a a' :=
  repeat rewrite app_assoc;
  lazymatch goal with
  | |- segRLs ?m (?s1 ++ ?h ^^ _) (?s2 ++ _ ^^ _) _ _ =>
    applys_eq (segRLs_phase_addmul m h s1 s2 a a' n b b');
    unfold DH0; flia; check_seg
  end.
Ltac plain b b' a a' := let n := fresh in intro n; phase n b b' a a'.
Ltac digit k :=
  let n := fresh in let b := fresh in intros n b; destruct b;
  [phase n (k+1) 0 2 1|phase n k 0 2 1].
Ltac check_rules :=
  constructor;
  [ intro; unfold left,send; esx
  | plain 0 1 1 2 | plain 0 0 1 2
  | plain 0 1 1 2 | plain 0 0 1 2
  | digit 0 | plain 0 0 1 2 | plain 1 1 1 2
  | check_seg | check_seg
  | digit 0 | plain 0 0 1 1 | digit 2
  | intros []; check_side ].

End Diagonal.

Module Counter.
Import List ListNotations ZArith PArith Lia ZifyNat PeanoNat Bool Diagonal.

Import QArith Qpower Lqa.
Local Open Scope Q_scope.
Local Open Scope list_scope.

Fixpoint scale x : Q :=
  match x with
  | [] => 1
  | sep::w => (1#2)*scale w
  | _::w => 2*scale w
  end.
Fixpoint mass x : Q :=
  match x with
  | [] => 0
  | sep::w => (1#2)*mass w
  | _::w => 1+2*mass w
  end.
Fixpoint zeros x : Q :=
  match x with
  | [] => 0
  | sep::w => (1#2)*zeros w
  | d0::w => 1+2*zeros w
  | d1::w => 2*zeros w
  end.
Lemma signs x : 0 < scale x /\ 0 <= zeros x <= mass x.
Proof. induction x as [|[| |] x IH]; cbn [scale zeros mass]; lra. Qed.
Lemma scale_app x y : scale (x++y) == scale x * scale y.
Proof. induction x as [|[| |] x IH]; cbn [app scale]; try rewrite IH; ring. Qed.
Lemma mass_app x y : mass (x++y) == mass x + scale x * mass y.
Proof. induction x as [|[| |] x IH]; cbn [app scale mass]; try rewrite IH; ring. Qed.
Lemma zeros_app x y : zeros (x++y) == zeros x + scale x * zeros y.
Proof. induction x as [|[| |] x IH]; cbn [app scale zeros]; try rewrite IH; ring. Qed.

Definition num p := inject_Z (Z.pos p).
Lemma num_I p : num (xI p) == 2*num p+1.
Proof. unfold num, Qeq, Qplus, Qmult, inject_Z; cbn; lia. Qed.
Lemma num_O p : num (xO p) == 2*num p.
Proof. unfold num, Qeq, Qmult, inject_Z; cbn; lia. Qed.
Lemma num_s p : num (Pos.succ p) == num p+1.
Proof. unfold num, Qeq, Qplus, inject_Z; cbn; lia. Qed.
Lemma num_pred p : num (Pos.pred_double p) == 2*num p-1.
Proof.
  pose proof (num_s (Pos.pred_double p)).
  rewrite Pos.succ_pred_double, num_O in H; lra.
Qed.

Definition amount p j :=
  (num p+1) * (if j:bool then 1 else (1#2)).
Definition loss p j y q k := amount p j + zeros y - scale y * amount q k.

Lemma loss_cat {p j y} q k w r b :
  loss p j (y++w) r b == loss p j y q k + scale y * loss q k w r b.
Proof. unfold loss; rewrite zeros_app, scale_app; ring. Qed.

Definition factor j : Q := if j:bool then 4 else 1.
Fixpoint discount n : Q :=
  match n with O => 1 | S m => (1#8)*discount m end.
Lemma walk_scale {x p j y q k u} : walk x p j y q k u ->
  factor k * scale y == factor j * scale x * discount u.
Proof.
  induction 1; try destruct (low p); cbn [bit negb scale discount factor] in *;
    try ring; lra.
Qed.

Ltac calc_loss :=
  unfold loss, amount; cbn [bit negb low Pos.div2 Pos.div2_up zeros scale];
  repeat first [rewrite num_O|rewrite num_I|rewrite num_s|rewrite num_pred]; try change (num xH) with (1%Q); ring.

Lemma loss_nil p j : loss p j [] p j == 0.
Proof. calc_loss. Qed.
Lemma loss_T p y q k : loss p false (sep::y) q k == (1#2)*loss (xI p) false y q k.
Proof. calc_loss. Qed.
Lemma loss_11 p y q k :
  loss p false (sep::y) q k == (1#4)+(1#2)*loss (xO p) false y q k.
Proof. calc_loss. Qed.
Lemma loss_1 p y q k :
  loss (xI p) false (bit (negb (low p))::y) q k == 2*loss (xO (Pos.div2_up p)) false y q k.
Proof. destruct p; calc_loss. Qed.
Lemma loss_0 p y q k : loss p false (sep::y) q k == (1#2)*loss p true y q k.
Proof. calc_loss. Qed.
Lemma loss_JT p y q k : large p=true ->
  loss p true (bit (low p)::y) q k == 2*loss (xI (Pos.div2 p)) false y q k.
Proof. destruct p; try discriminate; intros; calc_loss. Qed.
Lemma loss_J1 p y q k :
  loss p true y q k == 1+loss (Pos.pred_double p) false y q k.
Proof. calc_loss. Qed.
Lemma loss_J0 p y q k : large p=true ->
  loss p true (bit (low p)::y) q k == 2*loss (Pos.div2 p) true y q k.
Proof. destruct p; try discriminate; intros; calc_loss. Qed.

Ltac charge_cases_with pre :=
  induction 1; pre;
  [ rewrite loss_nil
  | rewrite loss_T
  | rewrite loss_11
  | rewrite loss_1
  | rewrite loss_0
  | rewrite loss_JT by assumption
  | rewrite loss_J1
  | rewrite loss_J0 by assumption ].

Ltac charge_cases := charge_cases_with ltac:(idtac).

Lemma loss_basic {x p j y q k u} : walk x p j y q k u ->
  0 <= loss p j y q k /\ (u=O -> loss p j y q k == 0).
Proof. charge_cases; split; try discriminate; intros; lra || intuition lra. Qed.

Definition credit x := mass x - (1#2)*zeros x.
Definition debit p j y q k := mass y + (3#2)*loss p j y q k.
Definition slack x p j y q k := credit x - debit p j y q k.

Lemma walk_charge {x p j y q k u} : walk x p j y q k u ->
  debit p j y q k <= factor j * credit x + (if j then 1 else 0).
Proof.
  unfold debit,credit. charge_cases.
  1: destruct j; cbn [factor mass zeros]; lra.
  all: try pose proof (signs x); try destruct (low p);
    cbn [factor bit negb mass zeros] in *; lra.
Qed.

Lemma pow_step h : 2^(h+1) == 2*2^h.
Proof. rewrite Qpower_plus by discriminate; ring_simplify; reflexivity. Qed.
Lemma pow_back h : 2^(h+ -1) == (1#2)*2^h.
Proof. rewrite Qpower_plus by discriminate; change (2^(-1)) with (1#2); ring. Qed.
Lemma pow_pos h : 0 < 2^h.
Proof. apply Qpower_0_lt; lra. Qed.
Lemma pow_ge h : (0<=h)%Z -> 1 <= 2^h.
Proof. intro; apply Qpower_1_le; [lra|assumption]. Qed.

Lemma loss_upper {x p j y q k u} : walk x p j y q k u ->
  forall h, proper h x -> loss p j y q k <= (1#2)*factor j*2^h.
Proof.
  induction 1; intros h P; pose proof (pow_pos h);
  [rewrite loss_nil|rewrite loss_T|rewrite loss_11|rewrite loss_1|rewrite loss_0|
   rewrite loss_JT by assumption|rewrite loss_J1|rewrite loss_J0 by assumption].
  1: destruct j; cbn [factor]; lra.
  all: apply proper_cons in P as [E P]; cbn [level] in P.
  2: { apply proper_cons in P as [D P]; cbn [level] in P.
       pose proof (pow_ge h ltac:(lia)). specialize (IHwalk _ P).
       cbn [factor] in *; rewrite !pow_back in IHwalk; lra. }
  5: { destruct (Z.eq_dec h (-1)) as [->|N].
       - destruct x; [|apply proper_cons in P; lia].
         inversion H0; subst; rewrite loss_nil; cbn [factor]; change (2^(-1)) with (1#2); lra.
       - pose proof (pow_ge h ltac:(lia)). specialize (IHwalk _ P).
         cbn [factor] in *; rewrite pow_back in IHwalk; lra. }
  all: specialize (IHwalk _ P); cbn [factor] in *;
    rewrite ?pow_step, ?pow_back in IHwalk; lra.
Qed.

Lemma walk_cut {x p j y q k u} : walk x p j y q k u ->
  forall a b, x=a++sep::b -> exists c d r m n,
  walk (a++[sep]) p j c r false m /\ walk b r false d q k n /\
  y=c++d /\ u=(m+n)%nat /\ low r=true.
Proof.
  induction 1; intros [|a l] b E; cbn [app] in E; try discriminate.
  3: destruct l as [|s l]; [discriminate|].
  all: inversion E; subst; clear E.
  1,6: eexists [_], _, _, O, _; split;
    [econstructor; [assumption|apply wNil; reflexivity]|repeat split; eassumption].
  all: destruct (IHwalk l b eq_refl) as [c [d [r [m [n [V [Z [-> [-> I]]]]]]]]].
  all: eexists _, d, r, _, n; split; [solve [cbn [app]; econstructor; eassumption]|];
    repeat split; assumption.
Qed.

Definition tip q : Q := if low q then 1 else (1#2).
Lemma no_gain {x p j y q k u} : walk x p j y q k u ->
  k=false -> ~In sep x -> u=O ->
  j=false /\ (x=[] /\ y=[] /\ p=q \/
     x=[d1] /\ low p=true /\ low q=false /\ scale y == 2).
Proof.
  induction 1; intros F B Z; cbn [In] in B; try discriminate.
  2,5: exfalso; apply B; left; reflexivity.
  - split; [exact F|left; repeat split; reflexivity].
  - destruct (IHwalk F ltac:(tauto) Z) as [_ [[-> [-> <-]]|[_ [W _]]]]; [|discriminate].
    split; [reflexivity|right]. destruct (low p); repeat split; reflexivity.
  - destruct (IHwalk F ltac:(tauto) Z); discriminate.
  - destruct (IHwalk F ltac:(tauto) Z); discriminate.
Qed.
Lemma loss_lower {x p j y q k u} : walk x p j y q k u ->
  k=false -> ~In sep x -> u<>O -> scale y * tip q <= loss p j y q k.
Proof.
  induction 1; intros F B Z; cbn [In] in B.
  1: contradiction.
  1,5: exfalso; apply B; left; reflexivity.
  - rewrite loss_11; cbn [scale].
    destruct u.
    + destruct (no_gain H0 F ltac:(tauto) eq_refl) as [_ [[-> [-> <-]]|[_ [W _]]]]; [|discriminate].
      subst; rewrite loss_nil; cbn [scale tip low]; lra.
    + specialize (IHwalk F ltac:(tauto) ltac:(discriminate)); lra.
  - rewrite loss_1. specialize (IHwalk F ltac:(tauto) Z).
    destruct (low p); cbn [bit negb scale]; lra.
  - rewrite loss_0; cbn [scale]. specialize (IHwalk F ltac:(tauto) Z); lra.
  - rewrite loss_J1. destruct u.
    + pose proof (loss_basic H0) as [A _].
      destruct (no_gain H0 F ltac:(tauto) eq_refl) as [_ [[-> [-> <-]]|[_ [_ [L R]]]]].
      * unfold tip; destruct (low (Pos.pred_double p)); cbn [scale]; lra.
      * unfold tip; rewrite L; lra.
    + specialize (IHwalk F ltac:(tauto) ltac:(discriminate)); lra.
  - rewrite loss_J0 by assumption. specialize (IHwalk F ltac:(tauto) Z).
    destruct (low p); cbn [bit scale]; lra.
Qed.

Lemma bits_only b : ~ In sep (bits b).
Proof. induction b; cbn [bits In]; intuition discriminate. Qed.
Lemma bits_len b : (1 <= length (bits b))%nat.
Proof. destruct b; cbn [bits length]; lia. Qed.
Lemma bits_long b : large b=true -> (2<=length (bits b))%nat.
Proof. destruct b; try discriminate; cbn [bits length]; pose proof (bits_len b); lia. Qed.

Lemma tail_gain {b p y q u} : walk (bits b) p false y q false u ->
  large b=true -> u<>O.
Proof.
  intros W B E. apply bits_long in B.
  destruct (no_gain W eq_refl (bits_only b) E) as [_ [[H _]|[H _]]];
    rewrite H in B; cbn in B; lia.
Qed.

Lemma source {a b p y q u} : walk (a++sep::bits b) p false y q false u ->
  large b=true -> (1<=u)%nat /\ scale y * tip q <= loss p false y q false.
Proof.
  intros W B. destruct (walk_cut W a (bits b) eq_refl)
    as [c [d [r [m [n [U [V [-> [-> H]]]]]]]]].
  pose proof (tail_gain V B) as G. split; [lia|].
  pose proof (loss_lower V eq_refl (bits_only b) G) as L.
  destruct (loss_basic U) as [A _].
  destruct (signs c) as [C _].
  rewrite (loss_cat r false), scale_app. nra.
Qed.

Lemma scale_height x : scale x == 2^(-height x).
Proof.
  induction x as [|[| |] x IH]; [reflexivity|..]; cbn [scale height level];
    rewrite IH, Z.opp_add_distr, Z.add_comm;
    first [rewrite pow_step|rewrite pow_back]; ring.
Qed.

Lemma pow_mono i j : (i<=j)%Z -> 2^i<=2^j.
Proof.
  intros H. pose proof (pow_ge (j-i) ltac:(lia)).
  pose proof (pow_pos i). replace j with ((j-i)+i)%Z at 1 by lia.
  rewrite Qpower_plus by discriminate; nra.
Qed.
Lemma scale_cap x : scale x <= mass x+1.
Proof. induction x as [|[| |] x IH]; cbn [scale mass]; lra. Qed.
Lemma mass_mono x y : mass x <= mass (x++y).
Proof. pose proof (signs x); pose proof (signs y); rewrite mass_app; nra. Qed.

Lemma bits_num b : num b+1<=scale (bits b)<=2*num b.
Proof.
  induction b; cbn [bits scale]; rewrite ?num_I, ?num_O;
    try change (num xH) with (1%Q); lra.
Qed.
Lemma bits_prop b : forall h, (-2<=h+height (bits b))%Z -> proper h (bits b).
Proof.
  induction b; intros h H; cbn [bits height level] in H |- *; apply proper_cons; cbn [level].
  1,2: assert (height (bits b)<=0)%Z as K by
      (clear; induction b; cbn [bits height level]; lia);
      split; [lia|apply IHb; lia].
  split; [lia|rewrite <-guard_ok; reflexivity].
Qed.

Lemma proper_end u b : mass u<=5#2 -> (-2<=height (u++bits b))%Z ->
  proper 0 (u++bits b).
Proof.
  intros M H. rewrite height_app in H.
  assert (forall a v, u=a++v -> (-1<=height a)%Z) as P.
  { intros a v E. subst u.
    pose proof (mass_mono a v). pose proof (scale_cap a).
    destruct (Z_le_gt_dec 2 (-height a)) as [D|D]; [|lia].
    pose proof (pow_mono _ _ D) as A. rewrite <-scale_height in A.
    change (2^2) with (4%Q) in A; lra. }
  generalize (bits_prop b _ H). clear H M.
  assert (R : forall x h, (forall a v, x=a++v -> (-1<=h+height a)%Z) ->
    proper (h+height x) (bits b) -> proper h (x++bits b)).
  { induction x as [|c x IH]; intros h B A; cbn [height app] in *.
    - now rewrite Z.add_0_r in A.
    - apply proper_cons. split.
      + specialize (B [] (c::x) eq_refl); cbn [height] in B; lia.
      + apply IH.
        * intros a v E. specialize (B (c::a) v ltac:(now rewrite E)); cbn [height] in B; lia.
        * now rewrite <-Z.add_assoc. }
  apply (R u 0%Z P).
Qed.

(* U ends at the final separator; positive b represents exactly the rest. *)
Definition energy u b := zeros u + 2 - (num b+1)*scale u.
Definition floorV u b := 2*tip b*scale u.
Definition debt u b := energy u b - floorV u b.
Definition score u b := mass u - floorV u b + (3#2)*debt u b.

Lemma source_E y q : energy (y++[sep]) q == loss 3%positive false y q false.
Proof.
  unfold energy, loss, amount. rewrite zeros_app, scale_app.
  cbn [zeros scale]. change (num 3%positive) with (3%Q). ring.
Qed.
Lemma source_V y q : floorV (y++[sep]) q == scale y * tip q.
Proof. unfold floorV; rewrite scale_app; cbn [scale]; ring. Qed.
Lemma floorV_bound u b : scale u <= floorV u b <= 2*scale u.
Proof. unfold floorV,tip. pose proof (signs u); destruct (low b); lra. Qed.

Lemma height_window x : 1<scale x<8 -> (-2<=height x<= -1)%Z.
Proof.
  rewrite scale_height. intros H.
  destruct (Z_le_gt_dec 3 (- height x)) as [D|D].
  - pose proof (pow_mono _ _ D) as A. change (2^3) with (8%Q) in A. lra.
  - destruct (Z_le_gt_dec (- height x) 0) as [E|E]; [|lia].
    pose proof (pow_mono _ _ E) as A. change (2^0) with (1%Q) in A. lra.
Qed.

Lemma scale_quarter u : (2<=height u)%Z -> scale u<=1#4.
Proof.
  intros H. rewrite scale_height. apply (pow_mono _ (-2)%Z). lia.
Qed.

Lemma safe_limits {u b} : (2<=height u)%Z ->
  floorV u b<=energy u b<=1#2 -> score u b<=2 ->
  (-2<=height (u++bits b)<= -1)%Z /\ proper 0 (u++bits b).
Proof.
  intros H E Q0.
  pose proof (scale_quarter _ H). pose proof (signs u).
  pose proof (floorV_bound u b).
  unfold score,debt in Q0.
  assert (mass u<=5#2) by lra.
  assert (W : (-2<=height (u++bits b)<= -1)%Z).
  { apply height_window. rewrite scale_app.
    pose proof (bits_num b). unfold energy in E,Q0; nra. }
  split; [exact W|apply proper_end; [assumption|lia]].
Qed.

Definition leads n x := exists w, x=repeat sep n++w.
Lemma leads_head n c x : leads (S n) (c::x) <-> c=sep /\ leads n x.
Proof.
  unfold leads. cbn [repeat app]. split.
  - intros [w E]. inversion E; eauto.
  - intros [-> [w ->]]. eauto.
Qed.
Lemma leads_add n x w : leads n x -> leads n (x++w).
Proof. intros [v ->]; exists (v++w); symmetry; apply app_assoc. Qed.
Lemma leads_grow n x : leads (S n) x -> leads n x.
Proof.
  intros [w ->]. exists (sep::w).
  replace (S n) with (n+1)%nat by lia.
  rewrite repeat_app, <-app_assoc; reflexivity.
Qed.

Lemma front n : forall x p y q u,
  walk x (xI p) false y q false u -> low p=true -> leads n x ->
  leads (S n) (y++[sep]) \/ exists w, y=repeat sep n++d0::w.
Proof.
  induction n; intros x p y q u W L G.
  - inversion W; subst; cbn [app repeat].
    all: try solve [left; eexists; reflexivity].
    rewrite L. right; eexists; reflexivity.
  - destruct G as [w ->]. cbn [repeat app] in W. inversion W; subst.
    match goal with H : walk _ _ false _ _ false _ |- _ =>
      destruct (IHn _ _ _ _ _ H eq_refl (ex_intro _ w eq_refl)) as [A|[v ->]]
    end.
    + left; apply leads_head; auto.
    + right; exists v; reflexivity.
Qed.

Lemma front0 n : forall w p y q u,
  walk (repeat sep n++d0::w) p false y q false u -> leads (S n) (y++[sep]).
Proof.
  induction n; intros w p y q u W; cbn [repeat app] in W; inversion W; subst.
  - eexists; reflexivity.
  - apply leads_head. split; [reflexivity|eapply IHn; eassumption].
Qed.

Lemma front_one {n x y q u} : walk x 3%positive false y q false u ->
  leads n x -> leads n (y++[sep]).
Proof.
  intros W H. destruct (front n _ _ _ _ _ W eq_refl H) as [G|[w ->]].
  - apply leads_grow,G.
  - apply leads_add; eexists; reflexivity.
Qed.
Lemma front_two {n x y q u z r v} : walk x 3%positive false y q false u ->
  walk (y++sep::bits q) 3%positive false z r false v ->
  leads n x -> leads (S n) (z++[sep]).
Proof.
  intros W U H. destruct (front n _ _ _ _ _ W eq_refl H) as [G|[w ->]].
  - apply (front_one U). change (leads (S n) (y++[sep]++bits q)).
    rewrite app_assoc. now apply leads_add.
  - rewrite <-app_assoc in U. eapply front0; eassumption.
Qed.

Record safe u b : Prop := {
  cut_last : exists a, u=a++[sep];
  cut_leads : leads 18 u;
  cut_high : (2<=height u)%Z;
  cut_height : (-2<=height (u++bits b)<= -1)%Z;
  cut_EV : floorV u b<=energy u b<=1#2;
  cut_proper : proper 0 (u++bits b)
}.
Lemma safe_large {u b} : safe u b -> large b=true.
Proof.
  intros [_ _ H T]. rewrite height_app in T. destruct b; try reflexivity.
  cbn [bits height level] in T; lia.
Qed.
Lemma bits_trim u b : trimmed (u++bits b).
Proof.
  destruct (bits_last b) as [w ->]. rewrite app_assoc.
  intros a E. apply app_inj_tail in E. intuition discriminate.
Qed.

Lemma safe_step {u b} : safe u b ->
  exists y q g, F (u++bits b)=Some ((y++[sep])++bits q) /\
    walk (u++bits b) 3%positive false y q false g.
Proof.
  intros S. destruct (next _ (bits_trim u b) (cut_proper _ _ S)) as [z E].
  destruct (F_walk (bits_trim u b) E) as [y [q [g [W ->]]]].
  exists y,q,g. rewrite <-app_assoc; auto.
Qed.

Lemma safe_image {u b y q g} : safe u b ->
  walk (u++bits b) 3%positive false y q false g ->
  (2<=height (y++[sep]))%Z /\
  floorV (y++[sep]) q <= energy (y++[sep]) q <= 1#2.
Proof.
  intros S W. pose proof (safe_large S) as B.
  destruct S as [[a ->] _ _ H _ P].
  pose proof (walk_height W) as A.
  pose proof (loss_upper W _ P) as L.
  rewrite <-app_assoc in W.
  destruct (source W B) as [G D].
  split.
  - rewrite height_app. cbn [height level]. lia.
  - rewrite source_E,source_V. split; [assumption|exact L].
Qed.

Theorem safe_recover u b y q g : safe u b ->
  walk (u++bits b) 3%positive false y q false g ->
  score (y++[sep]) q<=2 -> safe (y++[sep]) q.
Proof.
  intros S W Q0. destruct (safe_image S W) as [H E].
  destruct (safe_limits H E Q0).
  constructor; try assumption.
  - now exists y.
  - apply (front_one W),leads_add. exact (cut_leads _ _ S).
Qed.

(* The residual values R and N, in units of the last separator. *)
Definition remB b := num b - (1#2)*scale (bits b).
Definition gapB b := scale (bits b) - num b.
Definition sigma b := 2*tip b.
Lemma rem0 b : 0<=remB b /\ 1<=gapB b.
Proof. pose proof (bits_num b); unfold remB,gapB; lra. Qed.
Lemma rem_I b : remB (xI b)==2*remB b+1.
Proof. unfold remB; cbn [bits scale]; rewrite num_I; ring. Qed.
Lemma rem_O b : remB (xO b)==2*remB b.
Proof. unfold remB; cbn [bits scale]; rewrite num_O; ring. Qed.
Lemma gap_I b : gapB (xI b)==2*gapB b-1.
Proof. unfold gapB; cbn [bits scale]; rewrite num_I; ring. Qed.
Lemma gap_O b : gapB (xO b)==2*gapB b.
Proof. unfold gapB; cbn [bits scale]; rewrite num_O; ring. Qed.
Lemma gap_H : gapB xH==1.
Proof. reflexivity. Qed.
Lemma rem_H : remB xH==0.
Proof. reflexivity. Qed.
Lemma sigma_range b : large b=true -> 1<=sigma b<=2 /\ sigma b<=remB b+1.
Proof.
  intros H. unfold sigma,tip. destruct b; cbn [low]; try discriminate.
  - rewrite rem_I. pose proof (rem0 b); lra.
  - rewrite rem_O. pose proof (rem0 b); lra.
Qed.

Definition tailD p j y q := debit p j y q false - (5#2)*scale y*tip q.
Lemma tail_nil q : tailD q false [] q == -(5#2)*tip q.
Proof. unfold tailD,debit; rewrite loss_nil; cbn [mass scale]; ring. Qed.
Lemma tail_11 p y q : tailD p false (sep::y) q ==
  (3#8)+(1#2)*tailD (xO p) false y q.
Proof. unfold tailD,debit; rewrite loss_11; cbn [mass scale]; ring. Qed.
Lemma tail_1 p y q : tailD (xI p) false (bit (negb (low p))::y) q ==
  1+2*tailD (xO (Pos.div2_up p)) false y q.
Proof.
  unfold tailD,debit; rewrite loss_1; destruct (low p); cbn [negb bit mass scale]; ring.
Qed.
Lemma tail_0 p y q : tailD p false (sep::y) q == (1#2)*tailD p true y q.
Proof. unfold tailD,debit; rewrite loss_0; cbn [mass scale]; ring. Qed.
Lemma tail_J1 p y q : tailD p true y q == (3#2)+tailD (Pos.pred_double p) false y q.
Proof. unfold tailD,debit; rewrite loss_J1; ring. Qed.
Lemma tail_J0 p y q : large p=true ->
  tailD p true (bit (low p)::y) q == 1+2*tailD (Pos.div2 p) true y q.
Proof.
  intros L. unfold tailD,debit; rewrite loss_J0 by exact L; destruct (low p); cbn [bit mass scale]; ring.
Qed.
Definition upper b p j D :=
  if j:bool then D<=2*remB b-1 /\ D<=5*gapB b-1
  else D<=(1#2)*(remB b-1) /\
       D<= (if andb (low p) (low b) then (5#4)*(gapB b+1) else (5#4)*gapB b-(1#2)).

Lemma odd_pred p : low (Pos.pred_double p)=true.
Proof. destruct p; reflexivity. Qed.

Lemma upper_walk {x p j y q k u} : walk x p j y q k u ->
  k=false -> forall b, x=bits b -> upper b p j (tailD p j y q).
Proof.
  induction 1; intros F [b|b|] E; cbn [bits] in E; try discriminate; subst k.
  1: destruct b as [b|b|]; cbn [bits] in E; try discriminate.
  all: inversion E; subst x; clear E.
  all: try specialize (IHwalk eq_refl b eq_refl).
  all: unfold upper in *; cbn [low andb] in *;
    rewrite ?rem_I, ?rem_O, ?gap_I, ?gap_O, ?rem_H, ?gap_H.
  - rewrite tail_11. pose proof (rem0 b). destruct (low p); cbn [andb]; rewrite ?gap_I,?gap_O,?gap_H; lra.
  - inversion H0; subst. rewrite tail_11,tail_nil. unfold tip; cbn [low].
    destruct (low p); cbn [andb]; rewrite ?gap_I,?gap_O,?gap_H; lra.
  - rewrite tail_1. lra.
  - inversion H; subst. rewrite tail_1,tail_nil. unfold tip; cbn [low]. lra.
  - rewrite tail_0. destruct (low p); cbn [andb]; rewrite ?gap_I,?gap_O,?gap_H; lra.
  - rewrite tail_J1. pose proof (rem0 b).
    rewrite odd_pred in IHwalk. destruct (low b); cbn [andb] in IHwalk; lra.
  - inversion H0; subst. rewrite tail_J1,tail_nil. unfold tip. rewrite odd_pred. lra.
  - rewrite tail_J0 by assumption. lra.
Qed.

Lemma tail_bounds {b p y q u} : walk (bits b) p false y q false u ->
  tailD p false y q <= (1#2)*(remB b-1) /\
  tailD p false y q <= (if low b then (5#4)*(gapB b+1) else (5#4)*gapB b-(1#2)).
Proof.
  intros W. pose proof (upper_walk W eq_refl b eq_refl) as E.
  unfold upper in E. pose proof (rem0 b).
  destruct (low p),(low b); cbn [andb] in E; lra.
Qed.

Definition waste u c r := slack u 3%positive false c r false.
Lemma discount_range n : 0<discount n<=1.
Proof. induction n; cbn [discount]; lra. Qed.
Lemma cut_bounds {u c r m} : walk u 3%positive false c r false m ->
  0<scale c /\ scale c<=scale u /\ 0<=waste u c r.
Proof.
  intro W. pose proof (walk_scale W) as D.
  pose proof (walk_charge W) as A. cbn [factor] in D,A.
  pose proof (discount_range m). pose proof (signs u). pose proof (signs c).
  unfold waste,slack. nra.
Qed.

Lemma image_score c r d q :
  score ((c++d)++[sep]) q ==
     debit 3%positive false c r false + scale c * tailD r false d q.
Proof.
  unfold score,debt,tailD,debit.
  rewrite source_V,source_E,(loss_cat r false), !mass_app,scale_app.
  cbn [mass]. ring.
Qed.
Lemma cut_identity {u b c} r d q :
  score ((c++d)++[sep]) q - score u b ==
    -(1#2)*zeros u - (3#2)*energy u b + (5#2)*floorV u b +
    scale c*tailD r false d q - waste u c r.
Proof.
  rewrite (image_score c r). unfold score,debt,waste,slack,credit. ring.
Qed.

Lemma split_walk {u b y q g} : safe u b ->
  walk (u++bits b) 3%positive false y q false g ->
  exists c d r m n, y=c++d /\ walk u 3%positive false c r false m /\
    walk (bits b) r false d q false n /\ low r=true /\ g=(m+n)%nat.
Proof.
  intros [[a ->] _ _ _ _ _] W. rewrite <-app_assoc in W.
  destruct (walk_cut W a (bits b) eq_refl)
    as [c [d [r [m [n [C [D [-> [-> L]]]]]]]]].
  exists c,d,r,m,n; auto.
Qed.

Definition rho b := remB b+1-sigma b.
Lemma height_two {u b} : height (u++bits b)=(-2)%Z ->
  zeros u == energy u b + (remB b+1)*scale u.
Proof.
  intro H. pose proof (scale_height (u++bits b)) as E.
  rewrite H,scale_app in E. change (2^(- -2)) with (4%Q) in E.
  unfold energy,remB; nra.
Qed.
Lemma height_one {u b} : height (u++bits b)=(-1)%Z ->
  energy u b == zeros u + (gapB b-1)*scale u.
Proof.
  intro H. pose proof (scale_height (u++bits b)) as E.
  rewrite H,scale_app in E. change (2^(- -1)) with (2%Q) in E.
  unfold energy,gapB; nra.
Qed.

Lemma step_two {u b c r d q m n} :
  height (u++bits b)=(-2)%Z ->
  walk u 3%positive false c r false m -> walk (bits b) r false d q false n ->
  score ((c++d)++[sep]) q - score u b <=
    -2*debt u b - waste u c r - (2-sigma b)*scale c*(1#2)
        - (scale u-scale c)*rho b*(1#2).
Proof.
  intros H C D. destruct (tail_bounds D) as [T _].
  pose proof (signs c). rewrite (cut_identity r), (height_two H).
  unfold rho,debt,floorV,sigma; nra.
Qed.

Lemma falls {u b y q g} : safe u b -> height (u++bits b)=(-2)%Z ->
  walk (u++bits b) 3%positive false y q false g ->
  score (y++[sep]) q + 2*debt u b <= score u b.
Proof.
  intros S T W.
  destruct (split_walk S W) as [c [d [r [m [n [-> [C [D _]]]]]]]].
  pose proof (step_two T C D).
  pose proof (cut_bounds C).
  pose proof (sigma_range _ (safe_large S)).
  unfold rho in *; nra.
Qed.

(* For height -1, even ignoring both the old waste and the gain discount,
   a step increasing the score requires very few high zero digits. *)
Lemma step_one {u b c r d q m n} :
  height (u++bits b)=(-1)%Z ->
  walk u 3%positive false c r false m -> walk (bits b) r false d q false n ->
  score ((c++d)++[sep]) q - score u b ==
   (5#2)*floorV u b - (3#2)*(gapB b-1)*scale u - 2*zeros u +
   scale c*tailD r false d q - waste u c r.
Proof.
  intros H C D. rewrite (cut_identity r), (height_one H); ring.
Qed.

Module Export Pair52.

Definition ended x := exists a, x = a++[sep].
Definition terminal x p j := ended x \/ (x=[] /\ low p=true /\ j=false).
Lemma end_digit {c x} p j : terminal (c::x) p j -> c<>sep -> ended x.
Proof.
  intros [[[|d a] E]|[E _]] H; try discriminate.
  - inversion E. contradiction.
  - inversion E. exists a. reflexivity.
Qed.
Lemma end_sep x p j r : terminal (sep::x) p j -> terminal x (xI r) false.
Proof.
  intros [[[|d a] E]|[E _]]; try discriminate.
  - inversion E. right; auto.
  - inversion E. left; exists a; reflexivity.
Qed.

Definition balance x := mass x+(3#2)*zeros x-2*scale x.
Lemma balance_min x : ended x -> -1<=balance x.
Proof.
  intros [a ->]. unfold balance. rewrite mass_app,zeros_app,scale_app.
  cbn [mass zeros scale]. pose proof (scale_cap a); pose proof (signs a); lra.
Qed.

(* The provision is in units of output weight. In J, a unit of input
   weight may be charged four times, since its first zero emitted T. *)
Definition provision p j : Q := if j:bool then 9 else if low p then 4 else 2.
Definition price p j y q := mass y + 2*loss p j y q false + 2*scale y.

Lemma price_bound {x p j y q k m} : walk x p j y q k m ->
  k=false -> terminal x p j ->
  price p j y q <= provision p j + factor j * balance x.
Proof.
  unfold price. induction 1; intros F T; [subst j|..].
  2-8: subst k.
  - destruct T as [[[|] E]|[_ [A _]]]; try discriminate.
    rewrite loss_nil. unfold balance,provision; rewrite A. cbn [factor scale mass zeros]; lra.
  - specialize (IHwalk eq_refl (end_sep _ _ _ _ T)).
    rewrite loss_T. unfold balance,provision in *.
    destruct (low p); cbn [low mass scale zeros factor] in *; lra.
  - apply end_digit in T; [|discriminate].
    pose proof (end_digit p false (or_introl T) ltac:(discriminate)) as A; clear T; rename A into T.
    specialize (IHwalk eq_refl (or_introl T)).
    pose proof (balance_min _ T). rewrite loss_11. unfold balance,provision in *.
    destruct (low p); cbn [low mass scale zeros factor] in *; lra.
  - apply end_digit in T; [|discriminate].
    specialize (IHwalk eq_refl (or_introl T)). rewrite loss_1.
    unfold balance,provision in *. destruct (low p); cbn [low mass scale zeros factor bit negb] in *; lra.
  - apply end_digit in T; [|discriminate].
    specialize (IHwalk eq_refl (or_introl T)). rewrite loss_0.
    unfold balance,provision in *. destruct (low p); cbn [mass scale zeros factor] in *; lra.
  - specialize (IHwalk eq_refl (end_sep _ _ _ _ T)).
    rewrite loss_JT by assumption. unfold balance,provision in *.
    destruct (low p); cbn [low mass scale zeros factor bit] in *; lra.
  - apply end_digit in T; [|discriminate].
    specialize (IHwalk eq_refl (or_introl T)).
    pose proof (balance_min _ T). rewrite loss_J1.
    unfold balance,provision in *. rewrite odd_pred in IHwalk. cbn [mass scale zeros factor] in *; lra.
  - apply end_digit in T; [|discriminate].
    specialize (IHwalk eq_refl (or_introl T)).
    rewrite loss_J0 by assumption. unfold balance,provision in *.
    destruct (low p); cbn [mass scale zeros factor bit] in *; lra.
Qed.

Definition tiny n := scale (repeat sep n).
Lemma price_leads n : forall x p y q m, walk x p false y q false m ->
  terminal x p false -> leads n x -> price p false y q <= 4*tiny n + balance x.
Proof.
  induction n; intros x p y q m W T L.
  - pose proof (price_bound W eq_refl T).
    unfold tiny,provision in *. destruct (low p); cbn [repeat scale factor] in *; lra.
  - destruct L as [w ->]. cbn [repeat app] in W,T. inversion W; subst.
    match goal with H : walk _ _ false _ _ false _ |- _ =>
      specialize (IHn _ _ _ _ _ H (end_sep _ _ _ _ T) (ex_intro _ w eq_refl))
    end.
    unfold tiny,balance,price in *. rewrite loss_T. cbn [repeat app zeros scale mass]; lra.
Qed.

Theorem double_bound {u c r m l} : ended u -> leads l u ->
  walk u 3%positive false c r false m ->
  2*scale u + 2*scale c + (1#2)*loss 3%positive false c r false - 4*tiny l
  <= 2*zeros u + waste u c r.
Proof.
  intros E L W.
  pose proof (price_leads _ _ _ _ _ _ W (or_introl E) L).
  unfold price,balance,waste,slack,debit,credit in *; lra.
Qed.

Lemma one_bound {u b c r d q m n l} : ended u -> leads l u ->
  height (u++bits b)=(-1)%Z ->
  walk u 3%positive false c r false m -> walk (bits b) r false d q false n ->
  score ((c++d)++[sep]) q - score u b + (1#2)*loss 3%positive false c r false <=
   4*tiny l + ((5#2)*sigma b-(3#2)*(gapB b-1)-2)*scale u +
   (tailD r false d q-2)*scale c.
Proof.
  intros E L H C D. rewrite (step_one H C D).
  pose proof (double_bound E L C). unfold sigma,floorV; nra.
Qed.

Lemma gap_min b : gapB b==1 \/ 2<=gapB b.
Proof.
  induction b.
  - rewrite gap_I; intuition lra.
  - rewrite gap_O; pose proof (rem0 b); right; lra.
  - left; reflexivity.
Qed.
Lemma upper_gap {b p y q n} : walk (bits b) p false y q false n ->
  tailD p false y q <= (5#4)*(gapB b+1).
Proof.
  intros W. destruct (tail_bounds W) as [_ H].
  destruct (low b); lra.
Qed.

Lemma tail_odd1 {b p y q n} :
  walk (bits (xI (xI b))) p false y q false n ->
  2<=gapB b ->
  tailD p false y q <= (3#2)*gapB (xI (xI b))-(5#2).
Proof.
  intros W G. rewrite !gap_I. cbn [bits] in W. inversion W; subst.
  - rewrite tail_11.
    match goal with H : walk (bits _) _ _ _ _ _ _ |- _ =>
      pose proof (upper_gap H)
    end. lra.
  - rewrite tail_1.
    match goal with H : walk (d1::_) (xO _) _ _ _ _ _ |- _ =>
      destruct b as [b|b|]; cbn [bits] in H; inversion H; subst
    end.
    all: try (rewrite gap_H in G; lra).
    rewrite tail_11. rewrite gap_I in G |- *.
    match goal with H : walk (bits _) _ _ _ _ _ _ |- _ =>
      pose proof (upper_gap H)
    end. lra.
Qed.

Lemma tail_odd3 {b p y q n} :
  walk (bits (xI (xO (xI b)))) p false y q false n ->
  2<=gapB b ->
  tailD p false y q <= (3#2)*gapB (xI (xO (xI b)))-(5#2).
Proof.
  intros W G. rewrite gap_I,gap_O,gap_I. cbn [bits] in W. inversion W; subst.
  match goal with H : walk (d0::_) _ _ _ _ _ _ |- _ => inversion H; subst end.
  match goal with H : walk _ _ true _ _ _ _ |- _ => inversion H; subst end.
  rewrite tail_1,tail_0,tail_J1.
  match goal with H : walk (bits _) _ _ _ _ _ _ |- _ =>
    pose proof (upper_gap H)
  end. lra.
Qed.

Definition special b := gapB b==1 \/ gapB b==3 \/ gapB b==7.
Definition rate b := (5#2)*sigma b-(3#2)*(gapB b-1)-2.
Lemma screen {b p y q n} : walk (bits b) p false y q false n ->
  ~special b -> rate b <=0 /\ rate b + (tailD p false y q-2)<=0.
Proof.
  intros W A. unfold rate,sigma,tip,special in *.
  destruct b as [[b|[b|b|]|]|b|]; cbn [low].
  - destruct (gap_min b) as [B|B].
    + rewrite !gap_I in A. exfalso; apply A; left; lra.
    + pose proof (tail_odd1 W B).
      rewrite !gap_I in *; lra.
  - destruct (gap_min b) as [B|B].
    + rewrite gap_I,gap_O,gap_I in A. exfalso; apply A; right; left; lra.
    + pose proof (tail_odd3 W B).
      rewrite gap_I,gap_O,gap_I in *; lra.
  - pose proof (upper_gap W).
    rewrite gap_I,!gap_O in *. destruct (gap_min b); [exfalso; apply A; right; right|]; lra.
  - exfalso; apply A; right; left; reflexivity.
  - exfalso; apply A; left; reflexivity.
  - destruct (tail_bounds W) as [_ U]. cbn [low] in U.
    pose proof (rem0 b). rewrite gap_O in *; lra.
  - exfalso; apply A; left; reflexivity.
Qed.

End Pair52.

Lemma one_cap {u b c r d q m n l} :
  safe u b -> leads l u -> height (u++bits b)=(-1)%Z ->
  walk u 3%positive false c r false m -> walk (bits b) r false d q false n ->
  score ((c++d)++[sep]) q - score u b <=
   4*tiny l + rate b*scale u + (tailD r false d q-2)*scale c.
Proof.
  intros S L H C D. pose proof (one_bound
    (cut_last _ _ S) L H C D).
  pose proof (loss_basic C). unfold rate; lra.
Qed.
Lemma small_move {u b y q g l} :
  safe u b -> leads l u -> height (u++bits b)=(-1)%Z ->
  walk (u++bits b) 3%positive false y q false g ->
  ~ special b -> score (y++[sep]) q - score u b <= 4*tiny l.
Proof.
  intros S L H W A.
  destruct (split_walk S W) as [c [d [r [m [n [-> [C [D _]]]]]]]].
  pose proof (one_cap S L H C D).
  pose proof (cut_bounds C).
  pose proof (screen D A). nra.
Qed.
Lemma cut_len {u b} : height (u++bits b)=(-1)%Z ->
  scale (bits b) * scale u == 2.
Proof.
  intro H. pose proof (scale_height (u++bits b)) as E.
  rewrite scale_app,H in E. rewrite Qmult_comm; exact E.
Qed.

Lemma gap_one_short {b p d q n} :
  walk (bits b) p false d q false n -> gapB b==1 ->
  (scale (bits b)==8 -> tailD p false d q<=1#2) /\
  (scale (bits b)==16 -> tailD p false d q<=1#4).
Proof.
  intros W H. unfold gapB in H. split; intro A.
  - assert (num b==7) as K by lra.
    change (Z.pos b * 1 = 7 * 1)%Z in K.
    assert (b=7%positive) by lia. subst b.
    cbn [bits] in W. clear H A K.
    repeat match goal with U:walk _ _ _ _ _ _ _ |- _ => inversion U; clear U; subst end.
    rewrite tail_1,tail_11,tail_nil. unfold tip. cbn [low]; lra.
  - assert (num b==15) as K by lra.
    change (Z.pos b * 1 = 15 * 1)%Z in K.
    assert (b=15%positive) by lia. subst b.
    cbn [bits] in W. clear H A K.
    repeat match goal with U:walk _ _ _ _ _ _ _ |- _ => inversion U; clear U; subst end.
    rewrite !tail_11,tail_nil. unfold tip. cbn [low]; lra.
Qed.

Lemma small_height u : (2<=height u)%Z ->
  scale u == 1#4 \/ scale u == 1#8 \/ scale u <= 1#16.
Proof.
  intro B. rewrite scale_height.
  assert (height u=2 \/ height u=3 \/ 4<=height u)%Z as [->|[->|H]] by lia.
  - left; reflexivity.
  - right; left; reflexivity.
  - right; right; change (2^(-height u)<=2^(-4)).
    apply pow_mono; lia.
Qed.

Lemma rise_ones u b c r d q m n :
  safe u b -> height (u++bits b)=(-1)%Z -> gapB b==1 ->
  walk u 3%positive false c r false m -> walk (bits b) r false d q false n ->
  score ((c++d)++[sep]) q - score u b <= 3#8.
Proof.
  intros S H G C D.
  rewrite (step_one H C D), G.
  pose proof (floorV_bound u b). pose proof (cut_EV _ _ S).
  pose proof (height_one H) as E. rewrite G in E.
  pose proof (cut_bounds C). pose proof (cut_len H) as Z.
  destruct (gap_one_short D G) as [A B].
  destruct (small_height _ (cut_high _ _ S)) as [K|[K|K]].
  - rewrite K in Z. specialize (A ltac:(lra)). nra.
  - rewrite K in Z. specialize (B ltac:(lra)). nra.
  - pose proof (upper_gap D). nra.
Qed.

Lemma rise_37 u b c r d q m n :
  safe u b -> height (u++bits b)=(-1)%Z -> (gapB b==3 \/ gapB b==7) ->
  walk u 3%positive false c r false m -> walk (bits b) r false d q false n ->
  score ((c++d)++[sep]) q - score u b <= 3#8.
Proof.
  intros S H G C D.
  pose proof (one_cap S (cut_leads _ _ S) H C D) as A.
  change (tiny 18) with (1#262144) in A.
  pose proof (cut_bounds C). pose proof (upper_gap D).
  pose proof (sigma_range _ (safe_large S)). unfold rate in A.
  destruct G as [G|G].
  - destruct (Qlt_le_dec (1#16) (scale u)) as [K|K]; [|nra].
    assert (1#8<=scale u) by
      (destruct (small_height _ (cut_high _ _ S)) as [T|[T|T]]; lra).
    pose proof (cut_len H). pose proof (tail_bounds D).
    assert (scale (bits b)<=16) by nra.
    unfold remB,gapB in *. nra.
  - pose proof (height_one H). pose proof (cut_EV _ _ S).
    pose proof (signs u). nra.
Qed.

Lemma special_dec b : {special b}+{~special b}.
Proof.
  unfold special.
  destruct (Qeq_dec (gapB b) 1), (Qeq_dec (gapB b) 3), (Qeq_dec (gapB b) 7);
    intuition.
Qed.

Theorem max_rise {u b y q g} : safe u b ->
  walk (u++bits b) 3%positive false y q false g ->
  score (y++[sep]) q - score u b <= 3#8.
Proof.
  intros S W.
  destruct (Z.eq_dec (height (u++bits b)) (-2)) as [H|H].
  - pose proof (falls S H W). pose proof (cut_EV _ _ S).
    unfold debt in *; lra.
  - pose proof (cut_height _ _ S).
    assert (T : height (u++bits b)=(-1)%Z) by lia.
    destruct (special_dec b) as [E|E].
    + destruct (split_walk S W) as [c [d [r [m [n [-> [C [D _]]]]]]]].
      destruct E; [eapply rise_ones|eapply rise_37]; eassumption.
    + pose proof (small_move S (cut_leads _ _ S) T W E) as A.
      change (tiny 18) with (1#262144) in A; lra.
Qed.

Theorem safe_next {u b y q g} : safe u b -> score u b<=13#8 ->
  walk (u++bits b) 3%positive false y q false g -> safe (y++[sep]) q.
Proof.
  intros S H W. eapply safe_recover; [exact S|exact W|].
  pose proof (max_rise S W); lra.
Qed.

(* A nonempty run of ones leaves an even cursor.  After at most
   one digit its entire output is a string of separators. *)
Definition white (x:list letter) := Forall (eq d1) x.
Lemma gap_white b : gapB b==1 -> white (bits b).
Proof.
  induction b; intro H; cbn [bits].
  - rewrite gap_I in H. constructor; [reflexivity|apply IHb; lra].
  - rewrite gap_O in H; pose proof (rem0 b); lra.
  - repeat constructor.
Qed.
Lemma mass_T m : mass (repeat sep m) == 0.
Proof. induction m; cbn [repeat mass]; lra. Qed.
Lemma white_pairs {x p j y q k m} : walk x p j y q k m ->
  j=false -> low p=false -> white x ->
  y=repeat sep m /\ low q=false /\ loss p false y q k + (1#2)*scale y == 1#2.
Proof.
  induction 1; intros F L A; try discriminate.
  all: try solve [inversion A; discriminate].
  - subst j. rewrite loss_nil. cbn [scale]. repeat split; auto.
  - inversion A; subst. match goal with B:Forall _ _ |- _ => inversion B; subst end.
    destruct (IHwalk eq_refl eq_refl ltac:(assumption)) as [U [V T]].
    rewrite loss_11. cbn [scale repeat]. split; [congruence|]. split; [exact V|lra].
Qed.
Definition single (x:list letter) := x=[] \/ x=[d0] \/ x=[d1].
Lemma white_alignment {x p y q m} : walk x p false y q false m ->
  white x -> x<>[] ->
  low q=false /\ exists f, single f /\ y=f++repeat sep m /\
    1+mass y==scale f /\ loss p false y q false + (1#2)*scale y == (1#2)*scale f.
Proof.
  intros W A N. inversion W; subst; try contradiction; try solve [inversion A; discriminate].
  - inversion A; subst. match goal with B:Forall _ _ |- _ => inversion B; subst end.
    match goal with B:walk _ (xO _) _ _ _ _ _ |- _ =>
      destruct (white_pairs B eq_refl eq_refl ltac:(assumption)) as [E [L T]]
    end.
    split; [exact L|]. subst. exists [].
    split; [left; reflexivity|]. split; [reflexivity|].
    rewrite loss_11. cbn [scale mass]. rewrite mass_T; lra.
  - inversion A; subst.
    match goal with B:walk _ (xO _) _ _ _ _ _ |- _ =>
      destruct (white_pairs B eq_refl eq_refl ltac:(assumption)) as [E [L T]]
    end.
    split; [exact L|]. subst. exists [bit (negb (low p0))].
    split; [destruct (low p0); unfold single; auto|]. split; [reflexivity|]. rewrite loss_1.
    destruct (low p0); cbn [scale mass negb bit]; rewrite mass_T; lra.
Qed.

Definition shape p y q h :=
  tailD p false y q <= 2 \/
  (low q=false /\ exists f k, y=f++repeat sep k /\ mass y<=scale f /\
    scale f<=2*h /\ loss p false y q false + (1#2)*scale y <= h + (1#2)*scale f).

(* The two shapes differ by a single interior zero. In either case
   white_alignment gives both the prefix and its exact contribution. *)
Lemma white_shape {x p y q n} (extra:bool) :
  walk (d1::d0::(if extra then d0::d1::x else d1::x)) p false y q false n ->
  white x -> shape p y q (if extra then 4 else 1).
Proof.
  destruct extra; intros W A; repeat match goal with
    H:walk (_::_) _ _ _ _ _ _ |- _ => inversion H; clear H; subst end.
  all: destruct x as [|a x].
  1,3: match goal with H:walk [] _ _ _ _ _ _ |- _ => inversion H; subst end;
    left; rewrite tail_1,tail_0.
  1: rewrite tail_J0 by assumption.
  1,2: rewrite tail_J1,tail_nil;unfold tip;rewrite odd_pred;lra.
  all: match goal with W:walk (_::_) _ _ _ _ _ _ |- _ =>
       destruct (white_alignment W A ltac:(discriminate)) as (L&f&I&E&B&D)
    end.
  all: assert (scale f <= 2) by (destruct I as [->|[->| ->]]; cbn [scale];lra).
  all: right; split; [exact L|].
  - eexists (_::sep::_::f),_. split; [cbn [app]; rewrite E;reflexivity|].
    rewrite loss_1,loss_0,loss_J0,loss_J1 by assumption.
    destruct (low p0);cbn [bit low negb mass scale];lra.
  - eexists (_::sep::f),_. split; [cbn [app];rewrite E;reflexivity|].
    rewrite loss_1,loss_0,loss_J1.
    destruct (low p0);cbn [bit negb mass scale];lra.
Qed.

Lemma gap4 b : gapB b==1 \/ gapB b==2 \/ gapB b==3 \/ 4<=gapB b.
Proof.
  induction b; [rewrite gap_I|rewrite gap_O|rewrite gap_H]; intuition lra.
Qed.
Lemma prefix_copied l : forall u p c r m,
  walk u p false c r false m -> leads l u -> leads l c.
Proof.
  induction l; intros u p c r m W [z ->].
  - exists c; reflexivity.
  - cbn [repeat app] in W. inversion W; subst.
    apply leads_head; split; [reflexivity|].
    eapply IHl; [eassumption|exists z; reflexivity].
Qed.
Lemma zero_T k : zeros (repeat sep k)==0.
Proof. induction k; cbn [repeat zeros]; lra. Qed.
Lemma strip_T k : forall p c r m,
  walk (repeat sep k) p false c r false m ->
  c=repeat sep k /\ m=O.
Proof.
  induction k; intros p c r m W; cbn [repeat] in *; inversion W; subst; auto.
  match goal with H : walk _ (xI _) false _ _ _ _ |- _ =>
    destruct (IHk _ _ _ _ H) as [-> ->]; auto
  end.
Qed.

Lemma strip_end {a k c r m} :
  walk ((a++[sep])++repeat sep k) 3%positive false c r false m ->
  exists c0 r0, walk (a++[sep]) 3%positive false c0 r0 false m /\
    waste ((a++[sep])++repeat sep k) c r == waste (a++[sep]) c0 r0.
Proof.
  intro W. rewrite <-app_assoc in W.
  destruct (walk_cut W a (repeat sep k) eq_refl)
    as [e [d [v [j [n [E [D [-> [-> L]]]]]]]]].
  destruct (strip_T _ _ _ _ _ D) as [-> ->].
  rewrite Nat.add_0_r. exists e,v; split; [assumption|].
  pose proof (proj2 (loss_basic D) eq_refl) as V.
  unfold waste,slack,credit,debit.
  rewrite !mass_app, !zeros_app, mass_T, zero_T, (loss_cat v false), V. ring.
Qed.

Lemma early a k c r m l :
  walk ((a++[sep])++repeat sep k) 3%positive false c r false m ->
  leads l a ->
  (1+discount m)*scale a <=
    2*zeros ((a++[sep])++repeat sep k) + waste ((a++[sep])++repeat sep k) c r + 4*tiny l.
Proof.
  intros W L. destruct (strip_end W) as [d [q [D E]]].
  pose proof (double_bound (ex_intro _ a eq_refl) (leads_add _ _ _ L) D) as A.
  pose proof (loss_basic D).
  pose proof (walk_scale D) as B. cbn [factor] in B.
  rewrite E, zeros_app, zero_T.
  rewrite scale_app in A,B. cbn [scale] in A,B. nra.
Qed.
Lemma cut_early a k :
  (a++repeat sep k)++[sep]=(a++[sep])++repeat sep k.
Proof.
  rewrite <-!app_assoc. f_equal. rewrite <-repeat_cons. reflexivity.
Qed.

(* The only two possible ranges for the discount are {1} and (0,1/8]. *)
Lemma discount_small m : discount m==1 \/ discount m<=1#8.
Proof.
  destruct m; [left; reflexivity|right]. cbn [discount]. pose proof (discount_range m); lra.
Qed.

Lemma even_debit {v q c p d r m n} :
  height (v++bits q)=(-1)%Z -> low q=false ->
  walk v 3%positive false c p false m -> walk (bits q) p false d r false n ->
  scale c * tailD p false d r <= discount m *
    ((5#4)*(energy v q + scale v - zeros v)).
Proof.
  intros H L C D. pose proof (height_one H) as E.
  destruct (tail_bounds D) as [_ A]. rewrite L in A.
  pose proof (walk_scale C) as B. cbn [factor] in B.
  pose proof (signs c).
  assert (scale c * tailD p false d r <= scale c * ((5#4)*gapB q)) by nra.
  eapply Qle_trans; [eassumption|]. rewrite E.
  assert (scale c == scale v * discount m) as K by lra.
  rewrite K. apply Qle_lteq; right; ring.
Qed.

Lemma pay_early {v q a k z r g l w x} :
  safe v q -> low q=false ->
  walk (v++bits q) 3%positive false z r false g ->
  leads l a -> v=(a++[sep])++repeat sep k ->
  0<=w -> scale a<=2*x -> energy v q + scale v <= w+x+(1#2)*scale a ->
  score (z++[sep]) r - score v q + (3#2)*energy v q - (5#2)*floorV v q
    <= 2*w+2*x-scale a+4*tiny l.
Proof.
  intros S L W F A P X E.
  assert (0<tiny l) by apply (proj1 (signs _)).
  pose proof (cut_EV _ _ S). pose proof (floorV_bound v q). pose proof (signs v).
  destruct (Z.eq_dec (height (v++bits q)) (-2)) as [T|T].
  - pose proof (falls S T W); unfold debt in *; lra.
  - destruct (split_walk S W) as [c [d [p [m [n [-> [C [D _]]]]]]]].
    pose proof (cut_height _ _ S).
    pose proof (@even_debit v q _ _ _ _ _ _ ltac:(lia) L C D).
    pose proof (cut_bounds C).
    rewrite (cut_identity p).
    assert ((1+discount m)*scale a<=2*zeros v+waste v c p+4*tiny l).
    { subst v. eapply early; eassumption. }
    pose proof (discount_range m). pose proof (signs a).
    destruct (discount_small m); nra.
Qed.

Lemma chosen {b p d q n} :
  (gapB b==3 \/ gapB b==7) -> walk (bits b) p false d q false n ->
  exists h, shape p d q h /\ 1<=h /\ rate b<=2-2*h.
Proof.
  intros [B|B] W; [exists 1|exists 4]; split;
    try solve [unfold rate,sigma,tip; destruct (low b); lra].
  2: destruct b as [[b|[b|[b|b|]|]|]|b|].
  1: destruct b as [[b|[b|b|]|]|b|].
  all: repeat first [rewrite gap_I in B | rewrite gap_O in B | rewrite gap_H in B];
    try solve [lra | pose proof (gap4 b); intuition lra].
  1,2: eapply (white_shape false); [exact W|].
  3,4: eapply (white_shape true); [exact W|].
  all: first [apply gap_white; lra | constructor].
Qed.

Definition paid v q w x a dx l :=
  leads l a /\ 0<=w /\ scale a<=2*x /\
  energy v q+scale v<=w+x+(1#2)*scale a /\
  dx + 2*w+2*x-scale a - (3#2)*energy v q + (5#2)*floorV v q <= 4*tiny l.

Lemma raised {u b y q g l} :
  safe u b -> leads l u -> height (u++bits b)=(-1)%Z -> ~gapB b==1 ->
  walk (u++bits b) 3%positive false y q false g ->
  4*tiny l < score (y++[sep]) q - score u b ->
  low q=false /\ exists a k w x, y++[sep]=(a++[sep])++repeat sep k /\
    paid (y++[sep]) q w x a (score (y++[sep]) q - score u b) l.
Proof.
  intros S F H N W A.
  assert (gapB b==3 \/ gapB b==7) as B.
  { destruct (special_dec b) as [[E|E]|E]; try contradiction; [exact E|].
    pose proof (small_move S F H W E). lra. }
  destruct (split_walk S W) as [c [d [p [m [n [-> [C [D _]]]]]]]].
  pose proof (one_bound (cut_last _ _ S) F H C D) as U.
  fold (rate b) in U.
  pose proof (proj1 (loss_basic C)) as P.
  pose proof (cut_bounds C).
  destruct (chosen B D) as [h [K [M I]]].
  assert (rate b * scale u <= (2-2*h)*scale c) as R by nra.
  destruct K as [T|[T [f [k [E [Y [L O]]]]]]]; [exfalso; nra|].
  split; [exact T|].
  exists (c++f), k, (loss 3%positive false c p false), (h*scale c).
  split; [rewrite E,app_assoc; apply cut_early|].
  unfold paid. split; [apply leads_add; eapply prefix_copied; eassumption|].
  rewrite source_E,source_V,(loss_cat p false),!scale_app.
  cbn [scale].
  unfold tailD,debit in U. repeat split; nra.
Qed.

Lemma pay_carry v q w x a dx l : safe v q -> paid v q w x a dx l ->
  dx <= 4*tiny l + 2*debt v q.
Proof.
  intros S [F [P [X [E D]]]]. pose proof (cut_EV _ _ S).
  pose proof (floorV_bound v q); pose proof (signs v). unfold debt; lra.
Qed.

Theorem pair_bound {u b y q g z r j l} :
  safe u b -> leads l u -> height (u++bits b)=(-1)%Z -> ~gapB b==1 ->
  walk (u++bits b) 3%positive false y q false g ->
  4*tiny l < score (y++[sep]) q - score u b ->
  safe (y++[sep]) q -> walk ((y++[sep])++bits q) 3%positive false z r false j ->
  score (z++[sep]) r - score u b <= 8*tiny l /\
    score (y++[sep]) q - score u b <= 4*tiny l + 2*debt (y++[sep]) q.
Proof.
  intros S F H N W A T U.
  destruct (raised S F H N W A) as [L [a [k [w [x [E P]]]]]].
  split; [|eapply pay_carry; eassumption].
  destruct P as [Y [B [C [D I]]]].
  pose proof (pay_early T L U Y E B C D). lra.
Qed.

(* The unpaid suffix after each gain has two kinds of weight:
   ones, and starts of all blocks except the first. *)
Definition unpaid x := credit x - scale x + (1#2).
Definition margin x p j y q :=
  factor j * (credit x - scale x) + (if j then 1 else 0) -
    (debit p j y q false - scale y).
Definition fee x p j y q := 2*loss p j y q false + margin x p j y q.
Lemma unpaid_pos x : ended x -> 0<=unpaid x.
Proof.
  intros [w ->]. unfold unpaid,credit.
  rewrite mass_app,zeros_app,scale_app. cbn [mass scale zeros].
  pose proof (signs w); pose proof (scale_cap w); lra.
Qed.
Lemma keep_margin {x p j y q k m} : walk x p j y q k m ->
  k=false -> terminal x p j ->
  0<=margin x p j y q /\ (m=O -> margin x p j y q==0).
Proof.
  induction 1; intros F E.
  1: subst j; unfold margin,credit,debit; rewrite loss_nil; cbn [factor mass scale zeros]; lra.
  all: subst k.
  2: apply end_digit in E; [|discriminate];
     pose proof (end_digit p false (or_introl E) ltac:(discriminate)) as T;
     clear E; rename T into E.
  all: try (apply end_digit in E; [|discriminate]).
  all: first [specialize (IHwalk eq_refl (end_sep _ _ _ _ E))
             |specialize (IHwalk eq_refl (or_introl E)); pose proof (unpaid_pos _ E)].
  all: unfold margin,unpaid,credit,debit in *.
  1: rewrite loss_T.
  2: rewrite loss_11.
  3: rewrite loss_1.
  4: rewrite loss_0.
  5: rewrite loss_JT by assumption.
  6: rewrite loss_J1.
  7: rewrite loss_J0 by assumption.
  all: try destruct (low p).
  all:  cbn [bit negb factor mass zeros scale] in *;
    split; [lra|intro Z; try discriminate; pose proof (proj2 IHwalk Z); lra].
Qed.

Lemma cut_margin {u c p m} : ended u -> walk u 3%positive false c p false m ->
  scale u - scale c <= waste u c p /\ (m=O -> waste u c p==0).
Proof.
  intros E W.
  pose proof (keep_margin W eq_refl (or_introl E)) as [A B].
  pose proof (walk_scale W) as C.
  unfold waste,slack,margin in *; cbn [factor] in *.
  split; [lra|intro T; subst m; cbn [discount] in C; specialize (B eq_refl); lra].
Qed.

Lemma fee11 x p y q :
  fee (d1::d1::x) p false (sep::y) q ==
    (11#8) + (7#2)*unpaid x + (1#2)*fee x (xO p) false y q.
Proof.
  unfold fee,margin,credit,unpaid,debit; rewrite loss_11.
  unfold credit; cbn [mass zeros scale factor]. ring.
Qed.
Lemma feeJ1 x p y q :
  fee (d1::x) p true y q ==
    2 + 7*unpaid x + fee x (Pos.pred_double p) false y q.
Proof.
  unfold fee,margin,credit,unpaid,debit; rewrite loss_J1.
  unfold credit; cbn [mass zeros scale factor]. ring.
Qed.
Lemma fee_pos {x p j y q m} :
  terminal x p j -> walk x p j y q false m -> 0<=fee x p j y q.
Proof.
  intros T W. pose proof (loss_basic W).
  pose proof (keep_margin W eq_refl T).
  unfold fee. lra.
Qed.

Lemma gap1_low b : gapB b==1 -> low b=true.
Proof.
  destruct b; try reflexivity. rewrite gap_O. pose proof (rem0 b); lra.
Qed.
Lemma score_white {u b} : height (u++bits b)=(-1)%Z -> gapB b==1 ->
  score u b == mass u - zeros u + (5#2)*debt u b.
Proof.
  intros H G. pose proof (height_one H) as A. rewrite G in A.
  unfold score,debt; lra.
Qed.
Lemma delta_white {u b c p d q m n} : height (u++bits b)=(-1)%Z -> gapB b==1 ->
  walk u 3%positive false c p false m -> walk (bits b) p false d q false n ->
  score ((c++d)++[sep]) q - score u b + 2*debt u b + margin u 3%positive false c p
    == (1+tailD p false d q)*scale c.
Proof.
  intros H G C D.
  rewrite (step_one H C D), G.
  unfold debt,margin,waste,slack. rewrite (height_one H), G.
  unfold floorV,tip. rewrite (gap1_low _ G); cbn [factor]; ring.
Qed.
Lemma walk_white {u b c p d q m n} : safe u b -> height (u++bits b)=(-1)%Z ->
  gapB b==1 -> walk u 3%positive false c p false m ->
  walk (bits b) p false d q false n ->
  score ((c++d)++[sep]) q - score u b + 2*debt u b <= (7#2)*scale c.
Proof.
  intros S H G C D. pose proof (delta_white H G C D).
  pose proof (upper_gap D).
  pose proof (keep_margin C eq_refl (or_introl (cut_last _ _ S))).
  pose proof (signs c). nra.
Qed.

(* One-step, gain-free forbidden-window certificate for the SOC52--55 map.
   The computational lemma checks only 17 finite words and 16 end states.
   The path lemmas apply even to a window cutting through a zero group. *)

Module Bad52.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition word := list letter.

(* Same state convention as [walk]: K stores G-1, J stores G.
   Fields: J flag followed by the three least significant bits. *)
Inductive residue := R (j b0 b1 b2 : bool).

Definition hi1 (p:positive) :=
  match p with xH => false | xI a | xO a => low a end.
Definition hi2 (p:positive) :=
  match p with xH => false | xI a | xO a => hi1 a end.
Definition repr p j := R j (low p) (hi1 p) (hi2 p).

Definition backward (e:residue) (y:letter) : list (residue * letter) :=
  let 'R j b0 b1 b2 := e in
  match j,y with
  | true,sep => [(R false b0 b1 b2,d0)]
  | true,d0 => [(R true false b0 b1,d0)]
  | true,d1 => [(R true true b0 b1,d0)]
  | false,sep =>
      if b0 then [(R false b1 b2 false,sep);(R false b1 b2 true,sep)]
      else []
  | false,d0 =>
      if b0 then [(R true false b1 b2,sep)]
      else [(R false true true (negb b1),d1)]
  | false,d1 =>
      if b0 then [(R true true b1 b2,sep)]
      else [(R false true false b1,d1)]
  end.

Lemma backT p :
  In (repr p false,sep) (backward (repr (xI p) false) sep).
Proof.
  unfold repr. cbn [backward low hi1 hi2].
  destruct (hi2 p); simpl; auto.
Qed.

Lemma back1 p :
  In (repr (xI p) false,d1)
     (backward (repr (xO (Pos.div2_up p)) false) (bit (negb (low p)))).
Proof.
  (* When the half was rounded up, its parity was complemented. *)
  destruct p as [[p|p|]|[p|p|]|]; left; reflexivity.
Qed.

Lemma back0 p :
  In (repr p false,d0) (backward (repr p true) sep).
Proof. left; reflexivity. Qed.

Lemma backJT p : large p = true ->
  In (repr p true,sep)
    (backward (repr (xI (Pos.div2 p)) false) (bit (low p))).
Proof. destruct p; [| |discriminate]; intros; left; reflexivity. Qed.

Lemma backJ0 p : large p = true ->
  In (repr p true,d0)
    (backward (repr (Pos.div2 p) true) (bit (low p))).
Proof. destruct p; [| |discriminate]; intros; left; reflexivity. Qed.

Inductive path : word -> residue -> word -> residue -> Prop :=
| path_nil s : path [] s [] s
| path_cons x s y v a c m :
    In (s,a) (backward m c) -> path x m y v ->
    path (a::x) s (c::y) v.

Lemma walk_path x p j y q k : walk x p j y q k O ->
  path x (repr p j) y (repr q k).
Proof.
  intro H. remember O as u eqn:E in H. induction H; try discriminate.
  - constructor.
  - econstructor; [apply backT|auto].
  - econstructor; [apply back1|auto].
  - econstructor; [apply back0|auto].
  - econstructor; [apply backJT; assumption|auto].
  - econstructor; [apply backJ0; assumption|auto].
Qed.

Lemma path_length x s y e : path x s y e -> length x = length y.
Proof. induction 1; simpl; congruence. Qed.

Lemma path_split a b x s e : path x s (a++b) e ->
  exists u m v, x=u++v /\ path u s a m /\ path v m b e.
Proof.
  revert x s; induction a as [|c a IH]; intros x s H.
  - exists [],s,x; split; [reflexivity|split; [constructor|exact H]].
  - cbn [app] in H. inversion H; subst.
    match goal with
    | P : path ?w ?r (a++b) e |- _ =>
      destruct (IH w r P) as [u [m' [v [-> [A B]]]]]
    end.
    eexists (_::u),m',v; split; [reflexivity|].
    split; [econstructor; eassumption|exact B].
Qed.

(* Enumerate a superset of the actual inputs for y, given its end state. *)
Definition extend (c:letter) (r:residue * word) : list (residue * word) :=
  let '(m,x) := r in
  map (fun z0 => (fst z0, snd z0 :: x)) (backward m c).

Fixpoint inputs (y:word) (e:residue) : list (residue * word) :=
  match y with
  | [] => [(e,[])]
  | c::w => flat_map (extend c) (inputs w e)
  end.

Lemma path_inputs {x s y e} :
  path x s y e -> In (s,x) (inputs y e).
Proof.
  induction 1.
  - left; reflexivity.
  - cbn [inputs]. apply in_flat_map. exists (m,x); split; [assumption|].
    unfold extend. apply in_map_iff. exists (s,a); auto.
Qed.

Definition all_states :=
  [R false false false false; R false false false true;
   R false false true false; R false false true true;
   R false true false false; R false true false true;
   R false true true false; R false true true true;
   R true false false false; R true false false true;
   R true false true false; R true false true true;
   R true true false false; R true true false true;
   R true true true false; R true true true true].

Lemma all_states_complete e : In e all_states.
Proof. destruct e as [[] [] [] []]; repeat first [left; reflexivity|right]. Qed.

Definition occurs (w x:word) := exists a b, x=a++w++b.
Definition same (c a:letter) :=
  match c,a with sep,sep | d0,d0 | d1,d1 => true | _,_ => false end.

Fixpoint prefixb (w x:word) : bool :=
  match w,x with
  | [],_ => true
  | _::_,[] => false
  | c::v,a::u => same c a && prefixb v u
  end.

Fixpoint occursb (w x:word) {struct x} : bool :=
  prefixb w x ||
    match x with [] => false | _::u => occursb w u end.

Lemma prefixb_spec {w x} : prefixb w x = true -> exists b, x=w++b.
Proof.
  revert x. induction w as [|c w IH]; intros x H.
  - exists x; reflexivity.
  - destruct x as [|a x]; [discriminate|].
    apply andb_true_iff in H as [E H].
    destruct (IH _ H) as [b ->]. exists b. cbn [app].
    destruct c,a; try discriminate; reflexivity.
Qed.

Lemma occursb_sound w x : occursb w x = true -> occurs w x.
Proof.
  induction x as [|c x IH]; cbn [occursb]; intro H.
  - rewrite orb_false_r in H. destruct (prefixb_spec H) as [b E].
    exists [],b; exact E.
  - apply orb_true_iff in H as [H|H].
    + destruct (prefixb_spec H) as [b E]. exists [],b; exact E.
    + destruct (IH H) as [a [b ->]]. exists (c::a),b; reflexivity.
Qed.

(* Depth and ordinary left-to-right letter order, as in soc52dec_simple.md. *)
Definition table : list (nat * word) :=
  [(1, [sep;sep;d0;sep;d1;d0]);
   (1, [sep;sep;d1;sep;d0;d0]);
   (1, [sep;sep;sep;d1;sep;d1;d0;d0]);
   (2, [d0;sep;d0;sep;sep;d1;d0;d0]);
   (2, [d0;sep;d0;sep;sep;d1;d0;sep;d1;d0]);
   (2, [sep;sep;d1;sep;sep;d1;d0;sep;d0]);
   (2, [sep;sep;sep;d1;d0;sep;d0]);
   (3, [d0;sep;d0;sep;sep;d0;sep;d0;sep;d1]);
   (3, [d0;sep;sep;d0;sep;d0;sep;d1;sep;d1;sep;d0;sep;d0;d0]);
   (3, [sep;d1;sep;d1;sep;d0;sep;d0;d0;sep;d0]);
   (4, [d1;d0;sep;d1;sep;sep;d1;sep;d1;d0;sep;d1]);
   (4, [sep;d1;sep;sep;d1;sep;d1;d0;sep;d1;sep;sep;d1;sep;d1;d0]);
   (5, [d0;d0;sep;sep;d0;sep;d1;sep;d0;d0;sep;sep;d0;sep;d1;sep;d0]);
   (5, [d1;sep;d0;d0;sep;sep;d0;sep;d1;sep;d0;d0]);
   (6, [d0;sep;sep;d1;d0;sep;sep;d1;d0;sep;sep;d1;d0;sep;sep;d1;d0]);
   (6, [sep;d1;d0;sep;sep;d1;d0;sep;sep;d1;d0;sep;sep;d1;d0;sep;sep;d1]);
   (7, [sep;d0;sep;d0;sep;d0;sep;d0;sep;d0;sep;d0;sep;d0;sep;d0;sep;d0])].

Definition forbidden (d:nat) (w:word) := In (d,w) table.
Definition bad (d:nat) (x:word) :=
  exists w, forbidden d w /\ occurs w x.

Definition lowerb (d:nat) (x:word) : bool :=
  existsb (fun row => Nat.ltb (fst row) d && occursb (snd row) x) table.

Lemma lowerb_sound d x :
  lowerb d x = true -> exists i, i < d /\ bad i x.
Proof.
  unfold lowerb. rewrite existsb_exists.
  intros [[i w] [A B]]. apply andb_true_iff in B as [L B].
  exists i; split; [now apply Nat.ltb_lt|].
  exists w; split; [exact A|now apply occursb_sound].
Qed.

Definition check_entry (row:nat * word) : bool :=
  forallb (fun e =>
    forallb (fun cand => lowerb (fst row) (snd cand)) (inputs (snd row) e))
    all_states.

Lemma certificate : forallb check_entry table = true.
Proof. vm_compute. reflexivity. Qed.

Lemma path_forbidden x s w e d :
  path x s w e -> forbidden d w -> exists i, i < d /\ bad i x.
Proof.
  intros P A. pose proof certificate as H.
  rewrite forallb_forall in H. specialize (H (d,w) A).
  unfold check_entry in H. rewrite forallb_forall in H.
  specialize (H e (all_states_complete e)).
  rewrite forallb_forall in H.
  specialize (H (s,x) (path_inputs P)). now apply lowerb_sound.
Qed.

Lemma bad_extend d a b x : bad d x -> bad d (a++x++b).
Proof.
  intros [w [F [l [r ->]]]]. exists w; split; [assumption|].
  exists (a++l),(r++b). repeat rewrite <- app_assoc. reflexivity.
Qed.

(* Stronger aligned version: the smaller forbidden word occurs in the
   corresponding input window, not just somewhere on the input tape. *)
Theorem walk_bad_window {x p j} a w b q k d :
  walk x p j (a++w++b) q k O -> forbidden d w ->
  exists u v r, x=u++v++r /\ length u=length a /\
    length v=length w /\ length r=length b /\
    exists i, i < d /\ bad i v.
Proof.
  intros H F. apply walk_path in H.
  destruct (path_split a (w++b) _ _ _ H)
    as [u [m [v0 [-> [P1 P2]]]]].
  destruct (path_split w b _ _ _ P2)
    as [v [n [r [-> [P3 P4]]]]].
  exists u,v,r. repeat split; try reflexivity;
    try (eapply path_length; eassumption).
  eapply path_forbidden; eassumption.
Qed.

Theorem walk_bad {x p j y q k d} :
  walk x p j y q k O -> bad d y -> exists i, i < d /\ bad i x.
Proof.
  intros H [w [F [a [b ->]]]].
  destruct (walk_bad_window a w b _ _ d H F)
    as [u [v [r [-> [_ [_ [_ [i [L B]]]]]]]]].
  exists i; split; [exact L|now apply bad_extend].
Qed.

Lemma bad_depth d x : bad d x -> 1 <= d /\ d <= 7.
Proof.
  assert (V : forallb (fun row => (1 <=? fst row) && (fst row <=? 7)) table
              = true) by reflexivity.
  intros [w [F _]]. rewrite forallb_forall in V.
  specialize (V (d,w) F). apply andb_true_iff in V as [A B].
  split; now apply Nat.leb_le.
Qed.

Definition avoids (n:nat) (x:word) := forall d, d <= n -> ~ bad d x.

Corollary walk_avoids {x p j y q k n} :
  walk x p j y q k O -> avoids n x -> avoids (S n) y.
Proof.
  intros H A d L B. destruct (walk_bad H B) as [i [I V]].
  apply (A i); [apply Nat.succ_le_mono; exact (Nat.le_trans _ _ _ I L)|exact V].
Qed.

Definition t0_9 : word := concat (repeat [sep;d0] 9).

Lemma forbidden_t0_9 : forbidden 7 t0_9.
Proof. unfold forbidden,table. do 16 right. left; reflexivity. Qed.

Corollary no_t0_9 x : avoids 7 x -> ~ occurs t0_9 x.
Proof.
  intros A H. apply (A 7 (Nat.le_refl _)). exists t0_9.
  split; [exact forbidden_t0_9|exact H].
Qed.

End Bad52.

(* Static certificates for tagged SOC52--55 words.  All heights and
   cardinalities below are integers; the tags themselves are natural ages. *)

Module Tag52.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Inductive tok := T (a:nat) | D (v:bool) (a:nat).
Definition tape := list tok.
Definition erase c := match c with T _ => sep | D b _ => bit b end.
Definition plain := map erase.
Definition ht w := height (plain w).
Definition size {A:Type} (l:list A) := Z.of_nat (length l).
Fixpoint ts (w:tape) : list nat :=
  match w with [] => [] | T a::r => a::ts r | D _ _::r => ts r end.
Fixpoint ds (w:tape) : list nat :=
  match w with [] => [] | T _::r => ds r | D _ a::r => a::ds r end.

Lemma plain_app p q : plain (p++q) = plain p ++ plain q.
Proof. apply map_app. Qed.
Lemma ht_app p q : ht (p++q) = ht p + ht q.
Proof. unfold ht; rewrite plain_app,height_app; auto. Qed.
Lemma ht_nil : ht [] = 0. Proof. reflexivity. Qed.
Lemma ht_T a r : ht (T a::r) = 1 + ht r. Proof. reflexivity. Qed.
Lemma ht_D b a r : ht (D b a::r) = -1 + ht r.
Proof. destruct b; reflexivity. Qed.
Lemma ts_app p q : ts (p++q) = ts p ++ ts q.
Proof. induction p as [|[|] p IH]; simpl; congruence. Qed.
Lemma ds_app p q : ds (p++q) = ds p ++ ds q.
Proof. induction p as [|[|] p IH]; simpl; congruence. Qed.
Lemma size_app {A} (p q:list A) : size (p++q) = size p + size q.
Proof. unfold size; rewrite length_app; lia. Qed.
Lemma size_cons {A} a (r:list A) : size (a::r) = 1+size r.
Proof. unfold size; simpl length; lia. Qed.
Lemma size_nil {A} : size (@nil A) = 0. Proof. reflexivity. Qed.
Lemma size_nn {A} (p:list A) : 0 <= size p.
Proof. unfold size; lia. Qed.

Definition count (f:nat->bool) (l:list nat) := size (filter f l).
Definition young a := count (fun b => Nat.ltb b a).
Definition same a := count (Nat.eqb a).
Lemma count_app f p q : count f (p++q)=count f p + count f q.
Proof. unfold count. rewrite filter_app,size_app; auto. Qed.
Lemma count_cons f a q :
  count f (a::q)=(if f a then 1 else 0)+count f q.
Proof.
  unfold count; cbn [filter]. destruct (f a); [rewrite size_cons|]; lia.
Qed.
Lemma count_nn f l : 0 <= count f l.
Proof. apply size_nn. Qed.
Lemma count_bound f l : count f l <= size l.
Proof.
  induction l as [|a l IH]; [reflexivity|].
  rewrite count_cons,size_cons. destruct (f a); lia.
Qed.
Lemma count_nil f : count f [] = 0. Proof. reflexivity. Qed.
Lemma young_s a l : young (S a) l = young a l + same a l.
Proof.
  unfold young,same. induction l as [|b l IH]; [reflexivity|].
  rewrite !count_cons. destruct (b <? S a)%nat eqn:E;
    destruct (b <? a)%nat eqn:F; destruct (a =? b)%nat eqn:G;
    rewrite ?Nat.ltb_lt, ?Nat.ltb_ge, ?Nat.eqb_eq, ?Nat.eqb_neq in *; lia.
Qed.
Lemma young_zero l : young O l=0.
Proof. induction l; unfold young in *; auto. Qed.
Lemma all_young f l : Forall (fun a => f a=true) l -> size l=count f l.
Proof.
  induction 1; [reflexivity|]. rewrite size_cons,count_cons,H; lia.
Qed.
Lemma from_prefix_bound f l b : 0 <= b ->
  (forall p a q, l=p++a::q -> f a=true -> count f p < b) ->
  count f l <= b.
Proof.
  intros B. induction l as [|a l IH] using rev_ind; intro H.
  - now rewrite count_nil.
  - rewrite count_app,count_cons,count_nil.
    destruct (f a) eqn:E.
    + specialize (H l a [] eq_refl E); lia.
    + assert (count f l <= b).
      { apply IH. intros p v q G A. apply (H p v (q++[a])); auto.
        rewrite G,<-app_assoc; reflexivity. }
      lia.
Qed.

Definition L h :=
  if h <? 0 then 1 else
  15 * (h/3+1) + 8 * ((h+1)/3+1) + h+2.
Definition cap h := (h+2)*(9*(h+2)+25)/2.
Definition room h := (h+2)*cap h.
Lemma L_aff h : -1 <= h -> L h <= 9*h+25.
Proof.
  intro. unfold L. destruct (h <? 0) eqn:E;
    [apply Z.ltb_lt in E|apply Z.ltb_ge in E]; lia.
Qed.
Lemma cap_step h : -1 <= h -> cap (h-1)+1+L h <= cap h.
Proof.
  intros H. pose proof (L_aff _ H).
  replace (cap (h-1)) with (cap h - (9*h+26)).
  - lia.
  - unfold cap. replace ((h-1+2)*(9*(h-1+2)+25)) with
      ((h+2)*(9*(h+2)+25)-2*(9*h+26)) by ring. lia.
Qed.
Lemma cap_mono h k : -1 <= h -> h<=k -> cap h <= cap k.
Proof.
  intros. unfold cap. apply Z.div_le_mono; nia.
Qed.
Lemma cap_pos h : -2<=h -> 0<=cap h.
Proof. intros H. unfold cap. apply Z.div_pos; nia. Qed.

Definition old (d:nat) (l:list nat) := Forall (fun a => (d<=a)%nat) l.
Definition thin d l :=
  forall u v w, l=u++v++w -> old d v -> size v<=15.

Lemma old_young {d l} : old d l -> young d l = 0.
Proof.
  unfold old,young. induction 1; [reflexivity|].
  rewrite count_cons. destruct (x <? d)%nat eqn:E; [apply Nat.ltb_lt in E|]; lia.
Qed.

(* Each consecutive block of old separators has length at most 15.
   If at most k young ones can precede an old one, there are at most
   max(0,k+1) such blocks. Keep the unfinished block in p. *)
Lemma thin_bound d l k p : old d p -> thin d (p++l) ->
  (p=[] \/ 0<=k) ->
  (forall u b v, l=u++b::v -> (d<=b)%nat -> young d u<=k) ->
  size p+size l <= 15*Z.max 0 (k+1)+young d l.
Proof.
  revert p k. induction l as [|a l IH]; intros p k A B P K;
    pose proof (B [] p _ eq_refl A) as U; unfold young.
  - rewrite (@size_nil nat),count_nil. destruct P as [->|]; [rewrite (@size_nil nat)|];lia.
  - rewrite size_cons,count_cons. destruct (a <? d)%nat eqn:E.
    + assert (thin d l) as F.
      { intros u v w G. apply (B (p++a::u) v w). rewrite G,<-app_assoc; reflexivity. }
      specialize (IH [] (k-1) (Forall_nil _) F (or_introl eq_refl)).
      assert (size p <= 15*Z.max 0 (k+1)-15*Z.max 0 k)
        by (destruct P as [->|]; [rewrite (@size_nil nat)|];lia).
      unshelve epose proof (IH _) as R.
      * intros u b v -> D. specialize (K (a::u) b v eq_refl D).
        unfold young in *. rewrite count_cons,E in K;lia.
      * unfold young in R. rewrite (@size_nil nat) in R;lia.

    + apply Nat.ltb_ge in E.
      pose proof (K [] a l eq_refl E) as Z. unfold young in Z; rewrite count_nil in Z.
      assert (old d (p++[a])) as C by (apply Forall_app;split;auto).
      change (thin d (p++[a]++l)) in B. rewrite app_assoc in B.
      unshelve epose proof (IH _ k C B (or_intror Z) _) as R.
      * intros u b v -> D. specialize (K (a::u) b v eq_refl D).
        unfold young in *. rewrite count_cons,(proj2 (Nat.ltb_ge _ _) E) in K;lia.
      * rewrite size_app,size_cons,(@size_nil nat) in R. unfold young in R;lia.
Qed.

Definition legalT h a l :=
   3*young a l <= h+1 /\ 3*young a l + 3*same a l <= h+2.
Definition legalD h a p r := young a p + same a r <= h+1.
Definition census w :=
  (forall p a r, w=p++T a::r -> legalT (ht p) a (ts p)) /\
  (forall p v a r, w=p++D v a::r -> legalD (ht p) a (ts p) (ds r)).

Lemma young_le {a b} l : (a<=b)%nat -> young a l <= young b l.
Proof.
  intro A. unfold young; induction l; [reflexivity|].
  rewrite !count_cons. destruct (_ <? a)%nat eqn:E; destruct (_ <? b)%nat eqn:F;
    rewrite ?Nat.ltb_lt,?Nat.ltb_ge in *; lia.
Qed.
Lemma same_bound {l h} :
  (forall p a q, l=p++a::q -> legalT (h-1) a p) ->
  -1<=h -> forall b, same b l <= (h+1)/3+1.
Proof.
  intros H A b. apply from_prefix_bound; [lia|].
  intros p a q E B. apply Nat.eqb_eq in B; subst a.
  destruct (H p b q E) as [_ I].
  pose proof (count_nn (fun v => (v <? b)%nat) p).
  unfold same,young in I; lia.
Qed.

Lemma young_diff {l h} n b :
  (forall p a q, l=p++a::q -> legalT (h-1) a p) -> -1<=h ->
  young (b+n)%nat l <= young b l + Z.of_nat n * ((h+1)/3+1).
Proof.
  intros H A. induction n; [rewrite Nat.add_0_r; lia|].
  rewrite Nat.add_succ_r, young_s, Nat2Z.inj_succ.
  pose proof (same_bound H A (b+n)%nat); lia.
Qed.

Lemma legalT_before {h a} p q : legalT h a (p++q) -> legalT h a q.
Proof.
  unfold legalT,young,same. rewrite !count_app.
  pose proof (count_nn (fun v => (v <? a)%nat) p).
  pose proof (count_nn (Nat.eqb a) p). lia.
Qed.

Lemma links_bound {l h} a :
  -1 <= h -> (forall p b q, l=p++b::q -> legalT (h-1) b p) ->
  young a l <= h+1 -> thin (a+8)%nat l -> size l+1 <= L h.
Proof.
  intros A H B C. destruct (Z_lt_ge_dec h 0) as [V|V].
  - destruct l as [|b q].
    + unfold L; rewrite size_nil,(proj2 (Z.ltb_lt _ _) V); lia.
    + destruct (H [] b q eq_refl) as [Y _]. unfold young in Y.
      rewrite count_nil in Y; lia.
  - unfold L. rewrite (proj2 (Z.ltb_ge h 0) ltac:(lia)).
    pose proof (young_diff 8 a H A) as F.
    assert (G:forall u b v, l=u++b::v -> (a+8<=b)%nat -> young (a+8)%nat u<=h/3).
    { intros u b v I D. pose proof (proj1 (H u b v I)). pose proof (young_le u D).
      apply Z.div_le_lower_bound;lia. }
    pose proof (thin_bound _ l _ [] (Forall_nil _) C (or_introl eq_refl) G) as K.
    rewrite (@size_nil nat) in K; lia.
Qed.

(* [links c] encodes 1T ... 1T, immediately before the final 1. *)
Inductive links : tape -> Prop :=
| links_nil : links []
| links_cons a b c : links c -> links (D true a :: T b :: c).
Definition headed p := p=[] \/ exists l b, p=l++[T b].

Definition sparse w :=
  forall p c a s, w=p++c++D true a::s -> links c ->
    thin (a+8)%nat (ts c).

Definition young_digits w :=
  forall p v a s, w=p++D v a::s -> Z.of_nat a < cap (ht p).
Definition rank_ok w :=
  forall p c a s, w=p++c++D true a::s -> links c -> headed p ->
    Z.of_nat a+size (ts c)+1 < cap (ht p).

Lemma links_ht c : links c -> ht c = 0.
Proof. induction 1; [reflexivity|rewrite ht_D,ht_T; lia]. Qed.

Lemma links_ages {p c r} :
  links c -> census (p++c++r) ->
  forall l a s, ts c=l++a::s -> legalT (ht p-1) a (ts p++l).
Proof.
  intros A. revert p. induction A as [|b d c I IH]; intros p [C F] l a s E.
  - destruct l; discriminate.
  - cbn [ts] in E. destruct l as [|e l].
    + injection E as Eq Ev. subst a.
      specialize (C (p++[D true b]) d (c++r)
        ltac:(now rewrite <-app_assoc)).
      rewrite ht_app,ht_D,ht_nil,ts_app in C. cbn [ts] in C.
      replace (ht p-1) with (ht p+(-1+0)) by lia. exact C.
    + injection E as Eq Ev. subst e.
      specialize (IH (p++[D true b;T d])).
      rewrite <-app_assoc in IH. cbn [app] in IH.
      specialize (IH (conj C F) l a s Ev).
      rewrite ht_app,ht_D,ht_T,ht_nil,ts_app,<-app_assoc in IH.
      replace (ht p + (-1+(1+0))) with (ht p) in IH by lia.
      exact IH.
Qed.

Lemma chain_size w : census w -> sparse w ->
  forall p c a s, w=p++c++D true a::s ->
    links c -> size (ts c)+1 <= L (ht p).
Proof.
  intros C B p c a s E A. specialize (B _ _ _ _ E A). subst w.
  pose proof (links_ages A C) as J.
  destruct C as [_ C]. specialize (C (p++c) true a s (app_assoc _ _ _)).
  unfold legalD in C. rewrite ht_app, (links_ht _ A),ts_app in C.
  assert (0<=same a (ds s)) by apply count_nn.
  assert (0<=young a (ts p)) by apply count_nn.
  assert (0<=young a (ts c)) by apply count_nn.
  unfold young in C; rewrite count_app in C.
  apply (links_bound a); try assumption.
  - unfold young in *; lia.
  - intros l b q E. apply (legalT_before (ts p)). now apply (J l b q).
  - unfold young in *; lia.
Qed.

End Tag52.

Module TagBounds52.
Import Tag52.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Fixpoint below (H h:Z) (x:list letter) :=
  match x with
  | [] => 0
  | sep::r => below H (h+1) r
  | _::r => (if h <=? H then 1 else 0)+below H (h-1) r
  end.

Fixpoint active (H h:Z) (w:tape) :=
  match w with
  | [] => []
  | T _::r => active H (h+1) r
  | D _ a::r =>
      if h <=? H then a::active H (h-1) r else active H (h-1) r
  end.

Lemma active_size H w h : size (active H h w) = below H h (plain w).
Proof.
  revert h; induction w as [|[a|v a] r IH]; intro h; [reflexivity|apply IH|].
  destruct v; cbn [plain map erase bit below active]; destruct (h <=? H);
    rewrite ?size_cons, IH; reflexivity.
Qed.

Lemma active_le H w h f : count f (active H h w) <= count f (ds w).
Proof.
  revert h; induction w as [|[a|v a] r IH]; intro h; [reflexivity|apply IH|].
  cbn [ds active]; specialize (IH (h-1)).
  destruct (h <=? H); rewrite !count_cons; destruct (f a); lia.
Qed.

Lemma active_ok {H w} : -1<=H -> census w -> young_digits w ->
  forall p r, w=p++r ->
  Forall (fun a => Z.of_nat a < cap H) (active H (ht p) r) /\
  forall b, same b (active H (ht p) r) <= H+2.
Proof.
  intros V [_ C] A p r. revert p. induction r as [|[a|v a] r IH]; intros p E.
  - split; [constructor|]. intro b. unfold same. rewrite count_nil;lia.
  - specialize (IH (p++[T a]) ltac:(now rewrite <-app_assoc)).
    rewrite ht_app,ht_T,ht_nil in IH. exact IH.
  - specialize (IH (p++[D v a]) ltac:(now rewrite <-app_assoc)).
    rewrite ht_app,ht_D,ht_nil in IH.
    replace (ht p+(-1+0)) with (ht p-1) in IH by lia.
    cbn [active]. destruct (ht p <=? H) eqn:F; [apply Z.leb_le in F|exact IH].
    destruct IH as [Y N]. specialize (C p v a r E). unfold legalD in C.
    assert (0<=young a (ts p)) by apply count_nn.
    assert (0<=same a (ds r)) by apply count_nn.
    split.
    + constructor; auto. specialize (A p v a r E).
      pose proof (cap_mono (ht p) H ltac:(lia) F); lia.
    + intro b. specialize (N b). unfold same in *.
      rewrite count_cons. destruct (Nat.eqb b a) eqn:Q; [|lia].
      apply Nat.eqb_eq in Q. subst b.
      pose proof (active_le H r (ht p-1) (Nat.eqb a)); lia.
Qed.

Lemma below_whole {H w} : -1<=H -> census w -> young_digits w ->
  below H 0 (plain w) <= room H.
Proof.
  intros U C A. rewrite <-active_size.
  destruct (active_ok U C A [] w eq_refl) as [Y N].
  rewrite ht_nil in *. set (l:=active H 0 w) in *.
  assert (size l=young (Z.to_nat (cap H)) l) as E.
  { apply all_young; eapply Forall_impl; [|exact Y].
    cbn. intros; apply Nat.ltb_lt; lia. }
  assert (forall n, young n l <= (H+2)*Z.of_nat n) as B.
  { intro n. induction n.
    - rewrite young_zero; lia.
    - rewrite young_s,Nat2Z.inj_succ. specialize (N n). lia. }
  pose proof (cap_pos H ltac:(lia)).
  rewrite E; unfold room. specialize (B (Z.to_nat (cap H))).
  rewrite Z2Nat.id in B; auto.
Qed.

Lemma below_prefix H h p s : below H h p <= below H h (p++s).
Proof.
  revert h; induction p as [|[| |] p IH]; intro h; cbn [app below].
  - revert h. induction s as [|[| |] s IH]; intro h; cbn [below];
      [lia|apply IH|..]; specialize (IH (h-1)); destruct (h<=?H); lia.
  - apply IH.
  - specialize (IH (h-1)); lia.
  - specialize (IH (h-1)); lia.
Qed.

Definition chain k := concat (repeat [d1;sep] k).

Lemma split_plain {p q w} : plain w=p++q ->
  exists u v, w=u++v /\ plain u=p /\ plain v=q.
Proof.
  revert w; induction p as [|a p IH]; intros w E.
  - exists [],w; auto.
  - destruct w as [|b w]; [discriminate|]. injection E as A B.
    destruct (IH w B) as [u [v [-> [U V]]]].
    exists (b::u),v. split; [reflexivity|]. split; auto.
    change (erase b::plain u=a::p); congruence.
Qed.

Lemma chain_plain {k c} : plain c=chain k ->
  links c /\ size (ts c)=Z.of_nat k.
Proof.
  revert c; induction k as [|k IH]; intros c E.
  - destruct c; [split;[constructor|reflexivity]|discriminate].
  - destruct c as [|[b|[|] a] [|[v|[|] d] c]]; try discriminate.
    injection E as H. destruct (IH c H) as [C S1]. split.
    + constructor;auto.
    + cbn [ts]. rewrite size_cons; lia.
Qed.

Definition bounded x :=
  (forall H p s, -1<=H -> x=p++s -> below H 0 p <= room H) /\
  (forall p k s, x=p++chain k++d1::s -> Z.of_nat k+1<=L (height p)).

Lemma static_bounds w : census w -> sparse w -> young_digits w ->
  bounded (plain w).
Proof.
  intros C B A; split.
  - intros H p s I E. pose proof (below_whole I C A).
    rewrite E in H0; specialize (below_prefix H 0 p s); lia.
  - intros p k s E. destruct (split_plain E) as [u [v [-> [<- V]]]].
    destruct (split_plain V) as [c [r [-> [U R]]]].
    destruct (chain_plain U) as [W S1].
    destruct r as [|[b|[|] a] r]; try discriminate.
    rewrite <-S1. apply (chain_size _ C B u c a r eq_refl W).
Qed.
End TagBounds52.

(* A run is a walk cut at K states. A carry preserves a row of zero
   labels in order, writing the successive low bits one cell later. *)

Module TagRun52.
Import Tag52.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Inductive carry : tape -> positive -> tape -> positive -> Prop :=
| c_nil p : carry [] p [] p
| c_zero a x p y q :
    large p=true -> carry x (Pos.div2 p) y q ->
    carry (D false a::x) p (D (low p) (S a)::y) q.

Inductive shifted : tape -> positive -> nat -> tape -> positive -> nat -> Prop :=
| sT x p y q a : carry x p y q ->
    shifted (x++[T a]) p (S a) y (xI q) O
| sG x p y q a b : carry x p y q -> large q=true ->
    shifted (x++[D false a;D true b]) p O y (Pos.pred_double q) (S O).

Inductive block : tape -> positive -> tape -> positive -> nat -> Prop :=
| bS p a : block [D true a] (xI p)
    [D (negb (low p)) (S a)] (xO (Pos.div2_up p)) O
| bP p a b : large p=true ->
    block [D true a;D true b] p [T O] (xO p) (S O)
| bT x p a y q u : large p=true -> shifted x p a y q u ->
    block x p (T a::y) q u.

Inductive run : tape -> positive -> tape -> positive -> nat -> Prop :=
| rnil p : large p=true -> run [] p [] p O
| rsnoc x p y q u a b m v :
    run x p y q u -> block a q b m v ->
    run (x++a) p (y++b) m (u+v).

Lemma carry_labels {x p y q} : carry x p y q ->
  ts x=[] /\ ts y=[] /\ ds y=map S (ds x) /\ ht x=ht y.
Proof.
  induction 1; [auto|]. rewrite !ht_D. cbn [ts ds map].
  destruct IHcarry as [A [B [C F]]]; repeat split; congruence.
Qed.

Lemma walk_cat {x p j y q k u} : walk x p j y q k u ->
  forall a b m l v, walk a q k b m l v ->
   walk (x++a) p j (y++b) m l (u+v).
Proof.
  induction 1; intros; cbn [app Nat.add]; auto;
    econstructor; eauto.
Qed.

Lemma run_cat x p y q u : run x p y q u ->
  forall a b m v, run a q b m v ->
    run (x++a) p (y++b) m (u+v).
Proof.
  intros R a b m v S1. revert x p u y R.
  induction S1; intros.
  - now rewrite !app_nil_r,Nat.add_0_r.
  - rewrite !app_assoc,Nat.add_assoc. eapply rsnoc; eauto.
Qed.

Lemma block_first {x p y q u} : block x p y q u ->
  forall a b m v, run a q b m v ->
   run (x++a) p (y++b) m (u+v).
Proof.
  intros B a b m v R. eapply run_cat; [|exact R].
  change (run ([]++x) p ([]++y) q (0+u)).
  eapply rsnoc; [apply rnil|exact B]. destruct B; auto.
Qed.

Lemma shifted_walk x p a y q u : shifted x p a y q u ->
  large p=true -> walk (plain x) p false (sep::plain y) q false u.
Proof.
  intros B. destruct B as [x p y q a C | x p y q a b C G].
  - induction C as [p|b x p y q H C IH]; intros P.
    + apply wT; [auto|apply wNil; reflexivity].
    + apply w0; [auto|]. remember (Pos.div2 p) as e eqn:E.
      destruct C; subst.
      * apply wJT; [auto|apply wNil;reflexivity].
      * specialize (IH H0). inversion IH; subst.
        apply wJ0; assumption.
  - assert (large (Pos.pred_double q)=true) as F
      by (destruct q; auto; discriminate).
    induction C as [p|c x p y q H C IH]; intro P.
    + apply w0; [auto|apply wJ1; [auto|apply wNil;assumption]].
    + apply w0; [auto|]. assert (large (Pos.div2 p)=true) as L
        by (inversion C; subst;auto).
      specialize (IH G F L). inversion C; subst; inversion IH; subst;
        apply wJ0; assumption.
Qed.

Lemma block_walk {x p y q u} : block x p y q u ->
  walk (plain x) p false (plain y) q false u.
Proof.
  destruct 1.
  - apply w1,wNil;reflexivity.
  - apply w11;[auto|apply wNil;reflexivity].
  - eapply shifted_walk; eassumption.
Qed.

Lemma run_walk {x p y q u} : run x p y q u ->
  walk (plain x) p false (plain y) q false u.
Proof.
  induction 1; [now apply wNil|].
  rewrite !plain_app. eapply walk_cat; [exact IHrun|now apply block_walk].
Qed.

Lemma run_height {x p y q u} : run x p y q u ->
  ht y=ht x+3*Z.of_nat u.
Proof.
  intro R. pose proof (walk_height (run_walk R)).
  unfold ht; cbn [extra] in *; lia.
Qed.

Definition parsed (j:bool) x p y q u :=
  if j then forall a, exists l d r b s m i v,
    D false a::x=l++r /\ y=plain d++plain s /\ u=(i+v)%nat /\
    shifted l p b d m i /\ run r m s q v
  else exists w, y=plain w /\ run x p w q u.

Lemma parse {x p j y q k u} : walk x p j y q k u -> k=false ->
  forall w, x=plain w -> parsed j w p y q u.
Proof.
  intro W. induction W; intros K w E; specialize (IHW K) || idtac;
    cbn [parsed] in *.
  - destruct w; [subst j;exists [];split;auto;now constructor|discriminate].
  - destruct w as [|[a|[|] a] w]; try discriminate.
    injection E as E. destruct (IHW w E) as [s [-> R]].
    exists (T (S a)::s). split; [reflexivity|].
    apply (@block_first [T a] p [T (S a)] (xI p) O); auto.
    constructor; auto. apply (sT [] p [] p a),c_nil.
  - destruct w as [|[a|[|] a] [|[b|[|] b] w]]; try discriminate.
    injection E as E. destruct (IHW w E) as [s [-> R]].
    exists (T O::s). split; [reflexivity|].
    apply (@block_first [D true a;D true b] p [T O] (xO p) (S O));
      auto; constructor;auto.
  - destruct w as [|[a|[|] a] w]; try discriminate.
    injection E as E. destruct (IHW w E) as [s [-> R]].
    exists (D (negb (low p)) (S a)::s). split; [reflexivity|].
    exact (block_first (bS p a) _ _ _ _ R).
  - destruct w as [|[a|[|] a] w]; try discriminate.
    injection E as E.
    destruct (IHW w E a) as (l&d&r&b&s&m&i&v&V&->&->&B&R).
    exists (T b::d++s); split.
    + change (sep::(plain d++plain s)=sep::plain (d++s)). now rewrite plain_app.
    + rewrite V. exact (block_first (bT _ _ _ _ _ _ H B) _ _ _ _ R).
  - destruct w as [|[b|[|] b] w]; try discriminate.
    injection E as E. destruct (IHW w E) as [s [-> R]]. intro a.
    exists [D false a;T b],[D (low p) (S a)],w,(S b),s,(xI (Pos.div2 p)),O,u.
    repeat split;auto. apply (sT [D false a]); constructor;auto;constructor.
  - destruct w as [|[b|[|] b] w]; try discriminate.
    injection E as E. destruct (IHW w E) as [s [-> R]]. intro a.
    exists [D false a;D true b],[],w,O,s,(Pos.pred_double p),(S O),u.
    repeat split;auto. apply (sG []);auto;constructor.
  - destruct w as [|[c|[|] c] w]; try discriminate.
    injection E as E.
    destruct (IHW w E c) as (l&d&r&b&s&m&i&v&V&->&->&B&R).
    intro a. exists (D false a::l),(D (low p) (S a)::d),r,b,s,m,i,v.
    repeat split; auto.
    + cbn [app]. now rewrite V.
    + inversion B; subst.
      * apply (sT (D false a::x0)); constructor;auto.
      * apply (sG (D false a::x0));auto;constructor;auto.
Qed.

Lemma raise_count f l : count f (map S l) = count (fun a => f (S a)) l.
Proof.
  induction l; [reflexivity|]. cbn [map]. rewrite !count_cons,IHl. reflexivity.
Qed.

Lemma block_labels {x p y q u} : block x p y q u ->
  (forall f, count f (ts y)=count f (map S (ts x))+
     (if f O then Z.of_nat u else 0)) /\
  (forall f, count f (ds y)<=count f (map S (ds x))).
Proof.
  intros B. destruct B as [p a|p a b P|x p a y q u P H].
  - split;intros f; [cbn [ts map];destruct (f O);lia|reflexivity].
  - split; intros f; cbn [ts ds map].
    + rewrite count_cons; destruct (f O); lia.
    + rewrite !count_cons. destruct (f (S a)),(f (S b));lia.
  - destruct H as [x p y q a C|x p y q a b C G];
      destruct (carry_labels C) as [A [E [F _]]];
      rewrite ts_app,ds_app,A; cbn [ds ts app map];
      rewrite E,F,map_app;cbn [map].
    + rewrite app_nil_r. split; intros f; [destruct (f O);lia|reflexivity].
    + split;intro f.
      * rewrite count_cons;destruct (f O);lia.
      * rewrite count_app,!count_cons,count_nil. destruct (f (S a)),(f (S b));lia.
Qed.

Lemma run_counts {x p y q u} : run x p y q u ->
  (forall f, count f (ts y)=count f (map S (ts x))+
     (if f O then Z.of_nat u else 0)) /\
  (forall f, count f (ds y)<=count f (map S (ds x))).
Proof.
  induction 1 as [p H|x p y q u a b m v R [I J] B].
  - split; intro f; [cbn [map ts];destruct (f O);lia|reflexivity].
  - destruct (block_labels B) as [U V]. split; intro f.
    + rewrite !ts_app,map_app,!count_app,I,U. destruct (f O); lia.
    + rewrite !ds_app,map_app,!count_app. specialize (J f);specialize (V f);lia.
Qed.

Lemma run_tags {x p y q u} : run x p y q u ->
  same O (ts y)=Z.of_nat u /\
  (forall a, young (S a) (ts y)=young a (ts x)+Z.of_nat u) /\
  (forall a, same (S a) (ts y)=same a (ts x)) /\
  (forall a, same (S a) (ds y)<=same a (ds x)).
Proof.
  intros R. destruct (run_counts R) as [A B].
  unfold same,young. repeat split; intros.
  - rewrite A,raise_count. change (young O (ts x)+Z.of_nat u=Z.of_nat u).
    rewrite young_zero;lia.
  - rewrite A,raise_count. reflexivity.
  - rewrite A,raise_count,Z.add_0_r;reflexivity.
  - specialize (B (Nat.eqb (S a))). rewrite raise_count in B; exact B.
Qed.

End TagRun52.

Module TagCut52.
Import Tag52 TagRun52.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Lemma focus {A} (x y p q:list A) (a:A) :
  x++y=p++a::q ->
  (exists s, x=p++a::s /\ q=s++y) \/
  (exists r, y=r++a::q /\ p=x++r).
Proof.
  intro E. apply app_eq_app in E as [l [[E H]|[E H]]].
  - destruct l as [|b l].
    + right. exists []. rewrite E,!app_nil_r. split;[symmetry;exact H|reflexivity].
    + injection H as <- F. left. now exists l.
  - right;now exists l.
Qed.

Lemma run_cut {x p y q u} : run x p y q u ->
  forall l c r, y=l++c::r ->
  exists i j k m n a b g h v,
    x=i++j++k /\ l=a++m /\ r=n++b /\ u=(g+h+v)%nat /\
    exists s t', run i p a s g /\ block j s (m++c::n) t' h /\
                 run k t' b q v.
Proof.
  induction 1 as [p H|x p y q u A B M V R IH U]; intros l c r E.
  - destruct l;discriminate.
  - destruct (focus _ _ _ _ _ E) as [[s [I J]]|[m [I J]]].
    + destruct (IH _ _ _ I) as
        (i&j&k&m&n&a&b&g&h&v&X&L&S1&Y&s'&t'&P&Q&W).
      exists i,j,(k++A),m,n,a,(b++B),g,h,(v+V)%nat.
      rewrite X,J,S1,Y,!app_assoc,Nat.add_assoc.
      repeat split;auto. exists s',t';split;auto;split;auto.
      eapply rsnoc;eauto.
    + subst B. exists x,A,[],m,r,y,[],u,V,O.
      rewrite !app_nil_r,Nat.add_0_r.
      repeat split;auto. exists q,M;split;auto;split;auto.
      constructor. exact (end_large (block_walk U)).
Qed.

Lemma no_T x a p r : ts x=[] -> x<>p++T a::r.
Proof. intros E H. rewrite H,ts_app in E. apply app_eq_nil in E as [_ E]. discriminate E. Qed.

Lemma shifted_T {x p a y q u} : shifted x p a y q u -> ts y=[].
Proof.
  destruct 1; match goal with C : carry _ _ _ _ |- _ =>
    now destruct (carry_labels C) as [_ [E _]] end.
Qed.

Lemma block_T {x p m a n q u} : block x p (m++T a::n) q u ->
   m=[] /\ (a=O \/ exists i j r, x=i++[T j] /\ a=S j /\
     carry i p n r /\ q=xI r /\ u=O).
Proof.
  intros H. remember (m++T a::n) as y eqn:E; destruct H.
  - destruct m; [discriminate|]. injection E as _ E. destruct m;discriminate.
  - destruct m; [injection E as H1;auto|]. injection E as _ E. destruct m;discriminate.
  - destruct m.
    + injection E as <- <-. split;auto.
      destruct H0; [right;do 3 eexists;repeat split;eauto|auto].
    + injection E as _ E. exfalso. apply (no_T _ _ _ _ (shifted_T H0) E).
Qed.

Lemma cut_T {x p y q u} l a r : run x p y q u -> y=l++T (S a)::r ->
  exists i j k n b s m g v,
    x=i++j++T a::k /\ r=n++b /\ u=(g+v)%nat /\
    run i p l s g /\ carry j s n m /\ run k (xI m) b q v.
Proof.
  intros R E.
  destruct (run_cut R l (T (S a)) r E)
    as (i&j&k&m&n&d&b&g&h&v&X&L&F&Y&s&t'&P&Q&W).
  destruct (block_T Q) as [-> [G|(w&z'&c&J&A&C&U&H)]].
  - discriminate.
  - rewrite app_nil_r in L. injection A as A.
    subst d h j t' z'. rewrite Nat.add_0_r in Y.
    exists i,w,k,n,b,s,c,g,v. rewrite X,<-app_assoc;repeat split;auto.
Qed.

Lemma carry_cut {x p y q l b a r} : carry x p y q -> y=l++D b a::r ->
  exists i k m d,
    x=i++D false d::k /\ a=S d /\ carry i p l m /\
    b=low m /\ carry k (Pos.div2 m) r q.
Proof.
  intro C. revert l. induction C; intros l E.
  - destruct l;discriminate.
  - destruct l as [|c l].
    + injection E as <- <- <-. exists [],x,p,a0. repeat split;auto;constructor.
    + injection E as <- E. destruct (IHC l E) as (i&k&m&d&->&A&B&U&V).
      exists (D false a0::i),k,m,d. repeat split;auto;constructor;auto.
Qed.

Definition birth c := match c with sep => T O | d0 => D false O | d1 => D true O end.
Definition tail q := map birth (bits q).
Definition full x y :=
   exists b q u, run x 3%positive b q u /\ y=b++T O::tail q.

Lemma tail_plain q : plain (tail q)=bits q.
Proof.
  unfold tail,plain. rewrite map_map. induction (bits q) as [|[| |] r IH];
    cbn [map erase birth bit];congruence.
Qed.

Lemma tail_tags q : Forall (fun c=> c=D false O \/ c=D true O) (tail q).
Proof.
  induction q; unfold tail in *; cbn [bits map birth];constructor;auto.
Qed.

Lemma tail_ts q : ts (tail q)=[].
Proof. induction q;auto. Qed.

Lemma born {x y} : trimmed (plain x) -> F (plain x)=Some y ->
  trimmed y /\ exists w, full x w /\ y=plain w.
Proof.
  intros A B. destruct (F_walk A B) as (b&q&u&W&->).
  split.
  - destruct (bits_last q) as [s E]. rewrite E.
    intros r H. change (b++[sep]++s++[d1]=r++[d0]) in H.
    rewrite !app_assoc in H. apply app_inj_tail in H as [_ H];discriminate.
  - destruct (parse W eq_refl x eq_refl) as [d [-> R]].
    exists (d++T O::tail q). split.
    + now exists d,q,u.
    + rewrite plain_app,<-tail_plain. reflexivity.
Qed.

End TagCut52.

(* Static form of (II).  [before d n l] checks only the last n T's,
   so no aligned input prefix has to be retained from earlier rounds. *)

Module TagShield52.
Import Tag52 TagRun52 TagCut52 Bad52.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Fixpoint before (d n:nat) (l:list nat) : Prop :=
  match n with
  | O => True
  | S i => exists p a, l=p++[a] /\ (d<=a)%nat /\ before d i p
  end.
Definition shield w :=
  forall p b m a s d, w=p++T b::m++T a::s ->
    before (S d) d (ts p) -> old (S d) (b::ts m++[a]) ->
    avoids (S d) (sep::plain m).

Lemma ts_last {w l a} : ts w=l++[a] ->
  exists u v, w=u++T a::v /\ ts u=l /\ ts v=[].
Proof.
  revert l. induction w as [|[b|b i] w IH]; intros l E.
  - destruct l;discriminate.
  - destruct l as [|c l].
    + injection E as -> F. exists [],w. auto.
    + injection E as <- F. destruct (IH _ F) as (u&v&->&H&I).
      exists (T b::u),v. cbn [app ts];now rewrite H.
  - destruct (IH _ E) as (u&v&->&H&I). now exists (D b i::u),v.
Qed.

Lemma before_in {n d x p y q g} :
  run x p y q g -> before (S d) n (ts y) -> before d n (ts x).
Proof.
  revert x p y q g. induction n as [|n IH]; intros x p y q g R B; [exact I|].
  destruct B as (l&[|a]&E&A&B); [lia|].
  destruct (ts_last E) as (u&v&F&L&H).
  destruct (cut_T _ _ _ R F) as
      (i&j&k&z'&s&m&r&b&h&X&Y&G&U&C&V).
  destruct (carry_labels C) as [P [Q _]].
  rewrite Y,ts_app,Q in H. cbn [app] in H.
  assert (ts k=[]) as K.
  { pose proof (proj1 (run_counts V) (fun _=>true)) as Z.
    rewrite H,count_nil in Z. destruct (ts k); [reflexivity|].
    cbn [map] in Z. rewrite count_cons in Z.
    pose proof (count_nn (fun _=>true) (map S l0));lia. }
  rewrite X,!ts_app,P. cbn [ts app]. rewrite K.
  exists (ts i),a. repeat split; try lia.
  apply (IH _ _ _ _ _ U). now rewrite L.
Qed.

Lemma old_app d p q : old d (p++q) <-> old d p /\ old d q.
Proof. apply Forall_app. Qed.

Lemma young_old d l : young d l=0 -> old d l.
Proof.
  induction l as [|a l IH]; [constructor|].
  unfold young in *. rewrite count_cons. intro E.
  pose proof (count_nn (fun a => (a <? d)%nat) l).
  destruct (a <? d)%nat eqn:F; [lia|].
  apply Nat.ltb_ge in F; constructor; [auto|apply IH;lia].
Qed.

Lemma old_in {d x p y q g} : run x p y q g ->
  old (S d) (ts y) -> old d (ts x) /\ g=O.
Proof.
  intros R B. pose proof (old_young B) as E.
  pose proof (proj1 (proj2 (run_tags R)) d).
  assert (0<=young d (ts x)) by apply count_nn.
  split;[apply young_old|];lia.
Qed.

Lemma shield_after w : shield w ->
  forall d p m a s, w=p++m++T a::s ->
   before d d (ts p) -> old d (ts m++[a]) -> avoids d (plain m).
Proof.
  intros H [|d] p m a s E A B.
  - intros i I C. apply bad_depth in C;lia.
  - destruct A as (l&b&F&G&P).
    destruct (ts_last F) as (u&v&->&L&V).
    rewrite <-app_assoc in E. cbn [app] in E.
    rewrite app_assoc in E.
    assert (old (S d) (b::ts (v++m)++[a])) as Q.
    { rewrite ts_app,V. constructor;auto. }
    rewrite <-L in P. specialize (H u b _ _ _ _ E P Q).
    intros i I C. apply (H i I). rewrite plain_app.
    replace (sep::plain v++plain m) with
      ((sep::plain v)++plain m++[]) by now rewrite app_nil_r.
    now apply bad_extend.
Qed.

Lemma avoids_prefix {d p} q : avoids d (p++q) -> avoids d p.
Proof. intros A i I B. apply (A i I). exact (bad_extend _ [] _ _ B). Qed.

Lemma shield_run x y : shield x -> full x y -> shield y.
Proof.
  intros H (core&q&g&g0&->) l b m a s d E B A.
  inversion A as [|? ? V M]; subst.
  rewrite Forall_app in M. destruct M as [M W].
  inversion W as [|? ? Z _];subst. destruct a as [|a]; [lia|].
  destruct b as [|b]; [lia|].
  replace (l++T (S b)::m++T (S a)::s)
    with ((l++T (S b)::m)++T (S a)::s) in E by now rewrite <-app_assoc.
  destruct (focus _ _ _ _ _ E) as [[r [C _]]|[[|c k] [C _]]].
  2: discriminate.
  2: injection C as _ C; exfalso;exact (no_T _ _ _ _ (tail_ts _) C).
  destruct (cut_T _ _ _ g0 C)
    as (j&i&e&z'&t'&p&n&u&v&X&Y&G&R&P&U).
  destruct (cut_T l b m R eq_refl)
    as (i1&i2&i3&z1&z2&p1&p2&u1&u2&J&F&G1&R1&P1&U1).
  destruct (carry_labels P) as [I _].
  destruct (carry_labels P1) as [I1 [I2 _]].
  rewrite F,ts_app,I2 in M. cbn [app] in M.
  destruct (old_in U1 M) as [K ->].
  pose proof (before_in R1 B) as D.
  assert (run (i2++T b::i3) p1 (T (S b)::m) p O) as R2.
  { rewrite F. pose proof (sT _ _ _ _ b P1) as S1.
    pose proof (end_large (run_walk R1)) as E1.
    pose proof (block_first (bT _ _ _ _ _ _ E1 S1) _ _ _ _ U1) as R2.
    now rewrite <-app_assoc in R2. }
  apply (walk_avoids (run_walk R2)).
  apply (avoids_prefix (plain i));rewrite <-plain_app.
  apply (shield_after _ H d i1 _ a e);auto.
  - rewrite X,J,!app_assoc; reflexivity.
  - rewrite !ts_app,I,I1,app_nil_r. cbn [ts app]. constructor;[lia|].
    apply old_app;split;auto. constructor;[lia|constructor].
Qed.

End TagShield52.

Module TagChain52.
Import Tag52 TagRun52 TagCut52 TagShield52 Bad52.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Lemma links_snoc {c a b} : links c -> links (c++[D true a;T b]).
Proof. induction 1; cbn [app];constructor;auto;constructor. Qed.

Lemma links_rev (P:tape->Prop) : P [] ->
  (forall c a b, links c -> P c -> P (c++[D true a;T b])) ->
  forall c, links c -> P c.
Proof.
  intros I J c C. assert (forall l, links l -> P l -> P (l++c)) as A.
  { induction C; intros l L H.
    - now rewrite app_nil_r.
    - specialize (IHC (l++[D true a;T b]) (links_snoc L) (J _ _ _ L H)).
      now rewrite <-app_assoc in IHC. }
  apply (A []); auto;constructor.
Qed.

Lemma thin_mono d e l : (d<=e)%nat -> thin d l -> thin e l.
Proof.
  intros D H u v w E A. apply (H u v w E).
  eapply Forall_impl; [|exact A]. cbn;intros;lia.
Qed.
Lemma thin_nil d : thin d [].
Proof.
  intros u v w E. symmetry in E. apply app_eq_nil in E as [_ E].
  apply app_eq_nil in E as [-> _]. rewrite size_nil;lia.
Qed.
Lemma thin_push d l a : thin d l ->
  (forall p r, l=p++r -> old d r -> (d<=a)%nat -> size r<=14) ->
  thin d (l++[a]).
Proof.
  intros H J u v w E A. destruct w as [|b w].
  - rewrite app_nil_r in E. destruct v as [|c v] using rev_ind.
    + rewrite size_nil; lia.
    + rewrite app_assoc in E. apply app_inj_tail in E as [L ->].
      apply old_app in A as [R B]. inversion B.
      specialize (J _ _ L R ltac:(assumption)).
      rewrite size_app,size_cons,size_nil; lia.
  - destruct w as [|c w] using rev_ind.
    + rewrite !app_assoc in E. apply app_inj_tail in E as [L _].
      apply (H u v []); [now rewrite app_nil_r|auto].
    + change (l++[a]=u++v++(b::w)++[c]) in E.
      rewrite !app_assoc in E. apply app_inj_tail in E as [L _].
      apply (H u v (b::w)); [now rewrite app_assoc|auto].
Qed.

Lemma run_last {x p y q g l c} :
  run x p y q g -> y=l++[c] ->
  exists i j m s u v,
    x=i++j /\ l=m++s /\ g=(u+v)%nat /\
    exists r, run i p m r u /\ block j r (s++[c]) q v.
Proof.
  intros R E. destruct (run_cut R l c [] E)
    as (i&j&k&m&n&a&b&h&w&v&X&L&F&G&r&t'&P&B&Q).
  symmetry in F. apply app_eq_nil in F as [-> ->].
  inversion Q; subst.
  - rewrite app_nil_r,Nat.add_0_r. exists i,j,a,m,h,w. auto.
    repeat split;auto. now exists r.
  - match goal with H : _++_=[] |- _ => apply app_eq_nil in H as [_ ->] end.
    match goal with H : block _ _ [] _ _ |- _ => inversion H end.
Qed.

Lemma shifted_odd {x p a y q u} : shifted x p a y q u -> low q=true.
Proof. destruct 1;auto. destruct q;reflexivity. Qed.

Lemma last_shift {x p l b a q g} :
  run x p ((l++[T b])++[D true a]) q g -> low q=true ->
  exists i j r h v, x=i++j /\ run i p l r h /\ shifted j r b [D true a] q v.
Proof.
  intros R F. destruct (run_last R eq_refl)
    as (j&k&m&n&u&v&J&E&G&r&A&B).
  remember (n++[D true a]) as w eqn:W.
  destruct B as [p' c|p' c d K|k r b' y q v Q Y]; [discriminate|..].
  - symmetry in W; apply app_eq_unit in W as [[_ W]|[_ W]];discriminate.
  - destruct n as [|c n]; [discriminate|]. injection W as <- ->.
    destruct n as [|c n] using rev_ind.
    + apply app_inj_tail in E as [-> E]. injection E as <-.
      do 5 eexists. repeat split; eassumption.
    + change (l++[T b]=m++(T b'::n)++[c]) in E.
      rewrite app_assoc in E. apply app_inj_tail in E as [_ <-].
      exfalso; apply (no_T _ b n [D true a] (shifted_T Y)).
      now rewrite <-app_assoc.
Qed.

Lemma run_odd {x p l b a q g} :
  run x p ((l++[T (S b)])++[D true a]) q g -> low q=true ->
  exists i r h d, run i p l r h /\ low r=true /\ x=i++[D false d;T b].
Proof.
  intros R F. destruct (last_shift R F) as (i&j&r&h&v&X&A&Y).
  inversion Y;subst. cbn [app] in *. match goal with
    C:carry _ _ [_] _ |- _ => inversion C;subst end.
  match goal with
    C:carry _ _ [] _ |- _ => inversion C;subst end.
  do 4 eexists. repeat split;eauto.
Qed.

Fixpoint trail (n:nat) (i:tape) :=
  match n with
  | O => True
  | S m => exists p a b, i=p++[D false a;T b] /\ (7<=b)%nat /\ trail m p
  end.
Lemma trail_before n i : trail n i -> before 7 n (ts i).
Proof.
  revert i. induction n;intros i H; [exact I|].
  destruct H as (p&a&b&->&A&B).
  exists (ts p),b. rewrite ts_app. auto.
Qed.

Lemma trail_window n i : trail (n+7) i ->
  exists p b m, i=p++T b::m /\ before 7 6 (ts p) /\
    (7<=b)%nat /\ old 7 (ts m) /\ plain m=concat (repeat [d0;sep] n).
Proof.
  revert i. induction n as [|n IH]; intros i (l&a&b&->&A&B).
  - exists (l++[D false a]),b,[].
    rewrite <-app_assoc,ts_app. cbn [ts];rewrite app_nil_r.
    repeat split;auto; [now apply trail_before|constructor].
  - destruct (IH _ B) as (p&c&m&->&D1&E&F&G).
    exists p,c,(m++[D false a;T b]). rewrite <-app_assoc. repeat split;auto.
    + rewrite ts_app. apply old_app;split;auto. constructor;auto.
    + rewrite plain_app,G. cbn [repeat]. rewrite repeat_cons,concat_app. reflexivity.
Qed.

Lemma trail_mono n m i : (m<=n)%nat -> trail n i -> trail m i.
Proof.
  revert n i. induction m; intros n i L A; [exact I|].
  destruct n; [lia|]. destruct A as (p&a&b&->&H&J).
  exists p,a,b. repeat split;auto. eapply IHm; [|exact J];lia.
Qed.

Lemma odd_trace {p c} : links c ->
  forall i q g a u v, run i 3%positive ((p++c)++[D true a]) q g ->
    low q=true -> ts c=u++v -> old 8 v -> trail (length v) i.
Proof.
  induction 1 as [|c a b C IH] using links_rev; intros i q g d u v R F E H.
  - symmetry in E. apply app_eq_nil in E as [_ ->]. exact I.
  - destruct v as [|e v] using rev_ind; [exact I|].
    rewrite ts_app in E. cbn [ts] in E. rewrite app_assoc in E.
    apply app_inj_tail in E as [E <-].
    apply old_app in H as [M B]. inversion B as [|? ? L _].
    destruct b as [|b]; [lia|].
    replace (p++c++[D true a;T (S b)]) with
      (((p++c)++[D true a])++[T (S b)]) in R by now rewrite <-!app_assoc.
    destruct (run_odd R F) as (j&r&h&w&P&A&X).
    rewrite length_app. cbn [length]. rewrite Nat.add_1_r.
    exists j,w,b;repeat split;auto;[lia|].
    exact (IH j r h a u v P A E M).
Qed.

Lemma trail_limit x : shield x ->
  forall i a w b s, x=i++D false a::w++T b::s ->
    ts w=[] -> (7<=b)%nat -> ~trail 15 i.
Proof.
  intros B i a w b s E Z L A.
  destruct (trail_window 8 i A) as (p&d&m&->&C&I&M&G).
  replace ((p++T d::m)++D false a::w++T b::s) with
    (p++T d::(m++D false a::w)++T b::s) in E by now rewrite <-!app_assoc.
  refine (no_t0_9 _ (B _ _ _ _ _ _ E C _) _).
  2: {
    exists [],(plain w). rewrite plain_app,G;reflexivity. }
  - rewrite ts_app. cbn [ts]. rewrite Z,app_nil_r.
    constructor;auto. apply old_app. split;auto. constructor; auto.
Qed.

Definition odd_from x l b := exists i q g s,
  run i 3%positive l q g /\ low q=true /\ x=i++s /\
  (b=O \/ exists a w d r, s=D false a::w++T d::r /\ ts w=[] /\ b=S d).

Lemma from_shift {x l j s i q g b d y m u} :
  x=i++j++s -> run i 3%positive l q g ->
  shifted j q b (D true d::y) m u -> odd_from x l b.
Proof.
  intros X R B. exists i,q,g,(j++s).
  remember (D true d::y) as e eqn:E.
  destruct B as [w q z' m t' C|w q z' m t' a C A];
    destruct C;try discriminate;injection E as L _ _;repeat split;auto.
  right. exists a,x0,t',s.
  destruct (carry_labels C) as [P _]. rewrite <-app_assoc. auto.
Qed.

Lemma odd_back x i s q g l b a :
  x=i++s -> run i 3%positive ((l++[T b])++[D true a]) q g ->
  low q=true -> odd_from x l b.
Proof.
  intros X R F. destruct (last_shift R F) as (j&k&r&h&v&J&A&Y).
  rewrite X,J,<-app_assoc. eapply from_shift;[reflexivity|exact A|exact Y].
Qed.

Lemma odd_thin x : shield x ->
  forall p c, links c -> forall a b,
    odd_from x ((p++c)++[D true a]) b -> thin 8 (ts c++[b]).
Proof.
  intros H p c C. induction C as [|c f e C IH] using links_rev;
    intros a b (i&q&g&s&R&F&X&B).
  - apply thin_push; [apply thin_nil|]. intros u v E.
    symmetry in E. apply app_eq_nil in E as [_ ->]. rewrite size_nil;intros;lia.
  - apply thin_push.
    + rewrite ts_app.
      apply (IH f e), (odd_back _ i s q g _ _ a X); auto.
      now rewrite <-!app_assoc in *.
    + intros u v E V L. destruct B as [G|(d&w&k&r&->&Z&B)]; [lia|].
      pose proof (odd_trace (links_snoc C) _ _ _ _ _ _ R F E V) as T1.
      pose proof (trail_limit _ H _ _ _ _ _ X Z ltac:(lia)).
      unfold size. destruct (Nat.lt_ge_cases (length v) 15); [lia|].
      exfalso. apply H0. eapply trail_mono;eassumption.
Qed.

End TagChain52.

(* Going left from a short step. Crossing to a shifted chain requires
   a fresh T; if no gain occurred, the represented chain is copied. *)

Module TagShort52.
Import Tag52 TagRun52 TagCut52 TagShield52 TagChain52.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Lemma even_last {i l m g} :
  run i 3%positive l m g -> low m=false ->
  ((0<g)%nat /\ exists p, l=p++[T O]) \/
  exists j p d n, i=j++[D true d] /\
    l=p++[D (negb (low n)) (S d)] /\ run j 3%positive p (xI n) g.
Proof.
  intros R E. inversion R;subst; [discriminate|].
  match goal with B : block _ _ _ _ _ |- _ =>
    destruct B as [n d|n a1 b1 P1|x1 q1 a1 y1 r1 u1 P1 B1] end.
  - right. rewrite Nat.add_0_r. do 4 eexists;repeat split;eauto.
  - left;split;[lia|eauto].
  - rewrite (shifted_odd B1) in E;discriminate.
Qed.

Lemma odd_T {x i s l b m g} : x=i++s ->
  run i 3%positive (l++[T b]) (xI m) g -> low m=false ->
  (b=O /\ (0<g)%nat /\ odd_from x l b) \/
  exists j d, b=S d /\ i=j++[T d] /\ run j 3%positive l m g.
Proof.
  intros X R L. destruct (run_last R eq_refl)
    as (j&k&p&n&u&v&J&E&G&r&A&B).
  destruct (block_T B) as [-> _].
  rewrite app_nil_r in E. subst p.
  inversion B;subst.
  match goal with Y: shifted _ _ _ _ _ _ |- _ => inversion Y;subst end.
  - match goal with C: carry _ _ [] _ |- _ => inversion C;subst end.
    right. rewrite Nat.add_0_r. do 2 eexists;repeat split;eauto.
  - match goal with C: carry _ _ [] _ |- _ => inversion C;subst end.
    left;split;[reflexivity|]. split;[lia|].
    match goal with A: run ?j _ _ ?q ?u |- _ =>
      exists j,q,u;rewrite <-app_assoc end.
    eexists. split;[eassumption|]. split; [|split;[reflexivity|auto]].
    destruct q as [q|q|];auto. inversion H;subst;destruct q;discriminate.
Qed.

Lemma no_gain_head {i l m} : run i 3%positive l (xI m) O -> headed i.
Proof.
  intro R; inversion R;subst; [left;reflexivity|].
  match goal with B:block _ _ _ _ _ |- _ => inversion B;subst end.
  match goal with Y:shifted _ _ _ _ _ _ |- _ => inversion Y;subst end.
  all: try lia. right. rewrite app_assoc. eauto.
Qed.

Lemma headed_extra {i l m} : run i 3%positive l (xI m) O -> low m=false ->
  headed l -> exists j a b, i=j++[D true a;T b] /\ headed j.
Proof.
  intros R F [->|(v&b&->)].
  - inversion R; subst; [discriminate|].
    match goal with E : _++_=[] |- _ => apply app_eq_nil in E as [_ ->] end.
    match goal with B: block _ _ [] _ _ |- _ => inversion B end.
  - destruct (@odd_T (i++[]) _ [] _ _ _ _ eq_refl R F)
      as [[_ [G _]]|(j&d&->&->&A)];[lia|].
    destruct (even_last A F) as [[G _]|(k&p&a&n&->&_&U)]; [lia|].
    exists k,a,d. rewrite <-app_assoc. split;auto.
    exact (no_gain_head U).
Qed.

Lemma thin_map d l : thin d l -> thin (S d) (map S l).
Proof.
  intros A u v w E V.
  apply map_eq_app in E as (p&s&->&<-&B).
  apply map_eq_app in B as (q&r&->&<-&<-).
  unfold old in V. rewrite Forall_map in V.
  unfold size;rewrite length_map. apply (A p q r eq_refl).
  eapply Forall_impl;[|exact V]. cbn;intros;lia.
Qed.

Lemma thin_merge d l r : thin (S d) (l++[O]) -> thin (S d) r ->
  thin (S d) (l++O::r).
Proof.
  intros A B u v w E H.
  destruct (focus _ _ _ _ _ (eq_sym E)) as [[s [U R]]|[p [V L]]].
  - apply (B s v w);auto.
  - destruct (focus _ _ _ _ _ V) as [[s [K R]]|[q [J V1]]].
    + rewrite K,old_app in H. destruct H as [_ H]. inversion H;lia.
    + rewrite L,V1,!app_assoc in A.
      apply (A u v (q++[O])); [now rewrite !app_assoc|auto].
Qed.

Definition gap l := l=[] \/ exists u, l=u++[O] /\ thin 8 l.

Lemma pull_short {x p c} : shield x -> links c ->
  forall i s m g, x=i++s ->
    run i 3%positive (p++c) (xI m) g -> low m=false ->
    exists j d l, i=j++d /\ links d /\ ts c=l++map S (ts d) /\ gap l /\
      (g=O -> l=[] /\ exists n, run j 3%positive p (xI n) O /\ low n=false).
Proof.
  intros A C. induction C as [|c v b C IH] using links_rev;
    intros i s m g X R F.
  - exists i,[],[]. rewrite !app_nil_r in *. split;[reflexivity|].
    split;[constructor|]. split;[reflexivity|]. split;[left;reflexivity|].
    intros ->;eauto.
  - replace (p++c++[D true v;T b]) with (((p++c)++[D true v])++[T b])
      in R by now rewrite <-!app_assoc.
    destruct (odd_T X R F) as [[-> [G B]]|(k&e&->&I&E)].
    + exists i,[],(ts c++[O]). rewrite !app_nil_r,ts_app. cbn [ts map].
      split;[reflexivity|]. split;[constructor|]. split;[reflexivity|].
      split;[right;exists (ts c);split;auto;exact (odd_thin x A _ _ C v O B)|lia].
    + destruct (even_last E F) as [[_ [l U]]|(h&r&a&n&K&V&W)].
      * apply app_inj_tail in U as [_ U]; discriminate.
      * apply app_inj_tail in V as [<- V]. injection V as B Z.
        symmetry in B;apply negb_true_iff in B. rewrite I,K,<-!app_assoc in X.
        destruct (IH h _ _ _ X W B) as (j&d&l&J&D1&D2&L&M).
        exists j,(d++[D true a;T e]),l. rewrite I,K,J,<-!app_assoc.
        split;[reflexivity|]. split;[now apply links_snoc|].
        rewrite !ts_app,D2,map_app,<-app_assoc; auto.
Qed.

Lemma short_thin {x p c i s m g a} :
  shield x -> sparse x -> links c -> x=i++D true a::s ->
  run i 3%positive (p++c) (xI m) g -> low m=false ->
  thin (S a+8)%nat (ts c).
Proof.
  intros H B C X R F.
  destruct (pull_short H C _ _ _ _ X R F) as (j&d&l&->&A&E&G&_).
  rewrite <-app_assoc in X. specialize (B _ _ _ _ X A).
  rewrite E. destruct G as [->|(u&->&L)].
  - apply thin_map;auto.
  - rewrite <-app_assoc. apply thin_merge;[|now apply thin_map].
    apply (thin_mono 8 (S a + 8)%nat);[lia|exact L].
Qed.

End TagShort52.

Module TagCensus52.
Import Tag52 TagRun52 TagCut52 TagShield52 TagChain52 TagShort52.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Lemma proper_ht w p c s :
  proper 0 (plain w) -> w=p++c::s -> -1<=ht p.
Proof.
  intros H ->. rewrite plain_app in H. unfold ht; apply (H _ _ _ eq_refl).
Qed.
Lemma ht_end w : proper 0 (plain w) -> -2<=ht w.
Proof.
  destruct w as [|c p] using rev_ind; intro H; [rewrite ht_nil;lia|].
  pose proof (proper_ht _ p c [] H eq_refl).
  rewrite ht_app;destruct c;rewrite ?ht_D,?ht_T,ht_nil;lia.
Qed.
Lemma prefix_ht {w p s} : proper 0 (plain w) -> w=p++s -> -2<=ht p.
Proof.
  intros H E. destruct s.
  - rewrite app_nil_r in E;subst;now apply ht_end.
  - pose proof (proper_ht _ _ _ _ H E);lia.
Qed.
Lemma ht_digits w : ts w=[] -> ht w= -size (ds w).
Proof.
  induction w as [|[a|v a] w IH];intro E; [reflexivity|discriminate|].
  rewrite ht_D,IH by exact E. cbn [ds];rewrite size_cons;lia.
Qed.

Lemma legal_birth {x i l s q g} :
  proper 0 (plain x) -> x=i++s -> run i 3%positive l q g ->
  -1<=ht l -> legalT (ht l) O (ts l).
Proof.
  intros P X R F. unfold legalT. rewrite young_zero.
  pose proof (proj1 (run_tags R)).
  pose proof (run_height R).
  pose proof (prefix_ht P X). lia.
Qed.

Lemma legal_T {x y} : proper 0 (plain x) -> proper 0 (plain y) ->
  census x -> full x y ->
  forall l a r, y=l++T a::r -> legalT (ht l) a (ts l).
Proof.
  intros P Q [H _] (core&q&g&R&->) l a r E.
  pose proof (proper_ht _ _ _ _ Q E) as L.
  destruct (focus _ _ _ _ _ E) as [[v [U _]]|[[|c m] [U V]]].
  - destruct (run_cut R _ _ _ U) as
      (i&j&k&m&n&p&b&u&h&w&X&D1&V&G&s&t'&A&B&W).
    destruct (block_T B) as [-> [->|(z'&d&e&J&->&C&F&K)]].
    + rewrite app_nil_r in D1;subst p. exact (legal_birth P X A L).
    + rewrite app_nil_r in D1;subst p. destruct (carry_labels C) as [I _].
      rewrite J in X.
      specialize (H (i++z') d k ltac:(rewrite X,<-!app_assoc;reflexivity)).
      rewrite ht_app,ts_app,I,app_nil_r,(ht_digits _ I) in H.
      destruct (run_tags A) as [_ [Y [Z _]]].
      pose proof (run_height A). pose proof (size_nn (ds z')).
      unfold legalT in *. rewrite Y,Z;lia.
  - injection U as <- _. rewrite app_nil_r in V. subst l.
    apply (@legal_birth x x _ [] q g);auto. now rewrite app_nil_r.
  - injection U as _ U;exfalso; exact (no_T _ _ _ _ (tail_ts q) U).
Qed.

Definition start_odd x l v :=
  v=true -> forall p b, l=p++[T b] -> odd_from x p b.

Definition raised x l (a:nat) :=
  a=O \/ exists i d v s, x=i++D v d::s /\ a=S d /\ ht i<ht l.

Definition traced x l v a r :=
  legalD (ht l) a (ts l) (ds r) /\
  ( (raised x l a /\ start_odd x l v) \/
    exists i m g d s, x=i++D true d::s /\ run i 3%positive l (xI m) g /\
       v=negb (low m) /\ a=S d ).

Lemma carry_same {x p y q} a : carry x p y q ->
  same (S a) (ds y)=same a (ds x).
Proof.
  intro C;destruct (carry_labels C) as [_ [_ [-> _]]].
  unfold same;rewrite raise_count;reflexivity.
Qed.
Lemma same_app a l r : same a (l++r)=same a l+same a r.
Proof. apply count_app. Qed.
Lemma young_app a l r : young a (l++r)=young a l+young a r.
Proof. apply count_app. Qed.

Lemma move_trace x i j k l g q b m v a n p u r e h :
  census x -> x=i++j++k -> run i 3%positive l q g ->
  shifted j q b (m++D v a::n) p u -> run k p r e h ->
  traced x (l++T b::m) v a (n++r).
Proof.
  intros [_ A] X R Y Z.
  assert (start_odd x (l++T b::m) v) as SO.
  { intros -> p' c E. destruct m as [|d m] using rev_ind.
    - apply app_inj_tail in E as [<- F]. injection F as <-.
      exact (from_shift X R Y).
    - change (l++(T b::m)++[d]=p'++[T c]) in E.
      rewrite app_assoc in E. apply app_inj_tail in E as [_ ->].
      exfalso;apply (no_T _ c m (D true a::n) (shifted_T Y)).
      now rewrite <-app_assoc. }
  assert (exists w f t', j=w++f /\ carry w q (m++D v a::n) t') as U.
  { remember (m++D v a::n) as out eqn:E. destruct Y;subst;
      do 3 eexists; split; [reflexivity|eassumption|reflexivity|eassumption]. }
  destruct U as (w&f&t'&->&C).
  destruct (carry_cut C eq_refl)
    as (j1&j2&n'&d&->&->&P&V&Q).
  replace (i++((j1++D false d::j2)++f)++k) with
    ((i++j1)++D false d::j2++f++k) in X by now rewrite <-!app_assoc.
  specialize (A _ _ _ _ X). destruct (carry_labels P) as [T1 [T2 [_ HP]]].
  pose proof (run_height R) as Ht.
  assert (ht (l++T b::m)=ht (i++j1)+1+3*Z.of_nat g) as Hr
    by (rewrite !ht_app,ht_T;lia).
  split.
  - unfold legalD in *. rewrite ts_app,T1,app_nil_r,!ds_app,!same_app in A.
    rewrite Hr,ts_app,ds_app,same_app,(carry_same d Q).
    cbn [ts];rewrite T2,young_app,(proj1 (proj2 (run_tags R))).
    pose proof (proj2 (proj2 (proj2 (run_tags Z))) d).
    assert (0<=same d (ds f)) by apply count_nn.
    pose proof (count_bound (fun v => (v <? S d)%nat) [b]).
    rewrite size_cons,size_nil in H1. unfold young in *;lia.
  - left;split;auto. right;do 4 eexists;split;[exact X|]. split;auto;lia.
Qed.

Lemma core_trace {x core q u l v a r} : census x ->
  run x 3%positive core q u -> core=l++D v a::r -> traced x l v a r.
Proof.
  intros A R E.
  destruct (run_cut R _ _ _ E) as
    (i&j&k&m&n&p&b&g&h&w&X&L&F&G&s&t'&P&B&W).
  remember (m++D v a::n) as y eqn:Y.
  destruct B as [r' d|r' d d' G1|j s c y t' h J B].
  - destruct m; [|injection Y as _ Y;destruct m;discriminate].
    injection Y as <- <- <-. rewrite app_nil_r in L; subst l.
    cbn [app] in *. subst r. split.
    + specialize (proj2 A i true d k X);intro Z.
      destruct (run_tags P) as [_ [U _]].
      pose proof (proj2 (proj2 (proj2 (run_tags W))) d).
      pose proof (run_height P).
      unfold legalD in *. rewrite U;lia.
    + right. exists i,r',g,d,k;auto.
  - destruct m; [discriminate|]. injection Y as _ Y;destruct m;discriminate.
  - destruct m as [|d m]; [discriminate|].
    injection Y as <- ->. subst l r.
    eapply move_trace; eassumption.
Qed.

Lemma tail_same a q : same (S a) (ds (tail q))=0.
Proof. induction q; auto. Qed.
Lemma core_old {x core q u l v a r} :
  run x 3%positive core q u -> core=l++D v a::r -> a<>O.
Proof.
  intros R E ->. pose proof (proj2 (run_counts R) (Nat.eqb O)) as H.
  rewrite raise_count,E,ds_app,count_app in H. cbn [ds] in H.
  rewrite count_cons in H.
  change (same O (ds l)+(1+same O (ds r))<=young O (ds x)) in H.
  rewrite young_zero in H.
  assert (0<=same O (ds l)) by apply count_nn.
  assert (0<=same O (ds r)) by apply count_nn. lia.
Qed.

Lemma tail_low {q a r} : tail q=D true a::r -> low q=true.
Proof. destruct q;auto;discriminate. Qed.

Lemma full_trace {x y} : census x -> full x y -> proper 0 (plain y) ->
  forall l v a r, y=l++D v a::r -> traced x l v a r.
Proof.
  intros A (core&q&g&R&->) Q l v a r E.
  destruct (focus _ _ _ _ _ E) as [[u [U ->]]|[[|c m] [U V]]].
  - pose proof (core_old R U) as H.
    destruct (core_trace A R U) as [B C].
    split;auto. destruct a;[contradiction|]. unfold legalD.
    rewrite ds_app,same_app. cbn [ds]. rewrite tail_same,Z.add_0_r. exact B.
  - discriminate.
  - injection U as <- U.
    pose proof (tail_tags q) as H. rewrite U,Forall_app in H.
    destruct H as [_ H]. inversion H as [|? ? W _].
    assert (a=O) by (destruct W;congruence);subst a.
    pose proof (tail_ts q) as J. rewrite U,ts_app in J.
    apply app_eq_nil in J as [M N]. cbn [ts] in N.
    split.
    + pose proof (ht_end _ Q) as EndH. rewrite E,ht_app,ht_D,(ht_digits _ N) in EndH.
      unfold legalD. rewrite young_zero. pose proof (count_bound (Nat.eqb O) (ds r)).
      unfold same;lia.
    + left; split; [left;auto|].
      intros -> p b K. rewrite V in K.
      destruct m as [|d m] using rev_ind.
      * apply app_inj_tail in K as [<- B]. injection B as <-.
        exists x,q,g,[]. rewrite app_nil_r. pose proof (tail_low U). auto.
      * change (core++(T O::m)++[d]=p++[T b]) in K.
        rewrite app_assoc in K. apply app_inj_tail in K as [_ ->].
        exfalso. exact (no_T _ b m [] M eq_refl).
Qed.

Lemma census_step {x y} : proper 0 (plain x) -> proper 0 (plain y) ->
  census x -> full x y -> census y.
Proof.
  intros P Q A U. split.
  - exact (legal_T P Q A U).
  - intros p v a s E; exact (proj1 (full_trace A U Q _ _ _ _ E)).
Qed.

Lemma sparse_step {x y} : proper 0 (plain y) -> census x ->
  shield x -> sparse x -> full x y -> sparse y.
Proof.
  intros Q A H B U p c a s E C.
  rewrite app_assoc in E.
  destruct (full_trace A U Q _ _ _ _ E)
    as [_ [[_ SO]|(i&m&g&d&r&X&R&V&->)]].
  - clear E. induction C as [|c e b C IH] using links_rev; [apply thin_nil|].
    rewrite ts_app. cbn [ts]. apply (thin_mono 8); [lia|].
    apply (odd_thin x H p _ C e b), SO; auto.
    now rewrite <-!app_assoc.
  - symmetry in V;apply negb_true_iff in V.
    exact (short_thin H B C X R V).
Qed.

End TagCensus52.

Module TagRank52.
Import Tag52 TagRun52 TagCut52 TagShield52 TagChain52 TagShort52 TagCensus52.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma raise_ok {x l a} k :
  proper 0 (plain x) -> young_digits x -> raised x l a ->
  -1<=ht l -> k<=L (ht l) -> Z.of_nat a+k<cap (ht l).
Proof.
  intros P A B H K. pose proof (cap_step _ H).
  destruct B as [->|(i&d&v&s&E&->&U)].
  - pose proof (cap_pos (ht l-1) ltac:(lia));lia.
  - pose proof (proper_ht _ _ _ _ P E) as I.
    specialize (A _ _ _ _ E).
    pose proof (cap_mono _ (ht l-1) I ltac:(lia));lia.
Qed.

Lemma L_pos h : -1<=h -> 0<L h.
Proof.
  intros H. unfold L. destruct (h<?0) eqn:E;[lia|].
  apply Z.ltb_ge in E;lia.
Qed.

Lemma digits_step {x y} : proper 0 (plain x) -> proper 0 (plain y) ->
  census x -> young_digits x -> rank_ok x -> full x y -> young_digits y.
Proof.
  intros P Q C A B U p v a r E.
  pose proof (proper_ht _ _ _ _ Q E) as H.
  assert (raised x p a -> Z.of_nat a<cap (ht p)) as G.
  { intro V. pose proof (L_pos _ H).
    pose proof (raise_ok 0 P A V H ltac:(lia));lia. }
  destruct (full_trace C U Q _ _ _ _ E)
    as [_ [[V _]|(i&m&g&d&s&X&R&V&->)]];[auto|].
  pose proof (run_height R) as F.
  destruct g.
  - pose proof (no_gain_head R) as I.
    specialize (B i [] d s X links_nil I).
    cbn [ts] in B. rewrite size_nil in B.
    replace (ht p) with (ht i) by lia. lia.
  - apply G. right. exists i,d,true,s;repeat split;auto;lia.
Qed.

Lemma equal_rank {x i s p c m d} :
  shield x -> rank_ok x -> x=i++D true d::s ->
  links c -> headed p -> run i 3%positive (p++c) (xI m) O -> low m=false ->
  Z.of_nat (S d)+size (ts c)+1 < cap (ht p).
Proof.
  intros H B X C F R V.
  destruct (pull_short H C _ _ _ _ X R V)
    as (j&k&l&I&K&E&_&G).
  destruct (G eq_refl) as [-> [n [A N]]].
  destruct (headed_extra A N F) as (u&a&b&J&D1).
  rewrite I,J,<-!app_assoc in X.
  specialize (B u (D true a::T b::k) d s X (links_cons _ _ _ K) D1).
  pose proof (run_height A) as L.
  rewrite J,ht_app,ht_D,ht_T,ht_nil in L.
  replace (ht p) with (ht u) by lia.
  rewrite E. cbn [app ts] in *. rewrite size_cons in B.
  unfold size in *. rewrite length_map;lia.
Qed.

Lemma rank_step {x y} : proper 0 (plain x) -> proper 0 (plain y) ->
  census x -> shield x -> young_digits x -> rank_ok x -> full x y ->
  census y -> sparse y -> rank_ok y.
Proof.
  intros P Q C H A B U C' S' p c a s E K D1.
  pose proof (chain_size _ C' S' _ _ _ _ E K) as L.
  rewrite app_assoc in E.
  pose proof (proper_ht _ _ _ _ Q E) as F.
  assert (raised x (p++c) a -> Z.of_nat a+size (ts c)+1 < cap (ht p)) as G.
  { intro V.
    rewrite ht_app,(links_ht _ K),Z.add_0_r in F.
    assert (ht (p++c)=ht p) as I by now rewrite ht_app,(links_ht _ K),Z.add_0_r.
    pose proof (raise_ok (size (ts c)+1) P A V ltac:(lia)
      ltac:(now rewrite I)) as R. rewrite I in R;lia. }
  destruct (full_trace C U Q _ _ _ _ E)
    as [_ [[V _]|(i&m&g&d&r&X&R&V&->)]];[auto|].
  destruct g.
  - symmetry in V;apply negb_true_iff in V.
    exact (equal_rank H B X K D1 R V).
  - pose proof (run_height R).
    apply G. right. exists i,d,true,r;repeat split;auto;lia.
Qed.

Definition certified w :=
  census w /\ shield w /\ sparse w /\ young_digits w /\ rank_ok w.

Lemma certified_step {x y} : proper 0 (plain x) -> proper 0 (plain y) ->
  certified x -> full x y -> certified y.
Proof.
  intros P Q (C&H&S1&A&B) U.
  pose proof (census_step P Q C U) as C'.
  pose proof (sparse_step Q C H S1 U) as S'.
  split; [auto|]. split; [now apply (shield_run x)|].
  split; [auto|]. split.
  - exact (digits_step P Q C A B U).
  - exact (rank_step P Q C H A B U C' S').
Qed.
End TagRank52.

(* Public interface: both estimates use untagged words, and need only
   the history and its final proper-prefix condition. *)

Module TagHistory52.
Import Tag52 TagBounds52 TagRun52 TagCut52 TagShield52 TagChain52 TagShort52 TagCensus52 TagRank52.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma plant_plain x : plain (map birth x)=x.
Proof. unfold plain;rewrite map_map;induction x as [|[| |] x IH];cbn;congruence. Qed.
Lemma plant_zero x :
   Forall (eq O) (ts (map birth x)) /\ Forall (eq O) (ds (map birth x)).
Proof.
  induction x as [|[| |] x [A B]];split;cbn [map birth ts ds];auto.
Qed.

Ltac slots p H :=
  destruct p as [|u p]; cbn [app] in H;
    [inversion H;subst|first [discriminate H|injection H as <- H;slots p H]].
Lemma seed_trimmed x : seed x -> trimmed x.
Proof. destruct 1;intros p H;slots p H. Qed.

Lemma seed_census x : seed x -> census (map birth x).
Proof.
  destruct 1;split;[intros p a r H|intros p v a r H|intros p a r H|intros p v a r H|
                    intros p a r H|intros p v a r H|intros p a r H|intros p v a r H];
    cbn [map birth] in H;slots p H;vm_compute;repeat split;congruence.
Qed.

Lemma fresh_digit {w p v a s} :
   Forall (eq O) (ds w) -> w=p++D v a::s -> a=O.
Proof.
  intros H ->. rewrite ds_app,Forall_app in H. destruct H as [_ H].
  inversion H;auto.
Qed.

Lemma fresh_cert w :
  Forall (eq O) (ts w) -> Forall (eq O) (ds w) ->
  proper 0 (plain w) -> census w -> certified w.
Proof.
  intros T0 D0 P C.
  assert (shield w) as I.
  { intros p b m a s d E G A.
    rewrite E,ts_app,Forall_app in T0. destruct T0 as [_ T0].
    inversion T0;inversion A;lia. }
  assert (sparse w) as J.
  { intros p c a s E K u v r F V.
    rewrite E,!ts_app,F,!Forall_app in T0.
    destruct T0 as [_ [[_ [T0 _]] _]].
    destruct v;[rewrite size_nil;lia|].
    inversion T0;inversion V;lia. }
  split;[auto|]. split;[auto|]. split;[auto|]. split.
  - intros p v a s E. rewrite (fresh_digit D0 E).
    pose proof (proper_ht _ _ _ _ P E) as H.
    pose proof (cap_step _ H). pose proof (L_pos _ H).
    pose proof (cap_pos (ht p-1) ltac:(lia));lia.
  - intros p c a s E K U. pose proof (chain_size _ C J _ _ _ _ E K) as Bound.
    rewrite app_assoc in E. rewrite (fresh_digit D0 E).
    pose proof (proper_ht _ _ _ _ P E) as H.
    rewrite ht_app,(links_ht _ K),Z.add_0_r in H.
    pose proof (cap_step _ H). pose proof (cap_pos (ht p-1) ltac:(lia));lia.
Qed.

Lemma history_certified {x n w} : seed x -> history x n w -> proper 0 w ->
  trimmed w /\ exists y, w=plain y /\ certified y.
Proof.
  intros A H. induction H;intro Q.
  - split;[now apply seed_trimmed|].
    exists (map birth x). split;[now rewrite plant_plain|].
    destruct (plant_zero x). apply fresh_cert;auto;
      [now rewrite plant_plain|now apply seed_census].
  - destruct (IHhistory H0) as [T1 [i [-> C]]].
    destruct (born T1 H1) as [V [j [R ->]]].
    split;auto. exists j;split;auto. exact (certified_step H0 Q C R).
Qed.

Theorem history_bounded {x n w} :
  seed x -> history x n w -> proper 0 w -> bounded w.
Proof.
  intros A H Q.
  destruct (history_certified A H Q) as [_ [y [-> [C [_ [B [D1 _]]]]]]].
  exact (static_bounds _ C B D1).
Qed.

End TagHistory52.

(* The chain-head weight and its two clean-prefix bounds. *)

Module TagSum52.
Import Tag52 TagBounds52 TagHistory52.
Local Open Scope list_scope.
Inductive prior := Free | Zeroed | One | Join.
Definition afterT f := match f with One => Join | _ => Free end.
Definition digit f := match f with One | Zeroed => true | _ => false end.
Definition head_cost f : Q := match f with Join => 0 | _ => 1 end.

Fixpoint starts f x : Q :=
  match x with
  | [] => 0
  | sep::w => (1#2)*starts (afterT f) w
  | d0::w => 2*starts Zeroed w
  | d1::w => head_cost f+2*starts One w
  end.
Definition heads x := starts Free x.

Fixpoint clean_from f x : Prop :=
  match x with
  | [] => True
  | sep::w => clean_from (afterT f) w
  | d0::w => clean_from Zeroed w
  | d1::w => digit f=false /\ clean_from One w
  end.
Definition clean x := clean_from Free x.

(* One letter at a time, these are the only four remaining budgets.
   In particular the proof also works if a clean prefix ends inside a block. *)
Definition purse f : Q :=
  match f with Free => 2 | One => 1#2 | _ => 1 end.

Lemma input_charge {x f} : clean_from f x ->
  starts f x+(1#2)*scale x <= purse f+(3#2)*zeros x.
Proof.
  revert f. induction x as [|[| |] w IH];intros f C.
  - destruct f;cbn [purse starts zeros scale];lra.
  - specialize (IH _ C). destruct f;cbn [purse starts zeros scale afterT] in *;lra.
  - specialize (IH _ C). destruct f;cbn [purse starts zeros scale] in *;lra.
  - destruct C as [E C]. specialize (IH _ C).
    destruct f;try discriminate;cbn [purse starts zeros scale head_cost] in *;lra.
Qed.

Lemma input_heads {l t} : leads l t -> clean t ->
  heads t+(1#2)*scale t <=2*tiny l + (3#2)*zeros t.
Proof.
  intros [x ->]. unfold clean,heads,tiny.
  induction l;cbn [repeat app scale starts afterT zeros clean_from].
  - intro C;pose proof (input_charge C);cbn [purse] in *;lra.
  - intro C;specialize (IHl C);lra.
Qed.

Lemma heads_clean l x :
  clean (repeat sep l++x) ->
  heads (repeat sep l++x) <= 2*scale (repeat sep l)+(3#2)*zeros (repeat sep l++x).
Proof.
  intro C. pose proof (input_heads (ex_intro _ x eq_refl : leads l _) C).
  pose proof (proj1 (signs (repeat sep l++x))). unfold tiny in *;lra.
Qed.
Lemma scale_seps l : scale (repeat sep l)==2^(-Z.of_nat l).
Proof.
  induction l;[reflexivity|]. cbn [repeat scale].
  replace (-Z.of_nat (S l))%Z with ((-Z.of_nat l)+ -1)%Z by lia.
  rewrite pow_back, IHl; reflexivity.
Qed.

(* Before a short step that begins a chain, an odd half-counter
   prevents emitting 1; otherwise the previous output was a digit. *)
Definition ready f g p j :=
  j=true \/
  ((low p=false -> f=One) /\
   (forall r, p=xI r -> f=Free -> digit g=false -> low r=true)).

Definition omega p j g :=
  if j:bool then (if low p && negb (digit g) then 2 else 1)
  else if low p then 1 else (1#2).
(* Without a continuation, count only output zeros. With a continuation
   pay the same heads, reserving enough to finish the suffix. *)
Lemma prefix_credit {t p j a q k u} :
  walk t p j a q k u -> u=O ->
  forall (paid:bool) d f g,
   (forall h, clean_from h d ->
       (if paid then scale d else 0) - zeros d <= (if paid then omega q k h else 0)) ->
   ready f g p j -> clean_from f t -> clean_from g (a++d) ->
   factor j*starts f t + (if paid then scale (a++d) else 0) - zeros (a++d)
      <= (if paid then omega p j g else 0).
Proof.
  induction 1; intros G paid d f g W R A C;try discriminate;
     cbn [app clean_from] in A,C.
  - specialize (W g C). cbn [starts app];lra.
  - assert (ready (afterT f) (afterT g) (xI p) false) as I.
    { right;split;[discriminate|].
      intros n E F _. injection E as <-. destruct (low p) eqn:B;auto.
      destruct R as [D|[D _]];[discriminate|]. rewrite (D B) in F;discriminate. }
    specialize (IHwalk G paid d _ _ W I A C).
    unfold omega in *;destruct (low p);destruct paid;cbn [app low starts scale zeros] in *;lra.
  - destruct A as [A B].
    destruct (low p) eqn:V;cbn [negb bit clean_from] in C.
    + specialize (IHwalk G paid d One Zeroed W
        ltac:(right;split;[auto|discriminate]) B C).
      destruct f;destruct paid;cbn [app starts head_cost bit negb low zeros scale factor omega] in *;lra.
    + destruct C as [C D1].
      specialize (IHwalk G paid d One One W ltac:(right;split;[auto|discriminate]) B D1).
      destruct f;try discriminate.
      * destruct R as [E|[_ E]];[discriminate|].
        rewrite (E p eq_refl eq_refl C) in V;discriminate.
      * destruct paid;cbn [app starts head_cost bit negb low zeros scale factor omega] in *;lra.
  - specialize (IHwalk G paid d Zeroed (afterT g) W (or_introl eq_refl) A C).
    unfold omega in *;destruct (low p),g;
      destruct paid;cbn [afterT digit negb andb app scale zeros starts factor] in *;lra.
  - destruct (low p) eqn:V;cbn [bit clean_from] in C.
    + destruct C as [D C].
      specialize (IHwalk G paid d (afterT f) One W
        ltac:(right;split;[discriminate|intros;discriminate]) A C).
      unfold omega in *;rewrite V,D;
        destruct paid;cbn [low digit negb andb app scale zeros starts factor bit] in *;lra.
    + specialize (IHwalk G paid d (afterT f) Zeroed W
        ltac:(right;split;[discriminate|intros;discriminate]) A C).
      unfold omega in *;rewrite V;
        destruct paid;cbn [low digit negb andb app scale zeros starts factor bit] in *;lra.
  - destruct (low p) eqn:V;cbn [bit clean_from] in C.
    + destruct C as [D C].
      specialize (IHwalk G paid d Zeroed One W (or_introl eq_refl) A C).
      unfold omega in *;rewrite V,D;destruct (low (Pos.div2 p));
        destruct paid;cbn [digit negb andb app scale zeros starts factor bit] in *;lra.
    + specialize (IHwalk G paid d Zeroed Zeroed W (or_introl eq_refl) A C).
      unfold omega in *;rewrite V;destruct (low (Pos.div2 p));
        destruct paid;cbn [digit negb andb app scale zeros starts factor bit] in *;lra.
Qed.

Lemma heads_double_clean {x y q k} :
  walk x 3%positive false y q k O -> clean x -> clean y -> heads x<=zeros y.
Proof.
  intros H A B. assert (ready Free Free 3%positive false) as R.
  { right;split;[discriminate|intros r E;inversion E;auto]. }
  pose proof (prefix_credit H eq_refl false [] _ _ ltac:(intros;cbn;lra) R A) as D.
  rewrite app_nil_r in D;specialize (D B).
  cbn [factor] in *. unfold heads;lra.
Qed.
End TagSum52.

Module Opening.

(* Split just the four concrete words at their last T. The result is
   checked by conversion, so no correctness theorem for a parser is needed. *)
Fixpoint split_at x : list letter * positive :=
  match x with
  | [] | [d1] => ([],xH)
  | c::w =>
    let '(a,b) := split_at w in
    match a,c with
    | [],d0 => ([],xO b)
    | [],d1 => ([],xI b)
    | _,_ => (c::a,b)
    end
  end.
Definition opening x :=
  match iterate 36 x with Some w => w | None => [] end.

Theorem initial x : seed x ->
  exists u b, history x 36 (u++bits b) /\ safe u b /\
    height (u++bits b)=(-2)%Z /\ score u b<1#32768.
Proof.
  destruct 1; match goal with |- exists u b, history ?y _ _ /\ _ =>
    let v := constr:(split_at (opening y)) in
    let p := constr:(fst v) in
    exists p,(snd v); split; [apply iterate_spec|];
    split; [constructor;
      [exists (firstn (length p-1) p);symmetry
      |exists (skipn 18 p);symmetry
      |apply Z.leb_le |split;apply Z.leb_le
      |split;apply Qle_bool_iff |apply guard_ok]
    |split; [|unfold Qlt,Z.lt]]
  end.
  all: Helper.vm_check_eq.
Qed.
End Opening.

(* Remainders and clean words for the K/J scanner.  At a T cut the
   counter is G-1, so the signed offset below is 2*b-1. *)

Module Mark52.
Import TagSum52.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition base h (j:bool) := 2^(h+if j then 3 else 2).
Definition offset h j p := Z.pos p - base h j.
Definition rest h p := (offset h false p + 1)/2.

Lemma change_T h p : -1<=h ->
  offset (h+1) false (xI p)=2*offset h false p+1.
Proof.
  intros H. unfold offset,base.
  replace (h+1+2) with (h+3) by lia. pose proof (power_step _ H);lia.
Qed.
Lemma change_0 h p : offset (h-1) true p=offset h false p.
Proof. unfold offset,base. replace (h-1+3) with (h+2) by lia;auto. Qed.
Lemma change_1 h p : -1<=h ->
  offset h false (xI p) = 2*offset (h-1) false (xO (Pos.div2_up p)) +
      (if low p then -1 else 1).
Proof.
  intros H;unfold offset,base.
  replace (h-1+2) with (h+1) by lia. pose proof (power_step _ H).
  destruct p;cbn [Pos.div2_up low];lia.
Qed.
Lemma change_JT h p : large p=true ->
  offset (h+1) false (xI (Pos.div2 p)) =
     offset h true p + (if low p then 0 else 1).
Proof.
  intros H. unfold offset,base.
  replace (h+1+2) with (h+3) by lia.
  destruct p;try discriminate;cbn [Pos.div2 low];lia.
Qed.
Lemma change_J0 h p : -1<=h -> large p=true ->
  offset h true p = 2*offset (h-1) true (Pos.div2 p) +
     (if low p then 1 else 0).
Proof.
  intros H G. unfold offset,base.
  replace (h-1+3) with (h+2) by lia. pose proof (power_step _ H).
  destruct p;try discriminate;cbn [Pos.div2 low];lia.
Qed.
Lemma offset_parity h p j : -1<=h ->
   exists b, offset h j p=2*b+(if low p then 1 else 0).
Proof.
  intros H. unfold offset,base. pose proof (power_step _ H).
  destruct j;destruct p as [p|p|];cbn [low];
    [exists (Z.pos p-2^(h+2))|exists (Z.pos p-2^(h+2))|exists (-2^(h+2))|
     exists (Z.pos p-2^(h+1))|exists (Z.pos p-2^(h+1))|exists (-2^(h+1))];lia.
Qed.
Lemma rest_eq h p : -1<=h -> low p=true ->
  Z.pos p + 1 = 2^(h+2)+2*rest h p.
Proof.
  intros H E. destruct (offset_parity h p false H) as [b G].
  rewrite E in G. unfold rest,offset,base in *;lia.
Qed.

Lemma clean_drop x f : clean_from f x -> clean x.
Proof.
  destruct x as [|[| |] x];unfold clean;cbn [clean_from digit];auto.
  - destruct f;destruct x as [|[| |] x];auto.
  - intros [_ C];auto.
Qed.
Lemma clean_left l r f : clean_from f (l++r) -> clean_from f l.
Proof.
  revert f;induction l as [|[| |] l IH]; intros f C;cbn [clean_from app] in *;
    intuition eauto.
Qed.
Lemma clean_right {l r f} : clean_from f (l++r) -> clean r.
Proof.
  revert f;induction l as [|[| |] l IH]; intros f C;cbn [clean_from app] in *;
    eauto using clean_drop;destruct C;eauto.
Qed.

Lemma clean_iff {x p j y q k u} : walk x p j y q k u ->
    forall f, (j=true -> digit f=true) -> (j=false -> digit f=negb (low p)) ->
    (clean_from f x <-> u=O).
Proof.
  induction 1;intros f A B;cbn [clean_from] in *.
  - tauto.
  - exact (IHwalk (afterT f) ltac:(discriminate) ltac:(destruct f;auto)).
  - cbn [digit];split;[intros [_ [G _]]|intro];discriminate.
  - specialize (IHwalk One ltac:(discriminate) ltac:(auto)).
    split;[intros [_ C];now apply IHwalk|]. intro U. split;[|now apply IHwalk].
    exact (B eq_refl).
  - exact (IHwalk Zeroed ltac:(auto) ltac:(discriminate)).
  - exact (IHwalk (afterT f) ltac:(discriminate) ltac:(destruct f;auto)).
  - specialize (A eq_refl). split;[intros [C _];congruence|discriminate].
  - exact (IHwalk Zeroed ltac:(auto) ltac:(discriminate)).
Qed.

Lemma walk_clean_iff {x p y q k u} :
  walk x p false y q k u -> low p=true -> (clean x <-> u=O).
Proof.
  intros R L; exact (clean_iff R Free ltac:(discriminate)
     ltac:(now rewrite L)).
Qed.

Lemma unique0 {x p j y q k u} : walk x p j y q k u -> u=O ->
  forall y' q' k', walk x p j y' q' k' O -> y=y' /\ q=q' /\ k=k'.
Proof.
  induction 1; intros G y' q' k' W;try discriminate;
    inversion W;subst;try tauto.
  all: match goal with
    | IH : O=O -> _, H : walk _ _ _ _ _ _ O |- _ =>
      destruct (IH eq_refl _ _ _ H) as (->&->&->);auto
    end.
Qed.

Definition floorD (both j:bool) f : Z :=
  if both then (if j && digit f then 1 else 2) else 0.

Lemma walk_floor {x p j y q k u} : walk x p j y q k u -> u=O -> k=false ->
  forall h both f, proper h x -> 0<=h+height x ->
  (both=true -> clean_from f y) -> floorD both j f <= offset h j p ->
  (if both then 2 else 0)<=offset (h+height x) false q.
Proof.
  induction 1; intros G K h both f P EndH A B;try discriminate.
  1: subst j;cbn [height];rewrite Z.add_0_r;exact B.
  all: apply proper_cons in P as [Hh P];cbn [height level] in *;
    rewrite Z.add_assoc in EndH|-*;
    try replace (h+ -1) with (h-1) in * by lia.
  - apply (IHwalk G K _ both (afterT f) P EndH A).
    rewrite change_T by auto. destruct both;cbn [andb floorD] in *;lia.
  - assert (0<=h) as V.
    { destruct x; [cbn [height] in EndH;lia|apply proper_cons in P;lia]. }
    pose proof (change_1 _ p Hh) as Y.
    destruct (offset_parity h (xI p) false Hh) as [a E1].
    destruct (offset_parity (h-1) (xO (Pos.div2_up p)) false ltac:(lia)) as [b E2].
    cbn [low] in E1,E2.
    destruct (low p) eqn:F;cbn [bit negb clean_from] in A.
    + apply (IHwalk G K _ both Zeroed P EndH A).
      destruct both;cbn [andb floorD] in *;lia.
    + apply (IHwalk G K _ both One P EndH (fun L=>proj2 (A L))).
      destruct both;cbn [andb floorD] in *;lia.
  - apply (IHwalk G K _ both (afterT f) P EndH A).
    rewrite change_0. destruct both,f;cbn [andb floorD digit afterT] in *;lia.
  - pose proof (change_JT h _ H) as Y.
    destruct (offset_parity h p true Hh) as [a E1].
    destruct (low p) eqn:F;cbn [bit clean_from] in A.
    + apply (IHwalk G K _ both One P EndH (fun L=>proj2 (A L))).
      unfold floorD in *. destruct both;[rewrite (proj1 (A eq_refl)) in B|];
        cbn [andb] in *;lia.
    + apply (IHwalk G K _ both Zeroed P EndH A).
      destruct both,f;cbn [andb floorD digit] in *;lia.
  - pose proof (change_J0 h _ Hh H) as Y.
    destruct (low p) eqn:F;cbn [bit clean_from] in A.
    + apply (IHwalk G K _ both One P EndH (fun L=>proj2 (A L))).
      unfold floorD in *. destruct both;[rewrite (proj1 (A eq_refl)) in B|];
        cbn [andb digit] in *;lia.
    + apply (IHwalk G K _ both Zeroed P EndH A).
      destruct both,f;cbn [andb floorD digit] in *;lia.
Qed.

Lemma cut_barrier {x p y q u h} :
  walk x p false y q false u -> u=O ->
  proper h x -> -1<=h -> 0<=h+height x ->
  low p=true -> low q=true ->
  (1<=rest h p -> 1<=rest (h+height x) q) /\
  (2<=rest h p -> clean y -> 2<=rest (h+height x) q).
Proof.
  intros W G P H E L R.
  destruct (offset_parity h p false H) as [a A].
  destruct (offset_parity (h+height x) q false ltac:(lia)) as [b B].
  rewrite L in A. rewrite R in B. unfold rest.
  split.
  - intro V. pose proof (walk_floor W G eq_refl _ false Free P E
      ltac:(discriminate) ltac:(cbn [floorD];lia)). lia.
  - intros V C. pose proof (walk_floor W G eq_refl _ true Free P E
      (fun _ => C) ltac:(cbn [floorD andb];lia)). lia.
Qed.

Lemma step_cut {x p j y q k u} :
  walk x p j y q k u -> (exists z, x=z++[sep]) -> low q=true /\ k=false.
Proof.
  intros W (z'&->). destruct (walk_cut W z' [] eq_refl)
    as (c&d&r&m&n&P&Q&E&G&L). inversion Q;subst;auto.
Qed.
Lemma start_cut {x p j y q k u h} :
  walk x p j y q k u -> proper h x -> (exists z, x=z++[sep]) -> 0<=h+height x.
Proof.
  intros _ P (z'&->). specialize (P _ _ _ eq_refl).
  rewrite height_app. cbn [height level];lia.
Qed.
End Mark52.

(* Shifting a positive-height, gain-free scan two levels higher
   preserves all emitted letters and the final offset. *)

Module Shift52.
Import Mark52.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma base_multiple h j : 0<=h -> exists m, 0<=m /\ base h j=4*m.
Proof.
  intros H. unfold base. destruct j.
  - exists (2^(h+1));split;[apply Z.pow_nonneg;lia|].
    pose proof (power_step h ltac:(lia));lia.
  - exists (2^h);split;[apply Z.pow_nonneg;lia|].
    rewrite Z.pow_add_r by lia. ring.
Qed.

Lemma offset_shift {h j p p'} :
  0<=h -> offset h j p=offset (h+2) j p' ->
  (large p=true -> large p'=true) /\
  low p=low p' /\
  (forall a, p=xI a -> exists b, p'=xI b /\ low a=low b).
Proof.
  intros H E. destruct (base_multiple h j H) as (m&M&A).
  destruct (base_multiple (h+2) j ltac:(lia)) as (n&N&B).
  assert (m<=n) as L.
  { assert (base h j<=base (h+2) j) by
      (unfold base;apply Z.pow_le_mono_r;lia). lia. }
  unfold offset in E. rewrite A,B in E.
  split;[intro G;apply large_of_Z;destruct p;try discriminate;lia|].
  split;[destruct p,p';cbn [low];auto;exfalso;lia|].
  intros a ->. destruct p' as [b|b|];try lia.
  exists b; split;auto. destruct a,b;cbn [low];auto;exfalso;lia.
Qed.

Lemma strong_pos {h x} : proper (h-1) (x++[sep]) -> 0<=h.
Proof.
  destruct x;intro H;cbn [app] in H;apply proper_cons in H;lia.
Qed.

Lemma shift_walk {x p j y q k u} : walk x p j y q k u -> u=O ->
  forall h p', proper (h-1) (x++[sep]) -> offset h j p=offset (h+2) j p' ->
  exists q', walk x p' j y q' k O /\
    offset (h+height x) k q=offset (h+height x+2) k q'.
Proof.
  induction 1;intros G h p' P E;try discriminate;
    pose proof (strong_pos P) as L;
    destruct (offset_shift L E) as [T1 [T2 T3]].
  1: { exists p'. split;[apply wNil;auto|].
    cbn [height]. now rewrite Z.add_0_r. }
  all: cbn [app] in P;apply proper_cons in P as [_ P];cbn [level] in P.
  - replace (h-1+1) with (h+1-1) in P by lia.
    destruct (IHwalk G (h+1) (xI p') P) as (q'&R&V).
    + replace (h+1+2) with (h+2+1) by lia.
      rewrite !change_T,E by lia;reflexivity.
    + exists q';split;[apply wT;auto|]. cbn [height level];now rewrite Z.add_assoc.
  - destruct (T3 p eq_refl) as (b&->&A).
    replace (h-1+ -1) with (h-1-1) in P by lia.
    destruct (IHwalk G (h-1) (xO (Pos.div2_up b)) P) as (q'&R&V).
    + replace (h-1+2) with (h+2-1) by lia.
      rewrite !change_1,A in E by lia;lia.
    + exists q';split;[rewrite A;now apply w1|].
      cbn [height level];rewrite Z.add_assoc;now replace (h+ -1) with (h-1) by lia.
  - replace (h-1+ -1) with (h-1-1) in P by lia.
    destruct (IHwalk G (h-1) p' P) as (q'&R&V).
    + replace (h-1+2) with (h+2-1) by lia. now rewrite !change_0.
    + exists q';split;[apply w0;auto|].
      cbn [height level];rewrite Z.add_assoc;now replace (h+ -1) with (h-1) by lia.
  - replace (h-1+1) with (h+1-1) in P by lia.
    destruct (IHwalk G (h+1) (xI (Pos.div2 p')) P) as (q'&R&V).
    + replace (h+1+2) with (h+2+1) by lia.
      rewrite !change_JT,E,T2 by auto;reflexivity.
    + exists q';split;[rewrite T2;apply wJT;auto|].
      cbn [height level];now rewrite Z.add_assoc.
  - replace (h-1+ -1) with (h-1-1) in P by lia.
    destruct (IHwalk G (h-1) (Pos.div2 p') P) as (q'&R&V).
    + replace (h-1+2) with (h+2-1) by lia.
      rewrite (change_J0 h _ ltac:(lia) H),
        (change_J0 (h+2) _ ltac:(lia) (T1 H)),T2 in E. lia.
    + exists q';split;[rewrite T2;apply wJ0;auto|].
      cbn [height level];rewrite Z.add_assoc;now replace (h+ -1) with (h-1) by lia.
Qed.

Definition stop p := p++[sep;sep].
Definition extraT (b:bool) := if b then [sep] else [sep;sep].
Definition twice p := sep::sep::p.
Definition cert p q b :=
  proper (-1) (stop p++[sep]) /\ In d0 p /\
  exists r, walk (stop p) 3%positive false (q++extraT b) r false O /\
            2<=rest (height (stop p)) r.
Definition cycle p b :=
  exists q r s, cert p q b /\ cert q r (negb b) /\
     cert r s b /\ cert s (twice p) (negb b).

Lemma cert_shift {p q b} : cert p q b -> cert (twice p) (twice q) b.
Proof.
  intros (P&D1&r&W&F). split.
  - change (proper (-1) (sep::sep::(stop p++[sep]))).
    rewrite !proper_cons. split;[lia|split;[cbn [level];lia|]].
    intros l c s E. specialize (P l c s E);cbn [level];lia.
  - split;[unfold twice;cbn [In];auto|].
    destruct (shift_walk W eq_refl 0 15%positive P eq_refl)
      as (r'&R&E). exists r';split.
    + apply wT;[reflexivity|apply wT;[reflexivity|exact R]].
    + replace (height (stop (twice p))) with (0+height (stop p)+2)
        by (change (0+height (stop p)+2=1+(1+height (stop p)));lia).
      unfold rest. rewrite <-E,Z.add_0_l. exact F.
Qed.
Lemma turn {p b} : cycle p b ->
  exists q, cert p q b /\ cycle q (negb b).
Proof.
  intros (q&r&s&A&B&C&U). exists q;split;auto.
  exists r,s,(twice p); rewrite negb_involutive.
  exact (conj B (conj C (conj U (cert_shift A)))).
Qed.
End Shift52.

(* Each of the four starting words yields a marked prefix at step 36.
   Read the next three prefixes from F; walk checks them without gains. *)
Module Check52.
Import Mark52 Shift52.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Fixpoint takeD (n:nat) x :=
  match n,x with
  | S m, sep::r => sep::takeD n r
  | S m, c::r => c::takeD m r
  | _,_ => []
  end.
Definition image n p :=
  match F (stop p) with Some w => takeD n w | None => [] end.
Definition forced x :=
   match x with d1::_ => False | _ => True end.
Definition marked w := exists p b s, cycle p b /\ w=stop p++sep::sep::s /\
     (b=true -> forced s).

Lemma iter_hist {x n w} : history x n w -> iterate n x=Some w.
Proof.
  induction 1;[reflexivity|]. cbn [iterate]. rewrite IHhistory.
  apply guard_ok in H0. now rewrite H0.
Qed.
Import Opening.
Local Ltac step_cert :=
  split; [apply guard_ok; reflexivity|];
  split; [repeat first [left; reflexivity|right]|];
  eexists; split;
    [repeat econstructor | vm_compute;discriminate].
Local Ltac mark n b :=
  match goal with |- marked ?w =>
    let p := eval vm_compute in (takeD n w) in
    let q := eval vm_compute in (image n p) in
    let r := eval vm_compute in (image n q) in
    let s := eval vm_compute in (image n r) in
    exists p,b,(skipn (length p+4) w); split;
      [exists q,r,s; split; [step_cert|split;[step_cert|split;step_cert]]
      |split; [vm_compute;reflexivity|intros;vm_compute;exact I]]
  end.
Lemma marked36 x w : seed x -> history x 36 w -> marked w.
Proof.
  intros A H. replace w with (opening x) by (unfold opening;now rewrite (iter_hist H)).
  destruct A.
  - mark 3%nat true.
  - mark 5%nat true.
  - mark 7%nat false.
  - mark 6%nat true.
Qed.

End Check52.

(* The four-marker orbit has a four-T buffer. Whenever the next phase
   costs one extra T, the suffix must start by emitting a T. *)

Module Barrier52.
Import TagSum52 Mark52 Shift52 Check52.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma marker_cut {p q b r y t' k u} :
  cert p q b -> walk (stop p++r) 3%positive false y t' k u ->
  exists m z, y=(q++extraT b)++z /\ walk r m false z t' k u /\
    2<=rest (height (stop p)) m /\ low m=true.
Proof.
  intros (_&_&v&A&B) W.
  destruct (walk_cut W (p++[sep]) r
     ltac:(unfold stop;now rewrite <-!app_assoc)) as
       (a&d&e&i&j&P&R&->&->&L).
  rewrite <-app_assoc in P.
  assert (i=O) as I.
  { apply (proj1 (walk_clean_iff P eq_refl)).
    exact (proj2 (walk_clean_iff A eq_refl) eq_refl). }
  destruct (unique0 P I _ _ _ A) as (->&->&_).
  subst i. exists v,d;auto.
Qed.

Lemma buffer {x m y q g} :
  walk (sep::sep::x) m false y q false g ->
  exists r, y++sep::bits q=sep::sep::r /\ forced r /\
    (forced x -> exists s, r=sep::s).
Proof.
  intros R. inversion R;subst.
  match goal with W:walk (sep::_) _ _ _ _ _ _ |- _ => inversion W;subst end.
  match goal with W:walk x _ _ _ _ _ _ |- _ => inversion W;subst end.
  all: eexists;split;[reflexivity|];split;[exact I|].
  all: intros G;try contradiction; eexists;reflexivity.
Qed.

Lemma marker_step {x y} : marked x -> trimmed x -> F x=Some y -> marked y.
Proof.
  intros (p&b&s&C&->&H) T F1. destruct (turn C) as (q&A&B).
  destruct (F_walk T F1) as (v&r&g&W&->).
  destruct (marker_cut A W) as (m&z'&->&R&_).
  destruct (buffer R) as (r'&L&M&D1).
  rewrite <-!app_assoc,L.
  destruct b.
  - destruct (D1 (H eq_refl)) as [w ->]. exists q,false,w. split;auto.
    split;[unfold stop;now rewrite <-app_assoc|discriminate].
  - exists q,true,r'. split;auto. split;[unfold stop;now rewrite <-app_assoc|auto].
Qed.

Lemma history_trimmed {x n w} : seed x -> history x n w -> trimmed w.
Proof.
  intros A B. induction B;[now apply TagHistory52.seed_trimmed|].
  destruct (F_walk IHB H0) as (v'&q&g&W&->).
  change (trimmed (v'++[sep]++bits q)). rewrite app_assoc. apply bits_trim.
Qed.
Theorem history_marked {x n w} :
  seed x -> history x n w -> (36<=n)%nat -> marked w.
Proof.
  intros A B. induction B;[lia|]. intro N.
  destruct (Nat.eq_dec (S n) 36) as [E|F1].
  - apply (marked36 x);auto. rewrite <-E. exact (h_next _ _ _ _ B H H0).
  - exact (marker_step (IHB ltac:(lia)) (history_trimmed A B) H0).
Qed.

Definition buffered u := exists p q b w, cert p q b /\ u=stop p++sep::w.

(* The discarded tail may include the last separator. *)
Lemma history_prefix {x n u r} :
  seed x -> history x n (u++r) -> (36<=n)%nat ->
  ~ In sep (List.tl r) -> buffered u.
Proof.
  intros A H N K. destruct (history_marked A H N) as (p&b&s&C&E&_).
  destruct (turn C) as (q&D&_). exists p,q,b.
  replace (stop p++sep::sep::s) with ((stop p++[sep])++sep::s)
    in E by now rewrite <-app_assoc.
  apply app_eq_app in E as (l&[[-> L]|[L G]]).
  - exists l. now rewrite <-app_assoc.
  - destruct l as [|c l].
    + rewrite app_nil_r in L. exists []. auto.
    + exfalso. apply K. rewrite G. change (In sep (l++sep::s)).
      apply in_or_app;right;now left.
Qed.

Lemma bits_tail b : ~ In sep (List.tl (bits b)).
Proof. pose proof (bits_only b). destruct (bits b); cbn in *; tauto. Qed.

Lemma proper_left {h l} r : proper h (l++r) -> proper h l.
Proof.
  intros P a c b E;subst l. apply (P a c (b++r)). now rewrite <-app_assoc.
Qed.
Lemma proper_right h l r : proper h (l++r) -> proper (h+height l) r.
Proof.
  intros P a c b E;subst r.
  specialize (P (l++a) c b (app_assoc _ _ _)).
  now rewrite height_app,Z.add_assoc in P.
Qed.
Lemma marked_barrier {u v q} :
  buffered u -> proper 0 u -> (exists a, u=a++[sep]) ->
  walk u 3%positive false v q false O ->
  1<=rest (height u) q /\ (clean v -> 2<=rest (height u) q).
Proof.
  intros (p&r&b&s&A&->) P T W.
  pose proof (start_cut W P T) as H.
  rewrite Z.add_0_l,height_app in H.
  destruct (marker_cut A W) as (m&y&->&R&F&L).
  apply proper_right in P. rewrite Z.add_0_l in P.
  pose proof (proj1 (proper_cons _ _ _) P) as [M _].
  destruct (step_cut W T) as [Q _].
  rewrite height_app.
  destruct (cut_barrier R eq_refl P M H L Q) as [I J].
  split;[apply I;lia|]. intro D1. apply J;auto. exact (clean_right D1).
Qed.

Corollary safe_barrier {x n u b v q} :
  seed x -> history x n (u++bits b) -> (36<=n)%nat ->
  safe u b -> walk u 3%positive false v q false O ->
  1<=rest (height u) q /\ (clean v -> 2<=rest (height u) q).
Proof.
  intros A B N S1 W.
  exact (marked_barrier (history_prefix A B N (bits_tail b))
    (proper_left _ (cut_proper _ _ S1)) (cut_last _ _ S1) W).
Qed.

Corollary history_zero {x n u b} :
  seed x -> history x n (u++bits b) -> (36<=n)%nat -> In d0 u.
Proof.
  intros A B N. destruct (history_prefix A B N (bits_tail b)) as (p&q&j&w&(_&H&_)&->).
  unfold stop;rewrite !in_app_iff;auto.
Qed.
End Barrier52.

(* A local extension of 4+f(b) to interior K/J states. All three
   budgets are multiplied by four to keep one-letter tests integral. *)

Module Fee52.
Import TagSum52 Mark52 Barrier52.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition f b := Z.max 0 (2*(b/2)-2).
Definition budget h j p :=
  if j:bool then Z.max 8 (offset h true p + 6)
  else if low p then 16+4*f (rest h p)
       else Z.max 8 (2*offset h false p+4).

Lemma budget_T h p : -1<=h ->
  budget (h+1) false (xI p)<=2*budget h false p.
Proof.
  intros H. unfold budget,f,rest;cbn [low];rewrite change_T by auto.
  destruct (offset_parity _ p false H) as [a E].
  destruct (low p);lia.
Qed.

Lemma budget_1 h p : 0<=h ->
  2*budget (h-1) false (xO (Pos.div2_up p)) <= budget h false (xI p).
Proof.
  intros H. unfold budget,f,rest;cbn [low];rewrite change_1 by lia.
  destruct (offset_parity (h-1) (xO (Pos.div2_up p)) false ltac:(lia)) as [a E].
  cbn [low] in E. destruct (low p);lia.
Qed.
Lemma budget_0 h p : 2*budget (h-1) true p <= budget h false p+8.
Proof. unfold budget,f,rest;rewrite change_0;destruct (low p);lia. Qed.
Lemma budget_JT h p : large p=true ->
  budget (h+1) false (xI (Pos.div2 p))<=2*budget h true p.
Proof.
  intros G. unfold budget,f,rest;cbn [low]. rewrite change_JT by auto.
  destruct (low p);lia.
Qed.
Lemma budget_J0 h p : -1<=h -> large p=true ->
  2*budget (h-1) true (Pos.div2 p)<=budget h true p+8.
Proof.
  intros H G;unfold budget. rewrite (change_J0 _ _ H G);destruct (low p);lia.
Qed.

Lemma prefix_high {h x} : proper h x -> 0<=h+height x -> -1<=h.
Proof.
  destruct x;intro P;[cbn [height];lia|]. apply proper_cons in P;lia.
Qed.
Local Open Scope Q_scope.
Ltac lift_bound E :=
  rewrite Zle_Qle,?inject_Z_plus,?inject_Z_mult in E;
  try change (inject_Z 2) with (2%Q) in E;
  try change (inject_Z 8) with (8%Q) in E.

Lemma walk_fee {x p j y q k u} : walk x p j y q k u -> u=O ->
  forall h, proper h x -> (0<=h+height x)%Z ->
  inject_Z (budget (h+height x) k q)*scale x <=
    inject_Z (budget h j p)+8*zeros x.
Proof.
  induction 1;intros G h P E;try discriminate.
  1: cbn [height scale zeros];rewrite Z.add_0_r;lra.
  all: apply proper_cons in P as [V P];cbn [height level] in *;
    rewrite Z.add_assoc in E|-*;
    try replace (h+ -1)%Z with (h-1)%Z in * by lia;
    specialize (IHwalk G _ P E); cbn [scale zeros].
  - pose proof (budget_T _ p V) as F;lift_bound F;lra.
  - assert (0<=h)%Z by (pose proof (prefix_high P E);lia).
    pose proof (budget_1 h p ltac:(lia)) as F;lift_bound F;lra.
  - pose proof (budget_0 h p) as F;lift_bound F;lra.
  - pose proof (budget_JT h p H) as F;lift_bound F;lra.
  - pose proof (budget_J0 h p V H) as F;lift_bound F;lra.
Qed.

Lemma leading_any {n x y q j} : forall h p,
  walk (repeat sep n++x) p false y q j O ->
  proper h (repeat sep n++x) -> (0<=h+height (repeat sep n++x))%Z ->
  low p=true -> offset h false p=(-1)%Z ->
  inject_Z (budget (h+height (repeat sep n++x))%Z j q)*scale (repeat sep n++x)
    <= 16*scale (repeat sep n)+8*zeros (repeat sep n++x).
Proof.
  revert y. induction n; intros y h p W P H L E.
  - pose proof (walk_fee W eq_refl _ P H) as B.
    assert (budget h false p=16%Z) as F by (unfold budget,rest;rewrite L,E;reflexivity).
    rewrite F in B. change (inject_Z 16) with (16%Q) in B.
    cbn [repeat scale app] in *;lra.
  - cbn [repeat app] in W,P,H|-*. inversion W;subst.
    apply proper_cons in P as [V P]. cbn [height level zeros scale] in H,P|-*.
    rewrite Z.add_assoc in H|-*.
    match goal with S1:walk _ (xI p) false _ _ _ _ |- _ =>
      specialize (IHn _ _ _ S1 P H eq_refl ltac:(rewrite change_T,E by auto;lia)) end.
    lra.
Qed.

Theorem fee_bound {n u v q} :
  leads n u -> proper 0 u -> (exists l, u=l++[sep]) ->
  walk u 3%positive false v q false O ->
  (4+inject_Z (f (rest (height u) q)))*scale u <= 4*scale (repeat sep n)+2*zeros u.
Proof.
  intros [x ->] P T W.
  pose proof (leading_any _ _ W P (start_cut W P T)
    eq_refl eq_refl) as E.
  destruct (step_cut W T) as [L _].
  rewrite Z.add_0_l in E. unfold budget in E. rewrite L in E.
  rewrite inject_Z_plus,inject_Z_mult in E.
  change (inject_Z 16) with (16%Q) in E;change (inject_Z 4) with (4%Q) in E;lra.
Qed.
End Fee52.

(* The second-round charge needed to exclude a=0. The appended
   0,T,...,T is a terminal case and earns no allowance. *)

Module Zero52.
Import TagSum52 Mark52 Barrier52 Fee52.
Local Open Scope list_scope.
Definition allowance x := mass x - scale x +1+(3#2)*zeros x.
Definition bank p j : Q :=
  if j:bool then 5 else if low p then 3 else 1.

Lemma allowance_pos x : 0<=allowance x.
Proof. unfold allowance;pose proof (scale_cap x);pose proof (signs x);lra. Qed.
Lemma bank_pos p : 1<=bank p false<=3.
Proof. unfold bank;destruct (low p);lra. Qed.

Lemma debit_sep l : forall p y q g, walk (repeat sep l) p false y q false g ->
  debit p false y q false == 0.
Proof.
  induction l; intros p y q g W;cbn [repeat] in W;inversion W;subst.
  - unfold debit;rewrite loss_nil;reflexivity.
  - match goal with Z:walk (repeat sep l) _ _ _ _ _ _ |- _ =>
      specialize (IHl _ _ _ _ Z) end.
    unfold debit in *;rewrite loss_T;cbn [mass];lra.
Qed.
Lemma debit_finish {l p y q g} : walk (sep::repeat sep l) p true y q false g ->
  debit p true y q false == 1.
Proof.
  intro W; inversion W;subst.
  match goal with Z:walk (repeat sep l) _ _ _ _ _ _ |- _ =>
    pose proof (debit_sep _ _ _ _ _ Z) end.
  unfold debit in *. rewrite loss_JT by assumption.
  destruct (low p);cbn [mass bit];lra.
Qed.
Lemma debit_suffix {l p j y q g} : walk (d0::sep::repeat sep l) p j y q false g ->
  debit p j y q false<=bank p j.
Proof.
  intro W; inversion W;subst.
  all: match goal with Z:walk (sep::_) _ _ _ _ _ _ |- _ =>
    pose proof (debit_finish Z) end.
  - pose proof (bank_pos p). unfold debit in *. rewrite loss_0;cbn [mass];lra.
  - unfold debit in *. rewrite loss_J0 by assumption.
    destruct (low p);cbn [bit mass bank];lra.
Qed.
Lemma extra_charge {x p j y q k g} : walk x p j y q k g -> k=false ->
  forall v l, x=v++d0::sep::repeat sep l ->
  debit p j y q false <= factor j * allowance v + bank p j.
Proof.
  intros W. pose proof W as Original. induction W;
    intros K [|c v] l E;subst k || idtac.
  all: try solve [rewrite E in Original;
     pose proof (debit_suffix Original);
     unfold allowance;cbn [mass zeros scale];lra].
  all: try discriminate E.
  all: clear Original;injection E as <- E.
  2: destruct v as [|d v];[discriminate|];injection E as <- E.
  all: specialize (IHW ltac:(eassumption) eq_refl _ _ E);
    unfold allowance,debit in *.
  - rewrite loss_T. pose proof (bank_pos p).
    cbn [factor scale mass zeros bank low] in *;destruct (low p);lra.
  - rewrite loss_11. pose proof (allowance_pos v). unfold allowance in *.
    cbn [factor scale mass zeros bank low] in *;destruct (low p);lra.
  - rewrite loss_1. destruct (low p);cbn [bit negb factor bank low scale mass zeros] in *;lra.
  - rewrite loss_0. cbn [factor scale mass zeros bank] in *;destruct (low p);lra.
  - rewrite loss_JT by assumption. cbn [factor bank low mass scale zeros] in *.
    destruct (low p);cbn [bit mass];lra.
  - rewrite loss_J1 by assumption.
    pose proof (allowance_pos v). unfold allowance in *.
    pose proof (bank_pos (Pos.pred_double p)).
    cbn [factor mass zeros scale] in *. change (bank p true) with (5%Q). lra.
  - rewrite loss_J0 by assumption.
    destruct (low p);cbn [factor bank mass scale zeros bit] in *;lra.
Qed.

Lemma charged_leads n : forall x l p y q g,
  walk (repeat sep n++x++d0::sep::repeat sep l) p false y q false g ->
  debit p false y q false <=
    mass (repeat sep n++x) - scale (repeat sep n++x) +
       4*scale (repeat sep n) + (3#2)*zeros (repeat sep n++x).
Proof.
  induction n;intros x l p y q g W;cbn [repeat app] in *.
  - pose proof (extra_charge W eq_refl x l eq_refl).
    pose proof (bank_pos p). unfold allowance in *. cbn [scale factor] in *;lra.
  - inversion W;subst.
    match goal with R:walk _ (xI p) false _ _ _ _ |- _ =>
      specialize (IHn x _ _ _ _ _ R) end.
    unfold debit in *;rewrite loss_T;cbn [mass scale zeros];lra.
Qed.

Theorem terminal_charge {n v l y q g} :
  leads n v -> walk (v++d0::sep::repeat sep l) 3%positive false y q false g ->
  debit 3%positive false y q false <=
    mass v - scale v + 4*scale (repeat sep n) + (3#2)*zeros v.
Proof.
  intros [x ->] W. rewrite <-app_assoc in W. exact (charged_leads _ _ _ _ _ _ _ W).
Qed.

Lemma tzero l : mass (repeat sep l)==0 /\ zeros (repeat sep l)==0.
Proof. induction l;cbn [repeat mass zeros];[split;reflexivity|destruct IHl;split;lra]. Qed.
Theorem terminal_waste {n v l y q g} :
  leads n v -> walk (v++d0::sep::repeat sep l) 3%positive false y q false g ->
  (3#2)*scale v-2*zeros v-4*scale (repeat sep n) <=
     waste (v++d0::sep::repeat sep l) y q.
Proof.
  intros A B. pose proof (terminal_charge A B).
  destruct (tzero l) as [M Z]. unfold waste,slack,credit.
  rewrite mass_app,zeros_app. cbn [mass zeros]. rewrite M,Z. lra.
Qed.

Lemma amount_rest {h p} : (0<=h)%Z -> low p=true ->
  amount p false == 2*2^h + inject_Z (rest h p).
Proof.
  intros H L. pose proof (rest_eq h p ltac:(lia) L) as E.
  apply (f_equal inject_Z) in E. rewrite !inject_Z_plus,inject_Z_mult in E.
  change (inject_Z 1) with (1%Q) in E.
  unfold amount,num. cbn iota. rewrite E.
  rewrite Zpower_Qpower by lia.
  change (inject_Z 2) with (2%Q).
  rewrite Qpower_plus by discriminate.
  change (2^2) with (4%Q). ring.
Qed.
Lemma rest_weight v p : (0<=height v)%Z -> low p=true ->
  zeros v-loss 3%positive false v p false == inject_Z (rest (height v) p)*scale v.
Proof.
  intros H L. unfold loss. rewrite (amount_rest H L),scale_height.
  assert (amount 3%positive false==2) as A by reflexivity. rewrite A.
  assert (2^(-height v)*2^(height v)==1) as E.
  { rewrite <-Qpower_plus by discriminate. now rewrite Z.add_opp_diag_l. }
  lra.
Qed.
Corollary a_zero_waste {n v r l y q g} :
  leads n v -> walk (v++d0::sep::repeat sep l) 3%positive false y q false g ->
  (0<=height v)%Z -> low r=true -> rest (height v) r=0%Z ->
  (3#2)*scale v - 2*loss 3%positive false v r false - 4*scale (repeat sep n) <=
      waste (v++d0::sep::repeat sep l) y q.
Proof.
  intros A W H L F. pose proof (rest_weight _ _ H L) as E.
  rewrite F in E. change (inject_Z 0) with (0%Q) in E.
  pose proof (terminal_waste A W);lra.
Qed.
End Zero52.

Import Mark52 Zero52.

Definition toll u b c p := 2*debt u b + fee u 3%positive false c p.
Definition shift c f := (1#2)*scale (c++f).

Lemma shift_size c f : single f -> shift c f<=scale c.
Proof.
  intro A. unfold shift. rewrite scale_app. pose proof (signs c).
  destruct A as [->|[->| ->]]; cbn [scale]; lra.
Qed.

Lemma integral_step z : inject_Z z<=0 \/ 1<=inject_Z z.
Proof.
  destruct (Z_le_gt_dec z 0) as [E|E].
  - left. now rewrite Zle_Qle in E.
  - right. assert (1<=z)%Z as H by lia. now rewrite Zle_Qle in H.
Qed.

Lemma aligned_cut {c f} k p : (0<=height c)%Z -> low p=true -> single f ->
  let v := (c++(f++repeat sep k))++[sep] in
  let e := zeros v - loss 3%positive false c p false in
  e<=0 \/ scale c<=e.
Proof.
  intros H L S. cbn zeta. rewrite !zeros_app, zero_T. cbn [zeros].
  pose proof (rest_weight _ _ H L).
  pose proof (signs c).
  destruct S as [->|[->| ->]]; cbn [zeros].
  - destruct (integral_step (rest (height c) p)); [left|right]; nra.
  - destruct (integral_step (rest (height c) p+1)) as [A|A];
      rewrite inject_Z_plus in A; change (inject_Z 1) with (1%Q) in A; [left|right]; nra.
  - destruct (integral_step (rest (height c) p)); [left|right]; nra.
Qed.

Lemma aligned_energy c p d q f :
  loss p false d q false+(1#2)*scale d==(1#2)*scale f ->
  energy ((c++d)++[sep]) q + scale ((c++d)++[sep]) ==
    loss 3%positive false c p false + shift c f.
Proof.
  intro E. unfold shift. rewrite source_E, (loss_cat p false), !scale_app.
  cbn [scale]. nra.
Qed.

Lemma aligned_total {u b c p d q} f m n e r a s :
  height (u++bits b)=(-1)%Z -> gapB b==1 ->
  walk u 3%positive false c p false m -> walk (bits b) p false d q false n ->
  1+mass d==scale f ->
  let v := (c++d)++[sep] in
  score ((e++a)++[sep]) s - score u b + toll u b c p ==
    2*shift c f - (1#2)*(zeros v-loss 3%positive false c p false)
    + scale e * tailD r false a s - waste v e r.
Proof.
  intros H G C D M v.
  pose proof (@cut_identity v q e r a s) as Z.
  pose proof (delta_white H G C D) as Y.
  unfold toll,fee,shift. rewrite scale_app.
  unfold tailD,debit in Y. unfold v in Z |- *.
  rewrite source_E,source_V,(loss_cat p false),scale_app in Z. nra.
Qed.

Lemma aligned_one v q c p f k e r a s j i l :
  height (v++bits q)=(-1)%Z -> low q=false ->
  walk v 3%positive false e r false j -> walk (bits q) r false a s false i ->
  v=(c++(f++repeat sep k))++[sep] -> single f -> leads l c ->
  (0<=height c)%Z -> low p=true ->
  let w := loss 3%positive false c p false in
  energy v q + scale v == w + shift c f ->
  2*shift c f - (1#2)*(zeros v-w) + scale e * tailD r false a s - waste v e r
    <= 2*w+4*tiny l.
Proof.
  intros H L C D V S F G K w E.
  pose proof (even_debit H L C D) as U.
  assert ((1+discount j)*scale (c++f)<=2*zeros v+waste v e r+4*tiny l) as B.
  { rewrite (app_assoc c f),cut_early in V. subst v.
    eapply early; [exact C|now apply leads_add]. }
  assert (zeros v<=w) as A.
  { pose proof (height_one H). pose proof (signs v). pose proof (rem0 q).
    pose proof (shift_size c _ S).
    pose proof (aligned_cut k _ G K S) as T.
    cbn zeta in T. rewrite <-V in T. unfold w in *. nra. }
  rewrite E in U. pose proof (discount_range j).
  pose proof (signs (c++f)). unfold shift in *. nra.
Qed.

Lemma aligned_two {v q e r a s j i w beta} :
  height (v++bits q)=(-2)%Z ->
  walk v 3%positive false e r false j -> walk (bits q) r false a s false i ->
  energy v q + scale v == w + beta ->
  beta <= zeros v-w /\
  2*beta - (1#2)*(zeros v-w) + scale e * tailD r false a s
    <= (3#2)*beta - (1#2)*((1-discount j)*(zeros v-w-beta)+scale e).
Proof.
  intros H C D E. pose proof (height_two H) as V.
  pose proof (walk_scale C) as F. cbn [factor] in F.
  pose proof (signs v). pose proof (rem0 q).
  split; [nra|].
  pose proof (Qmult_le_compat_r _ _ (scale e) (proj1 (tail_bounds D))
    (Qlt_le_weak _ _ (proj1 (signs e)))) as B.
  assert (zeros v-w-beta == remB q * scale v) as A by lra.
  rewrite A. assert (scale e==scale v*discount j) as T by lra.
  rewrite T in B |- *. assert (zeros v-w == beta+remB q*scale v) as Z by lra.
  rewrite Z. lra.
Qed.

Lemma strip_margin b k e r j : walk ((b++[sep])++repeat sep k) 3%positive false e r false j ->
  (1-discount j)*((1#2)*scale b)<=waste ((b++[sep])++repeat sep k) e r.
Proof.
  intro C. destruct (strip_end C) as [d [p [D ->]]].
  pose proof (cut_margin (ex_intro _ b eq_refl) D).
  pose proof (walk_scale D) as T.
  rewrite scale_app in T,H. cbn [factor scale] in T,H. lra.
Qed.

(* In the single tail gain case, an even input needs a transfer
   only at rest = 1.  Testing the low two bits of the cursor suffices. *)
Definition reserve u b c p :=
  if Z.eqb (height (u++bits b)) (-2) then
    (if orb (low b) (negb (low (Pos.div2 p))) then scale u - scale c else 0)
  else 0.

Lemma full_reserve {u b} c p :
  height (u++bits b)=(-2)%Z ->
  (low b=true \/ (0<=height c)%Z /\ low p=true /\ rest (height c) p=1%Z) ->
  reserve u b c p == scale u - scale c.
Proof.
  intros H [B|[L [B R]]]; unfold reserve; rewrite H.
  - now rewrite B.
  - assert (low (Pos.div2 p)=false) as G.
    { pose proof (rest_eq (height c) _ ltac:(lia) B) as E.
      replace (height c+2)%Z with (2+height c)%Z in E by lia.
      rewrite Z.pow_add_r in E by lia. change (2^2)%Z with 4%Z in E.
      pose proof (Z.pow_pos_nonneg 2 (height c) ltac:(lia) L).
      destruct p as [[a|a|]|a|]; cbn [low Pos.div2] in *; try reflexivity; lia. }
    rewrite G. now destruct (low b).
Qed.

Lemma after_tt {a e r j} :
  walk (a++[sep;sep]) 3%positive false e r false j ->
  low (Pos.div2 r)=true.
Proof.
  intro W.
  destruct (walk_cut W a [sep] eq_refl)
    as [c [d [p [u [n [_ [D [_ [_ K]]]]]]]]].
  inversion D; subst. match goal with Z:walk [] _ _ _ _ _ _ |- _ => inversion Z; subst end.
  exact K.
Qed.

Lemma height_T n : height (repeat sep n)=Z.of_nat n.
Proof. induction n; cbn [height level repeat]; lia. Qed.
Lemma length_cut {u b p d q n f} :
  height (u++bits b)=(-1)%Z ->
  walk (bits b) p false d q false n ->
  d=f++repeat sep n ->
  height u=(2*Z.of_nat n - height f - 1)%Z.
Proof.
  intros H W ->. pose proof (walk_height W) as T.
  rewrite height_app in H,T. rewrite height_T in T. lia.
Qed.

Lemma white_transfer {u b c p d q m n e r j} :
  safe u b -> height (u++bits b)=(-1)%Z -> gapB b==1 ->
  walk u 3%positive false c p false m -> walk (bits b) p false d q false n ->
  walk ((c++d)++[sep]) 3%positive false e r false j ->
  reserve ((c++d)++[sep]) q e r == 0.
Proof.
  intros S H G C D E.
  destruct (white_alignment D (gap_white _ G) ltac:(destruct b; discriminate))
    as [L [f [A [K _]]]].
  pose proof (length_cut H D K) as F.
  assert ((1<=n)%nat).
  { pose proof (cut_high _ _ S).
    destruct A as [->|[->| ->]]; cbn [height level] in F; lia. }
  assert (low (Pos.div2 r)=true) as T.
  { destruct n; [lia|]. rewrite K in E. cbn [repeat] in E. rewrite repeat_cons, !app_assoc in E.
    rewrite <- (app_assoc _ [sep] [sep]) in E.
    eapply after_tt; exact E. }
  unfold reserve. rewrite L,T. destruct (Z.eqb _ (-2)); reflexivity.
Qed.

Lemma reserve_two {u b c p m} :
  safe u b -> walk u 3%positive false c p false m ->
  0<=reserve u b c p /\
  reserve u b c p <= waste u c p.
Proof.
  intros S C.
  pose proof (cut_margin (cut_last _ _ S) C).
  pose proof (cut_bounds C).
  pose proof (cut_EV _ _ S).
  unfold reserve,debt.
  destruct (Z.eqb _ (-2)),(orb (low b) (negb (low (Pos.div2 p)))); lra.
Qed.

Lemma fall_paid {u b c p d q m n} :
  safe u b -> height (u++bits b)=(-2)%Z ->
  walk u 3%positive false c p false m -> walk (bits b) p false d q false n ->
  score ((c++d)++[sep]) q + reserve u b c p +
    2*debt u b <= score u b.
Proof.
  intros S T C D.
  pose proof (step_two T C D).
  pose proof (cut_bounds C).
  pose proof (sigma_range _ (safe_large S)).
  pose proof (reserve_two S C).
  unfold rho in *. nra.
Qed.

Definition paid2 u b c p e a s :=
  score ((e++a)++[sep]) s - score u b + toll u b c p.

(* The true predecessor of a white cut, with its reserved transfer. *)
Definition arrival z q W :=
  exists x k u b c p m d n,
   seed x /\ history x k (u++bits b) /\ (36<=k)%nat /\ safe u b /\
   walk u 3%positive false c p false m /\ low p=true /\
   walk (bits b) p false d q false n /\ z=(c++d)++[sep] /\ W==reserve u b c p.

Definition actual u b := exists x k, seed x /\ history x k (u++bits b) /\ (36<=k)%nat.
(* Only trials of a white tail that would cross the barrier. *)
Record trial u b W c p m d q n e r j a s i l : Prop := {
  tr_real : actual u b;
  tr_prior : arrival u b W;
  tr_safe : safe u b;
  tr_front : leads l u;
  tr_height : height (u++bits b)=(-1)%Z;
  tr_white : gapB b==1;
  tr_c : walk u 3%positive false c p false m;
  tr_low : low p=true;
  tr_d : walk (bits b) p false d q false n;
  tr_safe2 : safe ((c++d)++[sep]) q;
  tr_e : walk ((c++d)++[sep]) 3%positive false e r false j;
  tr_a : walk (bits q) r false a s false i;
  tr_rise : 4*tiny l+W < score ((e++a)++[sep]) s - score u b;
  tr_over : 13#8 < score ((e++a)++[sep]) s + (24#262144)
}.

Lemma arrival_pos {u b W} : arrival u b W -> 0<=W.
Proof.
  intros (x&k&v&t&c&p&m&d&n&_&_&_&U&C&_&_&_&R).
  rewrite R;exact (proj1 (reserve_two U C)).
Qed.

(* If two scans together exceed the allowed small increment, the second
   input is necessarily of total height -2.  Keep the discount and the
   unused displacement, which give sharp bounds also at H = 2 and 5. *)
Lemma white_rise {u b w0 c p m d q n e r j a s i l} :
  trial u b w0 c p m d q n e r j a s i l ->
  let v := (c++d)++[sep] in
  height (v++bits q)=(-2)%Z /\ low q=false /\
  exists beta,
    0 < beta /\ beta <= scale c /\
    (height u=2%Z -> beta==scale c /\ scale v==(1#2)*scale c) /\
    (height u=5%Z -> beta==(1#2)*scale c) /\
    let z := zeros v - loss 3%positive false c p false in
    energy v q + scale v == loss 3%positive false c p false + beta /\
    scale c<=z /\
    paid2 u b c p e a s ==
      2*beta-(1#2)*z+scale e*tailD r false a s-waste v e r /\
    paid2 u b c p e a s <=
      (3#2)*beta - (1#2)*((1-discount j)*(z+beta)+scale e).
Proof.
  intros Trial0 v.
  pose proof Trial0 as [_ Ar S L H G C K D T E A R _].
  pose proof (arrival_pos Ar). fold v in T,E.
  destruct (white_alignment D (gap_white _ G) ltac:(destruct b; discriminate))
    as [B [f [U [V [M P]]]]].
  pose proof (aligned_total _ _ _ e r a s H G C D M) as I.
  pose proof (aligned_energy c _ _ _ _ P) as Z.
  cbn zeta in I. fold v in I,Z.
  assert (0<=height c)%Z as Y.
  { pose proof (walk_height C). pose proof (cut_high _ _ S). lia. }
  assert (v=(c++(f++repeat sep n))++[sep]) as VV by now rewrite <-V.
  assert (height (v++bits q)=(-2)%Z) as J.
  { destruct (Z.eq_dec (height (v++bits q)) (-2)) as [J|J]; [assumption|].
    pose proof (cut_height _ _ T).
    pose proof (aligned_one v q c p f n e r a s j i l ltac:(lia) B E A VV U
      (prefix_copied _ _ _ _ _ _ C L) Y K Z) as O.
    pose proof (cut_EV _ _ S).
    pose proof (keep_margin C eq_refl (or_introl (cut_last _ _ S))).
    cbn zeta in I,O. unfold toll,fee,debt in I. exfalso. lra. }
  split; [exact J|]. split; [exact B|].
  exists (shift c f).
  split; [unfold shift; pose proof (signs (c++f)); lra|].
  split; [now apply shift_size|].
  pose proof (length_cut H D V) as N.
  split.
  { intros X. unfold shift. rewrite VV,!scale_app.
    destruct U as [->|[->| ->]]; cbn [height level] in N; try lia;
      assert (n=1%nat) as -> by lia; cbn [repeat scale]; split;ring. }
  split.
  { intros X. unfold shift. destruct U as [->|[->| ->]]; cbn [height level] in N; try lia.
    now rewrite app_nil_r. }
  destruct (aligned_two J E A Z) as [W X].
  cbn zeta. split; [exact Z|]. split.
  - pose proof (aligned_cut n _ Y K U) as O.
    cbn zeta in O. rewrite <-VV in O. unfold shift in W.
    pose proof (signs (c++f)); lra.
  - split; [exact I|]. unfold paid2. rewrite I.
    assert ((1-discount j)*shift c f<=waste v e r).
    { rewrite (app_assoc c f),cut_early in VV. rewrite VV in E |- *.
      eapply strip_margin. exact E. }
    lra.
Qed.

Lemma cap2 {u b w0 c p m d q n e r j a s i l} :
  trial u b w0 c p m d q n e r j a s i l ->
  let cost := paid2 u b c p e a s in
  cost <= (3#2)*scale c /\
  (height u=2%Z -> cost<=((1#2)+(3#4)*discount j)*scale c) /\
  (height u=5%Z -> cost<=(3#4)*discount j*scale c).
Proof.
  intros Trial0 cost.
  pose proof Trial0 as [_ _ _ _ _ _ _ _ _ _ E _ _ _].
  destruct (white_rise Trial0) as (_&_&beta&L&U&B&D&_&Z&_&W).
  cbn zeta in W,Z. fold cost in W.
  pose proof (signs c). pose proof (signs e). pose proof (discount_range j).
  split; [nra|]. split.
  - intro X. destruct (B X) as [F P].
    pose proof (walk_scale E) as O. cbn [factor] in O.
    rewrite P in O. rewrite F in W. nra.
  - intro X. rewrite (D X) in W. nra.
Qed.

Import Mark52 Zero52.

Lemma six_ones {p d q n} : low p=true -> walk (bits 63%positive) p false d q false n ->
  d=repeat sep 3 /\ q=xO (xO (xO p)).
Proof.
  intros L W. cbn [bits] in W.
  repeat match goal with T:walk _ _ _ _ _ _ _ |- _ =>
    inversion T; clear T; subst end; auto.
Qed.

Lemma cost_0001 b p y q u :
  walk (bits (xO (xO (xO (xI b))))) p false y q false u ->
  tailD p false y q <= 3 + (1#16)*remB (xO (xO (xO (xI b)))).
Proof.
  intro W. cbn [bits] in W.
  do 4 match goal with T:walk _ _ _ _ _ _ _ |- _ => inversion T; clear T; subst end.
  match goal with T:walk (bits _) _ _ _ _ _ _ |- _ =>
    pose proof (proj1 (tail_bounds T)) end.
  rewrite tail_0, !tail_J0, tail_J1, !rem_O, rem_I by assumption. lra.
Qed.

Lemma zero3_scaled p v e r a s j i :
  low p=true -> large p=true ->
  let q:=xO (xO (xO p)) in
  height (v++bits q)=(-2)%Z ->
  walk v 3%positive false e r false j -> walk (bits q) r false a s false i ->
  scale e * tailD r false a s <=
    3*scale v+(1#16)*(zeros v-energy v q-scale v).
Proof.
  intros L B q T E A.
  assert (tailD r false a s <= 3 + (1#16)*remB q).
  { unfold q in *. destruct p; try discriminate. eapply cost_0001; eassumption. }
  pose proof (cut_bounds E).
  pose proof (rem0 q). rewrite (height_two T). nra.
Qed.

Lemma all_ones {u b} : height (u++bits b)=(-1)%Z -> gapB b==1 ->
  forall r, (num r+1)*2^(-height u)==2 -> b=r.
Proof.
  intros H G r R. pose proof (cut_len H). rewrite <-scale_height in R.
  pose proof (signs u). unfold gapB in G.
  assert (num b==num r) as J by nra.
  change (Z.pos b*1=Z.pos r*1)%Z in J. lia.
Qed.

Import TagSum52.
(* At height five the two applications differ only in how they rule
   out small residuals. A second gain already gives the uniform cap. *)
Lemma cap5 {u b w0 c p m d q n e r j a s i l} :
  trial u b w0 c p m d q n e r j a s i l ->
  height u=5%Z ->
  let cost := paid2 u b c p e a s in
  cost<=(3#32)*scale c \/
    clean c /\ ((2<=rest (height c) p)%Z -> cost<=(9#32)*scale c).
Proof.
  intros Trial0 B cost.
  pose proof Trial0 as [_ _ _ _ H G C K D _ E A _ _].
  pose proof (proj2 (proj2 (cap2 Trial0)) B) as Q.
  pose proof (signs c).
  destruct j as [|j].
  2: left; unfold cost; cbn zeta in Q; cbn [discount] in Q; pose proof (discount_range j); nra.
  right. split.
  { pose proof (proj2 (walk_clean_iff E eq_refl) eq_refl) as Z.
    eapply clean_left. eapply clean_left. exact Z. }
  intro M. rewrite Zle_Qle in M. change (inject_Z 2) with (2%Q) in M.
  pose (v := (c++d)++[sep]). fold v in E.
  destruct (white_rise Trial0)
    as (X&_&beta&_&_&_&F&I&Z&W&_).
  cbn zeta in I,Z,W. fold v cost in I,Z,W.
  assert (b=63%positive) by (eapply all_ones; [exact H|exact G|now rewrite B]).
  subst b. destruct (six_ones K D) as [D1 D2].
  rewrite (F B) in I,W.
  assert (scale e*tailD r false a s <= 3*scale v+(1#16)*(zeros v-energy v q-scale v)) as P.
  { rewrite D2 in X,A |- *.
    eapply zero3_scaled; [exact K|exact (end_large C)|exact X|exact E|exact A]. }
  assert (scale v==(1#16)*scale c /\ zeros v==zeros c) as [O N].
  { unfold v. rewrite D1,!scale_app,!zeros_app. cbn [scale repeat zeros]; split; ring. }
  assert (0<=height c)%Z as Y by (pose proof (walk_height C); lia).
  pose proof (rest_weight c p Y K). pose proof (cut_bounds E). nra.
Qed.

Import Mark52 Zero52.

Lemma three_ones {p d q n} : low p=true -> walk (bits 7%positive) p false d q false n ->
  d=[bit (negb (low (Pos.div2 p)));sep] /\ n=1%nat /\
    q=xO (xO (Pos.div2_up (Pos.div2 p))).
Proof.
  intros L W. cbn [bits] in W.
  repeat match goal with T:walk _ _ _ _ _ _ _ |- _ =>
    inversion T; clear T; subst end. repeat split.
Qed.

Lemma residual_digit {c p} : (0<=height c)%Z -> low p=true -> large p=true ->
  let a := rest (height c) p in
  let f := bit (negb (low (Pos.div2 p))) in
  (f=d0 /\ (exists k, a=(2*k)%Z)) \/ (f=d1 /\ (exists k, a=(2*k+1)%Z)).
Proof.
  intros H L U a f.
  pose proof (rest_eq (height c) _ ltac:(lia) L) as R. fold a in R.
  replace (height c+2)%Z with (2+height c)%Z in R by lia.
  rewrite Z.pow_add_r in R by lia. change (2^2)%Z with 4%Z in R.
  destruct p as [[p|p|]|p|]; try discriminate; unfold f; cbn [Pos.div2 low negb bit].
  - left. split; [reflexivity|exists (Z.pos p+1-2^height c)%Z; lia].
  - right. split; [reflexivity|exists (Z.pos p-2^height c)%Z; lia].
  - left. split; [reflexivity|exists (1-2^height c)%Z; lia].
Qed.

Definition digit2 p := bit (negb (low (Pos.div2 p))).
Definition mid2 c p := (c++[digit2 p;sep])++[sep].
Definition zeros2 c p := zeros (mid2 c p) - loss 3%positive false c p false.
Lemma residual_two {c p} : (0<=height c)%Z -> low p=true -> large p=true ->
  exists k, zeros2 c p == (1+2*inject_Z k)*scale c /\
    ((digit2 p=d0 /\ rest (height c) p=(2*k)%Z) \/
     (digit2 p=d1 /\ rest (height c) p=(2*k+1)%Z)).
Proof.
  intros H L U.
  pose proof (rest_weight _ _ H L) as W.
  destruct (residual_digit H L U) as [[A [k E]]|[A [k E]]];
    exists k; split; try solve [unfold digit2; auto].
  all: unfold zeros2,mid2,digit2; rewrite !zeros_app,A; cbn [zeros];
    rewrite E, ?inject_Z_plus,inject_Z_mult in W;
    change (inject_Z 2) with (2%Q) in W.
  - lra.
  - change (inject_Z 1) with (1%Q) in W; lra.
Qed.

Lemma early_two {c p e r j l} :
  walk (mid2 c p) 3%positive false e r false j -> leads l c ->
  2*(1+discount j)*scale c <= 2*zeros (mid2 c p)+waste (mid2 c p) e r+4*tiny l.
Proof.
  intros E F.
  assert (mid2 c p = ((c++[digit2 p])++[sep])++repeat sep 1) as K
    by (unfold mid2; rewrite <- !app_assoc; reflexivity).
  rewrite K in E |- *.
  pose proof (early _ _ _ _ _ _ E (leads_add _ _ _ F)) as B.
  assert (scale [digit2 p]==2) as D by (unfold digit2; destruct (low (Pos.div2 p)); reflexivity).
  rewrite scale_app,D in B. lra.
Qed.

Lemma small_rest c p e r j l :
  leads l c -> low p=true -> large p=true -> (0<=height c)%Z ->
  walk (mid2 c p) 3%positive false e r false j ->
  zeros2 c p==scale c ->
  2*loss 3%positive false c p false+4*tiny l + waste (mid2 c p) e r <
    (3#2)*scale c ->
  rest (height c) p=1%Z /\ digit2 p=d1 /\ (0<j)%nat.
Proof.
  intros F K G H E Z L.
  destruct (residual_two H K G) as [k [P M]].
  pose proof (signs c).
  assert (k=0)%Z.
  { destruct (Z_lt_ge_dec k 0).
    - assert (k<= -1)%Z as B by lia. rewrite Zle_Qle in B.
      change (inject_Z (-1)) with ((-1)%Q) in B. exfalso; nra.
    - destruct (Z.eq_dec k 0);[assumption|].
      assert (1<=k)%Z as B by lia. rewrite Zle_Qle in B.
      change (inject_Z 1) with (1%Q) in B. exfalso; nra. }
  subst k. destruct M as [[A B]|[A B]].
  - exfalso. replace (mid2 c p) with (c++d0::sep::repeat sep 1) in E,L
      by (unfold mid2; rewrite A,<-app_assoc; reflexivity).
    pose proof (a_zero_waste F E H K B). unfold tiny in L; lra.
  - split; [lia|]. split; [exact A|].
    destruct j; [|lia]. exfalso. pose proof (early_two E F) as T.
    pose proof (proj2 (cut_margin (ex_intro _ _ eq_refl) E) eq_refl).
    cbn [discount] in T. unfold zeros2 in Z. lra.
Qed.

Lemma raised2 {u b w0 c p m d q n e r j a s i l} :
  trial u b w0 c p m d q n e r j a s i l ->
  height u=2%Z ->
  let t := rest (height c) p in
  let cost := paid2 u b c p e a s in
  (t=1%Z /\ digit2 p=d1 /\ (0<j)%nat /\ cost<=(19#32)*scale c) \/
  ((2<=t)%Z /\ j=O /\ cost<=(5#4)*scale c).
Proof.
  intros Trial0 B t cost.
  pose proof Trial0 as [_ Ar S L H G C K D T E A R _].
  pose (v := (c++d)++[sep]). pose proof (arrival_pos Ar). fold v in T,E.
  pose proof (proj1 (proj2 (cap2 Trial0)) B) as U0.
  destruct (white_rise Trial0)
    as (X&_&beta&_&_&Gain2&_&I&Z&W&P).
  cbn zeta in I,Z,W,P,U0. fold v cost in I,Z,W,P,U0.
  assert (b=7%positive) by (eapply all_ones; [exact H|exact G|now rewrite B]).
  subst b. destruct (three_ones K D) as [D1 [D2 _]]. subst n.
  rewrite (proj1 (Gain2 B)) in I,W,P.
  pose proof (discount_range j).
  pose proof (cut_bounds E).
  pose proof (cut_bounds C).
  assert (2*loss 3%positive false c p false+4*tiny l<cost) as Y.
  { pose proof (cut_EV _ _ S).
    pose proof (keep_margin C eq_refl (or_introl (cut_last _ _ S))).
    unfold cost,paid2,toll,fee,debt. lra. }
  assert (0<cost).
  { pose proof (loss_basic C).
    assert (0<tiny l) by apply (proj1 (signs _)); lra. }
  assert (0<=height c)%Z as HC by (pose proof (walk_height C); lia).
  pose proof (end_large C) as LC.
  assert (v=mid2 c p) as VM by (unfold v; now rewrite D1).
  destruct (residual_two HC K LC) as (k&M&N).
  unfold zeros2 in M. rewrite <-VM in M.
  destruct (Z_le_gt_dec k 0) as [K0|K0].
  - left. rewrite Zle_Qle in K0. change (inject_Z 0) with (0%Q) in K0.
    pose proof (aligned_two X E A I) as J.
    assert (zeros v-loss 3%positive false c p false==scale c) as Z0 by nra.
    destruct J as [_ J]. fold v in J. rewrite Z0 in J,W.
    pose proof (small_rest c p e r j l (prefix_copied _ _ _ _ _ _ C L) K LC HC
      ltac:(now rewrite <-VM) ltac:(unfold zeros2; now rewrite <-VM) ltac:(rewrite <-VM; lra))
      as (B0&B1&B2).
    repeat split; try assumption.
    destruct j as [|j]; [lia|]. cbn [discount] in U0. pose proof (discount_range j); nra.
  - right. assert (1<=k)%Z as K1 by lia.
    split; [unfold t; destruct N as [[_ N]|[_ N]]; lia|].
    destruct j; [cbn [discount] in U0; split; [reflexivity|lra]|].
    exfalso. rewrite Zle_Qle in K1. change (inject_Z 1) with (1%Q) in K1.
    assert (3*scale c<=zeros v-loss 3%positive false c p false) by nra.
    cbn [discount] in P. pose proof (discount_range j); nra.
Qed.

Import Barrier52 TagSum52 Mark52 Zero52.

Lemma odd_gap {x p j y q k u} : walk x p j y q k u ->
  k=false -> low q=true -> forall b, x=bits b ->
  (j=true /\ b=xH) \/ scale (bits b)<=4*(gapB b-1).
Proof.
  induction 1; intros F L [b|b|] E; cbn [bits] in E; try discriminate; subst k.
  1: destruct b as [b|b|]; cbn [bits] in E; try discriminate.
  all: inversion E; subst x; clear E.
  all: try match goal with H:walk [] _ _ _ _ _ _ |- _ =>
    inversion H; subst; discriminate end.
  all: try solve [left; auto].
  all: right; destruct (IHwalk eq_refl L b eq_refl) as [[D ->]|G]; try discriminate;
    rewrite ?gap_I,?gap_O,?gap_H; cbn [bits scale]; lra.
Qed.

Lemma zeros_strict u : In d0 u -> 0 < zeros u.
Proof.
  intros I. apply in_split in I as [v [w ->]].
  rewrite zeros_app. cbn [zeros]. pose proof (signs v). pose proof (signs w). nra.
Qed.

Lemma odd_source {u b p d q n} : safe u b -> In d0 u ->
  walk (bits b) p false d q false n -> low q=true ->
  height (u++bits b)=(-2)%Z.
Proof.
  intros S Z W L. destruct (odd_gap W eq_refl L _ eq_refl) as [[? _]|G];
    [discriminate|].
  pose proof (cut_height _ _ S).
  destruct (Z.eq_dec (height (u++bits b)) (-2)) as [A|A]; [exact A|].
  assert (height (u++bits b)=(-1)%Z) as E by lia.
  pose proof (cut_EV _ _ S). pose proof (zeros_strict _ Z).
  pose proof (height_one E). pose proof (cut_len E).
  pose proof (signs u). exfalso; nra.
Qed.

(* A suffix read entirely in J, ending with the high 1 of the input.
   w is the output, not including the T written when entering J. *)
Inductive trail : positive -> list letter -> positive -> Prop :=
| tr_end p : large p=true -> trail p [] (Pos.pred_double p)
| tr_zero p w q : large p=true -> trail (Pos.div2 p) w q ->
    trail p (bit (low p)::w) q.

Definition last_run w := repeat d0 (length (w:list letter))++[d1].
Lemma split_odd {x p j y q k u} :
  walk x p j y q k u -> k=false -> low q=true -> ~In sep x ->
  (x=[] /\ y=[] /\ j=false /\ p=q /\ u=O) \/
  (j=true /\ x=last_run y /\ u=1%nat /\ trail p y q) \/
  (exists a c r w n, x=a++d0::last_run w /\ y=c++sep::w /\ u=S n /\
     walk a p j c r false n /\ trail r w q).
Proof.
  induction 1; intros F L I; cbn [In] in I.
  1: left; auto.
  1,5: exfalso; apply I; left; reflexivity.
  all: destruct (IHwalk F L ltac:(tauto))
    as [(->&->&E&<-&->)|[(E&A&->&T)|(a&c&r&w&n&->&->&->&W&T)]];
    try discriminate.
  all: try solve [right;right;
    exists (d1::d1::a),(sep::c),r,w,(S n);
    repeat split;[cbn [app]; econstructor; eassumption|exact T]].
  all: try solve [right;right;eexists (_::a),(_::c),r,w,n;
    repeat split;[cbn [app]; econstructor; eassumption|exact T]].
  all: try solve [right;right; exists (d1::a),c,r,w,(S n);
    repeat split;[cbn [app]; econstructor; eassumption|exact T]].
  - right;right. exists [],[],p,y,O. split; [now rewrite A|].
    repeat split; [constructor; assumption|assumption].
  - right;left. repeat split. constructor;assumption.
  - right;left. split;[reflexivity|]. split;[now rewrite A|]. split;[reflexivity|].
    constructor;assumption.
Qed.

Lemma last_odd {b p d q u} : walk (bits b) p false d q false u -> low q=true ->
  exists a c r w n, bits b=a++d0::last_run w /\ d=c++sep::w /\ u=S n /\
    walk a p false c r false n /\ trail r w q.
Proof.
  intros W L. destruct (split_odd W eq_refl L (bits_only b))
    as [[N _]|[[N _]|R]]; [destruct b;discriminate|discriminate|exact R].
Qed.

Lemma trail_loss {r w q} : trail r w q -> loss r true w q false == scale w.
Proof.
  induction 1.
  - rewrite loss_J1,loss_nil; reflexivity.
  - rewrite loss_J0 by assumption. rewrite IHtrail. now destruct (low p).
Qed.
Lemma trail_plain {r w q} : trail r w q -> ~In sep w.
Proof.
  induction 1; cbn [In];[tauto|]. destruct (low p); intuition discriminate.
Qed.

Definition top w := scale w - zeros w.
Lemma plain_mass w : ~In sep w -> mass w+1==scale w.
Proof.
  induction w as [|[| |] w IH]; cbn [In mass scale]; intros H; try tauto;
  [reflexivity|specialize (IH ltac:(tauto)); lra|specialize (IH ltac:(tauto)); lra].
Qed.
Lemma clean_top w f : ~In sep w -> clean_from f w ->
  top w==1 \/ (digit f=false /\ top w==2).
Proof.
  unfold top. revert f. induction w as [|[| |] w IH];
    intros f N M; cbn [In] in N; cbn [clean_from scale zeros] in *; [left; reflexivity|tauto| |].
  - destruct (IH Zeroed ltac:(tauto) M) as [U|[U _]]; [left; lra|discriminate].
  - destruct M as [K M]. destruct (IH One ltac:(tauto) M) as [U|[U _]];
      [right; split; [exact K|lra]|discriminate].
Qed.

Definition through v w := (v++sep::w)++[sep].
Lemma trail_debt {v w r q} :
  trail r w q -> debt (through v w) q == loss 3%positive false v r false.
Proof.
  intro T. unfold through,debt. rewrite source_E,source_V,scale_app,
    (loss_cat r false),loss_0,(trail_loss T).
  assert (low q=true) as L by (induction T; auto using odd_pred).
  unfold tip; rewrite L; cbn [scale]; ring.
Qed.

Lemma trail_weight {v w q} :
  height (through v w++bits q)=(-1)%Z -> gapB q==1 ->
  zeros v==debt (through v w) q + (1#2)*scale v*top w.
Proof.
  intros H G. unfold debt,floorV,tip. rewrite (height_one H),G,(gap1_low _ G).
  unfold through,top. rewrite !zeros_app,!scale_app; cbn [zeros scale]; ring.
Qed.

Lemma trail_score {v w q} : ~In sep w ->
  height (through v w++bits q)=(-1)%Z -> gapB q==1 ->
  score (through v w) q == mass v - zeros v +
    (1#2)*scale v*(top w-1)+(5#2)*debt (through v w) q.
Proof.
  intros N H G. rewrite (score_white H G).
  unfold through,top. rewrite !mass_app, !zeros_app. cbn [mass zeros].
  pose proof (plain_mass _ N) as A.
  rewrite <-A. ring.
Qed.

Lemma trail_tip {r w q} : trail r w q -> clean w -> (1#2)*top w <= tip r.
Proof.
  intros T K. destruct (clean_top _ _ (trail_plain T) K) as [E|[_ E]].
  - rewrite E. unfold tip. destruct (low r);lra.
  - rewrite E. unfold tip. destruct (low r) eqn:L;[lra|exfalso].
    inversion T; subst; [discriminate|]. rewrite L in *.
    match goal with U:trail _ _ _ |- _ =>
      destruct (clean_top _ Zeroed (trail_plain U) K) as [F|[F _]]
    end; [unfold top in E,F;cbn [bit zeros scale] in E;lra|discriminate].
Qed.

Lemma clean_through {v w} : clean (through v w) -> clean v /\ clean w.
Proof.
  intro C. apply clean_left in C. split; [eapply clean_left; eassumption|].
  apply clean_right in C. exact (@clean_right [sep] _ _ C).
Qed.

Lemma no_gain_shape {x p y q} :
  walk x p false y q false O -> ~In sep x ->
  (x=[] /\ y=[] /\ p=q) \/
  (x=[d1] /\ y=[digit2 p] /\ low q=false).
Proof.
  intros W I. destruct (no_gain W eq_refl I eq_refl) as [_ [K|[-> [_ [L _]]]]];
    [left;exact K|right]. inversion W;subst;
    match goal with D:walk [] _ _ _ _ _ _ |- _ => inversion D;subst;auto end.
Qed.

Lemma no_gain_rest {c p x y r w q} :
  (0<=height c)%Z -> low p=true -> large p=true ->
  walk x p false y r false O -> ~In sep x -> trail r w q ->
  let z := through (c++y) w in
  height (z++bits q)=(-1)%Z -> gapB q==1 -> clean w ->
  (rest (height c) p<=1)%Z /\
  (x=[] -> rest (height c) p=1%Z) /\
  (1#2)*scale (c++y)*top w <= scale c.
Proof.
  intros H L B W N T z V G K.
  pose proof (trail_weight V G) as A.
  rewrite (trail_debt T), (loss_cat p false),
    (proj2 (loss_basic W) eq_refl),zeros_app,scale_app in A.
  pose proof (rest_weight c p H L) as R.
  pose proof (signs c) as M.
  pose proof (trail_tip T K) as P.
  pose proof (integral_step (rest (height c) p)) as D.
  assert ((2<=rest (height c) p)%Z -> 2<=inject_Z (rest (height c) p)) as J.
  { intro J. rewrite Zle_Qle in J. exact J. }
  rewrite scale_app.
  destruct (no_gain_shape W N) as [[-> [-> <-]]|[-> [-> E]]].
  - cbn [scale zeros] in A|-*. unfold tip in P; rewrite L in P.
    assert (rest (height c) p=1%Z).
    { destruct (clean_top _ _ (trail_plain T) K) as [D1|[_ D1]]; rewrite D1 in A;
      destruct (Z_le_gt_dec 2 (rest (height c) p)) as [U|U];
        [specialize (J U); exfalso; nra| |specialize (J U); exfalso; nra|].
      all: destruct D as [D|D];[exfalso; nra|].
      all: change (inject_Z 1 <= inject_Z (rest (height c) p)) in D; rewrite <- Zle_Qle in D; lia. }
    repeat split; [lia|auto|nra].
  - unfold tip in P;rewrite E in P.
    destruct (residual_digit H L B) as [[F [k Y]]|[F [k Y]]];fold (digit2 p) in F;
      rewrite F in A|-*; cbn [scale zeros] in A|-*; repeat split; try discriminate; try nra.
    all: destruct (Z_le_gt_dec 2 (rest (height c) p)) as [U|U]; [specialize (J U)|lia].
    all: exfalso; nra.
Qed.

(* Finite descending induction for the three clipped tail estimates. *)

Module TagTail52.
Import Tag52 TagBounds52 TagHistory52 TagSum52.
Local Open Scope list_scope.

Definition unit (h:Z) := 2^(-h).
Definition clip (j h:Z) := if (h<=?j)%Z then unit j else unit h.
Fixpoint tally (f:Z->Q) (h:Z) x : Q :=
  match x with
  | [] => 0
  | sep::r => tally f (h+1) r
  | _::r => f h + tally f (h-1) r
  end.
Lemma unit_pos h : 0<unit h.
Proof. exact (pow_pos (-h)). Qed.
Lemma unit_step h : unit (h+1) == (1#2)*unit h.
Proof.
  unfold unit. replace (-(h+1))%Z with ((-h)+ -1)%Z by lia. apply pow_back.
Qed.
Lemma unit_down h : unit (h-1) == 2*unit h.
Proof.
  unfold unit. replace (-(h-1))%Z with ((-h)+1)%Z by lia. apply pow_step.
Qed.

Lemma clip_step j h :
  clip j h == clip (j+1) h + inject_Z (if (h<=?j)%Z then 1 else 0)*unit (j+1).
Proof.
  unfold clip. destruct (h<=?j)%Z eqn:E;destruct (h<=?j+1)%Z eqn:F;
    rewrite ?Z.leb_le,?Z.leb_gt in *;try lia.
  - rewrite unit_step. change (inject_Z 1) with (1%Q);ring.
  - replace h with (j+1)%Z by lia. change (inject_Z 0) with (0%Q);ring.
  - change (inject_Z 0) with (0%Q);ring.
Qed.

Lemma tally_step j h x :
  tally (clip j) h x == tally (clip (j+1)) h x + inject_Z (below j h x)*unit (j+1).
Proof.
  revert h. induction x as [|[| |] x IH];intro h;cbn [tally below].
  - change (inject_Z 0) with (0%Q);ring.
  - apply IH.
  - rewrite IH,clip_step,inject_Z_plus;ring.
  - rewrite IH,clip_step,inject_Z_plus;ring.
Qed.
Lemma tally_top j h x : (h+Z.of_nat (length x)<=j)%Z ->
  tally (clip j) h x == inject_Z (below j h x)*unit j.
Proof.
  revert h. induction x as [|[| |] x IH]; intros h H;cbn [tally below];
    cbn [length] in H.
  - change (inject_Z 0) with (0%Q);ring.
  - apply IH;lia.
  - rewrite IH by lia; unfold clip at 1;
    rewrite (proj2 (Z.leb_le h j) ltac:(lia)),inject_Z_plus;
    change (inject_Z 1) with (1%Q);ring.
  - rewrite IH by lia; unfold clip at 1;
    rewrite (proj2 (Z.leb_le h j) ltac:(lia)),inject_Z_plus;
    change (inject_Z 1) with (1%Q);ring.
Qed.

Definition cube (j:Z) := ((j+2)*(j+2)*(j+2))%Z.
Definition poly (j:Z) :=
   (cube j + 3*(j+2)*(j+2) + 9*(j+2)+13)%Z.
Definition reserve j := (21#4)*inject_Z (poly j)*unit j.

Lemma room_cube j : (15<=j -> 4*room j<=21*cube j)%Z.
Proof.
  intros J. unfold room,cap,cube.
  remember (j+2)%Z as m. assert (17<=m)%Z by lia.
  assert (2*(m*(9*m+25)/2) <= m*(9*m+25))%Z by lia.
  assert (2*(m*(9*m+25))<=21*m*m)%Z by nia.
  assert (4*(m*(9*m+25)/2)<=21*m*m)%Z by lia.
  replace (4*(m*(m*(9*m+25)/2)))%Z with ((4*(m*(9*m+25)/2))*m)%Z by ring.
  replace (21*(m*m*m))%Z with (21*m*m*m)%Z by ring.
  apply Z.mul_le_mono_nonneg_r;lia.
Qed.

Lemma reserve_step j :
  reserve j == reserve (j+1)+(21#4)*inject_Z (cube j)*unit (j+1).
Proof.
  assert ((poly (j+1)+cube j)%Z=(2*poly j)%Z) as E
    by (unfold poly,cube;ring).
  pose proof (f_equal inject_Z E) as F.
  rewrite inject_Z_plus,inject_Z_mult in F.
  unfold reserve. rewrite unit_step.
  transitivity ((21#4)*(inject_Z (poly (j+1))+inject_Z (cube j))*((1#2)*unit j)).
  - rewrite F. change (inject_Z 2) with (2%Q). ring.
  - ring.
Qed.

Lemma clip_upper x n j : (15<=j)%Z -> (Z.of_nat (length x)<=j+Z.of_nat n)%Z ->
  (forall k, (15<=k -> below k 0 x<=room k)%Z) -> tally (clip j) 0 x <= reserve j.
Proof.
  intros J T N. revert j J T.
  induction n as [|n IH]; intros j J T;
    pose proof (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ 4 ltac:(lia) (N j J))
      (room_cube j J)) as E;
    rewrite Zle_Qle,!inject_Z_mult in E;
    change (inject_Z 4) with (4%Q) in E;change (inject_Z 21) with (21%Q) in E.
  - rewrite tally_top by lia. unfold reserve.
    apply Qmult_le_compat_r; [|pose proof (unit_pos j);lra].
    assert (cube j<=poly j)%Z as V by (unfold poly;nia).
    rewrite Zle_Qle in V; lra.
  - rewrite tally_step,reserve_step. apply Qplus_le_compat.
    + apply IH;lia.
    + apply Qmult_le_compat_r;[lra|pose proof (unit_pos (j+1));lra].
Qed.

Definition extra_price := clip 19.
Lemma extra_upper {p s} : bounded (p++s) -> tally extra_price 0 p <= 1#8.
Proof.
  intros [A _]. apply Qle_trans with (reserve 19); [|vm_compute;discriminate].
  eapply (clip_upper _ (length p)); [lia|lia|].
  intros k K; apply (A k p s); [lia|reflexivity].
Qed.
End TagTail52.

(* Charge each maximal 1(T1)* chain just once and pay any excess
   using the single clipped price. *)

Module TagPay52.
Import Tag52 TagBounds52 TagHistory52 TagSum52 TagTail52.
Local Open Scope list_scope.

Lemma clip_pos j h : 0<clip j h.
Proof. unfold clip;destruct (h<=?j)%Z;apply unit_pos. Qed.
(* Up to height 14 one head pays for the whole chain; 15..18
   use the same clipped price 2^-19. At height >=19 it pays in full. *)
Lemma fee h n : (0<=n<=L h)%Z -> (-1<=h)%Z ->
  (inject_Z n-146)*unit h <= inject_Z n * extra_price h.
Proof.
  intros [A B] H. pose proof (unit_pos h) as U.
  rewrite Zle_Qle in A. change (inject_Z 0) with (0%Q) in A.
  destruct (Z_le_gt_dec h 14) as [D|D].
  - assert (n<=146)%Z as P by (unfold L in B;destruct (h<?0)%Z;lia).
    rewrite Zle_Qle in P. change (inject_Z 146) with (146%Q) in P.
    unfold extra_price. pose proof (clip_pos 19 h). nra.
  - unfold extra_price,clip. destruct (h<=?19)%Z eqn:E;[|lra].
    apply Z.leb_le in E.
    assert (h=15 \/ h=16 \/ h=17 \/ h=18 \/ h=19)%Z as F by lia.
    destruct F as [->|[->|[->|[->| ->]]]]; rewrite Zle_Qle in B;
      match type of B with _ <= inject_Z (L ?k) =>
        let m:=eval vm_compute in (inject_Z (L k)) in
        let u:=eval vm_compute in (unit k) in
        change (inject_Z (L k)) with m in B; change (unit k) with u
      end; change (unit 19) with (1#524288); lra.
Qed.

Definition ended x :=
  match x with sep::d1::_ => False | _ => True end.
Lemma strip : forall x, exists k r, d1::x=chain k++d1::r /\ ended r.
Proof.
  fix IH 1. intros [|[| |] x].
  - exists O,[];split;[reflexivity|exact I].
  - destruct x as [|[| |] x]; try (eexists O,_;split;[reflexivity|exact I]).
    destruct (IH x) as (k&r&E&G). exists (S k),r;split;auto.
    change (d1::sep::d1::x=d1::sep::chain k++d1::r). now rewrite E.
  - exists O,(d0::x);split;[reflexivity|exact I].
  - exists O,(d1::x);split;[reflexivity|exact I].
Qed.

Definition balance x := mass x-zeros x-146*heads x.
Lemma start_after r : ended r -> starts One r==heads r.
Proof.
  unfold heads;destruct r as [|[| |] r];try reflexivity.
  destruct r as [|[| |] r];try reflexivity;contradiction.
Qed.
Lemma chain_bal k r : ended r ->
  balance (chain k++d1::r) ==
   (inject_Z (Z.of_nat k+1)-146)+2*balance r.
Proof.
  intro H. induction k.
  - change (balance (d1::r)==1-146+2*balance r).
    unfold balance,heads;cbn [starts zeros mass head_cost]. rewrite start_after by auto.
    unfold heads;ring.
  - replace (Z.of_nat (S k)+1)%Z with (1+(Z.of_nat k+1))%Z by lia.
    rewrite inject_Z_plus. change (inject_Z 1) with (1%Q).
    transitivity (1+balance (chain k++d1::r)); [|rewrite IHk;ring].
    change (balance (d1::sep::chain k++d1::r)==1+balance (chain k++d1::r)).
    destruct k;unfold balance,heads;cbn [chain repeat concat app mass zeros starts head_cost afterT];ring.
Qed.

Lemma chain_tally h k r :
  tally extra_price h (chain k++d1::r) ==
    inject_Z (Z.of_nat k+1)*extra_price h+tally extra_price (h-1) r.
Proof.
  induction k.
  - change (extra_price h+tally extra_price (h-1) r==
      1*extra_price h+tally extra_price (h-1) r);ring.
  - change (chain (S k)++d1::r) with (d1::sep::chain k++d1::r).
    cbn [tally].
    replace (h-1+1)%Z with h by lia. rewrite IHk.
    replace (Z.of_nat (S k)+1)%Z with (1+(Z.of_nat k+1))%Z by lia.
    rewrite (inject_Z_plus 1 (Z.of_nat k+1)). change (inject_Z 1) with (1%Q). ring.
Qed.
Lemma chain_height k : height (chain k)=0%Z.
Proof.
  induction k;[reflexivity|]. change ((-1+(1+height (chain k)))%Z=0%Z);lia.
Qed.

Definition priced (h:Z) x :=
  forall p k r, x=p++chain k++d1::r ->
    (-1<=h+height p /\ Z.of_nat k+1<=L (h+height p))%Z.
Lemma priced_after {h x} p r : priced h x -> x=p++r -> priced (h+height p) r.
Proof.
  intros A -> q k b E. subst r.
  specialize (A (p++q) k b ltac:(now rewrite <-app_assoc)).
  now rewrite height_app,Z.add_assoc in A.
Qed.

Lemma pay n : forall h x, (length x<=n)%nat -> priced h x ->
  balance x * unit h <= tally extra_price h x.
Proof.
  induction n as [|n IH];intros h [|[| |] x] N A;cbn [length] in N; try lia.
  1,2: unfold balance,heads;cbn [mass zeros starts tally];lra.
  - pose proof (priced_after [sep] x A eq_refl) as C.
    specialize (IH (h+1)%Z x ltac:(lia) C).
    rewrite unit_step in IH. unfold balance,heads in *.
    cbn [starts mass zeros afterT tally];lra.
  - pose proof (priced_after [d0] x A eq_refl) as C.
    replace (h+height [d0])%Z with (h-1)%Z in C by (cbn [height level];lia).
    specialize (IH (h-1)%Z x ltac:(lia) C).
    rewrite unit_down in IH.
    assert (starts Zeroed x==heads x) as U by (destruct x as [|[| |] x];reflexivity).
    assert (0<=extra_price h) as E.
    { unfold extra_price. pose proof (clip_pos 19 h);lra. }
    unfold balance in *. unfold heads at 1. cbn [starts mass zeros tally]. rewrite U. lra.
  - destruct (strip x) as (k&r&D1&B).
    pose proof (A [] k r D1) as [V K]. cbn [height] in V,K.
    rewrite Z.add_0_r in V,K.
    pose proof (fee h (Z.of_nat k+1) ltac:(lia) V) as P.
    apply (priced_after (chain k++[d1]) r) in A.
    2: now rewrite <-app_assoc.
    rewrite height_app,chain_height in A. cbn [height level] in A.
    replace (h+(0+(-1+0)))%Z with (h-1)%Z in A by lia.
    assert (length r<=n)%nat as U.
    { apply (f_equal (@length _)) in D1. rewrite length_app in D1.
      cbn [length] in D1;lia. }
    specialize (IH (h-1)%Z r U A).
    rewrite unit_down in IH.
    rewrite D1,chain_tally,chain_bal by auto. lra.
Qed.

Lemma priced_prefix {p s} : proper 0 (p++s) -> bounded (p++s) -> priced 0 p.
Proof.
  intros P [_ W] q k r ->.
  rewrite <-!app_assoc in P,W. cbn [app] in P,W.
  split.
  - destruct k.
    + exact (P q d1 (r++s) eq_refl).
    + exact (P q d1 (sep::chain k++d1::r++s) eq_refl).
  - exact (W q k (r++s) eq_refl).
Qed.

Theorem bounded_146 {p s} :
  proper 0 (p++s) -> bounded (p++s) ->
  mass p - zeros p <= 146*heads p + (1#8).
Proof.
  intros H B.
  pose proof (pay (length p) 0 p (Nat.le_refl _) (priced_prefix H B)).
  pose proof (extra_upper B). unfold balance in *.
  change (unit 0) with (1%Q) in *. lra.
Qed.

Theorem history_146 {x n p s} :
  seed x -> history x n (p++s) -> proper 0 (p++s) ->
  mass p - zeros p <= 146*heads p + (1#8).
Proof.
  intros A H P. exact (bounded_146 P (history_bounded A H P)).
Qed.

End TagPay52.

Import Barrier52 TagSum52 Mark52 Zero52.

Lemma odd_height {z q W} : arrival z q W -> gapB q==1 ->
  exists g, height z=(3*Z.of_nat g-1)%Z.
Proof.
  intros (x&k&u&b&c&p&m&d&n&S&M&N&U&C&L&D&->&_) G.
  pose proof (odd_source U (history_zero S M N) D (gap1_low _ G)).
  pose proof (walk_height C).
  pose proof (walk_height D).
  exists (m+n)%nat. rewrite height_app in H. rewrite !height_app; cbn [height level]; lia.
Qed.

Lemma paid_last {u b c p m x y r w q j} :
  safe u b -> height (u++bits b)=(-2)%Z ->
  walk u 3%positive false c p false m -> low p=true ->
  bits b=x++d0::last_run w -> walk x p false y r false j -> trail r w q ->
  let z:=through (c++y) w in
  height (z++bits q)=(-1)%Z -> gapB q==1 -> clean z ->
  (m=O -> clean c -> (2<=rest (height u) p)%Z) ->
  (0<m+j)%nat /\
  ((1#2)*scale (c++y)*top w <= debt z q \/
     7*((1#2)*scale (c++y)*top w) <= reserve u b c p).
Proof.
  intros S E C L B Y T z H G K A.
  destruct (clean_through K) as [V F].
  assert (~In sep x) as N by (intro I; apply (bits_only b);rewrite B,in_app_iff;auto).
  destruct j.
  - assert (0<=height c)%Z as Hc by
      (pose proof (walk_height C);pose proof (cut_high _ _ S);lia).
    destruct (no_gain_rest Hc L (end_large C) Y N T H G F)
      as [R [R0 P]].
    destruct m as [|m].
    + specialize (A eq_refl (clean_left _ _ _ V)).
      assert (height c=height u) as D by (pose proof (walk_height C);lia).
      rewrite D in R. lia.
    + split; [lia|right].
      assert (low b=true \/ (0<=height c)%Z /\ low p=true /\ rest (height c) p=1%Z) as J.
      { destruct (no_gain_shape Y N) as [[I _]|[I _]].
        - right; auto.
        - left; rewrite I in B;destruct b;try reflexivity;discriminate. }
      rewrite (full_reserve c _ E J).
      pose proof (walk_scale C) as B1. cbn [factor discount] in B1.
      pose proof (discount_range m). pose proof (signs u).
      nra.
  - split; [lia|left]. unfold z.
    rewrite (trail_debt T),(loss_cat p false),scale_app.
    pose proof (trail_tip T F) as P.
    pose proof (loss_lower Y eq_refl N ltac:(discriminate)) as R.
    pose proof (proj1 (loss_basic C)).
    pose proof (signs y). pose proof (signs c).
    assert (scale y*((1#2)*top w)<=loss p false y r false) as B1 by nra.
    nra.
Qed.

Lemma clean_source {z q W} :
  arrival z q W -> height (z++bits q)=(-1)%Z -> gapB q==1 -> clean z ->
  let budget:=2*debt z q+W in
  (5<=height z)%Z /\ 0<=W /\
  exists v w, z=through v w /\ ~In sep w /\ leads 18 v /\
     zeros v <= budget /\ score z q + W <= mass v - zeros v + (9#4)*budget.
Proof.
  intros (x&k&u&b&c&p&m&d&n&S&M&N&U&C&L&D&->&B0) H G K budget.
  pose proof (odd_source U (history_zero S M N) D (gap1_low _ G)) as E.
  destruct (last_odd D (gap1_low _ G)) as (a&y&r&w&j&B&->&->&Y&T).
  unfold budget; clear budget. rewrite (app_assoc c y) in H,K|-*.
  fold (through (c++y) w) in H,K|-*.
  destruct (paid_last U E C L B Y T H G K
     ltac:(intro e; subst m; exact (proj2 (safe_barrier S M N U C)))) as [J F].
  split.
  - pose proof (walk_height C) as HC.
    pose proof (walk_height D) as HD.
    rewrite height_app in E. rewrite height_app in HD.
    unfold through. rewrite !height_app. cbn [height level] in *; lia.
  - assert (0<=debt (through (c++y) w) q).
    { rewrite (trail_debt T),(loss_cat p false).
      pose proof (loss_basic C).
      pose proof (loss_basic Y). pose proof (signs c). nra. }
    pose proof (proj1 (reserve_two U C)) as Q.
    split;[lra|]. exists (c++y),w.
    split; [reflexivity|]. split; [exact (trail_plain T)|].
    split; [apply leads_add; eapply prefix_copied; [exact C|exact (cut_leads _ _ U)]|].
    pose proof (trail_weight H G) as Z.
    pose proof (trail_score (trail_plain T) H G) as A.
    destruct (clean_top _ _ (trail_plain T) (proj2 (clean_through K)))
      as [X|[_ X]];rewrite X in F,Z,A;
      pose proof (signs (c++y)); destruct F;split;lra.
Qed.

(* With no gain the last block may start with one short step. *)
Definition cushion p j := if j:bool then 1 else if low p then 0 else (1#2).
Lemma last_zeros w : ~In sep w -> forall p j y q,
  walk (w++[sep]) p j y q false O -> zeros y + cushion p j <= scale y.
Proof.
  induction w as [|[| |] w IH]; intros N p j y q W; cbn [app] in W; cbn [In] in N.
  - inversion W; subst;
      match goal with D:walk [] _ _ _ _ _ _ |- _ => inversion D;subst end;
      unfold cushion; destruct (low p);cbn [bit zeros scale]; lra.
  - tauto.
  - inversion W;subst; match goal with D:walk (w++[sep]) _ _ _ _ _ O |- _ =>
      pose proof (IH ltac:(tauto) _ _ _ _ D) end;
      unfold cushion in *; destruct (low p); cbn [bit zeros scale]; lra.
  - inversion W;subst; match goal with D:walk (w++[sep]) _ _ _ _ _ O |- _ =>
      pose proof (IH ltac:(tauto) _ _ _ _ D) end;
      unfold cushion in *; cbn [low] in *;
      match goal with |- context [negb (low ?b)] => destruct (low b) end;
      cbn [bit negb zeros scale]; lra.
Qed.

Lemma fee_zeros {v y q} :
  leads 18 v -> proper 0 v -> (exists a, v=a++[sep]) ->
  walk v 3%positive false y q false O -> zeros y<=4*tiny 18 + 2*zeros v.
Proof.
  intros L P E C. pose proof (Fee52.fee_bound L P E C) as J.
  pose proof (walk_height C) as H.
  pose proof (start_cut C P E) as K.
  pose proof (proj1 (step_cut C E)) as A.
  assert (height y=height v) as Y by lia.
  pose proof (rest_weight y q ltac:(lia) A) as R.
  pose proof (proj2 (loss_basic C) eq_refl) as V.
  pose proof (walk_scale C) as T. cbn [discount factor] in T.
  assert (scale y==scale v) as D by lra.
  rewrite D,Y,V in R.
  assert (rest (height v) q<=4+Fee52.f (rest (height v) q))%Z as B by (unfold Fee52.f;lia).
  rewrite Zle_Qle,inject_Z_plus in B. change (inject_Z 4) with (4%Q) in B.
  pose proof (signs v). unfold tiny. nra.
Qed.

Lemma through_zeros {v w y q} :
  leads 18 v -> ~In sep w -> proper 0 (through v w) ->
  walk (through v w) 3%positive false y q false O ->
  zeros y<=4*tiny 18 + 2*zeros v + scale y.
Proof.
  unfold through. rewrite <-app_assoc. intros L N P C.
  destruct (walk_cut C v (w++[sep]) eq_refl) as (a&d&r&m&n&A&D&->&G&K).
  destruct m,n; try discriminate.
  assert (proper 0 (v++[sep])) as P1.
  { apply (proper_left (w++[sep])). rewrite <-app_assoc. exact P. }
  pose proof (fee_zeros (leads_add _ _ _ L) P1 (ex_intro _ v eq_refl) A) as U.
  pose proof (last_zeros _ N _ _ _ _ D) as B.
  unfold cushion in B; rewrite K in B. rewrite zeros_app,scale_app.
  rewrite zeros_app in U; cbn [zeros] in U. pose proof (signs a); nra.
Qed.

Lemma clean_wall {u b W c p} :
  actual u b -> arrival u b W -> safe u b ->
  height (u++bits b)=(-1)%Z -> gapB b==1 ->
  walk u 3%positive false c p false O ->
  let pay:=2*debt u b+W in
  (5<=height u)%Z /\
  (3#2 < score u b+W -> (3#512)<pay) /\
  (clean c -> scale c<=4*tiny 18 + 2*pay).
Proof.
  intros (x&k&A&M&N) B S H G C pay.
  pose proof (proj2 (walk_clean_iff C eq_refl) eq_refl) as K.
  destruct (clean_source B H G K) as [J [_ (v&w&I&P&L&Z&Q)]].
  split;[exact J|]. fold pay in Z,Q.
  pose proof (cut_proper _ _ S) as T.
  split.
  - assert (clean v) as X by (rewrite I in K;exact (proj1 (clean_through K))).
    rewrite I in M,T,K. unfold through in M,T. rewrite <-!app_assoc in M,T.
    pose proof (TagPay52.history_146 A M T) as R.
    assert (heads v<=2*tiny 18+(3#2)*zeros v) as Y.
    { destruct L as [a E]. rewrite E in X|-*. apply heads_clean; exact X. }
    change (tiny 18) with (1#262144) in Y. lra.
  - intro Y.
    pose proof (proj2 (safe_barrier A M N S C) Y) as R.
    rewrite Zle_Qle in R. change (inject_Z 2) with (2%Q) in R.
    pose proof (walk_height C) as E.
    assert (height c=height u) as D by lia.
    pose proof (rest_weight c p ltac:(lia) (proj1 (step_cut C (cut_last _ _ S)))) as F.
    rewrite D,(proj2 (loss_basic C) eq_refl) in F.
    apply proper_left in T. rewrite I in T,C.
    pose proof (through_zeros L P T C).
    pose proof (signs c). nra.
Qed.

Lemma trial_info {u b W c p m d q n e r j a s i l} :
  trial u b W c p m d q n e r j a s i l ->
  let cost := paid2 u b c p e a s in
  (0<=W /\ 0<=debt u b /\ 0<=fee u 3%positive false c p) /\
  4*tiny l + W + toll u b c p < cost /\
  cost <= (3#2)*scale c /\
  (height u=2%Z -> cost<=((1#2)+(3#4)*discount j)*scale c) /\
  (height u=5%Z -> cost<=(3#4)*discount j*scale c).
Proof.
  intros Trial0 cost. pose proof Trial0 as [X B S L H G C K D T E A R O].
  pose proof (arrival_pos B).
  pose proof (fee_pos (or_introl (cut_last _ _ S)) C).
  pose proof (cut_EV _ _ S).
  split; [unfold debt;lra|]. split; [unfold cost,paid2;lra|].
  exact (cap2 Trial0).
Qed.

Lemma clean_excluded {u b W c p d q n e r j a s i l} :
  ~trial u b W c p O d q n e r j a s i l.
Proof.
  intro T0. destruct (trial_info T0) as
    (Y&I&Cap&_).
  pose proof T0 as Trial0. destruct T0 as [X B S L H G C K D T E A R O1].
  destruct (clean_wall X B S H G C) as [U [U1 U2]].
  destruct (odd_height B G) as [g J].
  pose proof (walk_height C) as V.
  assert (height c=height u) as CC by lia.
  assert (scale c<=1#32) as SC.
  { rewrite scale_height,CC. exact (pow_mono (-height u) (-5) ltac:(lia)). }
  assert (0<tiny l) by apply (proj1 (signs _)).
  unfold toll in I.
  assert (3#2 < score u b+W) as High.
  { unfold paid2,toll in Cap. lra. }
  apply U1 in High.
  destruct (Z.eq_dec (height u) 5) as [H5|H5].
  - assert (scale c==1#32) by now rewrite scale_height,CC,H5.
    destruct (cap5 Trial0 H5) as [M|[F A2]]; [lra|].
    specialize (U2 F). change (tiny 18) with (1#262144) in U2.
    destruct X as (x&k&A0&M0&N).
    pose proof (proj2 (safe_barrier A0 M0 N S C) F) as P.
    rewrite CC in A2. specialize (A2 P). lra.
  - assert (scale c<=1#256) by (rewrite scale_height,CC; exact (pow_mono (-height u) (-8) ltac:(lia))).
    lra.
Qed.

Import Barrier52 TagSum52 Mark52 Zero52.

(* Split immediately before the first gain, even if that is inside a
   zero run.  Dividing by factor here would complicate the J case. *)
Definition ones w := mass w - zeros w.

Lemma unpaid_ones x : ended x ->
  ones x<=2*unpaid x /\ 2*scale x - zeros x <= 1+2*unpaid x.
Proof.
  intros [v ->]. unfold ones,unpaid,credit. rewrite mass_app,zeros_app,scale_app.
  cbn [mass zeros scale]. pose proof (scale_cap v). lra.
Qed.

Definition affordable x p j y q :=
  factor j*(2*scale x - zeros x) <= 4*fee x p j y q /\
  factor j*(ones x+(1#2)) <= 3*fee x p j y q.

Inductive gain : list letter -> positive -> bool -> list letter -> positive -> nat -> Prop :=
| gain11 x p y q n : large p=true -> walk x (xO p) false y q false n ->
    gain (d1::d1::x) p false (sep::y) q n
| gainJ x p y q n : large p=true -> walk x (Pos.pred_double p) false y q false n ->
    gain (d1::x) p true y q n.

Lemma first_gain {x p j y q k m} : walk x p j y q k m ->
  k=false -> m<>O ->
  exists v r a b f i n, x=v++r /\ y=a++b /\ m=S n /\
    walk v p j a f i O /\ gain r f i b q n.
Proof.
  induction 1; intros F M; [contradiction|..]; subst k.
  2: exists [],(d1::d1::x),[],(sep::y),p,false,u;repeat split;constructor;auto.
  5: exists [],(d1::x),[],y,p,true,u;repeat split;constructor;auto.
  all: destruct (IHwalk eq_refl M) as (v&r&a&b&f&i&n&->&->&->&V&A);
    eexists (_::v),r,(_::a),b,f,i,n;split;[reflexivity|];split;[reflexivity|];
    split;[reflexivity|];split;[cbn [app];econstructor;eassumption|auto].
Qed.

Lemma margin_output {x p y q n} : walk x p false y q false n -> ended x ->
  zeros y - loss p false y q false - scale y <= unpaid x-(1#2).
Proof.
  intros W T. pose proof (signs y). pose proof (loss_basic W).
  pose proof (proj1 (keep_margin W eq_refl (or_introl T))).
  unfold margin,unpaid,debit in *;cbn [factor] in *;lra.
Qed.

Lemma ended_suffix v x : ended (v++x) -> x<>[] -> ended x.
Proof.
  destruct x as [|c x] using rev_ind;[contradiction|].
  intros [z D] _. rewrite app_assoc in D. apply app_inj_tail in D as [_ ->].
  now exists x.
Qed.

Lemma digit_tail {c x} : ended (c::x) -> c<>sep -> ended x.
Proof. intros T D. exact (end_digit 3%positive false (or_introl T) D). Qed.

Definition tax j := if j:bool then 5 else 2.
Definition allowance1 k x :=
  2*k*(2*scale x-zeros x)-1+(1#8)*k*unpaid x.

(* Both kinds of gain carry the same three bounds: the suffix cost,
   the weighted remainder, and a sharper estimate for a single gain. *)
Lemma gain_bounds {v p j y q n} : gain v p j y q n -> ended v ->
  affordable v p j y q /\
  zeros y-loss p j y q false-scale y +
   factor j*(4*scale v-2*zeros v-(1#4)*tax j) <= (56#11)*fee v p j y q /\
  exists g x, v=g++x /\ (g=[d1] \/ g=[d1;d1]) /\ ended x /\ (n=O -> clean x) /\
    factor j*((1#16)*(7*scale g-6)+(7#8)*scale g*unpaid x) <= fee v p j y q /\
    zeros y-loss p j y q false-scale y +
     factor j*(4*scale v-2*zeros v-(1#4)*tax j)<=factor j*allowance1 (scale g) x.
Proof.
  intros A T;destruct A.
  - pose proof (digit_tail (digit_tail T ltac:(discriminate)) ltac:(discriminate)) as E.
    assert (n=O -> clean x) as C by
      (intro H1; apply (clean_drop _ One); exact (proj2 (clean_iff H0 One ltac:(discriminate) ltac:(auto)) H1)).
    pose proof (fee_pos (or_introl E) H0). pose proof (margin_output H0 E).
    pose proof (unpaid_ones _ E). pose proof (unpaid_pos _ E).
    split;[|split;[|exists [d1;d1],x;split;[reflexivity|];split;[auto|];split;[auto|];split;[auto|]]];
      unfold affordable,allowance1,ones in *;rewrite fee11,?loss_11;
      cbn [tax scale mass factor zeros];lra.
  - pose proof (digit_tail T ltac:(discriminate)) as E.
    pose proof (proj2 (walk_clean_iff H0 (odd_pred p))) as C.
    pose proof (fee_pos (or_introl E) H0). pose proof (margin_output H0 E).
    pose proof (unpaid_ones _ E). pose proof (unpaid_pos _ E).
    split;[|split;[|exists [d1],x;split;[reflexivity|];split;[auto|];split;[auto|];split;[auto|]]];
      unfold affordable,allowance1,ones in *;rewrite feeJ1,?loss_J1;
      cbn [tax scale mass factor zeros];lra.
Qed.

Lemma fee_transport {v p j a f i n} : walk v p j a f i n -> n=O -> forall x y q,
  fee (v++x) p j (a++y) q == scale a * fee x f i y q.
Proof.
  induction 1; intros G z d r;try discriminate;cbn [app].
  1: cbn [scale];ring.
  all: specialize (IHwalk G z d r);unfold fee,margin,credit,debit in *.
  1: rewrite loss_T.
  2: rewrite loss_1.
  3: rewrite loss_0.
  4: rewrite loss_JT by assumption.
  5: rewrite loss_J0 by assumption.
  all: try destruct (low p);cbn [bit negb mass scale factor zeros] in *;lra.
Qed.

Lemma afford_cut {v a f i r b p} :
  walk v 3%positive false a f i O -> affordable r f i b p ->
  let F:=fee (v++r) 3%positive false (a++b) p in
  2*scale (v++r) - zeros (v++r) + zeros v<=4*F /\
  ones (v++r)-ones v+(1#2)*scale v <= 3*F.
Proof.
  intros W [A B] F. unfold F. rewrite (fee_transport W eq_refl).
  pose proof (walk_scale W) as H. cbn [factor discount] in H.
  assert (scale v==factor i * scale a) as V by lra.
  pose proof (proj1 (signs a)) as M.
  apply Qlt_le_weak in M.
  pose proof (Qmult_le_compat_r _ _ _ A M) as L.
  pose proof (Qmult_le_compat_r _ _ _ B M) as R.
  unfold ones in *. rewrite !mass_app,!zeros_app,scale_app,V. lra.
Qed.

Lemma heads_mono v z : heads v<=heads (v++z).
Proof.
  unfold heads. generalize Free.
  induction v as [|[| |] v IH]; intro f;cbn [app starts].
  - revert f. induction z as [|[| |] z IH];intro f;cbn [starts];[lra| | |].
    + specialize (IH (afterT f));lra.
    + specialize (IH Zeroed);lra.
    + specialize (IH One);destruct f;cbn [head_cost];lra.
  - specialize (IH (afterT f));lra.
  - specialize (IH Zeroed);lra.
  - specialize (IH One);lra.
Qed.
Lemma zeros_mono v z : zeros v<=zeros (v++z).
Proof. rewrite zeros_app. pose proof (signs v). pose proof (signs z). nra. Qed.

Lemma core_prefix v : exists t h, v=t++h /\ (t=[] \/ ended t) /\ ~In sep h.
Proof.
  induction v as [|c v IH] using rev_ind.
  - exists [],[];simpl;auto.
  - destruct IH as (t&h&->&K&N). destruct c.
    + exists ((t++h)++[sep]),[]. rewrite app_nil_r. split; [reflexivity|].
      split; [right;now exists (t++h)|auto].
    + exists t,(h++[d0]); rewrite app_assoc,in_app_iff;cbn [In];intuition discriminate.
    + exists t,(h++[d1]); rewrite app_assoc,in_app_iff;cbn [In];intuition discriminate.
Qed.

Lemma clean_fragment h : clean h -> ~In sep h -> ones h <= (1#2)*scale h.
Proof.
  intros C N. pose proof (plain_mass _ N) as A.
  pose proof (signs h).
  destruct (clean_top _ _ N C) as [B|[_ B]];unfold top in B;unfold ones;lra.
Qed.
Lemma digits_cut {l v w z} :
  leads l (v++w++d1::z) -> ~In sep w -> leads l v.
Proof.
  revert v. induction l; intros v L N;[now exists v|].
  destruct v as [|c v].
  - destruct w as [|a w];apply leads_head in L as [U _];[discriminate|subst;exfalso;apply N;now left].
  - apply leads_head in L as [U L]. apply leads_head. split;auto.
Qed.

Lemma priced_prefix {u c p m} :
  leads 18 u -> ended u ->
  walk u 3%positive false c p false m -> m<>O ->
  let F:=fee u 3%positive false c p in
  exists v w, u=v++w /\ ended v /\ leads 18 v /\ clean v /\
    2*scale u - zeros u + zeros v<=4*F /\
    ones u<=ones v + 3*F /\ (clean c -> heads v<=zeros c).
Proof.
  intros L U C G F.
  destruct (first_gain C eq_refl G)
    as (t&r&a&b&f&i&n&->&->&_&V&A).
  assert (exists z,r=d1::z) as [z R] by (inversion A;eauto).
  pose proof (afford_cut V (proj1 (gain_bounds A (ended_suffix _ _ U ltac:(rewrite R;discriminate))))) as [P Q].
  pose proof (proj2 (walk_clean_iff V eq_refl) eq_refl) as Clean.
  destruct (core_prefix t) as (v&h&->&J&N).
  assert (leads 18 v) as X.
  { rewrite R,<-app_assoc in L. exact (digits_cut L N). }
  exists v,(h++r). split;[apply eq_sym; apply app_assoc|].
  split; [destruct J as [->|J];[destruct X as [? X];discriminate|exact J]|].
  split;[exact X|]. split;[eapply clean_left;exact Clean|].
  split;[pose proof (zeros_mono v h);unfold F;lra|].
  split.
  - pose proof (clean_fragment _ (clean_right Clean) N).
    assert (ones (v++h) <= ones v + (1#2)*scale (v++h)).
    { unfold ones in *. rewrite mass_app,zeros_app,scale_app. pose proof (signs v); nra. }
    unfold F;lra.
  - intro I.
    pose proof (heads_double_clean V Clean (clean_left _ _ _ I)).
    pose proof (heads_mono v h). pose proof (zeros_mono a b);lra.
Qed.

Lemma trial_credit {u b W c p m d q n e r j a s i l} :
  trial u b W c p m d q n e r j a s i l ->
  let cost:=paid2 u b c p e a s in
  m<>O /\
  exists v w, u=v++w /\ ended v /\ leads 18 v /\ clean v /\
    (13#8)<146*heads v + (1#8)+3*cost+(24#262144) /\
    heads v<=2*tiny 18 + (3#2)*zeros v /\ zeros v<4*cost /\
    (clean c -> heads v<=zeros c).
Proof.
  intro T0. assert (m<>O) as Gm.
  { intro Z; subst m. exact (clean_excluded T0). }
  split;[exact Gm|].
  destruct (trial_info T0) as
    (Y&I&Cap&_).
  destruct T0 as [(x&k&A&M&N) B S L H G C K D T E A0 R O1].
  destruct (priced_prefix (cut_leads _ _ S) (cut_last _ _ S) C Gm)
    as (v&w&V&J&L1&Y1&Z&P&Q).
  pose proof (cut_proper _ _ S) as X. rewrite V,<-app_assoc in M,X.
  pose proof (TagPay52.history_146 A M X) as F.
  exists v,w. split;[exact V|]. split;[exact J|]. split;[exact L1|]. split;[exact Y1|].
  assert (0<tiny l) by apply (proj1 (signs _)).
  pose proof (score_white H G) as A1.
  assert (debt u b==zeros u-2*scale u) as A2.
  { unfold debt,floorV,tip. rewrite (height_one H),G,(gap1_low _ G). ring. }
  unfold paid2,toll,ones in *.
  split;[lra|]. split; [destruct L1 as [y V1];rewrite V1 in Y1|-*;now apply heads_clean|].
  split;[lra|assumption].
Qed.

Theorem trial_small {u b W c p m d q n e r j a s i l} :
  trial u b W c p m d q n e r j a s i l ->
  height u=2%Z /\ (m=1%nat \/ m=2%nat).
Proof.
  intros Z. destruct (trial_credit Z)
    as (N&v&w&V&_&_&_&R&Y&M&J).
  destruct (trial_info Z)
    as (F&I&Cap&_).
  pose proof Z as Trial0. destruct Z as [X B S L H G C K D T E A R0 O1].
  destruct (odd_height B G) as [g HG].
  pose proof (walk_height C) as HC.
  pose proof (cut_high _ _ S) as HU.
  change (tiny 18) with (1#262144) in Y.
  assert (height c<11)%Z as Hc.
  { destruct (Z_lt_ge_dec (height c) 11);[assumption|].
    assert (scale c<=1#2048) by (rewrite scale_height;exact (pow_mono (-height c) (-11) ltac:(lia))).
    exfalso; lra. }
  destruct (Z.eq_dec (height u) 5) as [Q|Q];[exfalso|lia].
  assert (height c=8)%Z as H8 by lia.
  assert (scale c==1#256) as SC by now rewrite scale_height,H8.
  destruct (cap5 Trial0 Q) as [M0|[P M0]]; [lra|].
  specialize (J P).
  destruct (Z_le_gt_dec 2 (rest (height c) p)) as [U|U]; [specialize (M0 U); lra|].
  assert (rest (height c) p <= 1)%Z as V0 by lia.
  rewrite Zle_Qle in V0. change (inject_Z 1) with (1%Q) in V0.
  pose proof (rest_weight c p ltac:(lia) K) as D1. rewrite SC in D1.
  pose proof (keep_margin C eq_refl (or_introl (cut_last _ _ S))).
  assert (0<tiny l) by apply (proj1 (signs _)). unfold toll,fee in I. lra.
Qed.

Import Barrier52 TagSum52 Mark52 Zero52 Fee52.

Lemma price_floor h j p :
  ((if j:bool then 6+offset h j p else 4+2*offset h j p)<=budget h j p)%Z.
Proof. destruct j;unfold budget,f,rest;[lia|destruct (low p);lia]. Qed.

Lemma price_offset v j p : (0<=height v)%Z ->
  (if j:bool then 8 else 4) + inject_Z (offset (height v) j p)*scale v
    == num p * scale v.
Proof.
  intro H. unfold offset,base,num,Z.sub. rewrite inject_Z_plus,inject_Z_opp,Zpower_Qpower by (destruct j;lia).
  change (inject_Z 2) with (2%Q). rewrite Qpower_plus,scale_height by discriminate.
  assert (2^height v * 2^(-height v)==1).
  { rewrite <-Qpower_plus by discriminate. now rewrite Z.add_opp_diag_r. }
  destruct j;[change (2^3) with (8%Q)|change (2^2) with (4%Q)];lra.
Qed.

Lemma price_lead {l v a p j} :
  leads l v -> proper 0 v -> (0<=height v)%Z ->
  walk v 3%positive false a p j O ->
  zeros a + (1#4)*tax j*scale v <= 4*tiny l + 2*zeros v.
Proof.
  intros [u ->] P H V.
  pose proof (leading_any _ _ V P H eq_refl eq_refl) as J.
  rewrite Z.add_0_l in J.
  set (v:=repeat sep l++u) in *.
  pose proof (walk_scale V) as T. cbn [factor discount] in T.
  pose proof (proj2 (loss_basic V) eq_refl) as R.
  unfold loss in R. assert (amount 3%positive false==2) as E by reflexivity. rewrite E in R.
  unfold amount in R.
  pose proof (price_offset v j p H) as D.
  pose proof (price_floor (height v) j p) as U.
  rewrite Zle_Qle in U.
  pose proof (Qmult_le_compat_r _ _ _ U (Qlt_le_weak _ _ (proj1 (signs v)))) as U0.
  unfold tiny,tax. destruct j;rewrite inject_Z_plus,?inject_Z_mult in U0;
    try change (inject_Z 2) with (2%Q) in U0;
    try change (inject_Z 4) with (4%Q) in U0;
    try change (inject_Z 6) with (6%Q) in U0; cbn [factor] in R,T,D; nra.
Qed.

Lemma gain_front {l v x p j y q n} :
  gain x p j y q n -> leads l (v++x) -> proper 0 (v++x) -> ended (v++x) ->
  leads l v /\ proper 0 v /\ (0<=height v)%Z /\ ended x.
Proof.
  intros A L P U. assert (exists z,x=d1::z) as [z ->] by (inversion A; eauto).
  pose proof (ended_suffix _ _ U ltac:(discriminate)) as D.
  split;[exact (@digits_cut l v [] z L ltac:(auto))|].
  split;[eapply proper_left; eassumption|]. split;[|exact D].
  apply proper_right in P. apply proper_cons in P as [_ P].
  destruct z as [|h z].
  { destruct D as [[|d a] E];[discriminate|]. apply (f_equal (@length _)) in E.
    rewrite length_app in E;cbn in E;lia. }
  apply proper_cons in P. cbn [level] in P; lia.
Qed.

Lemma rate_56 {l u c p m} :
  leads l u -> proper 0 u -> ended u ->
  walk u 3%positive false c p false m -> m<>O ->
  zeros c-loss 3%positive false c p false-scale c <=
    4*tiny l + 2*zeros u - 4*scale u + (56#11)*fee u 3%positive false c p.
Proof.
  intros L P U C M.
  destruct (first_gain C eq_refl M) as (v&r&a&b&f&i&n&->&->&->&V&A).
  destruct (gain_front A L P U) as (Lv&Pv&Hv&R).
  pose proof (price_lead Lv Pv Hv V) as Z.
  pose proof (proj1 (proj2 (gain_bounds A R))) as B.
  pose proof (walk_scale V) as T. cbn [factor discount] in T.
  pose proof (proj2 (loss_basic V) eq_refl) as Y.
  pose proof (Qmult_le_compat_r _ _ _ B (Qlt_le_weak _ _ (proj1 (signs a)))) as I.
  rewrite !zeros_app,!scale_app,(loss_cat f i),Y,(fee_transport V eq_refl).
  assert (scale v==factor i * scale a) as X by lra.
  rewrite X in Z|-*. lra.
Qed.

Lemma trial_bounds {u b W c p m d q n e r j a s i l} :
  trial u b W c p m d q n e r j a s i l ->
  b=7%positive /\ debt u b==0 /\ zeros u==2*scale u /\
  (height c=5%Z /\ scale c==1#32 /\ m=1%nat \/
   height c=8%Z /\ scale c==1#256 /\ m=2%nat) /\
  paid2 u b c p e a s <= (5#4)*scale c /\
  (rest (height c) p<=7)%Z.
Proof.
  intro V.
  destruct (trial_small V) as [Hu M].
  destruct (trial_info V)
    as (Y&I&_&Cap&_).
  destruct V as [X B S L H G C K D T E A R O1].
  pose proof (walk_height C) as HC.
  assert (b=7%positive) as B7 by (eapply all_ones; [exact H|exact G|now rewrite Hu]).
  assert (scale u==1#4) as U by now rewrite scale_height,Hu.
  assert (debt u b==0 /\ zeros u==2*scale u) as [Z1 Z2].
  { pose proof (cut_EV _ _ S) as F. pose proof (height_one H) as D1.
    rewrite G in D1. unfold debt,floorV,tip in *. rewrite (gap1_low _ G) in F|-*. lra. }
  assert (height c=5%Z /\ scale c==1#32 /\ m=1%nat \/
          height c=8%Z /\ scale c==1#256 /\ m=2%nat) as Q.
  { destruct M as [->| ->].
    - left; assert (height c=5%Z) as V by lia;rewrite scale_height,V;repeat split.
    - right; assert (height c=8%Z) as V by lia;rewrite scale_height,V;repeat split. }
  assert (paid2 u b c p e a s <= (5#4)*scale c) as O2.
  { specialize (Cap Hu). pose proof (discount_range j). pose proof (signs c);nra. }
  split;[exact B7|]. split;[exact Z1|]. split;[exact Z2|]. split;[exact Q|]. split;[exact O2|].
  pose proof (rate_56 (cut_leads _ _ S)
    (proper_left _ (cut_proper _ _ S)) (cut_last _ _ S) C ltac:(lia)) as P.
  pose proof (rest_weight c p ltac:(lia) K) as X1.
  destruct (Z_le_gt_dec (rest (height c) p) 7);[assumption|].
  assert (8<=rest (height c) p)%Z as I8 by lia. rewrite Zle_Qle in I8.
  change (inject_Z 8) with (8%Q) in I8.
  assert (0<tiny l) by apply (proj1 (signs _)).
  unfold toll in I. change (tiny 18) with (1#262144) in P.
  exfalso. destruct Q as [(_&U1&_)|(_&U1&_)]; rewrite U1 in X1,O2,P; lra.
Qed.

Import Barrier52 TagSum52 Mark52 Zero52.

Lemma last_one {t v x} :
  t++[d1;sep]=v++d1::x ->
  (x=[sep] /\ t=v) \/ (ended x /\ scale x <= 2*unpaid x).
Proof.
  intro E. assert (ended (d1::x)) as A.
  { eapply ended_suffix;[rewrite <-E;exists (t++[d1]);now rewrite <-app_assoc|discriminate]. }
  pose proof (end_digit 3%positive false (or_introl A) ltac:(discriminate)) as B.
  destruct B as [w ->]. destruct w as [|a w] using rev_ind.
  - left;split;[reflexivity|]. now apply app_inv_tail in E.
  - right. split;[now exists (w++[a])|].
    change (t++[d1]++[sep]=v++[d1]++(w++[a])++[sep]) in E.
    rewrite !app_assoc in E. apply app_inj_tail in E as [F _].
    apply app_inj_tail in F as [_ <-].
    pose proof (proj1 (unpaid_ones _ (ex_intro _ (w++[d1]) eq_refl))) as C.
    unfold ones in C. rewrite !mass_app,!zeros_app in C.
    rewrite !scale_app. cbn [zeros scale mass] in C|-*. pose proof (signs w);lra.
Qed.

Lemma margin_prefix {v a f i x y q} :
  walk v 3%positive false a f i O ->
  margin (v++x) 3%positive false (a++y) q == scale a * margin x f i y q.
Proof.
  intro W. pose proof (fee_transport W eq_refl x y q) as H.
  unfold fee in H. rewrite (loss_cat f i),(proj2 (loss_basic W) eq_refl) in H.
  lra.
Qed.

Lemma last_paid {t v x f i b q n} :
  t++[d1;sep]=v++x -> gain x f i b q n ->
  (7#16)*factor i*scale x<=margin x f i b q \/
  (t=v /\ (1#2)*factor i*scale x<=fee x f i b q).
Proof.
  intros E A. destruct A.
  - left. change (t++[d1;sep]=v++[d1]++d1::x) in E. rewrite app_assoc in E.
    pose proof (fee11 x p y q) as F. unfold fee in F. rewrite loss_11 in F.
    cbn [factor scale].
    destruct (last_one E) as [[HX _]|[K P]]; [subst x|].
    + pose proof (proj1 (keep_margin H0 eq_refl (or_introl (ex_intro _ [] eq_refl)))).
      pose proof (unpaid_pos [sep] (ex_intro _ [] eq_refl)). cbn [app] in H1;cbn [scale];lra.
    + pose proof (proj1 (keep_margin H0 eq_refl (or_introl K))). lra.
  - pose proof (feeJ1 x p y q) as F. cbn [factor scale].
    destruct (last_one E) as [[HX ->]|[K P]]; [subst x|].
    + right; split;[reflexivity|].
      pose proof (fee_pos (or_introl (ex_intro _ [] eq_refl)) H0).
      pose proof (unpaid_pos [sep] (ex_intro _ [] eq_refl)). cbn [app] in H1;cbn [scale];lra.
    + left. pose proof (proj1 (keep_margin H0 eq_refl (or_introl K))).
      unfold fee in F;rewrite loss_J1 in F;lra.
Qed.

Lemma last_margin {t c p m} : walk (t++[d1;sep]) 3%positive false c p false m -> m<>O ->
  (7#16)*scale (t++[d1;sep])<=margin (t++[d1;sep]) 3%positive false c p \/
  (clean t /\ (1#2)*scale (t++[d1;sep])<=fee (t++[d1;sep]) 3%positive false c p).
Proof.
  intros C M. destruct (first_gain C eq_refl M) as
    (v&x&a&b&f&i&n&E&->&_&V&A).
  rewrite E,(margin_prefix V),(fee_transport V eq_refl),scale_app.
  pose proof (walk_scale V) as D. cbn [factor discount] in D.
  assert (scale v==factor i*scale a) as U by lra.
  rewrite U. pose proof (Qlt_le_weak _ _ (proj1 (signs a))) as Z.
  destruct (last_paid E A) as [R|[-> R]].
  - left. pose proof (Qmult_le_compat_r _ _ _ R Z);lra.
  - right. split;[exact (proj2 (walk_clean_iff V eq_refl) eq_refl)|].
    pose proof (Qmult_le_compat_r _ _ _ R Z);lra.
Qed.

Lemma push_last {h x p y q k m} :
  walk x p h y q k m -> k=false -> low (Pos.div2 q)=false ->
  ended x -> clean (y++[d1]) ->
  (x=[sep] /\ h=false /\ low p=false) \/ (exists t, x=t++[d1;sep]).
Proof.
  induction 1;intros F L U Y;try subst k.
  1: destruct U as [a D]; symmetry in D;apply app_eq_nil in D;intuition discriminate.
  all: try (pose proof (end_sep _ p false p (or_introl U)) as D;
     destruct D as [T|[T _]]; [|subst x; inversion H0; subst;
        solve [left;auto|destruct (low p);cbn [bit app clean clean_from afterT digit] in Y;
               intuition discriminate]]).
  all: try (pose proof (end_digit p false (or_introl U) ltac:(discriminate)) as T).
  2: pose proof (end_digit p false (or_introl T) ltac:(discriminate)) as T1;clear T; rename T1 into T.
  all: assert (clean (y++[d1])) as Z by
    first [exact Y|exact (@clean_right [_] _ _ Y)].
  all: destruct (IHwalk eq_refl L T Z) as [[-> [J K]]|[t ->]];right;
    try discriminate;first [eexists (_::t);reflexivity | eexists (_::_::t);reflexivity
                          | exists [];reflexivity | exists [d1];reflexivity].
Qed.

Lemma trial_even {u b W c p m d q n e r a s i l} :
  trial u b W c p m d q n e r O a s i l ->
  rest (height c) p=2%Z \/ rest (height c) p=4%Z \/ rest (height c) p=6%Z.
Proof.
  intro Z.
  destruct (trial_bounds Z)
    as [B7 [Z1 [Z2 [CC [U R7]]]]].
  pose proof (proj1 (trial_small Z)) as HU.
  destruct (trial_info Z) as (Y&I&_).
  pose proof Z as Trial0. destruct Z as [X B S L H G C K D T E A R O1].
  destruct (raised2 Trial0 HU)
    as [[_ [_ [R0 _]]]|[R2 _]]; [lia|].
  pose proof (end_large C) as LP.
  destruct (@residual_digit c p ltac:(lia) K LP) as [[_ [t M]]|[F _]];[lia|].
  assert (low (Pos.div2 p)=false) as P by (destruct (low (Pos.div2 p));[discriminate|reflexivity]).
  subst b. destruct (three_ones K D) as [V _]. rewrite F in V.
  pose proof (proj2 (walk_clean_iff E eq_refl) eq_refl) as M.
  rewrite V in M. apply clean_left in M.
  change (clean_from Free (c++[d1]++[sep])) in M.
  rewrite app_assoc in M. apply clean_left in M.
  destruct (push_last C eq_refl P (cut_last _ _ S) M)
    as [[_ [_ Bad]]|[v J]];[discriminate|].
  assert (scale u==1#4) as U4 by now rewrite scale_height,HU.
  assert (m<>O) as Ng by lia.
  pose proof (proj1 (loss_basic C)) as A1.
  unfold toll in I. subst u. assert (0<tiny l) by apply (proj1 (signs _)).
  destruct (last_margin C Ng) as [Z|[_ Z]];unfold fee in *;
    destruct CC as [(_&SC&_)|(_&SC&_)];exfalso;lra.
Qed.

Lemma strip_dirt {c e r j} :
  walk ((c++[d1;sep])++[sep]) 3%positive false e r false j ->
  j<>O -> ~clean c ->
  (1-discount j)*scale c+(7#16)*scale c<=waste ((c++[d1;sep])++[sep]) e r.
Proof.
  replace ((c++[d1;sep])++[sep]) with
    (((c++[d1])++[sep])++repeat sep 1) by now rewrite <-!app_assoc.
  intros E J D. destruct (strip_end E) as (d&p&C&F).
  rewrite F. rewrite <-app_assoc in C|-*.
  destruct (last_margin C J) as [Q|[K _]];[|contradiction].
  pose proof (walk_scale C) as Z.
  unfold margin in Q. unfold waste,slack. rewrite scale_app in Z,Q.
  cbn [factor scale app] in Q,Z|-*. lra.
Qed.

Lemma clean_test c : clean c \/ ~clean c.
Proof.
  unfold clean. generalize Free. induction c as [|[| |] c IH];intro f;
    cbn [clean_from];try tauto;try apply IH.
  destruct f;cbn [digit];destruct (IH One);intuition discriminate.
Qed.

Lemma rest_one_trial {u b W c p m d q n e r j a s i l} :
  trial u b W c p m d q n e r j a s i l -> j<>O ->
  rest (height c) p=1%Z /\ paid2 u b c p e a s <= (19#32)*scale c /\
    (clean c \/ paid2 u b c p e a s <= (5#32)*scale c).
Proof.
  intros Z J.
  pose proof (proj1 (trial_bounds Z)) as B7.
  pose proof (proj1 (trial_small Z)) as HU.
  pose proof Z as Trial0. destruct Z as [X B S L H G C K D T E A R O1].
  destruct (raised2 Trial0 HU)
    as [[P [F [_ U]]]|[_ [R0 _]]];[|contradiction].
  split;[exact P|]. split;[exact U|].
  destruct (white_rise Trial0) as (Y&_&beta&_&_&Gain2&_&I&_&N&_).
  destruct (Gain2 HU) as [U2 Z2]. cbn zeta in N. rewrite U2 in I,N.
  subst b. destruct (three_ones K D) as [V1 [N1 _]].
  fold (digit2 p) in V1. rewrite F in V1. rewrite V1 in E,Y,I,N,Z2.
  destruct (clean_test c) as [CL|CL];[left;exact CL|right].
  set (v:=(c++[d1;sep])++[sep]) in *.
  destruct (aligned_two Y E A I) as [W1 W2].
  pose proof (strip_dirt E J CL) as J1. fold v in J1.
  pose proof (walk_scale E) as E1. cbn [factor] in E1.
  fold v in Z2.
  pose proof (signs c).
  destruct j;[contradiction|]. cbn [discount] in W2,J1,E1.
  pose proof (discount_range j). rewrite Z2 in E1.
  assert (discount j * scale c<= scale c) by nra.
  assert (0<=(1-(1#8)*discount j)*(zeros v-loss 3%positive false c p false-scale c)) by nra.
  lra.
Qed.

(* Strong chain-head estimates with terminal credit. *)
Module Head52.
Import Barrier52 TagSum52 Mark52 Zero52.
Lemma output_credit {x p j y q k m} : walk x p j y q k m ->
  k=false -> low q=true ->
  forall g, clean_from g y -> scale y-zeros y<=omega p j g.
Proof.
  induction 1;intros K L g C;cbn [clean_from] in C.
  - subst j. unfold omega;rewrite L;cbn [scale zeros];lra.
  - specialize (IHwalk K L _ C).
    unfold omega in *;destruct (low p);cbn [low scale zeros] in *;lra.
  - specialize (IHwalk K L _ C).
    unfold omega in *;destruct (low p);cbn [low scale zeros] in *;lra.
  - destruct (low p);cbn [negb bit clean_from] in C.
    + specialize (IHwalk K L _ C);cbn [omega scale zeros bit negb low] in *;lra.
    + destruct C as [_ C]. specialize (IHwalk K L _ C).
      cbn [omega scale zeros bit negb low] in *;lra.
  - specialize (IHwalk K L _ C). unfold omega in *.
    destruct (low p),g;cbn [afterT digit negb andb scale zeros] in *;lra.
  - destruct (low p) eqn:E;cbn [bit clean_from] in C.
    + destruct C as [D C]. specialize (IHwalk K L _ C).
      unfold omega in *;rewrite E,D;cbn [low digit negb andb scale zeros bit] in *;lra.
    + specialize (IHwalk K L _ C).
      unfold omega in *;rewrite E;cbn [low digit negb andb scale zeros bit] in *;lra.
  - specialize (IHwalk K L _ C). unfold omega in *;rewrite odd_pred in IHwalk.
    destruct (low p && negb (digit g));lra.
  - destruct (low p) eqn:E;cbn [bit clean_from] in C.
    + destruct C as [D C]. specialize (IHwalk K L _ C).
      unfold omega in *;rewrite E,D;destruct (low (Pos.div2 p));
        cbn [digit negb andb scale zeros bit] in *;lra.
    + specialize (IHwalk K L _ C).
      unfold omega in *;rewrite E;destruct (low (Pos.div2 p));
        cbn [digit negb andb scale zeros bit] in *;lra.
Qed.

Lemma strip_output l t x d r m q k :
  walk x q k d r false m -> low r=true ->
  forall p a, walk (repeat sep l++t) p false a q k O ->
    ready Free Free p false -> low p=true -> clean (a++d) ->
    heads (repeat sep l++t)+scale (a++d) <= zeros (a++d)+tiny l.
Proof.
  intros W L;induction l;intros p a V R B C;cbn [repeat app] in V|-*.
  - pose proof (proj2 (walk_clean_iff V B) eq_refl) as T.
    pose proof (prefix_credit V eq_refl true d _ _ (output_credit W eq_refl L) R T C) as A.
    unfold omega in A;rewrite B in A. unfold tiny,heads;cbn [factor scale repeat] in *;lra.
  - inversion V;subst.
    assert (ready Free Free (xI p) false) as J.
    { right;split;[discriminate|]. intros n E. injection E as <-;auto. }
    match goal with P : walk _ (xI p) false _ _ _ _ |- _ =>
      specialize (IHl _ _ P J eq_refl C) end.
    unfold heads,tiny in *;cbn [app repeat scale zeros starts afterT];lra.
Qed.

Theorem output_heads {l t a q k x d r m} :
  leads l t -> walk t 3%positive false a q k O ->
  walk x q k d r false m -> low r=true -> clean (a++d) ->
  heads t+scale (a++d) <= zeros (a++d)+tiny l.
Proof.
  intros [t' ->] V W L C. apply (strip_output l t' _ _ _ _ _ _ W L _ _ V);auto.
  right;split;[discriminate|intros n E;inversion E;auto].
Qed.

Corollary final_heads {l t a q} :
  leads l t -> walk t 3%positive false a q false O ->
  low q=true -> clean a -> heads t+scale a <= zeros a+tiny l.
Proof.
  intros L V Q C. pose proof (output_heads L V
      (wNil _ false (end_large V)) Q) as I.
  rewrite app_nil_r in I;auto.
Qed.
End Head52.

Module HeadCut52.
Import Barrier52 TagSum52 Mark52 Zero52 Head52.
Definition limit u c p D :=
   let F:=fee u 3%positive false c p in
   scale c==1#32 /\ zeros u==2*scale u /\
   zeros c == (1#32)+loss 3%positive false c p false /\
   2*loss 3%positive false c p false<=F /\ 0<=F /\ F<D /\
   D<=19#1024 /\ (13#8)<ones u + D - F + (24#262144).

Lemma last_limit {u b W c p d q n e r j a s i l} :
  trial u b W c p 1 d q n e r j a s i l ->
  rest (height c) p=1%Z -> limit u c p (paid2 u b c p e a s).
Proof.
  intros T R.
  destruct (trial_bounds T)
    as (_&B&Z&[(H&X&_)|(_&_&U)]&_);[|discriminate].
  destruct (trial_info T)
    as ((_&_&_) &P&_).
  destruct (trial_small T) as [H2 _].
  pose proof T as Trial0. destruct T as [M W0 S1 L Y G C K D T E A R0 O1].
  pose proof (rest_weight c p ltac:(lia) K) as Q1. rewrite R in Q1.
  change (inject_Z 1) with (1%Q) in Q1.
  destruct (raised2 Trial0 H2)
    as [(_&_&_&J)|(J&_)];[|lia].
  pose proof (score_white Y G) as Q2.
  pose proof (proj1 (keep_margin C eq_refl (or_introl (cut_last _ _ S1)))) as F.
  pose proof (proj1 (loss_basic C)).
  pose proof (arrival_pos W0).
  assert (0<tiny l) by apply (proj1 (signs _)).
  unfold limit,paid2,toll,ones,fee in *;repeat split;lra.
Qed.

Lemma gain_full {r f j b p n} : gain r f j b p n -> walk r f j b p false (S n).
Proof. destruct 1;econstructor;eassumption. Qed.

Definition open_bill t D :=
   (13#8)<146*heads t+(1#8)+3*D+(24#262144).
Lemma first_bill {u b c p D} :
  actual u b -> safe u b -> walk u 3%positive false c p false 1 ->
  limit u c p D ->
  exists t x a y f i, u=t++x /\ c=a++y /\
    walk t 3%positive false a f i O /\ gain x f i y p O /\
    leads 18 t /\ clean t /\ ended x /\ open_bill t D.
Proof.
  intros (s&k&A&M&_) S1 C B.
  destruct (first_gain C eq_refl ltac:(discriminate))
    as (t&x&a&y&f&i&n&->&->&N&V&G). injection N as <-.
  pose proof (cut_proper _ _ S1) as P.
  destruct (gain_front G (cut_leads _ _ S1) (proper_left _ P)
      (cut_last _ _ S1)) as (L&_&_&U).
  exists t,x,a,y,f,i. split;[auto|]. split;[auto|]. split;[auto|]. split;[auto|].
  split;[auto|]. split;[exact (proj2 (walk_clean_iff V eq_refl) eq_refl)|].
  split;[exact U|].
  destruct (afford_cut V (proj1 (gain_bounds G U))) as [_ Q1].
  rewrite <-app_assoc in M,P.
  pose proof (TagPay52.history_146 A M P) as H.
  pose proof (signs t). unfold limit,open_bill,ones in *;lra.
Qed.

Theorem clean_impossible {u b c p D} :
  actual u b -> safe u b -> walk u 3%positive false c p false 1 ->
  low p=true -> limit u c p D -> ~clean c.
Proof.
  intros M S1 C K B U.
  destruct (first_bill M S1 C B) as (t&x&a&y&f&i&->&->&V&G&L&_&_&A).
  pose proof (output_heads L V (gain_full G) K U).
  unfold limit,open_bill in *. change (tiny 18) with (1#262144) in H. lra.
Qed.
End HeadCut52.

(* Extension II: the first two steps yield one of two possible tails.
   Everything is in the same effective-word and ledger conventions as trial. *)

Module Extra52.
Import Mark52 Shift52 Check52 Barrier52 TagSum52.

Lemma odd1_even {x p j y q k g} : walk x p j y q k g ->
  j=false -> low p=false -> odd1 x=false.
Proof.
  induction 1;intros E P;try discriminate;cbn [odd1];auto.
  rewrite IHwalk by reflexivity;reflexivity.
Qed.

Lemma replay {x p j y q k g} : walk x p j y q k g ->
  sweep x p j=Some (y++finish q k).
Proof.
  induction 1;cbn [sweep];rewrite ?H,?IHwalk; try reflexivity.
  - pose proof (odd1_even H0 eq_refl eq_refl) as E.
    cbn [odd1]. now rewrite E.
  - pose proof (odd1_even H eq_refl eq_refl) as E.
    now rewrite E.
Qed.

Lemma actual_next {u b c p m d q n} :
  actual u b -> safe u b ->
  walk u 3%positive false c p false m -> walk (bits b) p false d q false n ->
  actual ((c++d)++[sep]) q.
Proof.
  intros (x&k&S0&M&N) U C D. exists x,(S k).
  split;[auto|]. split;[|lia]. eapply h_next;[exact M|exact (cut_proper _ _ U)|].
  rewrite <-app_assoc. unfold F. exact (replay
    (TagRun52.walk_cat C _ _ _ _ _ D)).
Qed.

Lemma tt_value {v q e r} :
  actual (v++[sep]) q -> safe (v++[sep]) q -> ended v -> (0<=height v)%Z ->
  walk (v++[sep]) 3%positive false e r false O ->
  exists t, Z.pos r=(2^(height v+3)-1+4*t)%Z /\ (1<=t)%Z /\ (clean e -> (2<=t)%Z).
Proof.
  intros (x&l&A&B&N) T H F E.
  rewrite <-app_assoc in B. pose proof (history_prefix A B N (bits_only q)) as M.
  pose proof (proper_left _ (proper_left _ (cut_proper _ _ T))) as P.
  destruct H as [w ->]. rewrite <-app_assoc in E.
  destruct (walk_cut E w [sep] eq_refl)
    as (y&z'&d&m&n&Y&Z&->&G&L). destruct m,n;try discriminate.
  destruct (marked_barrier M P (ex_intro _ w eq_refl) Y) as [U I].
  pose proof (rest_eq (height (w++[sep])) _ ltac:(lia) L) as R.
  exists (rest (height (w++[sep])) d). split.
  - inversion Z;subst. match goal with H:walk [] _ _ _ _ _ _ |- _ => inversion H;subst end.
    replace (height (w++[sep])+3)%Z with (Z.succ (height (w++[sep])+2)) by lia.
    rewrite Z.pow_succ_r by lia. lia.
  - split;[auto|]. intro K. apply I;exact (clean_left _ _ _ K).
Qed.

Import Head52 HeadCut52.
Lemma clean_double {u b W c p d q n e r j a s i l} :
  trial u b W c p 2 d q n e r j a s i l -> clean c ->
  (3<=rest (height c) p)%Z.
Proof.
  intros T0 Cl. destruct (Z_le_gt_dec 3 (rest (height c) p));[assumption|exfalso].
  assert (rest (height c) p<=2)%Z as R2 by lia.
  rewrite Zle_Qle in R2. change (inject_Z 2) with (2%Q) in R2.
  destruct (trial_bounds T0) as
    (_&Z1&_&[(_&_&Z)|(Hc&Sc&_)]&Cap&_);[discriminate|].
  destruct (trial_info T0)
    as (Y&I&_).
  destruct T0 as [(x&k&A0&M&_) B S L H G C K D T E A R O1].
  pose proof (rest_weight c p ltac:(lia) K) as Z.
  rewrite Sc in Z,Cap.
  pose proof (score_white H G) as S1.
  pose proof (proj1 (keep_margin C eq_refl (or_introl (cut_last _ _ S)))) as U.
  destruct (first_gain C eq_refl ltac:(discriminate)) as
    (t&h&y&z&f&j0&g0&->&->&_&V&F).
  pose proof (cut_proper _ _ S) as P.
  destruct (gain_front F (cut_leads _ _ S) (proper_left _ P)
    (cut_last _ _ S)) as (L0&_&_&U0).
  pose proof (output_heads L0 V (gain_full F) K Cl) as D1.
  pose proof (proj2 (afford_cut V (proj1 (gain_bounds F U0)))) as D2.
  rewrite <-app_assoc in P,M.
  pose proof (TagPay52.history_146 A0 M P) as D3. pose proof (signs t).
  assert (0<tiny l) by apply (proj1 (signs _)).
  change (tiny 18) with (1#262144) in D1. unfold paid2,toll,fee,ones in *;lra.
Qed.

Lemma double_ends {u b W c p d q n e r j a s i l} :
  trial u b W c p 2 d q n e r j a s i l -> j=O.
Proof.
  intros V. destruct j;[reflexivity|exfalso].
  destruct (rest_one_trial V ltac:(discriminate))
    as [R [_ [C|P]]].
  - pose proof (clean_double V C);lia.
  - destruct (trial_credit V)
      as (_&v&w&_&_&_&_&Y&Z&A&_).
    destruct (trial_bounds V)
      as (_&_&_&[(_&_&J)|(_&Sc&_)]&_); [discriminate|].
    change (tiny 18) with (1#262144) in Z. lra.
Qed.

Lemma twelve {w r a s i} :
  (w=140%positive \/ w=1036%positive) ->
  walk (bits w) r false a s false i -> tailD r false a s == 2.
Proof.
  intros [->| ->] A; cbn [bits] in A;
  repeat match goal with T:walk _ _ _ _ _ _ _ |- _ =>
    inversion T;clear T;subst end;
  rewrite tail_0,tail_J0,tail_J1 by assumption;
  match goal with H : _ = Pos.pred_double _ |- _ => rewrite <-H end;
  rewrite tail_1,tail_0,!tail_J0,tail_J1,tail_nil by assumption;
  unfold tip; rewrite odd_pred; reflexivity.
Qed.

(* On either height, remainder 6 produces a suffix of excess 12.
   Its two units of credit are not enough for a crossing. *)
Lemma second {u b W c p m d q n e r a s i l} :
  trial u b W c p m d q n e r O a s i l ->
  let h:=height c in
  height e=(h+1)%Z /\
  ((h=5%Z /\ (q=132%positive \/ q=136%positive)) \/
   (h=8%Z /\ q=1032%positive)) /\
  exists t, Z.pos r=(2^(h+3)-1+4*t)%Z /\ (1<=t)%Z /\ (clean e -> (2<=t)%Z).
Proof.
  intro Z. cbn zeta.
  destruct (trial_bounds Z) as (B7&_&_&M&_).
  pose proof (trial_even Z) as J.
  assert (m=2%nat -> (3<=rest (height c) p)%Z) as F.
  { intros ->. apply (clean_double Z).
    destruct Z as [_ _ _ _ _ _ _ _ _ _ E _ _ _].
    pose proof (proj2 (walk_clean_iff E eq_refl) eq_refl) as P.
    eapply clean_left; eapply clean_left; exact P. }
  destruct (trial_info Z) as ((Hw&Hz&Hf)&I&_).
  destruct Z as [X B S1 L H G C K D T E A R O1].
  subst b. destruct (three_ones K D) as (D1&->&Q).
  assert (0<=height c)%Z as Hc by lia.
  pose proof (rest_eq (height c) _ ltac:(lia) K) as Hp.
  assert (d=[d0;sep] /\
          ((height c=5%Z /\ (q=132%positive \/ q=136%positive)) \/
           (height c=8%Z /\ q=1032%positive) \/
           (rest (height c) p=6%Z /\ (q=140%positive \/ q=1036%positive)))) as [-> U].
  { destruct M as [(Y&_&N)|(Y&_&N)]; rewrite Y in Hp,J,F|-*;
      destruct J as [P|[P|P]]; rewrite P in Hp; try lia;
      cbn [Z.add Z.pow Pos.iter] in Hp;
      match type of Hp with _ = ?w =>
        let k:=eval compute in (Z.to_pos (w-1)) in
        assert (p=k) by lia; subst p d q
      end; (split;[reflexivity|intuition congruence]). }
  pose proof (walk_height E) as He.
  rewrite !height_app in He. cbn [height level] in He.
  split;[lia|]. split.
  - destruct U as [U|[U|[P Q1]]];[auto|auto|exfalso].
    pose proof (aligned_total [d0] _ _ e r a s H G C D eq_refl) as Tot.
    pose proof (rest_weight c p Hc K) as R1.
    rewrite P in R1. change (inject_Z 6) with (6%Q) in R1.
    pose proof (cut_bounds E) as V.
    cbn zeta in Tot. unfold shift in Tot.
    rewrite (twelve Q1 A),!zeros_app,!scale_app in Tot.
    rewrite !scale_app in V. cbn [scale zeros] in Tot,V.
    unfold paid2 in I. assert (0<tiny l) by apply (proj1 (signs _)). unfold toll in I,Tot. lra.
  - pose proof (actual_next X S1 C D) as Y.
    pose proof (tt_value Y T (ex_intro _ (c++[d0]) (app_assoc c [d0] [sep]))
         ltac:(rewrite height_app;cbn [height level];lia) E) as V.
    now rewrite height_app in V; change (height [d0;sep]) with 0%Z in V; rewrite Z.add_0_r in V.
Qed.
End Extra52.
Module ExtraTail52.
Import Mark52 Barrier52 TagSum52 Extra52.
Definition dbl := Pos.pred_double.
Lemma half_bound p : (Z.pos p<=2*Z.pos (Pos.div2 p)+1)%Z.
Proof. destruct p;cbn [Pos.div2];lia. Qed.
Lemma dbl_value p : Z.pos (dbl p)=(2*Z.pos p-1)%Z.
Proof.
  unfold dbl. assert (Z.succ (Z.pos (Pos.pred_double p)) = 2*Z.pos p)%Z.
  { rewrite <-Pos2Z.inj_succ,Pos.succ_pred_double;reflexivity. } lia.
Qed.

(* Each suffix 0^i 1 0^j 1 has the same charge calculation.
   Pull the lower bound back through its shifts, leaving only the
   few exceptional remainders to be evaluated. *)
Ltac twogains W :=
  cbn [bits] in W;
  repeat match goal with T:walk _ _ _ _ _ _ _ |- _ =>
    inversion T;clear T;subst end;
  split;[reflexivity|]; split;[apply odd_pred|];
  do 2 rewrite loss_0,!loss_J0,loss_J1 by assumption;
    rewrite loss_nil; split; [discriminate|].
Ltac backshift p :=
  lazymatch p with
  | Pos.pred_double ?q => pose proof (dbl_value q); backshift q
  | Pos.div2 ?q => pose proof (half_bound q); backshift q
  | _ => unfold dbl in *; lia
  end.
Ltac tall := match goal with |- (_<=Z.pos ?p)%Z => backshift p end.

Definition third e a := (e++a)++[sep].
Definition pair61 := [sep;d1;d1;sep;d1;d1].
Definition long61 := [sep;d1;d1;sep;d1;d1;d1;d1;d1].

Lemma copy_clean {e a} : clean (third e a) -> clean e /\ clean a.
Proof.
  unfold third. intro C. apply clean_left in C. split.
  - exact (clean_left _ _ _ C).
  - exact (clean_right C).
Qed.

Definition final63 a := exists b, (b=d0 \/ b=d1) /\ a=[sep;d1;sep;d1;d0;b].

Definition choices e a s (x:Q) :=
  (65<=Z.pos s)%Z \/
  (s=61%positive /\ (a=pair61 \/ a=long61) /\ (3#2048)<=x) \/
  (s=63%positive /\ ~clean (third e a) /\
    ((3#1024)<=x \/ (height e=6%Z /\ final63 a))).

(* [x] is what the third round may still spend after settling the first two.
   Only 132, with final remainder 63, may require the extra suffix estimate. *)
Lemma classify {e q r a s i t} :
  walk (bits q) r false a s false i ->
  ((height e=6%Z /\ (q=132%positive \/ q=136%positive)) \/
    (height e=9%Z /\ q=1032%positive)) ->
  Z.pos r=(2^(height e+2)-1+4*t)%Z -> (1<=t)%Z -> (clean e -> (2<=t)%Z) ->
  let budget := if (height e =? 6)%Z then (1#32) else (5#1024) in
  let x := 2*(scale e*loss r false a s false - (1#16))-budget in
  i=2%nat /\ low s=true /\ 0<=x /\ choices e a s x.
Proof.
  intros W C E T B. cbn zeta. unfold choices. rewrite scale_height.
  destruct C as [[Y [->| ->]]|[Y ->]]; rewrite Y in E|-*; twogains W.
  - change (Z.pos r=255+4*t)%Z in E.
    destruct (Z_le_gt_dec 267 (Z.pos r));[left;tall|].
    right;right. assert (r=259%positive \/ r=263%positive) as [->| ->] by lia.
    + split;[reflexivity|]. split.
      * intro C. specialize (B (proj1 (copy_clean C)));lia.
      * right;split;[auto|exists d0;split;[auto|reflexivity]].
    + split;[reflexivity|]. split.
      * intro C. pose proof (proj2 (copy_clean C)) as K;vm_compute in K;intuition discriminate.
      * right;split;[auto|exists d1;split;[auto|reflexivity]].
  - change (Z.pos r=255+4*t)%Z in E.
    destruct (Z_le_gt_dec 271 (Z.pos r));[left;tall|].
    right. assert (r=259%positive \/ r=263%positive \/ r=267%positive) as F by lia.
    destruct F as [->|[->| ->]];[left;split;[reflexivity|split;[left;reflexivity|discriminate]]|..].
    all: right;split;[reflexivity|];split;[|left;discriminate];
       intro C; pose proof (proj2 (copy_clean C)) as K;vm_compute in K;intuition discriminate.
  - change (Z.pos r=2047+4*t)%Z in E.
    destruct (Z_le_gt_dec 2055 (Z.pos r)) as [U|U].
    + lazymatch goal with |- (65<=Z.pos ?p)%Z \/ _ =>
        destruct (Z_le_gt_dec 65 (Z.pos p));[now left|];
        assert (Z.pos p=63)%Z as Q by backshift p end.
      right;right. split;[lia|]. split;[|left;discriminate].
      intro C. pose proof (proj2 (copy_clean C)) as X.
      destruct r as [[r|r|]|r|];try lia.
      cbn [clean clean_from afterT digit low Pos.div2 bit] in X;intuition discriminate.
    + assert (r=2051%positive) by lia. subst r;right;left.
      split;[reflexivity|]. split;[right;reflexivity|discriminate].
Qed.

Lemma high_end {z s} : safe z s -> height z=5%Z -> (65<=Z.pos s)%Z ->
   height (z++bits s)=(-2)%Z.
Proof.
  intros T H U. pose proof (cut_height _ _ T).
  destruct (Z.eq_dec (height (z++bits s)) (-1)) as [A|A];[|lia].
  pose proof (cut_len A) as C. rewrite (scale_height z),H in C.
  change (scale (bits s)*(1#32)==2) in C.
  rewrite Zle_Qle in U. change (65<=num s) in U.
  pose proof (bits_num s). exfalso;lra.
Qed.

End ExtraTail52.

Module ExtraWhite52.
Import Mark52 Barrier52 TagSum52 Extra52 ExtraTail52.

Lemma six_end z : height z=5%Z -> height (z++bits 63%positive)=(-1)%Z.
Proof. intro H. rewrite height_app,H;reflexivity. Qed.

Lemma fourth_shape {z c p m d q n} :
  safe z 63%positive -> height z=5%Z -> ~clean z ->
  score z 63%positive<=(13#8)+(1#32) ->
  walk z 3%positive false c p false m ->
  walk (bits 63%positive) p false d q false n ->
  (1<=m)%nat /\ scale c<=1#256 /\ low p=true /\ large p=true /\
  d=repeat sep 3 /\ q=xO (xO (xO p)) /\
  safe (third c d) q /\ (9<=height (third c d))%Z.
Proof.
  intros U H F B C D.
  destruct (step_cut C (cut_last _ _ U)) as [L _].
  destruct (six_ones L D) as [J Q1].
  assert (1<=m)%nat as M.
  { destruct m;[|lia]. exfalso;exact (F (proj2 (walk_clean_iff C eq_refl) eq_refl)). }
  pose proof (walk_height C) as T.
  assert (scale c<=1#256) as V by
    (rewrite scale_height;exact (pow_mono (-height c) (-8) ltac:(lia))).
  split;[auto|]. split;[auto|]. split;[auto|].
  split;[exact (end_large C)|].
  split;[auto|]. split;[auto|]. split.
  - pose proof (walk_white U (six_end _ H) eq_refl C D) as R.
    pose proof (cut_EV _ _ U).
    unfold third. eapply safe_recover;[exact U|exact (TagRun52.walk_cat C _ _ _ _ _ D)|].
    unfold debt in R;lra.
  - unfold third. rewrite J,!height_app,height_T. cbn [height level];lia.
Qed.

Definition earn z c p :=
  (3#1024)<=margin z 3%positive false c p \/
  (1#128)<=loss 3%positive false c p false<=zeros c.

(* At the exceptional remainder 132 the fragment at 63 ends in 1 T 1 0 b T.
   A gain before this fragment contracts its cost at least eightfold.
   Otherwise b=1 and the output has at least one unit of zero weight. *)
Lemma earn63 e b c p m :
  let x:=[d1;sep;d1;d0;b;sep] in (b=d0 \/ b=d1) ->
  height e=6%Z -> (1<=m)%nat ->
  walk ((e++[sep])++x) 3%positive false c p false m ->
  earn ((e++[sep])++x) c p.
Proof.
  intros x B H N C. rewrite <-app_assoc in C.
  destruct (walk_cut C e x eq_refl) as (a&d&r&i&j&A&D&->&->&L).
  assert (scale (e++[sep])==1#128) as S by now rewrite scale_height,height_app,H.
  pose proof (walk_scale A) as G. cbn [factor] in G.
  pose proof (proj1 (keep_margin A eq_refl (or_introl (ex_intro _ e eq_refl)))) as M.
  pose proof (proj2 (loss_basic A)) as W.
  pose proof (signs a) as P.
  unfold earn,margin,debit,credit in *. cbn [factor] in *.
  rewrite (mass_app (e++[sep])), (mass_app a), (scale_app (e++[sep])), (scale_app a),
          (zeros_app (e++[sep])), (zeros_app a), (loss_cat r false).
  unfold x in *; clear C A. destruct B as [->| ->];
    repeat match goal with T:walk _ _ _ _ _ _ _ |- _ => inversion T;clear T;subst end.
  - rewrite loss_1,loss_T,loss_1,loss_0,loss_J0,loss_JT,loss_nil by assumption.
    left. destruct i;[lia|]. cbn [discount] in G.
    pose proof (discount_range i).
    match goal with |- context [bit (negb (low ?f))] => destruct (low f) end;
       cbn [mass zeros low negb Pos.div2 bit scale];
       match goal with |- context [bit (low ?f)] => destruct (low f) end;
       cbn [bit];nra.
  - rewrite loss_1,loss_T,loss_1,loss_0,loss_J1,loss_T,loss_nil.
    destruct i as [|i].
    + right. rewrite (W eq_refl). specialize (W eq_refl). cbn [discount] in G.
      match goal with |- context [bit (negb (low ?f))] =>
        destruct f as [k|k|]
      end; cbn [bit negb low zeros mass scale]; try lra.
      unfold loss,amount in W;rewrite (num_I (xO k)),num_O in W.
      change (num 3) with (3%Q) in W.
      assert (128<=num k).
      { assert (127<num k) as X by nra. unfold num,inject_Z,Qlt,Qle in X|-*;simpl in X|-*;lia. }
      nra.
    + left. cbn [discount] in G. pose proof (discount_range i).
      match goal with |- context [bit (negb (low ?f))] => destruct (low f) end;
        cbn [mass zeros low negb bit scale]; nra.
Qed.
Lemma paid63 {z c p m d q n e r j a s i} x :
  safe z 63%positive -> height z=5%Z -> ~clean z ->
  score z 63%positive<=(13#8)+(1#32) ->
  walk z 3%positive false c p false m ->
  walk (bits 63%positive) p false d q false n ->
  0<=x -> ((3#1024)<=x \/ earn z c p) ->
  let v:=third c d in
  walk v 3%positive false e r false j ->
  walk (bits q) r false a s false i ->
  score (third e a) s + reserve v q e r - score z 63%positive
    <= x-2*debt z 63%positive.
Proof.
  intros U H F B C D Xp Pay v E A.
  destruct (fourth_shape U H F B C D) as (M&Sc&L&G&J&Q1&T&H1).
  fold v in T,H1.
  destruct (white_alignment D (gap_white 63%positive eq_refl) ltac:(discriminate))
    as (Lq&f&Uf&U1&Y&P).
  assert (f=[]) as K.
  { pose proof (length_cut (six_end _ H) D U1) as N.
    destruct Uf as [->|[->| ->]];cbn [height level] in N;[reflexivity|lia|lia]. }
  subst f.
  pose proof (aligned_total _ _ _ e r a s (six_end _ H) eq_refl C D Y) as Z.
  pose proof (aligned_energy c _ _ _ _ P) as I.
  cbn zeta in Z;fold (third c d) in Z,I; fold v in Z,I.
  fold (third e a) in Z.
  pose proof (keep_margin C eq_refl (or_introl (cut_last _ _ U))) as [J1 _].
  pose proof (loss_basic C) as [J2 _].
  unfold toll,fee in Z.
  assert (shift c []==(1#2)*scale c) as Sh
     by now unfold shift;rewrite app_nil_r.
  destruct (Z.eq_dec (height (v++bits q)) (-1)) as [V|V].
  - pose proof (walk_height C).
    pose proof (aligned_one v q c p [] n e r a s j i 18 V Lq E A
      ltac:(unfold v,third;rewrite U1;reflexivity) (or_introl eq_refl)
      (prefix_copied _ _ _ _ _ _ C (cut_leads _ _ U)) ltac:(lia) L I) as R.
    cbn zeta in R. change (tiny 18) with (1#262144) in R.
    unfold reserve;rewrite V. cbn [Z.eqb Pos.eqb].
    destruct Pay as [Y0|[Y0|[Y0 Y1]]];try lra.
    assert (zeros v==zeros c) as D0 by
      (unfold v,third;rewrite J,!zeros_app;reflexivity || cbn [repeat zeros];ring).
    pose proof (even_debit V Lq E A) as ED.
    pose proof (cut_bounds E). pose proof (discount_range j).
    pose proof (signs c). nra.
  - pose proof (cut_height _ _ T).
    destruct (@aligned_two v q e r a s j i _ _ ltac:(lia) E A I) as [R X].
    pose proof (discount_range j). pose proof (signs e).
    pose proof (proj2 (reserve_two T E)) as O1.
    destruct Pay as [Y0|[Y0|Y0]];nra.
Qed.
End ExtraWhite52.

Module ExtraShort52.
Import Mark52 Barrier52 TagSum52 Extra52 ExtraTail52 ExtraWhite52.
Lemma tail61 {p d q n} : walk (bits 61%positive) p false d q false n ->
  tailD p false d q == 3.
Proof.
  intro D. cbn [bits] in D.
  repeat match goal with T:walk _ _ _ _ _ _ _ |- _ =>
    inversion T;clear T;subst end.
  rewrite tail_1,tail_0,tail_J1.
  cbn [Pos.pred_double].
  rewrite tail_1,tail_11,tail_nil. reflexivity.
Qed.

Lemma delta61 {z c p m d q n} :
  height z=5%Z ->
  walk z 3%positive false c p false m ->
  walk (bits 61%positive) p false d q false n ->
  height (z++bits 61%positive)=(-1)%Z /\
  score (third c d) q + reserve z 61%positive c p - score z 61%positive ==
      (1#16)-2*debt z 61%positive + 3*scale c-waste z c p.
Proof.
  intros H C D. assert (height (z++bits 61%positive)=(-1)%Z) as Y
    by now rewrite height_app,H.
  split;[auto|].
  assert (scale z==1#32) as V by now rewrite scale_height,H.
  pose proof (@cut_identity z 61%positive c p d q) as I. fold (third c d) in I.
  rewrite (tail61 D) in I.
  unfold reserve;rewrite Y;cbn [Z.eqb Pos.eqb].
  unfold debt,energy,floorV in *. change (num 61) with (61%Q) in *.
  change (tip 61) with (1%Q) in *. lra.
Qed.

Lemma pay61 {e a c p m d q n} :
  let z:=third e a in
  (a=pair61 \/ a=long61) -> height z=5%Z ->
  walk z 3%positive false c p false m ->
  walk (bits 61%positive) p false d q false n ->
  score (third c d) q + reserve z 61%positive c p - score z 61%positive
    <= (3#2048)-2*debt z 61%positive.
Proof.
  intros z J H C D.
  pose proof (proj2 (delta61 H C D)) as F.
  assert (exists t,z=(e++[sep])++t /\
     (t=[d1;d1;sep;d1;d1;sep] \/ t=[d1;d1;sep;d1;d1;d1;d1;d1;sep])) as (t&V&R).
  { unfold z,third. destruct J as [->| ->];rewrite <-!app_assoc.
    all: eexists; split;[rewrite <-app_assoc;cbn [app pair61 long61];reflexivity|auto]. }
  pose proof (walk_height C) as HC.
  rewrite V,<-app_assoc in C.
  destruct (walk_cut C e t eq_refl)
     as (u&v&r&i&j&U&B&->&->&_).
  assert (debit r false v p false<=1 /\ (2<=j)%nat) as [E N].
  { clear C U. destruct R as [->| ->];repeat match goal with X:walk _ _ _ _ _ _ _ |- _ =>
      inversion X;clear X;subst end; split;try lia;unfold debit.
    - rewrite loss_11,loss_T,loss_11,loss_T,loss_nil;reflexivity || discriminate.
    - rewrite loss_11,loss_T,loss_1,loss_11,loss_11,loss_T,loss_nil.
      match goal with |- context [low ?p] => destruct (low p) end;discriminate. }
  assert (scale (u++v)<=1#2048) by
    (rewrite scale_height;exact (pow_mono (-height (u++v)) (-11) ltac:(lia))).
  pose proof (cut_bounds U) as G.
  assert (waste z (u++v) p == waste (e++[sep]) u r +
    scale (e++[sep])*credit t - scale u*debit r false v p false) as I.
  { rewrite V. unfold waste,slack,credit,debit.
    rewrite (mass_app (e++[sep])),(zeros_app (e++[sep])),
       (mass_app u),(loss_cat r false). ring. }
  assert ((1#16)<=scale (e++[sep])*(credit t-1)) as A.
  { rewrite V,height_app in H. rewrite scale_height.
    destruct R as [->| ->];cbn [height level] in H.
    - assert (height (e++[sep])=7)%Z as Y by lia. rewrite Y. discriminate.
    - assert (height (e++[sep])=10)%Z as Y by lia. rewrite Y. discriminate. }
  nra.
Qed.
End ExtraShort52.

Module ExtraPay52.
Import Mark52 Barrier52 TagSum52 Extra52 ExtraTail52 ExtraWhite52 ExtraShort52.
Definition one_paid z s Q0 :=
  forall c p m d q n,
    walk z 3%positive false c p false m ->
    walk (bits s) p false d q false n ->
    score (third c d) q + reserve z s c p <= Q0.

Definition two_paid z s Q0 :=
  forall c p m d q n,
    walk z 3%positive false c p false m ->
    walk (bits s) p false d q false n ->
    safe (third c d) q /\ one_paid (third c d) q Q0.

Definition extension z s Q0 :=
  safe z s /\ (one_paid z s Q0 \/ two_paid z s Q0).

Lemma pay_white z Q0 :
  safe z 63%positive -> height z=5%Z -> ~ clean z ->
  score z 63%positive<=(13#8)+(1#32) ->
  score z 63%positive - 2*debt z 63%positive <= Q0 ->
  (score z 63%positive + (3#1024) - 2*debt z 63%positive <= Q0 \/
   (forall c p m, (1<=m)%nat -> walk z 3%positive false c p false m -> earn z c p)) ->
  extension z 63%positive Q0.
Proof.
  intros T H U B G P. split;[auto|right].
  intros c p m d q n C D.
  destruct (fourth_shape T H U B C D) as (M&_&L&K&J&Q1&V&Y).
  split;[auto|].
  intros e r j a s i E A.
  pose proof (paid63
    (Q0-score z 63%positive+2*debt z 63%positive) T H U B C D ltac:(lra)
    ltac:(destruct P as [P|P];[left;lra|right;exact (P _ _ _ M C)]) E A); lra.
Qed.

Theorem extend {u b W c p m d q n e r a s i l} :
  trial u b W c p m d q n e r O a s i l ->
  score u b+W<=13#8 ->
  (m=1%nat -> 1#128 <= W + fee u 3%positive false c p) ->
  extension (third e a) s (score u b+W).
Proof.
  intros T B P.
  destruct (second T) as (Y&U&t&V&N&F).
  assert ((height e=6%Z /\ (q=132%positive \/ q=136%positive)) \/
          (height e=9%Z /\ q=1032%positive)) as R by
    (destruct U as [[H G]|[H G]]; [left|right];split;auto;lia).
  replace (height c+3)%Z with (height e+2)%Z in V by lia.
  destruct (trial_bounds T) as (_&Z1&_&M&Cap&_).
  destruct T as [X B0 S1 L H G C K D T E A R0 O1].
  destruct (classify A R V N F) as (J&L1&O2&Y1).
  set (h := if (height e =? 6)%Z then (1#32) else (5#1024)) in *.
  set (z:=third e a) in *.
  assert (score z s-score u b-W<=h) as R1.
  { unfold h,z,third,paid2,toll in *.
    destruct M as [(HC&SC&M)|(HC&SC&M)]; rewrite Y,HC.
    - change (score ((e++a)++[sep]) s-score u b-W<=1#32).
      specialize (P M);lra.
    - change (score ((e++a)++[sep]) s-score u b-W<=5#1024).
      pose proof (fee_pos (or_introl (cut_last _ _ S1)) C).
      pose proof (arrival_pos B0);lra. }
  assert (score z s<=(13#8)+(1#32)) as G1 by
     (unfold h in R1;destruct ((height e =? 6)%Z);lra).
  assert (safe z s) as S1'.
  { unfold z,third in *. eapply safe_recover;
     [exact T|exact (TagRun52.walk_cat E _ _ _ _ _ A)|lra]. }
  assert (height z=5%Z) as H3.
  { pose proof (walk_height A) as D1. rewrite J in D1.
    unfold z,third. rewrite !height_app. destruct R as [[I [->| ->]]|[I ->]];
      cbn [bits height level] in D1|-*;lia. }
  assert (debt z s==scale e*loss r false a s false - (1#16)) as Cost.
  { assert (scale z==1#32) as Sc by now rewrite scale_height,H3.
    unfold debt,floorV,tip; rewrite L1, Sc. unfold z,third.
    rewrite source_E,(loss_cat r false),(proj2 (loss_basic E) eq_refl); ring. }
  destruct Y1 as [U1|[[-> [D1 A1]]|[-> [D1 A1]]]].
  - split;[auto|left]. intros c' p' m' d' q' n' C' D'.
    pose proof (fall_paid S1' (high_end S1' H3 U1) C' D') as G2.
    unfold third in *;lra.
  - split;[auto|left]. intros c' p' m' d' q' n' C' D'.
    pose proof (pay61 D1 H3 C' D');unfold z in *;lra.
  - apply pay_white;auto;try lra.
    destruct A1 as [A1|[He (b'&D1'&->)]];[left;lra|right].
    unfold z,third; rewrite <-app_assoc. cbn [app].
    intros c' p' m' J1 E1. specialize (earn63 e b' c' p' m' D1' He J1) as Z.
    rewrite <-app_assoc in Z. now apply Z.
Qed.
End ExtraPay52.

Module HeadTail52.
Import Barrier52 TagSum52 Mark52 Zero52 Head52 HeadCut52.

Definition defect x := mass x+1-2*scale x.
Lemma defect_pos x : ended x -> 0<=defect x.
Proof.
  intros [v ->]. unfold defect. rewrite mass_app,scale_app. cbn [mass scale].
  pose proof (scale_cap v);lra.
Qed.
Lemma defect_half v w : ended w -> (1#2)<=defect (v++sep::w).
Proof.
  intros H. induction v as [|[| |] v IH];unfold defect in *;
    cbn [app mass scale];try lra.
  pose proof (defect_pos _ H);unfold defect in *;lra.
Qed.
Lemma terminal_tail {c x} : ended (c::x) -> x<>[] -> ended x.
Proof. exact (ended_suffix [c] x). Qed.
Lemma classic_list (x:list letter) : x=[] \/ x<>[].
Proof. destruct x;[auto|right;discriminate]. Qed.
Lemma clean_value x : ended x ->
  forall f, clean_from f x ->
  2*scale x-zeros x <= (if digit f then 1 else 2).
Proof.
  induction x as [|[| |] x IH];intros T f C;cbn [clean_from scale zeros] in *.
  - destruct T as [v E]. symmetry in E. apply app_eq_nil in E as [_ E];discriminate.
  - destruct (classic_list x) as [->|N].
    + destruct f;cbn [digit scale zeros];lra.
    + specialize (IH (terminal_tail T N) _ C).
      destruct f;cbn [digit afterT] in *;lra.
  - specialize (IH (digit_tail T ltac:(discriminate)) _ C).
    destruct f;cbn [digit] in *;lra.
  - destruct C as [U C].
    specialize (IH (digit_tail T ltac:(discriminate)) _ C).
    rewrite U;cbn [digit] in *;lra.
Qed.

Lemma two_bound x v w : x=v++sep::w -> ended w -> ended x -> clean x ->
  2*scale x - zeros x <= unpaid x+(1#2).
Proof.
  intros -> E T C. pose proof (defect_half v w E) as D.
  assert (ones (v++sep::w)<=3*defect (v++sep::w)-1) as V.
  { destruct v as [|[| |] v].
    - cbn [app] in C,D|-*.
      pose proof (clean_value _ E (afterT Free) C) as I.
      unfold defect,ones in *;cbn [afterT digit scale zeros mass] in *;lra.
    - assert (ended (v++sep::w)) as TW.
      { apply (@terminal_tail sep);[exact T|]. destruct v;discriminate. }
      pose proof (clean_value _ TW Free C) as I.
      unfold defect,ones in *;cbn [digit app scale zeros mass] in *;lra.
    - pose proof (clean_value _ T _ C) as I.
      pose proof (defect_half v w E).
      unfold defect,ones in *;cbn [digit app scale zeros mass] in *;lra.
    - pose proof (clean_value _ T _ C) as I.
      pose proof (defect_half v w E).
      unfold defect,ones in *;cbn [digit app scale zeros mass] in *;lra. }
  unfold ones,unpaid,defect,credit in *;lra.
Qed.

Definition gain_bill t g x :=
  scale t * ((1#16)*(7*scale g-6)+(7#8)*scale g*unpaid x).

Lemma one_prices {t v a f i y p} :
  walk t 3%positive false a f i O -> gain v f i y p O -> ended v ->
  exists g x, v=g++x /\ (g=[d1] \/ g=[d1;d1]) /\ ended x /\ clean x /\
    gain_bill t g x<=fee (t++v) 3%positive false (a++y) p /\
    (leads 18 t -> proper 0 t -> (0<=height t)%Z ->
     zeros (t++v)==2*scale (t++v) ->
     1#32<=zeros (a++y)-loss 3%positive false (a++y) p false-scale (a++y) ->
     1#32<=4*(1#262144)+scale t*allowance1 (scale g) x).
Proof.
  intros V G E.
  destruct (gain_bounds G E) as (_&_&g&x&I&J&U&C&B&A).
  exists g,x. split;[exact I|]. split;[exact J|]. split;[exact U|]. split;[auto|].
  pose proof (walk_scale V) as T. cbn [factor discount] in T.
  assert (scale t==factor i * scale a) as X by lra.
  pose proof (Qlt_le_weak _ _ (proj1 (signs a))) as D.
  split.
  - unfold gain_bill. rewrite X, (fee_transport V eq_refl).
    pose proof (Qmult_le_compat_r _ _ _ B D);lra.
  - intros L P H Z R. pose proof (price_lead L P H V) as K.
    change (tiny 18) with (1#262144) in K.
    rewrite zeros_app,scale_app in Z.
    rewrite zeros_app,scale_app,(loss_cat f i),
      (proj2 (loss_basic V) eq_refl) in R.
    pose proof (Qmult_le_compat_r _ _ _ A D). rewrite X in K,Z|-*. lra.
Qed.

Lemma rich_heads {t g x} :
  leads 18 t -> clean t -> (g=[d1] \/ g=[d1;d1]) -> ended x ->
  zeros (t++g++x)==2*scale (t++g++x) ->
  2*scale x - zeros x <= unpaid x+(1#2) ->
  heads t<=2*tiny 18 + 2*gain_bill t g x.
Proof.
  intros L C G T Z H.
  pose proof (input_heads L C) as P.
  pose proof (Qlt_le_weak _ _ (proj1 (signs t))) as A.
  pose proof (Qmult_le_compat_r _ _ _ H A).
  pose proof (Qmult_le_compat_r _ _ _ (unpaid_pos _ T) A).
  rewrite !zeros_app,!scale_app in Z.
  unfold gain_bill. destruct G as [->| ->];cbn [zeros scale] in *;lra.
Qed.

Lemma last_digits {v} : ended v -> clean v ->
  (2*scale v-zeros v<=unpaid v+(1#2) -> False) ->
  exists d, v=d++[sep] /\ ~In sep d /\ clean d.
Proof.
  intros [d ->] V N. exists d. split; [auto|].
  split; [|exact (clean_left _ _ _ V)].
  intro I. destruct (in_split _ _ I) as (u&w&->). apply N.
  apply (two_bound _ u (w++[sep])); [now rewrite <-app_assoc|now exists w|eexists;reflexivity|exact V].
Qed.

Lemma single_cost t g d :
  (g=[d1] \/ g=[d1;d1]) -> ~In sep d -> clean d ->
  gain_bill t g (d++[sep]) == (1#16)*scale t*(7*ones (g++d)+1) /\
  (ones (g++d)==1 \/ ones (g++d)==3 \/ ones (g++d)==7).
Proof.
  intros G N C.
  pose proof (plain_mass _ N) as M.
  assert (unpaid (d++[sep])==(1#2)*ones d) as H.
  { unfold unpaid,credit,ones;rewrite mass_app,zeros_app,scale_app.
    cbn [mass scale zeros];lra. }
  split.
  - unfold gain_bill;rewrite H. unfold ones;destruct G as [->| ->];
      cbn [app scale zeros mass];ring.
  - destruct (clean_top _ _ N C) as [F|[_ F]];
      unfold top in F;destruct G as [->| ->]; unfold ones;cbn [app mass zeros];
      solve [left;lra|right;left;lra|right;right;lra].
Qed.

Lemma halve {t n} : scale t < 2^n -> scale t <=(1#2)*2^n.
Proof.
  rewrite scale_height,<-pow_back. intros A.
  destruct (Z_le_gt_dec n (-height t)) as [I|I].
  - pose proof (pow_mono _ _ I);lra.
  - apply pow_mono;lia.
Qed.

(* The same last digit estimate at the two price cutoffs.  With a
   single T, the number of weighted ones is 1, 3 or 7; the price bounds
   the dyadic scale immediately before this block. *)
Lemma single_cap t g d :
  (g=[d1] \/ g=[d1;d1]) -> ~In sep d -> clean d ->
  gain_bill t g (d++[sep]) <1#128 ->
  scale t * allowance1 (scale g) (d++[sep]) <=31#1024 /\
  (gain_bill t g (d++[sep]) <5#1024 ->
   scale t<=1#128 /\ scale t*ones (g++d)<=1#128).
Proof.
  intros G N K F. destruct (single_cost t _ _ G N K) as [E A].
  assert (16*allowance1 (scale g) (d++[sep]) <= 33*ones (g++d)+15) as P.
  { pose proof (plain_mass _ N).
    unfold allowance1,unpaid,credit,ones. rewrite mass_app,zeros_app,scale_app.
    destruct G as [->| ->];cbn [app scale zeros mass];lra. }
  pose proof (Qmult_le_compat_r _ _ _ P (Qlt_le_weak _ _ (proj1 (signs t)))) as B.
  rewrite E in F|-*.
  destruct A as [A|[A|A]];rewrite A in F,B|-*.
  all: split; [|intro]; first [lra|
    let shrink k := assert (scale t<2^k) as L by lra; pose proof (halve L); lra in
    first [shrink (-6)%Z|shrink (-7)%Z|shrink (-8)%Z|shrink (-9)%Z]].
Qed.

Lemma only_last {u b c p D} :
  actual u b -> safe u b -> walk u 3%positive false c p false 1 ->
  limit u c p D -> D<=5#1024 ->
  exists t d, u=t++d++[sep] /\ clean t /\ ~In sep d /\
    scale t<=1#128 /\ scale t*ones d<=1#128.
Proof.
  intros M T C B P.
  destruct (first_bill M T C B) as (t&x&a&y&f&i&->&->&V&G&L&K&U&A).
  destruct (one_prices V G U) as (g&v&->&J&E&X&H&_).
  unfold limit in B.
  assert (gain_bill t g v < D) as F by lra.
  destruct (last_digits E X) as (d&->&N&D1).
  { intro R. pose proof (rich_heads L K J E ltac:(lra) R) as U0.
    change (tiny 18) with (1#262144) in U0. unfold open_bill in A; lra. }
  exists t,(g++d);rewrite <-app_assoc. split;[auto|]. split;[auto|].
  split.
  - rewrite in_app_iff. destruct J as [->| ->];cbn [In];intuition discriminate.
  - exact (proj2 (single_cap t g d J N D1 ltac:(lra)) ltac:(lra)).
Qed.
End HeadTail52.

Import HeadTail52 Head52 HeadCut52 ExtraPay52 ExtraTail52 Barrier52 TagSum52 Mark52 Zero52.

Module HeadPrior52.
Import Barrier52 TagSum52 Mark52 Zero52 Head52 HeadCut52 HeadTail52.

Lemma align_trail {v w t d} : through v w=t++d++[sep] -> ~In sep d ->
  exists h, t=v++sep::h /\ w=h++d.
Proof.
  unfold through. rewrite (app_assoc t d).
  intros E N. apply app_inj_tail in E as [E _].
  destruct (TagCut52.focus _ _ _ _ _ (eq_sym E)) as [H|(r&->&_)].
  - exact H.
  - exfalso;apply N;rewrite in_app_iff;right;left;auto.
Qed.

Lemma prefix_tip {p h d q} : trail p (h++d) q -> clean h -> (1#2)*top h<=tip p.
Proof.
  intros T K.
  pose proof (trail_plain T) as N;rewrite in_app_iff in N.
  destruct (clean_top h Free ltac:(tauto) K) as [E|[_ E]].
  - rewrite E. unfold tip;destruct (low p);lra.
  - rewrite E. unfold tip;destruct (low p) eqn:L;[lra|exfalso].
    destruct h as [|b h];[discriminate|].
    inversion T;subst;rewrite L in *.
    cbn [In] in N.
    destruct (clean_top h Zeroed ltac:(tauto) K) as [F|[F _]];
       [unfold top in E,F;cbn [bit zeros scale] in E;lra|discriminate].
Qed.

Lemma rem_last k b : bits b = repeat d0 k++[d1] -> remB b==0.
Proof.
  revert b. induction k;intros [b|b|] E;cbn [bits repeat app] in E;try discriminate.
  - destruct b;discriminate.
  - apply rem_H.
  - injection E as E. rewrite rem_O,(IHk b E). reflexivity.
Qed.
Lemma rem_start {b w} : bits b=d1::d0::last_run w -> remB b==1.
Proof.
  destruct b;intro E;try discriminate. injection E as E.
  rewrite rem_I,(rem_last (S (length w)) _ E). reflexivity.
Qed.
Lemma pre_shape {b a p y r w} :
  low p=true -> bits b=a++d0::last_run w -> walk a p false y r false O ->
  remB b<=1 /\ scale y*tip r==1.
Proof.
  intros L B W.
  assert (~In sep a) as N by (intro I;apply (bits_only b);rewrite B,in_app_iff;auto).
  destruct (no_gain_shape W N) as [(->&->&<-)|(->&->&F)].
  - split.
    + rewrite (rem_last (S (length w)) _ B);lra.
    + unfold tip;rewrite L;reflexivity.
  - split.
    + rewrite (rem_start B);lra.
    + unfold tip,digit2;rewrite F;destruct (low (Pos.div2 p));reflexivity.
Qed.

Lemma trail_parts {c y r w q t d} :
  height (through (c++y) w++bits q)=(-1)%Z -> gapB q==1 ->
  debt (through (c++y) w) q==0 -> trail r w q -> scale y*tip r==1 ->
  through (c++y) w=t++d++[sep] -> clean t -> ~In sep d ->
  scale t<=1#128 -> scale t*ones d<=1#128 ->
  clean c /\ scale c<=1#64 /\ zeros c<=scale c+(1#128).
Proof.
  intros H G V T R E K N X A.
  pose proof (trail_weight H G) as Z.
  destruct (align_trail E N) as (h&->&->).
  split.
  { exact (clean_left _ _ _ (clean_left _ _ _ K)). }
  pose proof (@clean_right [sep] h _ (clean_right K)) as F.
  pose proof (prefix_tip T F) as I.
  pose proof (trail_plain T) as J. rewrite in_app_iff in J.
  pose proof (plain_mass h ltac:(tauto)) as M.
  assert (top (h++d)==top h+scale h*ones d) as O1.
  { unfold top,ones;rewrite scale_app,zeros_app,<-(plain_mass _ N);ring. }
  rewrite O1 in Z.
  assert (scale (c++y)*tip r==scale c) as Y.
  { rewrite scale_app,<-Qmult_assoc,R;ring. }
  pose proof (Qlt_le_weak _ _ (proj1 (signs (c++y)))) as P.
  pose proof (Qmult_le_compat_r _ _ _ I P) as B.
  rewrite scale_app in X,A. cbn [scale] in X,A.
  split.
  - assert (tip r<=1) as U by (unfold tip;destruct (low r);lra).
    pose proof (Qmult_le_compat_r _ _ _ U P).
    pose proof (signs h).
    assert (1<=scale h) as D by lra.
    pose proof (Qmult_le_compat_r _ _ _ D P);lra.
  - pose proof (zeros_mono c y). lra.
Qed.

Definition ceiling:=146*((1#128)+(1#262144))+(1#8)+(1#32)+(1#4).

Lemma score_cap {x k u b c p} :
  seed x -> history x k (u++bits b) -> safe u b ->
  height (u++bits b)=(-2)%Z -> walk u 3%positive false c p false O ->
  low p=true -> remB b<=1 -> clean c -> scale c<=1#64 ->
  zeros c<=scale c+(1#128) ->
  score u b-2*debt u b<=ceiling.
Proof.
  intros S M U E C L B K X A.
  pose proof (TagPay52.history_146 S M (cut_proper _ _ U)) as P.
  pose proof (final_heads (cut_leads _ _ U) C L K) as R.
  change (tiny 18) with (1#262144) in R.
  pose proof (height_two E) as Y.
  pose proof (walk_scale C) as J.
  cbn [factor discount] in J.
  pose proof (Qmult_le_compat_r _ _ _ B (Qlt_le_weak _ _ (proj1 (signs u)))) as I.
  pose proof (cut_EV _ _ U).
  pose proof (floorV_bound u b).
  pose proof (signs u).
  unfold score,debt,ceiling;lra.
Qed.

Lemma prior_bound {z q W t d} :
  arrival z q W -> height z=2%Z ->
  height (z++bits q)=(-1)%Z -> gapB q==1 -> debt z q==0 ->
  z=t++d++[sep] -> clean t -> ~In sep d ->
  scale t<=1#128 -> scale t*ones d<=1#128 ->
  ones z<=ceiling.
Proof.
  intros (x&k&u&b&c&p&m&v&n&S&M&N&U&C&L&D&->&_) H2 H G V E K I X A.
  pose proof (odd_source U (history_zero S M N) D (gap1_low _ G)) as O1.
  destruct (last_odd D (gap1_low _ G)) as (a&y&r&w&j&B&J&Z&Y&T).
  assert (m=O /\ j=O) as [-> ->].
  { pose proof (walk_height C).
    pose proof (walk_height D).
    rewrite height_app in O1;rewrite !height_app in H2;cbn [height level] in H2;lia. }
  pose proof (falls U O1 (TagRun52.walk_cat C _ _ _ _ _ D)) as F.
  rewrite (score_white H G),V in F.
  destruct (pre_shape L B Y) as [B1 R].
  rewrite J,(app_assoc c y) in H,V,E. fold (through (c++y) w) in H,V,E.
  destruct (trail_parts H G V T R E K I X A) as (Q&Hc&Zc).
  pose proof (score_cap S M U O1 C L B1 Q Hc Zc).
  unfold ones;lra.
Qed.

Theorem last_impossible {u b W c p d q n e r j a s i l} :
  trial u b W c p 1 d q n e r j a s i l ->
  rest (height c) p=1%Z ->
  (clean c \/ paid2 u b c p e a s <=(5#32)*scale c) -> False.
Proof.
  intros T R P.
  pose proof (last_limit T R) as B.
  pose proof (proj1 (trial_small T)) as H2.
  pose proof (proj1 (proj2 (trial_bounds T))) as V.
  destruct T as [M W0 S1 L Y G C K D T E A R0 O1].
  destruct P as [P|P].
  - exact (clean_impossible M S1 C K B P).
  - assert (paid2 u b c p e a s <=5#1024) as U by (unfold limit in B;lra).
    destruct (only_last M S1 C B U) as (t&v&H&F&I&X&J).
    pose proof (prior_bound W0 H2 Y G V H F I X J).
    unfold limit,ceiling in *;lra.
Qed.
End HeadPrior52.

Import HeadPrior52 HeadTail52 Head52 HeadCut52 ExtraPay52 ExtraTail52 Barrier52 TagSum52 Mark52 Zero52.

Lemma pin_gain {u c p} :
  leads 18 u -> proper 0 u -> ended u ->
  walk u 3%positive false c p false 1 ->
  zeros u==2*scale u ->
  1#32<=zeros c-loss 3%positive false c p false-scale c ->
  (1#128)<=fee u 3%positive false c p.
Proof.
  intros L P U C Z R. destruct (Qlt_le_dec (fee u 3%positive false c p) (1#128)) as [F|F];[|exact F].
  destruct (first_gain C eq_refl ltac:(discriminate))
    as (t&v&a&y&f&i&n&->&->&B&V&G).
  injection B as <-.
  destruct (gain_front G L P U) as (Lt&Pt&Ht&Ev).
  destruct (one_prices V G Ev) as (g&x&->&J&E&K&D&A).
  specialize (A Lt Pt Ht Z R).
  assert (gain_bill t g x<1#128) as B by lra.
  destruct (last_digits E K) as (h&->&N&H).
  { intro I. pose proof (Qlt_le_weak _ _ (proj1 (signs t))) as T.
    pose proof (Qmult_le_compat_r _ _ _ I T).
    unfold gain_bill,allowance1 in *. destruct J as [->| ->];cbn [scale] in *;lra. }
  pose proof (proj1 (single_cap t g h J N H B)); lra.
Qed.

Lemma single_price {u b W c p d q n e r a s i l} :
  trial u b W c p 1 d q n e r O a s i l ->
  1#128 <= W + fee u 3%positive false c p.
Proof.
  intros T. pose proof (trial_even T) as Even.
  destruct (trial_bounds T)
    as (_&V&Z&[(HC&SC&_)|(_&_&M)]&_);[|discriminate].
  pose proof (proj1 (trial_small T)) as HU.
  destruct T as [X B S L H G C K D T E A R O1].
  pose proof (arrival_pos B) as W0.
  pose proof (proper_left _ (cut_proper _ _ S)) as P.
  pose proof (rest_weight c p ltac:(lia) K) as Y. rewrite SC in Y.
  assert (2<=rest (height c) p)%Z as M by lia. rewrite Zle_Qle in M.
  change (inject_Z 2) with (2%Q) in M.
  pose proof (pin_gain (cut_leads _ _ S) P (cut_last _ _ S) C Z ltac:(lra)).
  lra.
Qed.

Theorem trial_paid {u b W c p m d q n e r j a s i l} :
  trial u b W c p m d q n e r j a s i l -> score u b+W<=13#8 ->
  extension (third e a) s (score u b+W).
Proof.
  intros T U.
  destruct j.
  - apply (extend T U); intro J; subst m. now apply (single_price T).
  - destruct (proj2 (trial_small T)) as [->| ->].
    + destruct (rest_one_trial T ltac:(discriminate)) as (Y&_&D).
      exfalso;exact (last_impossible T Y D).
    + pose proof (Extra52.double_ends T); discriminate.
Qed.

Module Finish52.
Import HeadPrior52 HeadTail52 Head52 HeadCut52 ExtraPay52 ExtraTail52 Barrier52 TagSum52 Mark52 Zero52.

(* Budget for future small errors.  Each pair of scans copies at least
   one more leading separator, even across the boundary of a group. *)
Record phase := Ph { depth:nat; late:bool }.
Definition tick i := if late i then Ph (S (depth i)) false else Ph (depth i) true.
Definition charge i := (if late i then 18 else 24)*tiny (depth i).
Definition pace u b i :=
  (18<=depth i)%nat /\ leads (depth i) u /\
  (late i=true -> forall y q g, walk (u++bits b) 3%positive false y q false g ->
    leads (S (depth i)) (y++[sep])).

Lemma pace_step {u b i y q g} :
  pace u b i -> walk (u++bits b) 3%positive false y q false g ->
  pace (y++[sep]) q (tick i).
Proof.
  intros (H&L&B) W. pose proof (leads_add _ _ (bits b) L) as P.
  unfold pace,tick. destruct (late i);cbn [depth late].
  - split;[lia|]. split;[apply (B eq_refl _ _ _ W)|discriminate].
  - split;[auto|]. split;[exact (front_one W P)|].
    intros _ z r v R. rewrite <-app_assoc in R.
    exact (front_two W R P).
Qed.

Lemma charge_cost i :
  0<tiny (depth i) /\ 0<charge i /\
  charge (tick i)+4*tiny (depth i)<=charge i /\
  charge (tick (tick i))+8*tiny (depth i)<=charge i.
Proof.
  destruct i as [l [|]];unfold charge,tick,tiny;cbn [depth late repeat scale].
  all: pose proof (signs (repeat sep l));repeat split;lra.
Qed.
Lemma charge_cap {u b i} : pace u b i -> charge i<=24#262144.
Proof.
  intros (N&_).
  assert (tiny (depth i)<=1#262144) as A.
  { unfold tiny. rewrite scale_seps. apply (pow_mono _ (-18)%Z);lia. }
  unfold charge;destruct (late i);lra.
Qed.

Record stage u b i : Prop := {
  st_safe:safe u b;
  st_real:actual u b;
  st_pace:pace u b i
}.
Definition startable u b i W :=
   stage u b i /\ (height (u++bits b)=(-1)%Z -> arrival u b W) /\
   0<=W /\ score u b+W+charge i<=13#8.

Inductive live : list letter -> Prop :=
| ready u b i W : startable u b i W -> live (u++bits b)
| skip x y : F x=Some y -> live y -> live x.

Definition round u b c p m d q n :=
  F (u++bits b)=Some (third c d++bits q) /\
  walk u 3%positive false c p false m /\ low p=true /\
  walk (bits b) p false d q false n.

Lemma advance {u b i} : stage u b i ->
  exists c p m d q n, round u b c p m d q n.
Proof.
  intros [S _ _].
  destruct (safe_step S) as (y&q&g&F1&W).
  destruct (split_walk S W) as (c&d&p&m&n&->&C&D&L&_).
  exists c,p,m,d,q,n. unfold round;auto.
Qed.

Lemma round_stage {u b i c p m d q n} :
  stage u b i -> round u b c p m d q n ->
  safe (third c d) q -> stage (third c d) q (tick i).
Proof.
  intros [S0 (x&k&M&H&B) P] (F1&C&L&D) S1. constructor;[exact S1| |].
  - exists x,(S k). split;[auto|]. split;[|lia].
    exact (h_next _ _ _ _ H (cut_proper _ _ S0) F1).
  - exact (pace_step P (TagRun52.walk_cat C _ _ _ _ _ D)).
Qed.

Lemma finish_round {u b i c p m d q n} :
  stage u b i -> round u b c p m d q n ->
  score (third c d) q + reserve u b c p + charge (tick i)<=13#8 ->
  live (third c d++bits q).
Proof.
  intros U A H. pose proof U as [S0 (x&k&M&V&B) P].
  pose proof A as (F1&C&L&D).
  pose proof (proj1 (reserve_two S0 C)) as R.
  pose proof (charge_cost (tick i)).
  apply (ready _ _ (tick i) (reserve u b c p)). split.
  - apply (round_stage U A).
    exact (safe_recover _ _ _ _ _ S0 (TagRun52.walk_cat C _ _ _ _ _ D) ltac:(unfold third in H;lra)).
  - split;[|auto]. intro. exists x,k,u,b,c,p,m,d,n. split;[auto|]. split;[auto|]. split;[auto|]. split;[auto|]. split;[auto|]. split;[auto|]. split;[auto|]. split;reflexivity.
Qed.

Lemma finish_one {u b i Q0} :
  stage u b i -> one_paid u b Q0 -> Q0+charge i <=13#8 ->
  live (u++bits b).
Proof.
  intros S1 O1 H. destruct (advance S1) as (c&p&m&d&q&n&A).
  pose proof A as (F1&C&L&D).
  apply (skip _ _ F1). apply (finish_round S1 A).
  pose proof (charge_cost i). specialize (O1 _ _ _ _ _ _ C D). lra.
Qed.
Lemma finish_extension {u b i Q0} :
  stage u b i -> extension u b Q0 -> Q0+charge i <=13#8 ->
  live (u++bits b).
Proof.
  intros U (_&[R|R]) H;[exact (finish_one U R H)|].
  destruct (advance U) as (c&p&m&d&q&n&A).
  pose proof A as (F1&C&L&D).
  destruct (R _ _ _ _ _ _ C D) as [G O1].
  apply (skip _ _ F1).
  exact (finish_one (round_stage U A G)
    O1 ltac:(pose proof (charge_cost i);lra)).
Qed.
End Finish52.

Import HeadPrior52 HeadTail52 Head52 HeadCut52 ExtraPay52 ExtraTail52 Barrier52 TagSum52 Mark52 Zero52 Finish52.

Lemma pay_pair {u b h W c p m d q n e r j a s i} :
  startable u b h W -> height (u++bits b)=(-1)%Z ->
  round u b c p m d q n -> stage (third c d) q (tick h) ->
  round (third c d) q e r j a s i ->
  4*tiny (depth h)<score (third c d) q-score u b ->
  live (third e a++bits s).
Proof.
  intros (U&Arr&W0&B) H T Y A1 P.
  specialize (Arr H).
  pose proof U as [S0 X (N&L&_)].
  pose proof Y as [S1 _ _].
  destruct T as (F1&C&K&D). pose proof A1 as (F2&E&J&A).
  pose proof (charge_cost h) as Z.
  pose proof (TagRun52.walk_cat C _ _ _ _ _ D) as Y1.
  pose proof (TagRun52.walk_cat E _ _ _ _ _ A) as Y2.
  destruct (Qeq_dec (gapB b) 1) as [G|G].
  - pose proof (white_transfer S0 H G C D E) as R.
    destruct (Qlt_le_dec (13#8)
      (score (third e a) s+reserve (third c d) q e r +charge (tick (tick h)))) as [O1|O1].
    2: exact (finish_round Y A1 O1).
    assert (trial u b W c p m d q n e r j a s i (depth h)) as V.
    { pose proof (pace_step (st_pace _ _ _ Y) Y2) as P2.
      pose proof (charge_cap P2) as Max.
      unfold third in *. constructor;try assumption;lra. }
    pose proof (trial_paid V ltac:(lra)) as R1.
    exact (finish_extension
      (round_stage Y A1 (proj1 R1)) R1 ltac:(lra)).
  - apply (finish_round Y A1).
    destruct (pair_bound S0 L H G Y1 P S1 Y2) as [T1 T2].
    destruct (Z.eq_dec (height (third c d++bits q)) (-2)) as [M|M].
    + pose proof (fall_paid S1 M E A) as K1.
      unfold third in *;lra.
    + assert (reserve (third c d) q e r==0) as R by
          (unfold reserve;rewrite (proj2 (Z.eqb_neq _ _) M);reflexivity).
      rewrite R;unfold third;lra.
Qed.

Lemma live_round {u b h W} :
  startable u b h W -> exists v, F (u++bits b)=Some v /\ live v.
Proof.
  intro I. pose proof I as (U&Arr&W0&B). pose proof U as [S0 X P].
  destruct (advance U) as (c&p&m&d&q&n&T).
  pose proof T as (F1&C&L&D). eexists;split;[exact F1|].
  pose proof (charge_cost h) as Z.
  destruct (Z.eq_dec (height (u++bits b)) (-2)) as [H|H].
  - apply (finish_round U T).
    pose proof (fall_paid S0 H C D).
    pose proof (cut_EV _ _ S0). unfold third,debt in *;lra.
  - assert (height (u++bits b)=(-1)%Z) as H1 by (pose proof (cut_height _ _ S0);lia).
    destruct (Qlt_le_dec (4*tiny (depth h)) (score (third c d) q-score u b)) as [A|A].
    + pose proof (TagRun52.walk_cat C _ _ _ _ _ D) as Y1.
      pose proof (safe_next S0 ltac:(lra) Y1) as S1.
      pose proof (round_stage U T S1) as Y.
      destruct (advance Y) as (e&r&j&a&s&i&T2).
      apply (skip _ _ (proj1 T2)).
      exact (pay_pair I H1 T Y T2 A).
    + apply (finish_round U T).
      assert (reserve u b c p==0) as R by (unfold reserve;rewrite H1;reflexivity).
      rewrite R;lra.
Qed.

Theorem seed_forever x : seed x -> forever x.
Proof.
  intros S0. destruct (Opening.initial _ S0) as (u&b&H&S1&E&Q0).
  apply (history_forever H).
  exists live. split.
  - apply (ready _ _ (Ph 18 false) 0). split.
    + constructor;[exact S1|exists x,36%nat;auto|].
      split;[cbn;lia|]. split;[exact (cut_leads _ _ S1)|discriminate].
    + split;[lia|]. change (charge (Ph 18 false)) with (24*(1#262144)).
      split;lra.
  - intros z V. destruct V as [a q i W J|a v F1 L].
    + exact (live_round J).
    + exists v;auto.
Qed.

End Counter.

Import Individual62 Longitudinal ES_v3 DivModCases String List Lia ZifyNat NArith.
Import ListNotations Diagonal Counter.
Open Scope nat.
Open Scope list.

Module TM52.
Definition tm := Eval compute in (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---").
Lemma local_rules : rules tm A B C.
Proof. check_rules. Qed.
Theorem nonhalt : ~halts tm c0.
Proof.
  apply (reduction tm A B C local_rules (o*>0inf) [d1]).
  - unfold start, send; esx.
  - repeat constructor.
  - exact (seed_forever _ seed52).
Qed.
End TM52.
Print Assumptions TM52.nonhalt.

Module TM53.
Definition tm := Eval compute in (TM_from_str "1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---").
Lemma local_rules : rules tm B C D.
Proof. check_rules. Qed.
Theorem nonhalt : ~halts tm c0.
Proof.
  apply (reduction tm B C D local_rules (t*>o*>o*>0inf) [sep;d0;d0;d1]).
  - unfold start, send; esx.
  - eapply vT with (s':=z*>z*>o*>0inf).
    + apply BoundedConfig.sideRLs_c_spec with (r:=o++o) (r':=z++z++o) (T:=1000); reflexivity.
    + repeat constructor.
  - exact (seed_forever _ seed53).
Qed.
End TM53.
Print Assumptions TM53.nonhalt.

Module TM54.
Definition tm := Eval compute in (TM_from_str "1LB0LA_1LC0LC_1RD0RE_1LA1RC_1RC0RF_0RC---").
Lemma local_rules : rules tm C D A.
Proof. check_rules. Qed.
Theorem nonhalt : ~halts tm c0.
Proof.
  apply (reduction tm C D A local_rules (0inf) []).
  - unfold start, send; esx.
  - repeat constructor.
  - exact (seed_forever _ seed54).
Qed.
End TM54.
Print Assumptions TM54.nonhalt.

Module TM55.
Definition tm := Eval compute in (TM_from_str "1LB0LB_1RC0RE_1LD1RB_1LA0LD_1RB0RF_0RB---").
Lemma local_rules : rules tm B C D.
Proof. check_rules. Qed.
Theorem nonhalt : ~halts tm c0.
Proof.
  apply (reduction tm B C D local_rules (z*>o*>0inf) [d0;d1]).
  - unfold start, send; esx.
  - repeat constructor.
  - exact (seed_forever _ seed55).
Qed.
End TM55.
Print Assumptions TM55.nonhalt.
