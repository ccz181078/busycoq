(** * Reading the queue forward, with the pushed blocks counted, and the doublings before each block of 7 sums *)
From BusyCoq Require Import FibBig FibStack3 FibStack3Hard FibStack3Laws GoldenLog FibStack3Read FibStack3Log
  FibStack3Run FibStack3Exact.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Ltac Zify.zify_post_hook ::= idtac.
Open Scope Z_scope.
Open Scope list_scope.
Notation LGo := FibStack3Laws.Go.

(** ** The laws of FibStack3Laws.v on integers *)
Definition GZ d ds m x l m' x' l' := GoU d ds (Z.to_nat m) (Z.to_nat x) (map Z.to_nat l) (Z.to_nat m') (Z.to_nat x')
  (map Z.to_nat l').
Lemma vV m : v (Z.to_nat m) = Z.to_nat (V m). Proof. unfold V. now rewrite Nat2Z.id. Qed.
Lemma vVS m : 0 <= m -> v (S (Z.to_nat m)) = Z.to_nat (V (m+1)). Proof. intro. rewrite <-vV. f_equal. lia. Qed.
Lemma list_sum_len l : pz l -> Z.of_nat (sum (map Z.to_nat l)) = sm l.
Proof. intro H. destruct (sm_nat l H) as [-> ?]. lia. Qed.
Lemma GoU_eq e us m x l m' x' l' x1 x1' m1 : GoU e us m x l m' x' l' -> x1 = x -> m1 = m' -> x1' = x' ->
  GoU e us m x1 l m1 x1' l'.
Proof. now intros H -> -> ->. Qed.
Lemma e_up m x l : 0 <= m -> V m + 2 <= x -> GZ 1 [] m x l (m+1) (x - V m - 1) l.
Proof. intros Hm H. pose proof (V_ge m). refine (GoU_eq _ _ _ _ _ _ _ _ _ _ _ (GoU_up _ (Z.to_nat x) _ _) _ _ _);
  rewrite ?vV; lia. Qed.
Lemma e_turns m x l k : 2 <= m -> 1 <= x -> 0 <= k -> x + 2*k <= V m + 1 -> GZ (3 * Z.to_nat k) [] m x l m (x+2*k) l.
Proof.
  intros Hm Hx Hk H. unfold GZ. pose proof (vV m) as E. replace (Z.to_nat m) with (S (S (Z.to_nat (m-2)))) in * by lia.
  refine (GoU_eq _ _ _ _ _ _ _ _ _ _ _ (GoU_turns _ (Z.to_nat x) _ (Z.to_nat k) _ _) _ _ _); lia.
Qed.
Lemma e_eat m a l : 1 <= m -> 0 <= a -> GZ 2 [] m (V m) (a::l) (m+1) (a+1) l.
Proof.
  intros Hm Ha. unfold GZ. cbn [map]. rewrite <-vV. replace (Z.to_nat m) with (S (Z.to_nat (m-1))) by lia.
  refine (GoU_eq _ _ _ _ _ _ _ _ _ _ _ (GoU_eat _ _ _) _ _ _); lia.
Qed.
Definition evok u m a := a + 2 <= V (m+1) \/ (V (m+1) + 2 <= a /\ a + 2 <= V (m+3)) \/ (u = true /\ V (m+3) + 1 <= a /\
  a + 2 <= 2 * V (m+3)).
Lemma not_bad u m a : 1 <= m -> 0 <= a -> evok u m a -> ~ Bad (S (Z.to_nat (m-1))) (Z.to_nat a) /\
  (u = false -> (Z.to_nat a <= v (S (S (S (S (Z.to_nat (m-1)))))))%nat) /\
  (v (S (S (Z.to_nat (m-1)))) <? Z.to_nat a)%nat = (V (m+1) <? a) /\
  (v (S (S (S (S (Z.to_nat (m-1)))))) <? Z.to_nat a)%nat = (V (m+3) <? a).
Proof.
  intros Hm Ha H. pose proof (V_ge (m+1)). pose proof (V_ge (m+3)). pose proof (V_rec1 m ltac:(lia)).
    pose proof (V_ge (m+2)).
  unfold Bad. replace (S (S (Z.to_nat (m-1)))) with (Z.to_nat (m+1)) by lia.
  replace (S (S (Z.to_nat (m+1)))) with (Z.to_nat (m+3)) by lia. rewrite !vV. unfold evok in H.
  split; [lia|]. split; [intros ->; destruct H as [H|[H|[H _] ] ]; [lia|lia|discriminate] |].
  split; apply eq_true_iff_eq; rewrite Nat.ltb_lt, Z.ltb_lt; lia.
Qed.
Lemma e_zero m a l : 1 <= m -> 0 <= a -> evok true m a -> GZ (if V (m+1) <? a then 7 else 4) (if V (m+3) <? a then
  [3%nat]
  else []) m (V m + 1) (a::l) (m+1) (if V (m+1) <? a then 3 else 1) (a+1::l).
Proof.
  intros Hm Ha H. destruct (not_bad _ _ _ Hm Ha H) as (H1 & _ & H2 & H3). unfold GZ. cbn [map].
  pose proof (GoU_zero _ _ (map Z.to_nat l) H1) as G. rewrite H2, H3 in G. pose proof (vV m) as E. pose proof (V_ge m).
  replace (Z.to_nat m) with (S (Z.to_nat (m-1))) in * by lia. replace (Z.to_nat (a+1)) with (Z.to_nat a + 1)%nat by lia.
  refine (GoU_eq _ _ _ _ _ _ _ _ _ _ _ G _ _ _); [lia|lia|now destruct (_ <? _)].
Qed.

(** ** The reader for a fixed target; u: blocks of 7 sums may be pushed *)
Section Reader.
Variables (u : bool) (m' x' : nat).
Definition RL m x l := LGo u (Z.to_nat m) (Z.to_nat x) (map Z.to_nat l) m' x' [].
Lemma l_step d m x l m1 x1 l1 : GZ d [] m x l m1 x1 l1 -> RL m1 x1 l1 -> RL m x l.
Proof. intros G. apply FibStack3Laws.Go_trans, (GoU_go d), G. Qed.
#[export] Instance law_reader : Reader.
Proof.
  refine {| up := u; RD := RL |}.
  - intros m x l Hm _ H. now apply (l_step 1), e_up.
  - intros m l x Hm _ H1 H2. pose proof (e_turns (m+2) x l 1 ltac:(lia) H1 ltac:(lia) ltac:(lia)) as G.
    exact (l_step _ _ _ _ _ _ _ G).
  - intros m a l Hm Ha _. pose proof (e_eat (m+1) a l ltac:(lia) Ha) as G. replace (m+1+1) with (m+2) in G by lia.
    exact (l_step _ _ _ _ _ _ _ G).
  - intros m a l Hm Ha _ O K. assert (O' : evok u (m+1) a) by (unfold evok, ok_size in *; intuition lia).
    destruct (not_bad u (m+1) a ltac:(lia) Ha O') as (H1 & H2 & H3 & _). unfold RL in *.
    pose proof (Go_zero u _ _ (map Z.to_nat l) H1 H2) as G. rewrite H3 in G. pose proof (vV (m+1)) as E.
      pose proof (V_ge (m+1)).
    cbn [map] in *. replace (Z.to_nat (m+1)) with (S (Z.to_nat (m+1-1))) in * by lia.
    replace (Z.to_nat (V (m+1) + 1)) with (v (S (Z.to_nat (m+1-1))) + 1)%nat by lia.
      refine (FibStack3Laws.Go_trans _ _ _ _ _ _ _ _ _ _ G _).
    replace (Z.to_nat a + 1)%nat with (Z.to_nat (a+1)) by lia.
      replace (S (S (Z.to_nat (m+1-1)))) with (Z.to_nat (m+2)) by lia.
    destruct (_ <? _); [apply (K 3)|apply (K 1)]; auto.
Defined.
End Reader.

(** ** Exact blocks *)
(* e doublings so far, us the doublings before each block of 7 sums *)
Fixpoint rdEv n m v0 v1 x (l:list BZ) e us : option (Z*BZ*BZ*list BZ) := match n with O => None | S n =>
  let w1 := (v0+v1+$2)%B in if (v0+$2 <=? x)%B then rdEv n (m+1) v1 w1 (x-v0-$1)%B l (e+$1)%B us else
  if (x <? v0)%B then match l with [] => Some (m,x,e,us) | _ => if 2 <=? m then let k := bhalf (v0+$1-x)%B in
    rdEv n m v0 v1 (x+$2*k)%B l (e+$3*k)%B us else None end else
  match l with [] => if (x =? v0)%B then Some (m,x,e,us) else None | a::l => if 1 <=? m then
    if (x =? v0)%B then rdEv n (m+1) v1 w1 (a+$1)%B l (e+$2)%B us else let v3 := (v1+w1+$2)%B in
    if (a+$2 <=? v1)%B then rdEv n (m+1) v1 w1 ($1)%B ((a+$1)%B::l) (e+$4)%B us else
    if (v1+$2 <=? a)%B && (a+$2 <=? v3)%B then rdEv n (m+1) v1 w1 ($3)%B ((a+$1)%B::l) (e+$7)%B us else
    if (v3+$1 <=? a)%B && (a+$2 <=? $2*v3)%B then rdEv n (m+1) v1 w1 ($3)%B ((a+$1)%B::l) (e+$7)%B ((e+$3)%B::us) else
      None
  else None end end.
Definition EvOk e us m x l m' x' e' us' := exists d ds, GZ d ds m x l m' x' [] /\ e' = e + Z.of_nat d /\
  (forall u, In u ds -> In (e + Z.of_nat u) us') /\ incl us us' /\ 0 <= m' /\ 1 <= x' <= V m'.
Lemma Ev_pre e us m x l d ds m1 x1 l1 us1 m' x' e' us' : GZ d ds m x l m1 x1 l1 ->
  EvOk (e + Z.of_nat d) us1 m1 x1 l1 m' x' e' us' -> incl us us1 -> (forall u, In u ds -> In (e + Z.of_nat u) us1) ->
  EvOk e us m x l m' x' e' us'.
Proof.
  intros G (d' & ds' & G' & -> & K1 & K2 & K3) H1 H2. exists (d+d')%nat, (ds ++ map (Nat.add d) ds')%list.
  split; [exact (GoU_trans _ _ _ _ _ _ _ _ _ _ _ _ _ G G')|]. split; [lia|].
    split; [|split; [eapply incl_tran; eassumption|exact K3] ].
  intros u Hu. apply in_app_iff in Hu as [Hu|Hu]; [auto|]. apply in_map_iff in Hu as (u' & <- & Hu).
    specialize (K1 _ Hu).
  now replace (e + Z.of_nat (d + u')) with (e + Z.of_nat d + Z.of_nat u') by lia.
Qed.
Lemma rdEv_sound n : forall m v0 v1 x l e us m' x' e' us', val v0 = V m -> val v1 = V (m+1) -> 0 <= m -> 1 <= val x ->
  pz (map val l) -> rdEv n m v0 v1 x l e us = Some (m',x',e',us') ->
  EvOk (val e) (map val us) m (val x) (map val l) m' (val x') (val e') (map val us').
Proof.
  induction n as [|n IH]; intros m v0 v1 x l e us m' x' e' us' E0 E1 Hm Hx Hl K; [discriminate|]. cbn [rdEv] in K.
    cbv zeta in K.
  pose proof (V_rec m Hm) as W2. pose proof (V_rec1 m Hm) as W3.
  assert (E2 : val (v0 + v1 + $2)%B = V (m+1+1)) by (vals; replace (m+1+1) with (m+2) by lia; lia).
  assert (Done : 1 <= val x <= V m -> l = [] -> Some (m,x,e,us) = Some (m',x',e',us') ->
    EvOk (val e) (map val us) m (val x) (map val l) m' (val x') (val e') (map val us')).
  { intros A -> B. apply some_inj in B. injection B as <- <- <- <-. exists O, []. split; [apply GoU_refl|].
    split; [lia|].
    split; [intros u []|]. split; [apply incl_refl|]. split; assumption. }
  destruct (_ <=? x)%B eqn:Q1; [|destruct (x <? v0)%B eqn:Q2]; vals.
  - apply Z.leb_le in Q1. apply IH in K; try assumption; vals; try lia. rewrite E0 in *.
    refine (Ev_pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e_up m _ _ Hm Q1) K (incl_refl _) _). intros u [].
  - apply Z.leb_gt in Q1. apply Z.ltb_lt in Q2. destruct l as [|a l]; [apply Done; [lia|reflexivity|exact K] |].
    destruct (2 <=? m) eqn:M; [apply Z.leb_le in M|discriminate].
    pose proof (Z.mul_div_le (val v0 + 1 - val x) 2 ltac:(lia)).
      pose proof (Z.div_pos (val v0 + 1 - val x) 2 ltac:(lia) ltac:(lia)).
    apply IH in K; try assumption; vals; try lia. set (k := (val v0 + 1 - val x) / 2) in *.
    refine (Ev_pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e_turns m _ _ k M Hx ltac:(lia) ltac:(lia)) _ (incl_refl _) _);
      [|intros u [] ].
    replace (Z.of_nat (3 * Z.to_nat k)) with (3*k) by lia. exact K.
  - apply Z.leb_gt in Q1. apply Z.ltb_ge in Q2. destruct l as [|a l]; vals.
    { destruct (_ =? _) eqn:Q3; [apply Z.eqb_eq in Q3|discriminate]. apply Done; [lia|reflexivity|exact K]. }
    destruct (1 <=? m) eqn:M; [apply Z.leb_le in M|discriminate]. cbn [map] in Hl.
      assert (Ha : 0 <= val a) by now inversion Hl.
    assert (Hl' : pz (map val l)) by now inversion Hl. cbn [map].
    destruct (_ =? _) eqn:Q3; [apply Z.eqb_eq in Q3|apply Z.eqb_neq in Q3].
    { apply IH in K; try assumption; vals; try lia. rewrite Q3, E0.
      refine (Ev_pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e_eat m _ _ M Ha) K (incl_refl _) _). intros u []. }
    replace (val x) with (V m + 1) by lia. pose proof (e_zero m (val a) (map val l) M Ha) as Z0. unfold evok in Z0.
      rewrite E0, E1 in *.
    assert (P : pz (map val ((a+$1)%B :: l))) by (cbn [map]; vals; constructor; [lia|exact Hl']).
    pose proof (V_ge (m+2)). pose proof (V_ge m).
    replace (V (m+1) + (V m + V (m+1) + 2) + 2) with (V (m+3)) in K by lia.
    destruct (_ + 2 <=? V (m+1)) eqn:Q4; [apply Z.leb_le in Q4|apply Z.leb_gt in Q4; destruct (_ && _) eqn:Q5;
      [apply andb_true_iff in Q5 as [Q5 Q6]; apply Z.leb_le in Q5, Q6|clear Q5; destruct (_ && _) eqn:Q5;
        [|discriminate];
        apply andb_true_iff in Q5 as [Q5 Q6]; apply Z.leb_le in Q5, Q6] ].
    + specialize (Z0 ltac:(lia)). replace (V (m+1) <? val a) with false in Z0 by (symmetry; apply Z.ltb_ge; lia).
      replace (V (m+3) <? val a) with false in Z0 by (symmetry; apply Z.ltb_ge; lia).
      apply IH in K; try assumption; vals; try lia. cbn [map] in K. vals.
      refine (Ev_pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z0 K (incl_refl _) _). intros u [].
    + specialize (Z0 ltac:(lia)). replace (V (m+1) <? val a) with true in Z0 by (symmetry; apply Z.ltb_lt; lia).
      replace (V (m+3) <? val a) with false in Z0 by (symmetry; apply Z.ltb_ge; lia).
      apply IH in K; try assumption; vals; try lia. cbn [map] in K. vals.
      refine (Ev_pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z0 K (incl_refl _) _). intros u [].
    + specialize (Z0 ltac:(auto)). replace (V (m+1) <? val a) with true in Z0 by (symmetry; apply Z.ltb_lt; lia).
      replace (V (m+3) <? val a) with true in Z0 by (symmetry; apply Z.ltb_lt; lia).
      apply IH in K; try assumption; vals; try lia. cbn [map] in K. vals.
      refine (Ev_pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z0 K (incl_tl _ (incl_refl _)) _). intros u [<-|[] ]. now left.
Qed.
(** ** Pieces as segments, for sizes that are multiples of numbers between lo and hi *)
(* the number of bits of a *)
Fixpoint topw (a:BigUint.BigUint) (i j t:Uint63.int) := match a with BigUint.BigUintNil => (j,t) | BigUint.BigUintCons
  a0 a =>
  if Uint63.eqb a0 (Uint63.of_Z 0) then topw a (Uint63.add i (Uint63.of_Z 1)) j t
  else topw a (Uint63.add i (Uint63.of_Z 1)) i a0 end.
Definition bits x := match x with Bp a => let (j,t) := topw a (Uint63.of_Z 0) (Uint63.of_Z 0) (Uint63.of_Z 0) in
  54 * Uint63.to_Z j + Z.log2 (Uint63.to_Z t) | Bn _ => 0 end.
Section Seg.
Variables (lo hi : Z).
Definition fits a (u:fac*Z) := let (f,i) := u in let t := val (bsr i a) in (1 <=? i) && (fz f * lo <=? t) && (t + 1 <=?
  fz f * hi).
Definition fexp a := let k := bits a - Z.log2 lo in List.find (fits a)
  [(F1,k);(F1,k+1);(F1,k-1);(F3,k-1);(F3,k-2);(F3,k);
  (F7,k-2);(F7,k-3);(F7,k-1)].
Definition pseg p : option segB := match p with
  | pO a => match fexp a with Some (f,i) => Some (OneB f (bz i) (bodd a)) | None => None end
  | pC u w k s j => let q := negb (bodd w) in let s1 := (s+u+$1)%B in let e := bits s - Z.log2 lo in
    if ($1 <=? u)%B && (u <=? w)%B && (w <=? $2*u+$2)%B && ($1 <=? j)%B && (j+$(2*k) <=? u+$1)%B && (0 <=? k) &&
      ($0 <=? s)%B && eqb (bodd (s+j+u)%B) q then
      match List.find (fun i => (1 <=? i) && (lo <=? val (bsr i s)) && (val (bsr i s1) + 1 <=? hi)) [e;e+1;e-1] with
      Some i => Some (ClmB (bz i) (bz k) q) | None => None end else None end.
Fixpoint psegs l := match l with [] => Some [] | p::l => match pseg p, psegs l with Some g, Some gs => Some (g::gs)
  | _, _ => None end end.
Lemma bsr_bd i a : 1 <= i -> val (bsr i a) * 2^i <= val a < (val (bsr i a) + 1) * 2^i.
Proof.
  intro Hi. rewrite bsr_ok, Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 i ltac:(lia) ltac:(lia)) as P.
  pose proof (Z.div_mod (val a) (2^i) ltac:(lia)). pose proof (Z.mod_pos_bound (val a) (2^i) P). lia.
Qed.
Lemma fexp_ok a f i : fexp a = Some (f,i) -> 1 <= i /\ Bl lo hi f i (val a).
Proof.
  intro K. apply find_some in K as [_ K]. cbn [fits] in K. rewrite !andb_true_iff, !Z.leb_le in K.
    destruct K as [ [Hi A] B].
  split; [exact Hi|]. pose proof (bsr_bd i a Hi). pose proof (Z.pow_pos_nonneg 2 i ltac:(lia) ltac:(lia)). unfold Bl.
    nia.
Qed.
Lemma pseg_ok p g : pseg p = Some g -> segs_ok [vg g] = true /\ forall gs l,
  Bs lo hi gs l -> Bs lo hi (vg g::gs) (pcl p ++ l).
Proof.
  destruct p as [a|u w k s j]; cbn [pseg]; intro K.
  - destruct (fexp a) as [ [f i]|] eqn:E; [|discriminate]. apply some_inj in K. subst g. apply fexp_ok in E as [Hi B].
    cbn [vg segs_ok Bs pcl]. vals. split; [rewrite andb_true_r; apply Z.leb_le; lia|]. intros gs l G. exists (val a), l.
      auto.
  - cbv zeta in K. destruct (_ && _) eqn:Q; [|discriminate]. destruct (List.find _ _) as [i|] eqn:F; [|discriminate].
    apply some_inj in K. subst g. apply find_some in F as [_ F]. rewrite !andb_true_iff, !Z.leb_le in F.
      destruct F as [ [Hi A] B].
    pose proof (bsr_bd i s Hi) as A'. pose proof (bsr_bd i (s+u+$1)%B Hi) as B'.
    pose proof (Z.pow_pos_nonneg 2 i ltac:(lia) ltac:(lia)) as P2. vals. rewrite !andb_true_iff, !Z.leb_le in Q.
    destruct Q as [ [ [ [ [ [ [Q1 Q2] Q3] Q4] Q5] Q6] Q7] Q8]. apply eqb_prop in Q8. cbn [vg segs_ok Bs pcl]. vals.
    split; [rewrite andb_true_r; apply Z.leb_le; lia|]. intros gs l G. eexists _, l. split; [reflexivity|].
      split; [|exact G].
    apply climb_Cl; try assumption; try reflexivity; try lia; nia.
Qed.
Lemma psegs_ok l : forall gs, psegs l = Some gs -> segs_ok (map vg gs) = true /\ Bs lo hi (map vg gs) (pcs l).
Proof.
  induction l as [|p l IH]; intros gs K; cbn [psegs] in K; [apply some_inj in K; subst gs; split; reflexivity|].
  destruct (pseg p) as [g|] eqn:E; [|discriminate]. destruct (psegs l) as [gs'|]; [|discriminate]. apply some_inj in K.
    subst gs.
  destruct (IH _ eq_refl) as [S B]. apply pseg_ok in E as [S' B']. split; [|exact (B' _ _ B)].
  cbn [map]. change (vg g :: map vg gs') with ([vg g] ++ map vg gs')%list. rewrite segs_app, S', S. reflexivity.
Qed.
End Seg.

(** ** Reading all segments, and the last block with its exact counter *)
Section ReadB.
Variables (c : CB) (e : BZ) (E G0 lo hi : Z) (jf : BZ -> BZ -> BZ -> Z -> BZ) (n : nat).
Notation C := (cv c).
Fixpoint runs (r:rst) (g:list segB) : option rst := let '(s,U0,i,y) := r in let '(m,p,_,_) := s in match g with [] =>
  Some r
  | OneB f i1 q :: g => let y := mv c y (i1 - i)%B in let J := ad c f y in if ($1 <=? i1)%B then
      match rdB c e m p U0 q J with Some (m,p) => runs ((m,p,f,i1),J,i1,y) g | None => None end else None
  | ClmB i1 k q :: g => let y := mv c y (i1 - i)%B in if ($1 <=? i1)%B && ($0 <=? k)%B then
      match climb c e [] ($0)%B ($0)%B [] jf n (s,U0,i1,y) k q (mv c y ($3*k)%B) with Some r => runs r g | None => None
        end
      else None end.
(* the counter x at level m, the blocks b, pb, y1, y: level after them and what is added to y *)
Definition readB m (x b:BZ) pb (y1 y:BZ) : option (Z*Z) :=
  match fexp lo hi b, psegs lo hi (pb ++ [pO y1]), fexp lo hi y with Some (f,i), Some gs, Some (f2,i2) =>
  if (G0 <=? m) && ($1 <=? x)%B then let i := bz i in let i2 := bz i2 in let y0 := ivB c i in let J := ad c f y0 in
    match zerosB c 3 e (bz m) (bodd x) (bodd b) J with None => None | Some (m2,p2) =>
    match runs ((m2,p2,f,i),J,i,y0) gs with None => None | Some ((m3,p3,_,_),U0,i3,y3) =>
    match upsB c e m3 p3 U0 with None => None | Some (l,p4) =>
    match zerosB c 3 e l p4 (bodd y) (ad c f2 (mv c y3 (i2 - i3)%B)) with None => None | Some (m4,_) =>
    let a := val m4 - val l in if 1 <=? a then Some (val m4, a) else None end end end end else None | _, _,
      _ => None end.
Hypothesis (D2 : val (d2 c) = 2 * 2^wz (w c)) (HE : 0 <= E <= cP C) (He : val e = 2^(cP C - E)) (HG : 2*E + 40 <= G0).
Hypothesis (H22 : h2 C <= 2 * t2 C).
Section Sound.
Context {Rr : Reader}.
Hypothesis (H : Ok C lo hi).
Lemma no_jump v s i k y z s' : jump C (map vc []) (val ($0)%B) (val ($0)%B) v (map vr []) s i k (fst y) (snd y) (fst z)
  (snd z)
  = Some s' -> False.
Proof. unfold jump. destruct s as [ [ [m p] f] i0]. cbn. discriminate. Qed.
Lemma runs_ok : forall gs r r', segs_ok (map vg gs) = true -> fine_st c G0 r -> runs r gs = Some r' -> fine_st c G0 r'
  /\
  forall l L, Bs lo hi (map vg gs) l -> pz L -> Rdy lo hi (vs (fst (fst (fst r')))) L -> Rdy lo hi (vs (fst (fst (fst
    r)))) (l++L).
Proof.
  induction gs as [|g gs IH]; intros [ [ [ [ [ [m p] f0] i0] U0] i] y] r' S F K; cbn [runs] in K.
  { apply some_inj in K. subst r'. split; [exact F|]. cbn [map Bs]. now intros l L ->. }
  pose proof F as (G & HI & Hi & Hy). cbn [vs fst snd] in *.
  destruct g as [f i' q|i' k q]; cbn [map vg segs_ok Bs] in *; apply andb_true_iff in S as [S0 S]; cbv zeta in K;
    pose proof (mv_iv c y _ (i' - i)%B Hy) as Y; set (y' := mv c y (i' - i)%B) in *; clearbody y'; rewrite bmin_ok in Y;
    replace (val i + (val i' - val i)) with (val i') in Y by lia.
  - destruct (_ <=? _)%B eqn:Hi'; [|discriminate]. vals. apply Z.leb_le in Hi'. pose proof (ad_iv c y' f _ Y) as YJ.
    destruct (rdB _ _ _ _ _ _ _) as [ [m1 p1]|] eqn:R; [|discriminate]. apply (rd_some c D2) in R. rewrite HI, YJ in R.
    destruct (one_Go C lo hi H E (val e) HE He G0 HG (val m,p,f0,val i0) f (val i') q (val m1,p1,f,val i') G
      ltac:(lia) ltac:(unfold rdOne; now rewrite R)) as [Q _].
    assert (F' : fine_st c G0 ((m1,p1,f,i'),ad c f y',i',y')).
    { unfold fine_st. cbn [vs fst snd]. split; [apply Q|]. split; [exact YJ|]. split; [lia|exact Y]. }
    destruct (IH _ _ S F' K) as [F2 K2]. split; [exact F2|]. intros l L (b & l' & -> & B1 & B2 & B) HL RL.
    specialize (K2 _ _ B HL RL). apply (proj2 Q [b] (l'++L)); [exists b; auto| |exact K2].
    apply Forall_app. split; [exact (Bs_pz c lo hi 0 e jf H _ _ S B)|exact HL].
  - destruct (_ && _) eqn:Hk; [|discriminate]. vals. rewrite andb_true_iff, !Z.leb_le in Hk. destruct Hk as [Hi' Hk].
    destruct (climb _ _ _ _ _ _ _ _ _ _ _ _) as [r2|] eqn:R; [|discriminate].
    eapply (climb_ok c lo hi E e G0) in R; try eassumption.
    + destruct r2 as [ [ [s2 U2] i2] y2]. destruct R as [F2 Q]. destruct (IH _ _ S F2 K) as [F3' K2].
      split; [exact F3'|].
      intros l L (l1 & l2 & -> & B1 & B) HL RL. specialize (K2 _ _ B HL RL). rewrite <-app_assoc.
      apply (proj2 Q l1 (l2++L) B1); [|exact K2]. apply Forall_app.
        split; [exact (Bs_pz c lo hi 0 e jf H _ _ S B)|exact HL].
    + intros. exfalso. eapply no_jump. eassumption.
    + unfold fine_st. cbn [vs fst snd]. split; [exact G|]. split; [exact HI|]. split; [lia|exact Y].
    + cbn [fst snd]. rewrite (mv_iv c y' _ _ Y). vals. reflexivity.
Qed.
End Sound.
Lemma mo_some {A} (f:A -> Z) r m p : r = Some (m,p) -> mo f r = Some (f m,p). Proof. now intros ->. Qed.
Lemma readB_ok m x b pb y1 y m' a : (forall Rr:Reader, (cu C = true -> up = true) -> Ok C lo hi) -> 1 <= val x <= V m ->
  readB m x b pb y1 y = Some (m',a) -> 1 <= a /\ G0 <= m' /\
  LGo (cu C) (Z.to_nat m) (Z.to_nat (val x)) (map Z.to_nat (val b :: pcs pb ++ [val y1;
    val y])) (Z.to_nat m') (Z.to_nat (val y + a)) [].
Proof.
  intros HO Hx K. unfold readB in K. destruct (fexp lo hi b) as [ [f i]|] eqn:E1; [|discriminate].
  destruct (psegs _ _ _) as [gs|] eqn:E2; [|discriminate].
    destruct (fexp lo hi y) as [ [f2 i2]|] eqn:E3; [|discriminate].
  destruct (_ && _) eqn:Hm; [|discriminate]. apply andb_true_iff in Hm as [Hm _]. apply Z.leb_le in Hm. cbv zeta in K.
  apply fexp_ok in E1 as [Hi B1]. apply fexp_ok in E3 as [Hi2 B3]. apply psegs_ok in E2 as [S B2].
  destruct (zerosB _ _ _ _ _ _ _) as [ [m2 p2]|] eqn:R1; [|discriminate].
  destruct (runs _ _) as [ [ [ [ [ [ [m3 p3] f3] i3'] U0] i3] y3] |] eqn:R2; [|discriminate].
  destruct (upsB _ _ _ _ _) as [ [l p4]|] eqn:R3; [|discriminate].
  destruct (zerosB _ _ _ l _ _ _) as [ [m4 p5]|] eqn:R4; [|discriminate]. destruct (1 <=? _) eqn:Ha; [|discriminate].
  apply Z.leb_le in Ha. apply some_inj in K. apply pair_equal_spec in K as [<- <-].
  set (Rr := law_reader (cu C) (Z.to_nat (val m4)) (Z.to_nat (val y + (val m4 - val l)))).
    assert (H : Ok C lo hi) by (apply HO; auto).
  pose proof (ivB_ok c (bz i)) as Y0. pose proof (ad_iv c _ f _ Y0) as YJ. rewrite bz_ok in Y0, YJ.
  apply (mo_some val) in R1, R3, R4. rewrite (zerosB_ok c D2) in R1, R4. rewrite (upsB_ok c D2) in R3. vals.
    rewrite YJ in R1.
  pose proof (iv_Sz C lo hi H f i _ ltac:(lia) B1) as Sb.
  destruct (zeros_sound C (val e) E HE He (oD _ _ _ H) (ot1 _ _ _ H) (oL1 _ _ _ H) (oU _ _ _ H) _ (val b) Sb 3 m _ _
    (val x) 0 (val m2) p2
    ltac:(lia) Hx eq_refl ltac:(now rewrite Z.add_0_r) ltac:(lia) ltac:(lia) R1) as (z & _ & C1 & C2 & C3 & C4).
      rewrite Z.add_0_r in C4.
  assert (Fs : fine_st c G0 ((m2,p2,f,$i),ad c f (ivB c $i),$i,ivB c $i)%B).
  { unfold fine_st. cbn [vs fst snd]. vals. split; [split; lia|]. split; [exact YJ|]. split; [exact Hi|exact Y0]. }
  destruct (runs_ok H gs _ _ S Fs R2) as [(G & HI & Hi3 & Y3) K2]. cbn [vs fst snd] in *. destruct G as [G1 G2].
  pose proof (mv_iv c y3 _ ($i2 - i3)%B Y3) as Y4. pose proof (ad_iv c _ f2 _ Y4) as Y5. rewrite Y5, HI in *. vals.
  replace (val i3 + (i2 - val i3)) with i2 in R4 by lia. pose proof (iv_Sz C lo hi H f2 i2 _ ltac:(lia) B3) as Sy.
  assert (Yp : 0 < val y) by apply Sy.
  assert (Last : Rdy lo hi (val m3,p3,f3,val i3') [val y]).
  { intros a c0 Hc Hp Ha'. pose proof (iv_Sz C lo hi H f3 _ _ G2 Ha') as Sa.
    destruct (ups_sound C (val e) E HE He (oD _ _ _ H) (ot1 _ _ _ H) (ot2 _ _ _ H) (oL1 _ _ _ H) (oL2 _ _ _ H) (val m3)
      p3 _ a c0 _ _ Sa ltac:(lia) ltac:(lia) Hp R3)
      as (x0 & X1 & X2 & X3 & X4).
    destruct (zeros_sound C (val e) E HE He (oD _ _ _ H) (ot1 _ _ _ H) (oL1 _ _ _ H) (oU _ _ _ H) _ (val y) Sy 3 (val l)
      _ _ x0 0
      (val m4) p5 ltac:(lia) X1 X2 ltac:(now rewrite Z.add_0_r) ltac:(lia) ltac:(lia) R4) as (z' & -> & _ & _ & _ & D4).
    rewrite Z.add_0_r, Z.add_0_l in D4. apply X4; [pzs|]. apply D4; [constructor|].
    cbn [RD Rr law_reader]. unfold RL. cbn [map]. apply FibStack3Laws.Go_refl. }
  assert (Hy2 : pz [val y]) by (constructor; [lia|constructor]).
  assert (Pp : pz (pcs (pb ++ [pO y1]))) by exact (Bs_pz c lo hi 0 e jf H _ _ S B2).
  pose proof (K2 _ _ B2 Hy2 Last _ z C1 C2 B1) as K3. specialize (C4 (pcs (pb ++ [pO y1]) ++ [val y]) (proj2 (Forall_app
    _ _ _) (conj Pp Hy2)) K3).
  cbn [RD Rr law_reader] in C4. unfold RL in C4. rewrite pcs_app, <-app_assoc in C4. split; [exact Ha|].
    split; [|exact C4].
  assert (G' : val m3 <= val l) .
  { clear -R3. destruct (iv C f3 (val i3')). unfold ups in R3. cases R3; try discriminate; injection R3 as R3 _; lia. }
  lia.
Qed.
End ReadB.

(** ** V at any level, by squaring in Z[φ] with a given fast product *)
Section Fast.
Variable mu : BZ -> BZ -> BZ.
Hypothesis mu_ok : forall x y, val (mu x y) = val x * val y.
Definition vz (x:BZ*BZ) : Zφ := (val (fst x), val (snd x)).
Definition sqφ (x:BZ*BZ) := let (a,b) := x in let c := mu a a in let s := (a+b)%B in ((c + mu b b)%B, (mu s s - c)%B).
Fixpoint pwφ p := match p with xH => ($0,$1)%B | xO p => sqφ (pwφ p) | xI p => let (a,b) := sqφ (pwφ p) in (b,
  (a+b)%B) end.
Lemma pwφ_ok p : vz (pwφ p) = pw φ (Pos.to_nat p).
Proof.
  assert (Sq : forall x, vz (sqφ x) = (vz x * vz x)%O).
  { intros [a b]. unfold vz, sqφ, omul. cbn [fst snd]. vals. rewrite !mu_ok. vals. f_equal; ring. }
  induction p as [p IH|p IH|].
  - cbn [pwφ]. rewrite Pos2Nat.inj_xI. cbn [pw]. replace (2 * Pos.to_nat p)%nat with (Pos.to_nat p + Pos.to_nat p)%nat
    by lia.
    rewrite pw_add, <-IH, <-Sq. destruct (sqφ _) as [a b]. unfold vz, omul. cbn [fst snd]. vals. f_equal; ring.
  - cbn [pwφ]. rewrite Pos2Nat.inj_xO. replace (2 * Pos.to_nat p)%nat with (Pos.to_nat p + Pos.to_nat p)%nat by lia.
    now rewrite pw_add, <-IH, <-Sq.
  - unfold vz. cbn [pwφ fst snd]. now vals.
Qed.
(* V m and V (m+1) *)
Definition vf m := let (a,b) := pwφ (Z.to_pos (m+3)) in ((b-$2)%B, (a+b-$2)%B).
Lemma vf_ok m : 0 <= m -> val (fst (vf m)) = V m /\ val (snd (vf m)) = V (m+1).
Proof.
  intro H. unfold vf. pose proof (pwφ_ok (Z.to_pos (m+3))) as E. pose proof (V_φ m H) as A.
    pose proof (V_φ (m+1) ltac:(lia)) as B.
  replace (Z.to_nat (m+1+3)) with (S (Z.to_nat (m+3))) in B by lia. cbn [pw] in B.
  replace (Pos.to_nat (Z.to_pos (m+3))) with (Z.to_nat (m+3)) in E by lia. rewrite <-E in A, B.
  destruct (pwφ _) as [a b]. unfold vz, omul in *. cbn [fst snd] in *. vals. lia.
Qed.

(** ** Exact blocks, blocks known by their sizes, exact blocks *)
Fixpoint itv n (v:BZ*BZ) := match n with O => v | S n => let (a,b) := v in itv n (b,(a+b+$2)%B) end.
Lemma itv_ok n : forall m v, 0 <= m -> val (fst v) = V m -> val (snd v) = V (m+1) ->
  val (fst (itv n v)) = V (m + Z.of_nat n) /\ val (snd (itv n v)) = V (m + Z.of_nat n + 1).
Proof.
  induction n as [|n IH]; intros m [a b] Hm A B; cbn [itv fst snd] in *; [now rewrite Z.add_0_r|].
  replace (m + Z.of_nat (S n)) with (m+1 + Z.of_nat n) by lia. pose proof (V_rec m Hm) as W.
  apply IH; cbn [fst snd]; vals; try assumption; [lia|]. replace (m+1+1) with (m+2) by lia. lia.
Qed.
(* the reader, with v_m and v_(m+1) for the last level too *)
Definition rdV n m v x l e us := match rdEv n m (fst v) (snd v) x l e us with None => None | Some (m',x',e',us') =>
  if m <=? m' then Some (m', itv (Z.to_nat (m'-m)) v, x', e', us') else None end.
Lemma rdV_ok n m v x l e us m' v' x' e' us' : val (fst v) = V m -> val (snd v) = V (m+1) -> 0 <= m -> 1 <= val x ->
  pz (map val l) -> rdV n m v x l e us = Some (m',v',x',e',us') -> val (fst v') = V m' /\ val (snd v') = V (m'+1) /\
  EvOk (val e) (map val us) m (val x) (map val l) m' (val x') (val e') (map val us').
Proof.
  intros A B Hm Hx Hl K. unfold rdV in K. destruct (rdEv _ _ _ _ _ _ _ _) as [ [ [ [m1 x1] e1] us1]|] eqn:R;
    [|discriminate].
  destruct (m <=? m1) eqn:L; [|discriminate]. apply Z.leb_le in L. apply some_inj in K. injection K as <- <- <- <- <-.
  destruct (itv_ok (Z.to_nat (m1-m)) m v Hm A B) as [A' B']. rewrite Z2Nat.id in A', B' by lia.
  replace (m+(m1-m)) with m1 in * by lia. split; [exact A'|]. split; [exact B'|]. now apply rdEv_sound in R.
Qed.
(* a climb, block by block, so that few long numbers are there at a time *)
Definition cb1 (u s j:BZ) := ($3*s+j+u-$2)%B.
Definition cb2 (w s j:BZ) := ($4*s+$2*j+w-$1)%B.
Lemma cb1_ok u s j : val (cb1 u s j) = 3*val s + val j + val u - 2. Proof. unfold cb1. now vals. Qed.
Lemma cb2_ok w s j : val (cb2 w s j) = 4*val s + 2*val j + val w - 1. Proof. unfold cb2. now vals. Qed.
Fixpoint rdCl n u w k s j m v x e us := match k with O => rdV n m v x [] e us | S k =>
  let b := cb1 u s j in let c := cb2 w s j in match rdV n m v x [b;c] e us with None => None | Some (m,v,x,e,us) =>
  rdCl n u w k (s+b+c)%B (j+$2)%B m v x e us end end.
Lemma rdCl_ok n u w k : forall s j m v x e us m' v' x' e' us', val (fst v) = V m -> val (snd v) = V (m+1) -> 0 <= m ->
  1 <= val x -> let l := climbL (val u) (val w) k (val s) (val j) in pz l ->
  rdCl n u w k s j m v x e us = Some (m',v',x',e',us') -> val (fst v') = V m' /\ val (snd v') = V (m'+1) /\
  EvOk (val e) (map val us) m (val x) l m' (val x') (val e') (map val us').
Proof.
  induction k as [|k IH]; intros s j m v x e us m' v' x' e' us' A B Hm Hx l Hl K; subst l; cbn [rdCl climbL] in *.
  { now apply rdV_ok in K. }
  cbv zeta in K. destruct (rdV _ _ _ _ _ _ _) as [ [ [ [ [m1 v1] x1] e1] us1]|] eqn:R; [|discriminate].
  rewrite <-cb1_ok, <-cb2_ok in *. set (b := cb1 u s j) in *. set (c := cb2 w s j) in *.
  inversion Hl as [|? ? Hb Hl']. inversion Hl' as [|? ? Hc Hl2]. subst.
  apply rdV_ok in R; try assumption; [|cbn [map]; pzs]. destruct R as (A1 & B1 & d & ds & G1 & E1 & K1 & K2 & M1 & X1).
  replace (val s + val b + val c) with (val (s+b+c)%B) in * by (now vals).
    replace (val j + 2) with (val (j+$2)%B) in * by (now vals).
  apply IH in K; try assumption; [|lia]. destruct K as (A2 & B2 & K). split; [exact A2|]. split; [exact B2|].
  refine (Ev_pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K2 K1); [|rewrite <-E1; exact K].
  unfold GZ in *. exact (GoU_app _ _ _ _ _ _ _ _ G1 _).
Qed.
Definition plen := fold_right (fun p t => match p with pO _ => 1 | pC _ _ k _ _ => 2*k end + t) 0.
Definition psum := fold_right (fun p t => match p with pO a => a | pC u w k s j => ctot u w k s j - s end + t)%B ($0)%B.
Definition pok := forallb (fun p => match p with pO _ => true | pC _ _ k _ _ => 0 <=? k end).
Lemma plen_ok l : pok l = true -> Z.of_nat (length (pcs l)) = plen l.
Proof.
  induction l as [|p l IH]; [reflexivity|]. cbn [pok forallb]. rewrite andb_true_iff. intros [A B]. specialize (IH B).
  cbn [pcs flat_map plen fold_right]. fold plen. fold (pcs l). rewrite app_length, Nat2Z.inj_add, IH.
  destruct p; cbn [pcl]; [reflexivity|]. apply Z.leb_le in A. rewrite climb_len. lia.
Qed.
Lemma psum_ok l : pok l = true -> val (psum l) = sm (pcs l).
Proof.
  induction l as [|p l IH]; [intros _; now vals|]. cbn [pok forallb]. rewrite andb_true_iff. intros [A B].
    specialize (IH B).
  cbn [pcs flat_map psum fold_right]. fold psum. fold (pcs l). rewrite sm_app. vals. rewrite IH.
  destruct p; cbn [pcl fold_right]; [lia|]. apply Z.leb_le in A. vals. rewrite ctot_ok by exact A. lia.
Qed.
Variables (c : CB) (e : BZ) (E G0 lo hi : Z) (jf : BZ -> BZ -> BZ -> Z -> BZ) (n n' : nat).
Definition readC m v0 v1 x lA b pb y1 y u w k s j := match rdEv n' m v0 v1 x lA ($0)%B [] with None => None | Some
  (m1,x1,e1,us1) =>
  match readB c e G0 lo hi jf n m1 x1 b pb y1 y with None => None | Some (m2,a) =>
  let wv := vf m2 in let x2 := (y+$a)%B in let len := plen pb + 3 in
  let nw := (x2 + snd wv - (x1 + snd (vf m1) + (b + psum pb + y1 + y) + $len))%B in
  if pok pb then rdCl n' u w k s j m2 wv x2 (e1 + bhalf ($3*nw + $(m1 - m2 - len)))%B us1 else None end end.
Hypothesis (D2 : val (d2 c) = 2 * 2^wz (w c)) (HE : 0 <= E <= cP (cv c)) (He : val e = 2^(cP (cv c) - E))
  (HG : 2*E + 40 <= G0) (H22 : h2 (cv c) <= 2 * t2 (cv c)) (U : bu c = false).
Lemma readC_ok m v0 v1 x lA b pb y1 y u w' k s j m' v' x' e' us' : (forall Rr:Reader,
  Ok (cv c) lo hi) -> val v0 = V m ->
  val v1 = V (m+1) ->
  0 <= m -> 1 <= val x -> let l := (map val lA ++ (val b :: pcs pb ++ [val y1; val y]) ++
    climbL (val u) (val w') k (val s) (val j))%list in pz l ->
  readC m v0 v1 x lA b pb y1 y u w' k s j = Some (m',v',x',e',us') -> val (snd v') = V (m'+1) /\
  EvOk 0 [] m (val x) l m' (val x') (val e') (map val us').
Proof.
  intros HO V0 V1' Hm Hx l Hl K. subst l. set (lC := climbL _ _ _ _ _) in *.
    set (B := val b :: pcs pb ++ [val y1; val y]) in *. unfold readC in K.
  apply Forall_app in Hl as [PA Hl]. apply Forall_app in Hl as [PB PC].
  destruct (rdEv n' m v0 v1 x lA _ _) as [ [ [ [m1 x1] e1] us1]|] eqn:R1; [|discriminate].
  apply rdEv_sound in R1; try assumption. vals. cbn [map] in R1. destruct R1 as (d & ds & G1 & E1 & K1 & _ & M1 & X1).
  destruct (readB _ _ _ _ _ _ _ _ _ _ _ _ _) as [ [m2 a]|] eqn:R2; [|discriminate].
  apply (readB_ok c e E G0 lo hi jf n D2 HE He HG H22) in R2; [|intros; apply HO|exact X1].
    destruct R2 as (A1 & M2 & e2 & us2 & U2 & G2).
  cbn [cv cu] in U2. rewrite (U2 U) in G2. clear U2 us2. fold B in G2.
  assert (Yy : 0 <= val y). { unfold B in PB. inversion PB as [|? ? _ P]. apply Forall_app in P as [_ P].
    inversion P as [|? ? _ P'].
    now inversion P'. }
  destruct (vf_ok m1 M1) as [_ F1]. destruct (vf_ok m2 ltac:(lia)) as [F2 F2']. destruct (vf m2) as [w0 w1].
    cbn [fst snd] in F2, F2', K.
  destruct (pok pb) eqn:Pk; [|discriminate]. apply rdCl_ok in K; vals; try assumption; try lia.
  destruct K as (_ & Wv & K). split; [exact Wv|]. fold lC in K.
  assert (Q : (3 * (val y + a + val w1 - (val x1 + val (snd (vf m1)) + (val b + val (psum pb) + val y1 + val y) + (plen
    pb + 3))) +
    (m1 - m2 - (plen pb + 3))) / 2 = Z.of_nat e2).
  { destruct G2 as (nn & [C1 _ C3] & _). pose proof (list_sum_len B PB) as S1. rewrite map_length in *.
    unfold B in S1, C1, C3. cbn [fold_right length] in *. rewrite app_length in *. rewrite sm_app in S1.
      cbn [fold_right length] in *.
    pose proof (plen_ok _ Pk) as L. pose proof (psum_ok _ Pk) as S. rewrite !vVS in C1 by lia. rewrite F1, F2', S.
    pose proof (V_ge (m1+1)). pose proof (V_ge (m2+1)). fold B in S1, C1. change (sum []) with O in *.
    set (sB := sum (map Z.to_nat B)) in *. clearbody sB. symmetry. apply (Z.div_unique_exact _ 2); lia. }
  rewrite Q in K. clear Q.
  assert (E12 : GZ (d+e2) (ds ++ map (Nat.add d) []) m (val x) (map val lA ++ B ++ lC) m2 (val y + a) (lC)).
  { unfold GZ in *. rewrite !map_app. eapply GoU_trans; [exact (GoU_app _ _ _ _ _ _ _ _ G1 _)|].
    cbn [map List.app]. exact (GoU_app _ _ _ _ _ _ _ _ G2 _). }
  cbn [map] in E12. rewrite app_nil_r in E12. refine (Ev_pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E12 _ _ K1).
  - now replace (0 + Z.of_nat (d+e2)) with (val e1 + Z.of_nat e2) by lia.
  - intros ? [].
Qed.
End Fast.

(** ** Logarithms of 2^u for a long u *)
Open Scope O_scope. Open Scope Z_scope.
(* square roots keep the order *)
Lemma root2 X Y : nn X -> nn Y -> (X*X <= Y*Y -> X <= Y)%O.
Proof.
  intros [b B] [c C] [d D]. unfold ole. destruct (nn_total (Y-X)%O) as [K|[a A] ]; [exact K|]. exists (a+b+c+d)%nat.
  apply (nn_ge _ _ (b+c+d)) in A. apply (nn_ge _ _ (a+c+d)) in B. apply (nn_ge _ _ (a+b+d)) in C.
  apply (nn_ge _ _ (a+b+c+(a+b+c+d))) in D.
  replace (a+(b+c+d))%nat with (a+b+c+d)%nat in A by lia. replace (b+(a+c+d))%nat with (a+b+c+d)%nat in B by lia.
  replace (c+(a+b+d))%nat with (a+b+c+d)%nat in C by lia.
  replace (d+(a+b+c+(a+b+c+d)))%nat with ((a+b+c+d)+(a+b+c+d))%nat in D by lia. rewrite pw_add in D.
  set (p := pw φ (a+b+c+d)) in *. clearbody p.
  replace ((Y*Y - X*X) * (p*p))%O with ((Y*p)*(Y*p) - (X*p)*(X*p))%O in D by ring.
  replace (- (Y-X) * p)%O with (X*p - Y*p)%O in A by ring. replace ((Y-X)*p)%O with (Y*p - X*p)%O by ring.
  destruct (X*p)%O as [x1 x2], (Y*p)%O as [y1 y2]. unfold co, omul, osub, oadd, oopp in *. cbn [fst snd] in *.
  assert (x1 = y1 \/ x1 > y1) as [->|?] by lia; assert (x2 = y2 \/ x2 > y2) as [->|?] by lia; nia.
Qed.
Lemma root_pw k : forall X Y, nn X -> nn Y -> (pw X (2^k) <= pw Y (2^k) -> X <= Y)%O.
Proof.
  induction k as [|k IH]; intros X Y HX HY H.
  - cbn [Nat.pow pw] in H. now replace (X * #1)%O with X in H by ring; replace (Y * #1)%O with Y in H by ring.
  - apply root2; [exact HX|exact HY|]. apply IH; [now apply nn_mul..|]. rewrite !pw_sq.
    replace (2^k + 2^k)%nat with (2^S k)%nat by (cbn; lia). exact H.
Qed.
Section Prec.
Variables (P k : Z) (A : Zφ).
Hypothesis (HP : 0 <= P) (Hk : 0 <= k) (HA : nn A).
Lemma two_split : (2^Z.to_nat (P+k) = 2^Z.to_nat P * 2^Z.to_nat k)%nat.
Proof. rewrite <-Nat.pow_add_r. f_equal. lia. Qed.
Lemma two_nat : Z.of_nat (2^Z.to_nat k) = 2^k.
Proof. rewrite Nat2Z.inj_pow. now rewrite Z2Nat.id. Qed.
Lemma Lw_down r r' : 0 <= r' -> r' * 2^k <= r -> Lw (P+k) A r -> Lw P A r'.
Proof.
  unfold Lw. intros H0 H L. rewrite two_split, pw_mul in L. apply (root_pw (Z.to_nat k)); [nn|now apply nn_pw|].
  eapply ole_trans; [|exact L]. rewrite <-pw_mul. apply ole_φ. pose proof two_nat. nia.
Qed.
Lemma Uw_down r r' : 0 <= r -> r <= r' * 2^k -> Uw (P+k) A r -> Uw P A r'.
Proof.
  unfold Uw. intros H0 H L. rewrite two_split, pw_mul in L. apply (root_pw (Z.to_nat k)); [now apply nn_pw|nn|].
  eapply ole_trans; [exact L|]. rewrite <-pw_mul. apply ole_φ. pose proof two_nat. nia.
Qed.
End Prec.
(* the logarithm of 2^u is 3z + d, in units of 1/2^P *)
Definition Shift C u z (d:Z*Z) := 0 <= fst d <= snd d /\ 0 <= z /\ Lw (cP C) #(2^u) (fst d + 3*z*cD C) /\ Uw (cP C)
  #(2^u) (snd d + 3*z*cD C).
Section Shift.
Variable mu : BZ -> BZ -> BZ.
Hypothesis mu_ok : forall x y, val (mu x y) = val x * val y.
(* from the first q bits l2 of the logarithm of 2 *)
Definition shiftOf P q l2 u : BZ * (Z*Z) := let p := mu u l2 in let a := bsr (q-P) p in let b := (bsr (q-P) (p+u) +
  $1)%B in
  let z := ($2 * bdiv6 (bsr P a))%B in let s := bshlb P ($3*z)%B in (z, (val (a-s)%B, val (b-s)%B)).
Lemma shiftOf_ok C q l2 u : cD C = 2^cP C -> 0 <= cP C <= q -> 0 <= val u -> 0 <= val l2 -> Lw q #2 (val l2) -> Uw q #2
  (val l2 + 1) ->
  let (z,d) := shiftOf (cP C) q l2 u in Shift C (val u) (val z) d.
Proof.
  intros HD HP Hu Hl L1 L2. unfold shiftOf, Shift. cbv zeta. cbn [fst snd]. set (P := cP C) in *. vals.
  rewrite !bshlb_ok by lia. vals. rewrite mu_ok, !Z.shiftr_div_pow2 by lia. set (k := q - P) in *.
  pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)) as K0.
    pose proof (Z.pow_pos_nonneg 2 P ltac:(lia) ltac:(lia)) as P0.
  set (p := val u * val l2) in *. assert (p0 : 0 <= p) by (apply Z.mul_nonneg_nonneg; assumption).
  pose proof (Z.div_mod p (2^k) ltac:(lia)) as D1. pose proof (Z.mod_pos_bound p _ K0) as M1.
  pose proof (Z.div_mod (p + val u) (2^k) ltac:(lia)) as D2. pose proof (Z.mod_pos_bound (p + val u) _ K0) as M2.
  pose proof (Z.div_pos p (2^k) p0 K0) as A0. set (a := p / 2^k) in *. set (b := (p + val u) / 2^k) in *.
  pose proof (Z.div_mod a (2^P) ltac:(lia)) as D3. pose proof (Z.mod_pos_bound a _ P0) as M3.
    pose proof (Z.div_pos a (2^P) A0 P0).
  set (g := a / 2^P) in *. pose proof (Z.div_mod g 6 ltac:(lia)) as D4.
    pose proof (Z.mod_pos_bound g 6 ltac:(lia)) as M4.
  set (h := g / 6) in *. rewrite HD.
  assert (S : 2^P * (3 * (2*h)) <= a) by nia.
  replace (a - 2^P * (3 * (2*h)) + 3 * (2*h) * 2^P) with a by ring.
  replace (b + 1 - 2^P * (3 * (2*h)) + 3 * (2*h) * 2^P) with (b+1) by ring.
  pose proof (Z.div_le_mono p (p + val u) (2^k) K0 ltac:(lia)).
  split; [lia|]. split; [lia|]. replace q with (P+k) in * by lia. split.
  - apply (Lw_down P k) with (r:=p); try assumption; [lia|lia|nn|lia|]. now apply Lw_pow.
  - apply (Uw_down P k) with (r:=val u * (val l2 + 1)); [lia|lia|nn|nia|lia|]. apply Uw_pow; try assumption; lia.
Qed.
End Shift.
(* the size of a block f 2^(u+r) B, up to the 3z *)
Definition sint C (d:Z*Z) f r := (fst (iv C f r) + fst d, snd (iv C f r) + snd d).
Lemma sint_Sz {Rr:Reader} C lo hi u z d f r a : Ok C lo hi -> 0 <= u -> 0 <= r -> Shift C u z d -> Bl lo hi f (u+r) a ->
  Sz C (sh C z (sint C d f r)) a.
Proof.
  intros H Hu Hr (D0 & Z0 & D1 & D2) [B1 B2]. pose proof (olo _ _ _ H). pose proof (olh _ _ _ H).
  pose proof (Z.pow_pos_nonneg 2 r ltac:(lia) Hr) as R0. pose proof (Z.pow_pos_nonneg 2 u ltac:(lia) Hu) as U0.
  assert (F0 : 0 < fz f) by (destruct f; cbn; lia). rewrite Z.pow_add_r in B1, B2 by lia.
  destruct (iv_Sz C lo hi H f r (fz f * 2^r * lo) Hr ltac:(split; nia)) as (L0 & L1 & _).
  destruct (iv_Sz C lo hi H f r (fz f * 2^r * hi) Hr ltac:(split; nia)) as (U1 & _ & U2).
  destruct H as [G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 G17 G18 G19 G20 G21].
  assert (I1 : 0 <= fst (iv C f r) + 3 * cD C) by (destruct f; cbn [iv fst]; nia).
  assert (I2 : 0 <= snd (iv C f r) + 3 * cD C) by (destruct f; cbn [iv snd]; nia).
  assert (DD : 0 <= cD C) by (rewrite G2; apply Z.pow_nonneg; lia).
  split; [nia|]. unfold sh, sint. cbn [fst snd]. split.
  - replace (_ + _ + _ + _) with ((fst (iv C f r) + 3 * cD C) + (fst d + 3*z*cD C)) by ring.
    apply (Lw_mono _ (s5 * #(fz f * 2^r * lo) * #(2^u))%O).
    + apply nn_mul; [apply nn_s5a; lia|nn].
    + unfold ole. replace (_ - _)%O with (s5 * #(a - fz f * 2^r * lo * 2^u))%O by (rewrite ofz_sub, (ofz_mul _ (2^u));
      ring).
      apply nn_s5a. nia.
    + apply Lw_mul; try assumption; [apply nn_s5a; lia|nn|nia].
  - assert (D3 : 0 <= snd d + 3*z*cD C) by nia.
    replace (_ + _ + _ + _) with ((snd (iv C f r) + 3 * cD C) + (snd d + 3*z*cD C)) by ring.
    apply (Uw_mono _ _ (s5 * #(fz f * 2^r * hi) * #(2^u))%O).
    + apply nn_s5a. nia.
    + unfold ole. replace (_ - _)%O with (s5 * #(fz f * 2^r * hi * 2^u - a))%O by (rewrite ofz_sub, (ofz_mul _ (2^u));
      ring).
      apply nn_s5a. nia.
    + apply Uw_mul; try assumption; [apply nn_s5a; lia|nn].
Qed.

(** ** Sizes that are not next to 2 V k *)
Definition Far a := forall k i, (i <= 8)%nat -> (a + i + 1 <> 2 * v k)%nat.
Definition farOk C E z d := let e := 2^(cP C - E) in let i := sint C d F7 0 in let l := (fst i - t2 C - e) / cD C in
  (l * cD C + t2 C + e <=? fst i) && (snd i + e <=? (l+1) * cD C + t1 C) && ($(2*E+40) <=? $3*z)%B && (0 <=? l).
Lemma farOk_ok {Rr:Reader} C lo hi E u z d a : Ok C lo hi -> 0 <= E <= cP C -> 0 <= u -> Shift C u (val z) d ->
  farOk C E z d = true -> Bl lo hi F7 u (Z.of_nat a) -> Far a.
Proof.
  intros H HE Hu Hd K B. rewrite <-(Z.add_0_r u) in B. pose proof (sint_Sz C lo hi u (val z) d F7 0 _ H Hu (Z.le_refl 0)
    Hd B) as S.
  unfold farOk in K. cbv zeta in K. set (i := sint C d F7 0) in *. set (l := _ / cD C) in K. clearbody l.
  vals. rewrite !andb_true_iff, !Z.leb_le in K. destruct K as [ [ [K1 K2] K3] K4].
  pose proof (c_gt2 C _ E HE eq_refl (oD _ _ _ H) (ot2 _ _ _ H) (oL2 _ _ _ H) _ _ (l+3*val z) S ltac:(lia)) as X1.
  pose proof (c_lt2 C _ E HE eq_refl (oD _ _ _ H) (ot1 _ _ _ H) (oL1 _ _ _ H) _ _ (l+1+3*val z) S ltac:(lia)) as X2.
  unfold sh in X1, X2. cbn [fst snd] in X1, X2. specialize (X1 ltac:(nia)). specialize (X2 ltac:(nia)).
    intros k j Hj Ek.
  unfold V in X1, X2. destruct (Nat.le_gt_cases k (Z.to_nat (l + 3 * val z))) as [G|G].
  - pose proof (v_mono _ _ G). lia.
  - pose proof (v_mono (Z.to_nat (l + 1 + 3 * val z)) k ltac:(lia)). lia.
Qed.

(** ** Exact moves with an unknown rest of the queue *)
Definition more (t:pst) U : pst := let '(m,v0,v1,j,L,e,lo,hi,s,g) := t in (m,v0,v1,j,(L++U)%list,e,lo,hi,s,g).
Lemma pstep_more U t t' : pstep t = Some t' -> pstep (more t U) = Some (more t' U).
Proof.
  destruct t as [ [ [ [ [ [ [ [ [m v0] v1] j] L] e] lo] hi] s] g].
  assert (P : forall m' v0' v1' j' L' nw de d s' t', push (m,v0,v1,j,L,e,lo,hi,s,g) m' v0' v1' j' L' nw de d s' = Some
    t' ->
    push (m,v0,v1,j,(L++U)%list,e,lo,hi,s,g) m' v0' v1' j' (L'++U)%list nw de d s' = Some (more t' U)).
  { intros m' v0' v1' j' L' nw de d s' t2. unfold push. cbv zeta. destruct (_ && _)%bool; [|discriminate].
    intro K. apply some_inj in K. now subst t2. }
  unfold more at 1. unfold pstep. cbv zeta. destruct (_ <=? j)%B; [apply P|]. destruct (j <? v0)%B.
  { destruct (_ && _ && _); [|discriminate]. intro K. apply some_inj in K. now subst t'. }
  destruct L as [|a L]; [discriminate|]. cbn [List.app].
  assert (P' : forall m' v0' v1' j' L' nw de d s' t', push (m,v0,v1,j,(a::L)%list,e,lo,hi,s,g) m' v0' v1' j' L' nw de d
    s' = Some t' ->
    push (m,v0,v1,j,(a::L++U)%list,e,lo,hi,s,g) m' v0' v1' j' (L'++U)%list nw de d s' = Some (more t' U)) by exact P.
  repeat match goal with |- context[if ?b then _ else _] => destruct b end; try discriminate; intro K;
    try exact (P' _ _ _ _ _ _ _ _ _ _ K); exact (P' _ _ _ _ (_::_)%list _ _ _ _ _ K).
Qed.
Lemma pgo_ok n U t t' r : itn pstep n t = Some t' -> PI (more t U) r -> PJ t -> exists r', PI (more t' U) r' /\ PJ t' /\
  let '(m,_,_,j,_,_,_,_,_,_) := t in let '(m',_,_,j',_,_,_,_,_,_) := t' in Rounds (sT m (val j) r) (sT m' (val j') r').
Proof.
  revert t t' r. induction n as [|n IH]; intros t t' r K I J; cbn [itn] in K.
  { apply some_inj in K. subst t'. exists r. split; [exact I|]. split; [exact J|].
    destruct t as [ [ [ [ [ [ [ [ [? ?] ?] ?] ?] ?] ?] ?] ?] ?]. apply rs_refl. }
  destruct (pstep t) as [t1|] eqn:E; [|discriminate]. apply (pstep_more U) in E.
  set (Tg := fun s => exists r1, PI (more t1 U) r1 /\ PJ t1 /\ let '(m',_,_,j',_,_,_,_,_,_) := t1 in Rounds s (sT m'
    (val j') r1)).
  assert (Bk : forall s u, Next s u -> Tg u -> Tg s).
  { intros s u N (r1 & A & B & R). exists r1. split; [exact A|]. split; [exact B|].
    destruct t1 as [ [ [ [ [ [ [ [ [? ?] ?] ?] ?] ?] ?] ?] ?] ?]. exact (rs_step _ _ _ (r_next _ _ N) R). }
  pose proof (@pstep_ok {| Shown := Tg; back := Bk |} _ _ E) as X.
  assert (A : Tg (let '(m,_,_,j,_,_,_,_,_,_) := t in sT m (val j) r)).
  { assert (Y : @PD {| Shown := Tg; back := Bk |} (more t1 U)).
    { unfold PD. intros r1 I1 J1. subst Tg. destruct t1 as [ [ [ [ [ [ [ [ [? ?] ?] ?] ?] ?] ?] ?] ?] ?]. exists r1.
      split; [exact I1|]. split; [exact J1|]. apply rs_refl. }
    specialize (X Y r I). destruct t as [ [ [ [ [ [ [ [ [? ?] ?] ?] ?] ?] ?] ?] ?] ?]. exact (X J). }
  destruct A as (r1 & I1 & J1 & R1). destruct (IH _ _ _ K I1 J1) as (r' & I' & J' & R'). exists r'. split; [exact I'|].
    split; [exact J'|].
  destruct t as [ [ [ [ [ [ [ [ [? ?] ?] ?] ?] ?] ?] ?] ?] ?], t' as [ [ [ [ [ [ [ [ [? ?] ?] ?] ?] ?] ?] ?] ?] ?],
    t1 as [ [ [ [ [ [ [ [ [? ?] ?] ?] ?] ?] ?] ?] ?] ?]. eapply Rounds_trans; eassumption.
Qed.
