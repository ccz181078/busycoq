(** Composing the bound for the long prefix with the terminal window. *)
From BusyCoq Require Import Individual62 WordRunBase WordRunCursor WordRunWriter
  WordRunPacked WordRunBlocks WordRunWindow.
From Coq Require Import ZArith Bool List Lia.
From Coq Require Uint63.
Import ListNotations Packed Bounds.
Local Close Scope sym_scope.
Local Open Scope Z_scope.

Module FoldM (M : Machine) (D : Data).
Module W := WindowM M D.
Module P := PackedM M.
Import M D W W.B P.
Import Cursor Guard Travel Blocks.

Module Fold.
Module T := Tail.
Local Notation b := B.ofZ.
Local Notation z := B.toZ.

(* The counter represents the exponent in [cap]. A pair of odd words
   increases it by 16. A pair of even words decreases it by 3 until 0. *)
Definition charge (st:B.BigUint*bool) a :=
  let '(n,t):=st in
  match a with
  | Single _ r => (B.add n (b 20),xorb t r)
  | Pairs true m => (B.add n (B.mulc m (Uint63.of_Z 16)),t)
  | Pairs false m => (B.sub n (thrice m),t)
  end.
(* The counter starts at 20 * e0.  Reserve 79 pairs:
   one clears a possible increment, the other 78 start the last window.
   They cost 237 units of the counter.  The offset in [summary] is
   3 * 78 + 1 + 1 + 1 + 3 + 1 = 241, measured after the clearing pair. *)
Definition tally l := fold_left charge (rev' l) (b (20*e0),false).
Definition ends l :=
  match l with
  | Single h5 _ :: Single h4 r4 :: Single h3 r3 :: Single h2 r2 ::
    Single h1 r1 :: Pairs r m :: u =>
      let '(n,t):=tally u in
      (h5=?1) && (h4=?3) && r4 && (h3=?1) && negb r3 && (h2=?1) && negb r2 &&
      (h1=?1) && r1 && negb r && Bool.eqb t cls && B.leb (B.add n (b 237)) (thrice m)
  | _ => false
  end.
Definition summary :=
  match front boot lv target e0 with
  | None => None
  | Some v =>
    if ends (letters v) then Some (sum v,exponent v-241) else None
  end.
Definition strong s := 2^150<=s.
Definition scale s E := s*2^E.
Lemma scale_step s E k : 0<=E -> 0<=k -> scale s (E+k)=2^k*scale s E.
Proof. intros H Q. unfold scale. rewrite Z.pow_add_r by lia. ring. Qed.
Lemma scale2 s E : 0<=E -> scale s (E+2)=4*scale s E.
Proof. intro H. apply scale_step;lia. Qed.
Lemma scale3 s E : 0<=E -> scale s (E+3)=8*scale s E.
Proof. intro H. apply scale_step;lia. Qed.
Lemma large s E : strong s -> 0<=E -> 10^32<=scale s E.
Proof.
  intros H T. assert (Y:0<2^E) by (apply Z.pow_pos_nonneg;lia).
  unfold scale,strong in *. assert (W:10^32<=2^150) by (vm_compute;discriminate).
  nia.
Qed.
Lemma band s E g r v : strong s -> 0<=E -> item s g E r v ->
  1000000000*Z.abs (v-(2^g-1)*scale s E)<=scale s E.
Proof.
  intros H P (_&_&A). unfold scale. unfold lam in A.
  rewrite <- Z.mul_assoc in A. eapply Z.le_trans.
  - apply Z.mul_le_mono_nonneg_l; [lia|exact A].
  - rewrite Z.pow_add_r by lia. rewrite (Z.mul_comm (2^E)),Z.mul_assoc.
    apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
    unfold strong in *. eapply Z.le_trans; [|exact H]. vm_compute;discriminate.
Qed.
Lemma packed s E g r v : strong s -> 0<=E -> 1<=g<=3 -> item s g E r v ->
  packet (scale s E) (scale s (E+g)) v.
Proof.
  intros H P Q T. pose proof (large _ _ H P). pose proof (band _ _ _ _ _ H P T).
  rewrite scale_step by lia. unfold packet,zoom.
  assert (2^g=2 \/ 2^g=4 \/ 2^g=8).
  { assert (g=1 \/ g=2 \/ g=3) by lia. destruct H2 as [->|[->| ->]];auto. }
  destruct H2 as [J|[J|J]];rewrite J in *;lia.
Qed.
Lemma paired s E r v w : strong s -> 0<=E -> item s 2 E r v -> item s 1 (E+2) r w ->
  pair (scale s E) r v w.
Proof.
  intros S H V W. pose proof (packed s E 2 r v S H ltac:(lia) V) as P.
  pose proof (packed s (E+2) 1 r w S ltac:(lia) ltac:(lia) W) as Q.
  replace (E+2+1) with (E+3) in Q by lia. rewrite scale3,scale2 in Q by lia.
  rewrite scale2 in P by lia. split;[exact P|]. split;[exact Q|]. split;[apply V|apply W].
Qed.

Definition step (st:Z*bool) a :=
  let '(n,t):=st in
  match a with
  | L1 _ r => (n+20,xorb t r)
  | LP r m => (cost r m n,t)
  end.
Definition readout (st:B.BigUint*bool) := (z (fst st),snd st).
Lemma charge_ok st a : readout (charge st a)=step (readout st) (letterZ a).
Proof.
  destruct st as [n t],a as [g r|[|] m];unfold readout;cbn [fst snd charge letterZ step cost].
  - rewrite B.add_spec,B.ofZ_spec by lia. reflexivity.
  - rewrite B.add_spec,B.mulc_spec by reflexivity. change (Uint63.to_Z (Uint63.of_Z 16)) with 16.
    f_equal. lia.
  - rewrite B.sub_spec,thrice_z. reflexivity.
Qed.
Lemma tally_ok l : readout (tally l)=fold_left step (rev (map letterZ l)) (20*e0,false).
Proof.
  unfold tally,rev'. rewrite <-rev_alt,<-map_rev. pose proof e0_big.
  replace (20*e0,false) with (readout (b (20*e0),false))
    by (unfold readout;cbn [fst snd];rewrite B.ofZ_spec by lia;reflexivity).
  generalize (b (20*e0),false). induction (rev l) as [|a u IH];intro st;[reflexivity|].
  cbn [fold_left map]. rewrite IH,charge_ok. reflexivity.
Qed.

Lemma follow s E ls ws F : strong s -> lok s E ls ws F -> 0<=E ->
  forall i t, 0<=i ->
  let st:=fold_left step ls (i,t) in
  flow (scale s E) i ws (scale s F) (fst st) /\
  snd st=xorb t (Z.odd (sumz ws)).
Proof.
  intros S K. induction K;intros P i t I;cbn [fold_left step fst snd].
  - split;[apply empty|destruct t;reflexivity].
  - destruct (IHK ltac:(lia) (i+20) (xorb t r) ltac:(lia)) as [X Y]. split.
    + apply (chain _ _ [v] (scale s (E+g)) (i+20) ws);[apply atom;exact (packed s E g r v S P ltac:(lia) H0)|exact X].
    + change (sumz (v::ws)) with (v+sumz ws). rewrite Z.odd_add,(proj1 (proj2 H0)),Y. apply xorb_assoc_reverse.
  - replace (cost r 0 i) with i by (unfold cost;destruct r;lia). apply IHK;assumption.
  - replace (cost r (Z.succ n) i) with (cost r n (pair_cost r i)) by (unfold cost,pair_cost;destruct r;lia).
    destruct (IHK ltac:(lia) (pair_cost r i) t ltac:(unfold pair_cost;destruct r;lia)) as [X Y].
    cbn [fold_left step] in X,Y. split.
    + rewrite scale3 in X by lia. apply (chain _ _ [v1;v2] (8*scale s E) (pair_cost r i) ws);
        [exact (pair_flow _ _ _ _ _ (paired _ _ _ _ _ S P H0 H1))|exact X].
    + change (sumz (v1::v2::ws)) with (v1+(v2+sumz ws)).
      rewrite !Z.odd_add,(proj1 (proj2 H0)),(proj1 (proj2 H1)),Y. destruct r;destruct (Z.odd (sumz ws));reflexivity.
Qed.

Lemma split_at s E ls us ws F : lok s E (ls++us) ws F ->
  exists D a b, ws=a++b /\ lok s E ls a D /\ lok s D us b F.
Proof.
  intro H. remember (ls++us) as all in H. revert ls Heqall.
  induction H; intros [|x xs] L;cbn [app] in L; try discriminate;
    try solve [subst us;eexists _,[],_;split;[reflexivity|];split;[constructor|econstructor;eauto]].
  - inversion L;subst. destruct (IHlok xs eq_refl) as (D&a&b&->&A&K).
    exists D,(v::a),b. split;[reflexivity|]. split;[apply lok_1;assumption|assumption].
  - inversion L;subst. destruct (IHlok xs eq_refl) as (D&a&b&->&A&K).
    exists D,a,b. split;[reflexivity|]. split;[apply lok_P0;assumption|assumption].
  - inversion L;subst. destruct (IHlok (LP r n::xs) eq_refl) as (D&a&b&->&A&K).
    exists D,(v1::v2::a),b. split;[reflexivity|]. split;[apply lok_PS;assumption|assumption].
Qed.
Lemma peel s E r n ls ws F : lok s E (LP r n::ls) ws F -> 1<=n ->
  exists a v w, ws=a::v::w /\ item s 2 E r a /\ item s 1 (E+2) r v /\
      lok s (E+3) (LP r (n-1)::ls) w F.
Proof.
  intros L H. inversion L;subst;[lia|]. eexists _,_,_. split;[reflexivity|].
  split;[eassumption|]. split;[eassumption|]. replace (Z.succ n0-1) with n0 by lia. assumption.
Qed.
Lemma clear0 s E r ls ws F : lok s E (LP r 0::ls) ws F -> lok s E ls ws F.
Proof. intros L. inversion L;subst;[assumption|lia]. Qed.
Lemma head1 s E g r ls ws F : lok s E (L1 g r::ls) ws F ->
  exists v w, ws=v::w /\ item s g E r v /\ lok s (E+g) ls w F.
Proof. intros L. inversion L;subst. eexists _,_. split;[reflexivity|]. auto. Qed.

Lemma divide s E r m ls ws F i : 0<=i -> i<=m -> lok s E (LP r m::ls) ws F ->
  exists D a b, ws=a++b /\ lok s E [LP r i] a D /\ lok s D (LP r (m-i)::ls) b F.
Proof.
  intro H. revert E m ws. pattern i. apply natlike_ind;[| |exact H];clear i H;
    [|intros i H I];intros E m ws A L.
  - exists E,(@nil Z),ws. rewrite Z.sub_0_r. split;[reflexivity|]. split;[constructor;constructor|exact L].
  - destruct (peel _ _ _ _ _ _ _ L ltac:(lia)) as (a&v&w&->&X&Y&K).
    destruct (I (E+3) (m-1) w ltac:(lia) K) as (D&u&z0&->&U&Z0).
    exists D,(a::v::u),z0. split;[reflexivity|]. split;[apply lok_PS;assumption|].
    replace (m-Z.succ i) with (m-1-i) by lia. exact Z0.
Qed.

(* A narrower interval leaves room for the writer's rounding error. *)
Definition tight U x a := 999999*a*U<=10*x<=1000001*a*U.
Lemma relax U x a : 0<=a*U -> tight U x a -> T.box U x a.
Proof. unfold tight,T.box. intros. rewrite <-!Z.mul_assoc in *. lia. Qed.
Lemma zoom_in U x a k : 0<=k -> tight U x a -> tight U (k*x) (k*a).
Proof.
  unfold tight. intros L [A D].
  pose proof (Z.mul_le_mono_nonneg_l _ _ _ L A).
  pose proof (Z.mul_le_mono_nonneg_l _ _ _ L D). nia.
Qed.
Lemma fit s E g r v U a :
  strong s -> 0<=E -> 1<=g<=3 -> item s g E r v -> tight U (scale s E) a ->
  T.fits U ((2^g-1)*a,r) v.
Proof.
  intros S P Q V A. pose proof (band _ _ _ _ _ S P V) as W.
  pose proof (large _ _ S P). split;[exact (proj1 V)|]. split;[exact (proj1 (proj2 V))|].
  unfold T.box,tight in *. cbn [fst]. rewrite <-!Z.mul_assoc in *.
  assert (g=1 \/ g=2 \/ g=3) by lia. destruct H0 as [->|[->| ->]];lia.
Qed.

Lemma fit_at s E D g c r v U a : strong s -> 0<=E -> E<=D -> 1<=g<=3 ->
  c=(2^g-1)*2^(D-E) -> item s g D r v -> tight U (scale s E) a ->
  T.fits U (c*a,r) v.
Proof.
  intros S P Q H -> V A. rewrite <- Z.mul_assoc. apply (fit s D g _ _ _ _ S ltac:(lia) H V).
  pose proof (zoom_in _ _ _ (2^(D-E)) ltac:(apply Z.pow_nonneg;lia) A) as K.
  rewrite <-scale_step in K by lia. replace (E+(D-E)) with D in K by lia. exact K.
Qed.

Definition stops r := [L1 1 true;L1 1 false;L1 1 false;L1 3 true;L1 1 r].
Lemma suffix k s r : strong s -> forall E ws F, 0<=E ->
  lok s E (LP false (Z.of_nat k)::stops r) ws F ->
  F=E+3*Z.of_nat k+7 /\ exists w j, ws=w++j /\ posz j /\
    forall U a, tight U (scale s E) a -> Forall2 (T.fits U) (T.suffix k a) w.
Proof.
  intro S. induction k as [|k I];intros E ws F P L.
  - apply clear0 in L. unfold stops in L.
    destruct (head1 _ _ _ _ _ _ _ L) as (v1&w1&->&V1&L1).
    destruct (head1 _ _ _ _ _ _ _ L1) as (v2&w2&->&V2&L2).
    destruct (head1 _ _ _ _ _ _ _ L2) as (v3&w3&->&V3&L3).
    destruct (head1 _ _ _ _ _ _ _ L3) as (v4&w4&->&V4&L4).
    split.
    + destruct (head1 _ _ _ _ _ _ _ L4) as (v5&w5&_&_&L5). inversion L5. lia.
    + exists [v1;v2;v3;v4],w4. split;[reflexivity|]. split;[eapply lok_posz;exact L4|].
      intros U a H. cbn [T.suffix]. constructor.
      * replace a with (1*a) at 1 by lia.
        exact (fit_at s E E 1 1 true v1 U a S P ltac:(lia) ltac:(lia)
          ltac:(rewrite Z.sub_diag;reflexivity) V1 H).
      * constructor.
        -- eapply (fit_at s E (E+1) 1);try eassumption;try lia.
           replace (E+1-E) with 1 by lia. reflexivity.
        -- constructor.
           ++ eapply (fit_at s E (E+1+1) 1);try eassumption;try lia.
              replace (E+1+1-E) with 2 by lia. reflexivity.
           ++ constructor;[|constructor]. eapply (fit_at s E (E+1+1+1) 3);try eassumption;try lia.
              replace (E+1+1+1-E) with 3 by lia. reflexivity.
  - rewrite Nat2Z.inj_succ in L.
    destruct (peel _ _ _ _ _ _ _ L ltac:(lia)) as (v1&v2&w&->&V1&V2&K).
    replace (Z.succ (Z.of_nat k)-1) with (Z.of_nat k) in K by lia.
    destruct (I (E+3) w F ltac:(lia) K) as (D&w'&j&->&J&A).
    split;[lia|]. exists (v1::v2::w'),j. split;[reflexivity|]. split;[exact J|].
    intros U a H. cbn [T.suffix]. constructor.
    + eapply (fit_at s E E 2);try eassumption;try lia. rewrite Z.sub_diag. reflexivity.
    + constructor.
      * eapply (fit_at s E (E+2) 1);try eassumption;try lia.
        replace (E+2-E) with 2 by lia. reflexivity.
      * apply A. rewrite scale3 by lia. apply zoom_in;[lia|assumption].
Qed.

Lemma ends_ok l : ends l=true ->
  exists u m r i, rev (map letterZ l)=u++LP false m::stops r /\
    fold_left step u (20*e0,false)=(i,cls) /\ 0<=i /\ i+237<=3*m.
Proof.
  destruct l as [|[h5 r5|] l];try discriminate.
  destruct l as [|[h4 r4|] l];try discriminate.
  destruct l as [|[h3 r3|] l];try discriminate.
  destruct l as [|[h2 r2|] l];try discriminate.
  destruct l as [|[h1 r1|] l];try discriminate.
  destruct l as [|[|r m] u];try discriminate.
  cbn [ends]. destruct (tally u) as [n t] eqn:A.
  pose proof e0_big.
  rewrite !Bool.andb_true_iff,!Z.eqb_eq,!Bool.negb_true_iff,Bool.eqb_true_iff,le_z,Z.leb_le,B.add_spec,
    B.ofZ_spec,thrice_z by lia.
  intros (((((((((((->&->)&->)&->)&->)&->)&->)&->)&->)&->)&T0)&J).
  subst t.
  exists (rev (map letterZ u)),(z m),r5,(z n). split.
  - cbn [map rev letterZ]. rewrite <-!app_assoc. reflexivity.
  - rewrite <-tally_ok,A. split;[reflexivity|]. split;[apply B.toZ_ge0|exact J].
Qed.

Lemma first_live s xs : nice s xs -> Cur tm G e0 false xs ->
   at_head (Ptr e0 false 0) s xs.
Proof.
  intros (v&ws&D&->&A&_) C. pose proof e0_big. cbn [at_head]. split;[cbn [layer];lia|].
  split;[apply safe_zero;[exact (proj1 A)|cbn;lia]|]. cbn [inc layer flag]. rewrite Z.add_0_r. exact C.
Qed.
Lemma no_carry : Z.odd (mass (Ptr e0 false 0))=false.
Proof.
  change (Z.odd (zpz e0+0)=false). pose proof e0_big. rewrite Z.add_0_r,zpz_odd by lia. exact e0_even.
Qed.
Lemma drop_end a j : posz j -> Cur tm G e0 false (a++j) -> Cur tm G e0 false a.
Proof.
  intros H (u&P&K). exists (j++u). split; [apply posz_app;assumption|].
  rewrite app_assoc. exact K.
Qed.

Definition location s E := exists e U, 32<=U /\ T.good U anchor e /\ tight U (scale s E) 1000000000.
Lemma close_window s F ws u m r i : strong s ->
  lok s 0 (u++LP false m::stops r) ws F -> Cur tm G e0 false ws ->
  fold_left step u (20*e0,false)=(i,cls) -> 0<=i -> i+237<=3*m ->
  (0<=F-241 -> location s (F-241)) -> halts tm c0.
Proof.
  intros S L C A I J H.
  destruct (split_at _ _ _ _ _ _ L) as (D&us&vs&->&U&V).
  destruct (divide s D false m (stops r) vs F (m-79) ltac:(lia) ltac:(lia) V) as (X&ys&zs&->&Y&Z0).
  replace (m-(m-79)) with 79 in Z0 by lia.
  destruct (peel _ _ _ _ _ _ _ Z0 ltac:(lia)) as (a&v&w&->&P&Q&R).
  pose proof (lok_le _ _ _ _ _ U). pose proof (lok_le _ _ _ _ _ Y).
  destruct (suffix 78 s r S (X+3) w F ltac:(lia) R) as (F'&w'&j&->&J'&T').
  change (Z.of_nat 78) with 78 in F'. replace (F-241) with (X+3) in H by lia.
  destruct (H ltac:(lia)) as (e&t&B0&G0&K).
  assert (Win:Join.window t (scale s X) e w').
  { split;[exact B0|]. split;[exact G0|]. split.
    - rewrite <-scale3 by lia. apply relax;[lia|exact K].
    - exact (T' _ _ K). }
  pose proof (lok_app _ _ _ _ _ _ _ _ U Y) as All.
  pose proof e0_big as E0.
  pose proof (follow _ _ _ _ _ S All ltac:(lia) (20*e0) false ltac:(lia)) as L'.
  rewrite fold_left_app,A in L'. cbn [fold_left step fst snd] in L'.
  replace (cost false (m-79) i) with 0 in L' by (unfold cost;lia).
  destruct L' as [X' Par].
  change (flow (s*1) (20*e0) (us++ys) (scale s X) 0) in X'. rewrite Z.mul_1_r in X'.
  pose proof (paired s X false _ _ S ltac:(lia) P Q) as M0.
  eapply (Join.whole _ _ _ _ _ _ _ _ _ (Ptr e0 false 0) Win M0 X').
  - apply first_live.
    + eapply (fun N=>proj1 (X' (a::v::w') N)). exists a,(v::w'),(4*scale s X). split;[reflexivity|].
      split;[exact (proj1 M0)|]. apply posz_cons;[exact (proj1 Q)|]. exact (Join.fits_pos _ _ _ (T' _ _ K)).
    + apply (drop_end _ j J'). rewrite <-!app_assoc. exact C.
  - apply (initial_cap e0 s);unfold strong in *;lia.
  - rewrite Z.odd_add,no_carry,xorb_false_l. symmetry. exact Par.
Qed.

Local Opaque front.
Theorem summary_ok s E : summary=Some (s,E) -> strong s ->
  (0<=E -> location s E) -> halts tm c0.
Proof.
  unfold summary. destruct front as [v|] eqn:V; [|discriminate].
  destruct (ends (letters v)) eqn:N; [|discriminate].
  intro H. inversion H;subst s E. clear H.
  destruct (front_ok _ _ _ _ V) as (ws&L&C).
  destruct (ends_ok _ N) as (u&m&r&i&J&A&P&Q).
  rewrite J in L. intros S K. exact (close_window _ _ _ _ _ _ _ S L C A P Q K).
Qed.
End Fold.
End FoldM.
