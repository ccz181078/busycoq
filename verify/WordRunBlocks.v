(** Long stretches need only the parity of the queue, and an upper bound
    on the Fibonacci number at the read head relative to the write scale. *)
From BusyCoq Require Import Individual62 WordRunBase WordRunCursor WordRunPacked.
From Coq Require Import ZArith List Bool Lia.
Import ListNotations.
Local Close Scope sym_scope.
Local Open Scope Z_scope.

Module Bounds.

Definition fib (e:Z) := zb e + 2.
Lemma fpos e : 2 <= fib e.
Proof. unfold fib. pose proof (zb_nonneg e). lia. Qed.
Lemma fstep e : 0 <= e -> fib (e+2) = fib (e+1) + fib e.
Proof.
  intro E. unfold fib. pose proof (zb_SS (e+1) ltac:(lia)) as A.
  replace (e+1+1) with (e+2) in A by lia. replace (e+1-1) with e in A by lia. lia.
Qed.
Lemma fle1 e : 0 <= e -> fib e <= fib (e+1).
Proof.
  intro E. destruct (Z.eq_dec e 0) as [->|N];[easy|].
  unfold fib. rewrite zb_SS by lia. pose proof (zb_nonneg (e-1)). lia.
Qed.
Lemma fle e h : 0 <= e <= h -> fib e <= fib h.
Proof.
  intros EH. assert (H : 0 <= h-e) by lia.
  replace h with (e+(h-e)) by lia. generalize (h-e) H. clear H.
  apply natlike_ind; [rewrite Z.add_0_r; apply Z.le_refl|]. intros x X IH.
  replace (e+Z.succ x) with (e+x+1) by lia. pose proof (fle1 (e+x) ltac:(lia)). lia.
Qed.
Lemma f3 e : 0 <= e -> fib (e+3) = 2*fib (e+1)+fib e.
Proof.
  intro E. replace (e+3) with (e+1+2) by lia. rewrite fstep by lia.
  replace (e+1+1) with (e+2) by lia. rewrite fstep by lia. lia.
Qed.
Lemma f4 e : 0 <= e -> fib (e+4) = 3*fib (e+1)+2*fib e.
Proof.
  intro E. replace (e+4) with (e+1+3) by lia. rewrite f3 by lia.
  replace (e+1+1) with (e+2) by lia. rewrite fstep by lia. lia.
Qed.
Lemma f6 e : 0 <= e -> fib (e+6) = 8*fib (e+1)+5*fib e.
Proof.
  intro E. replace (e+6) with (e+2+4) by lia. rewrite f4 by lia.
  replace (e+2+1) with (e+3) by lia. rewrite f3,fstep by lia. lia.
Qed.
Lemma ratio e : 8 <= e -> 8*fib e <= 5*fib (e+1) /\ 21*fib (e+1) <= 34*fib e.
Proof.
  intro E. set (x:=e-8). assert (X:0<=x) by (unfold x;lia).
  assert (A : fib e = 21*fib (x+1)+13*fib x).
  { replace e with (x+2+6) by (unfold x;lia). rewrite f6 by lia.
    replace (x+2+1) with (x+3) by lia. rewrite f3,fstep by lia. lia. }
  assert (D : fib (e+1) = 34*fib (x+1)+21*fib x).
  { replace (e+1) with (x+3+6) by (unfold x;lia). rewrite f6 by lia.
    replace (x+3+1) with (x+4) by lia. rewrite f4,f3 by lia. lia. }
  pose proof (fpos x). pose proof (fpos (x+1)). lia.
Qed.
Lemma limits e : 8 <= e ->
  fib (e+3) <= 5*fib e /\ 7*fib (e+4) <= 48*fib e /\ fib (e+6) <= 18*fib e.
Proof.
  intro H. rewrite f3,f4,f6 by lia. pose proof (ratio e H). pose proof (fpos e). lia.
Qed.

(* Integer form of P/B <= 1024 (421/400)^n.  Only the proof uses
   the exponent n. The test does not evaluate either power. *)
Definition cap n P B :=
  0 <= n /\ 0 <= P /\ 0 < B /\ P * 400^n <= 1024*B*421^n.

Lemma cap_small n P B : 0 <= n -> 0 <= P -> 0 < B -> P <= 1024*B -> cap n P B.
Proof.
  intros H P0 B0 L. unfold cap. repeat split; try lia.
  apply Z.mul_le_mono_nonneg; first [apply Z.pow_le_mono_l;lia|apply Z.pow_nonneg;lia|lia].
Qed.
Lemma cap_pos n P B Q D a b k :
  cap n P B -> 0 <= Q -> 0 < D -> 0 < a -> 0 < b -> 0 <= k ->
  Q <= a*P -> b*B <= D -> a*400^k <= b*421^k -> cap (n+k) Q D.
Proof.
  intros (N&P0&B0&H) Q0 D0 A C K V W F.
  unfold cap. repeat split; try lia. rewrite !Z.pow_add_r by lia.
  assert (V1 : Q*(400^n*400^k) <= a*P*(400^n*400^k)).
  { apply Z.mul_le_mono_nonneg_r; [apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia|assumption]. }
  eapply Z.le_trans; [exact V1|].
  replace (a*P*(400^n*400^k)) with (P*400^n*(a*400^k)) by ring.
  eapply Z.le_trans with (m:=1024*B*421^n*(b*421^k)).
  - apply Z.mul_le_mono_nonneg; try assumption; (apply Z.mul_nonneg_nonneg; [lia|apply Z.pow_nonneg;lia]).
  - replace (1024*B*421^n*(b*421^k)) with (1024*(b*B)*(421^n*421^k)) by ring.
    apply Z.mul_le_mono_nonneg_r; [apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia|lia].
Qed.
Lemma single n P B Q D :
  cap n P B -> 0 <= Q -> 2*B <= D -> Q <= 1024*D \/ Q <= 5*P -> cap (n+20) Q D.
Proof.
  intros H Q0 DB [S|S]; pose proof H as (N & _ & B0 & _).
  - apply cap_small;lia.
  - eapply (cap_pos n P B Q D 5 2 20); try assumption; try lia; vm_compute;discriminate.
Qed.
Lemma odd n P B Q :
  cap n P B -> 0 <= Q -> Q <= 1024*(8*B) \/ Q <= 18*P -> cap (n+16) Q (8*B).
Proof.
  intros H Q0 [S|S]; pose proof H as (N & _ & B0 & _).
  - apply cap_small;lia.
  - eapply (cap_pos n P B Q (8*B) 18 8 16); try assumption; try lia; vm_compute;discriminate.
Qed.
Lemma even n P B Q :
  cap n P B -> 0 <= Q -> Q <= 1024*(8*B) \/ 7*Q <= 48*P ->
  cap (Z.max 0 (n-3)) Q (8*B).
Proof.
  intros (N&P0&B0&H) Q0 [S|S]; [apply cap_small;lia|].
  destruct (Z_le_gt_dec n 3) as [L|L].
  - apply cap_small;try lia. assert (n=0 \/ n=1 \/ n=2 \/ n=3) by lia.
    destruct H0 as [->|[->|[->| ->]]]; cbn [Z.pow Z.pow_pos Pos.iter] in H; lia.
  - rewrite Z.max_r by lia.
    set (m:=n-3). assert (M:0<=m) by (unfold m;lia).
    replace n with (m+3) in H by (unfold m;lia).
    rewrite !Z.pow_add_r in H by lia.
    pose proof (Z.pow_nonneg 400 m ltac:(lia)).
    assert (7*Q*400^m <= 48*P*400^m) by (apply Z.mul_le_mono_nonneg_r;assumption).
    change (400^3) with 64000000 in H. change (421^3) with 74618461 in H.
    assert (0<=P*400^m) by (apply Z.mul_nonneg_nonneg;lia).
    unfold cap. repeat split;lia.
Qed.

(* A pending increment is charged only once, even if it changes a
   high pair's two parity decisions. *)
Definition weight (e u:Z) := if u =? 0 then fib e else 3*fib e.
Lemma weight_range e u : fib e <= weight e u <= 3*fib e.
Proof. pose proof (fpos e). unfold weight. destruct (u =? 0);lia. Qed.
Lemma high_even e u e' : 8 <= e -> 0 <= e' <= e+6 ->
  (u=0 -> e'<=e+4) -> 7*weight e' 0 <= 48*weight e u.
Proof.
  intros E D U. pose proof (limits e E) as (_&L&M).
  pose proof (fle e' (e+6) ltac:(lia)).
  pose proof (fpos e). unfold weight. rewrite Z.eqb_refl.
  destruct (Z.eqb_spec u 0);[pose proof (fle e' (e+4) ltac:(lia))|];lia.
Qed.
Lemma high_odd e u e' : 8 <= e -> 0 <= e' <= e+6 ->
  weight e' 0 <= 18*weight e u.
Proof.
  intros E D. pose proof (limits e E). pose proof (weight_range e u).
  pose proof (fle e' (e+6) ltac:(lia)). change (weight e' 0) with (fib e'). lia.
Qed.
Lemma small_pair e t e' u' B : 0 < B -> fib e <= 64*B ->
  fib t <= 6*fib e+20*B -> fib e' <= 6*fib t+20*(4*B) ->
  weight e' u' <= 1024*(8*B).
Proof. pose proof (weight_range e' u'). lia. Qed.

Lemma initial_cap e B : 0<=e -> 1<=B -> cap (20*e) (weight e 0) B.
Proof.
  intros E U. change (weight e 0) with (fib e). revert e E.
  apply natlike_ind; [apply cap_small; change (fib 0) with 2;lia|].
  intros e E IH. unfold Z.succ. replace (20*(e+1)) with (20*e+20) by lia.
  assert (K:fib (e+1)<=2*fib e).
  { destruct (Z.eq_dec e 0) as [->|N].
    - change (fib (0+1)) with 3. change (fib 0) with 2. lia.
    - pose proof (fle1 (e-1) ltac:(lia)). pose proof (fstep (e-1) ltac:(lia)).
      replace (e-1+1) with e in * by lia. replace (e-1+2) with (e+1) in * by lia. lia. }
  pose proof (fpos (e+1)). eapply (cap_pos _ _ _ _ _ 2 1 _ IH); try lia;vm_compute;discriminate.
Qed.

End Bounds.

Module BlocksM (M : Machine).
Import M.

(* price counts units consumed before the current comparison.  A credit
   relation records both a lower bound and the parity of a difference. *)
Module Cursor.
Import Bounds.

Definition reached_at e x ws :=
  exists J, posz J /\ reached tm (zcfg G e x (ws++J)).
Definition ok_fork e w :=
  let p:=zb e in let c:=zb (e+1) in let d:=zb (e+2) in
    (p+2<=w /\ w+2<=c) \/ (c+2<=w /\ w+1<=2*c) \/
    (2*c+3<=w /\ w+2<=c+d) \/ c+d+1<=w.
Definition guard e a w :=
  (a=zb e+1 -> ok_fork e w) /\ (a=zb (e+2) -> zb (e+2)<=w).
Definition merge e a := (a =? zb e) || (a+1 =? zb (e+2)).
Definition out e a w :=
  if merge e a then [w+(a+1)] else
  if a =? zb e+1 then [a;w+1] else [a+1;w].
Lemma fork_bridge e a w k : 2<=e -> Z.to_nat e=(k+2)%nat ->
  1<=a -> 2<=w -> guard e a w ->
  WordRunBase.guard k (Z.to_nat a) (Z.to_nat w).
Proof.
  unfold guard,ok_fork,WordRunBase.guard,WordRunBase.fork,zb.
  intros E K A W T.
  replace (Z.to_nat (e+1)) with (k+3)%nat in T by lia.
  replace (Z.to_nat (e+2)) with (k+4)%nat in T by lia. rewrite K in T. lia.
Qed.
Lemma out_bridge e a w k : 2<=e -> Z.to_nat e=(k+2)%nat ->
  1<=a -> 2<=w ->
  rev (nl (out e a w)) = WordRunBase.after k (Z.to_nat a) (Z.to_nat w).
Proof.
  intros E K A W. unfold out,merge,WordRunBase.after,zb.
  replace (Z.to_nat (e+2)) with (k+4)%nat by lia. rewrite K.
  destruct (Z.eqb_spec a (Z.of_nat (bf (k+2)))),
    (Nat.eqb_spec (Z.to_nat a) (bf (k+2))); try lia;
    destruct (Z.eqb_spec (a+1) (Z.of_nat (bf (k+4)))),
    (Nat.eqb_spec (Z.to_nat a+1) (bf (k+4)));try lia;
    cbn [orb];try solve [cbn [nl map rev app];f_equal;lia].
  destruct (Z.eqb_spec a (Z.of_nat (bf (k+2))+1)),
    (Nat.eqb_spec (Z.to_nat a) (bf (k+2)+1));try lia;
    cbn [nl map rev app];repeat f_equal;lia.
Qed.
Lemma fresh js : pos js -> posz (map Z.of_nat (rev js)) /\
  rev (nl (map Z.of_nat (rev js)))=js.
Proof.
  intro P. split.
  - pose proof (pos_rev js P) as X. clear P. induction X;constructor;auto;lia.
  - unfold nl. rewrite map_map. replace (map _ (rev js)) with (rev js);[apply rev_involutive|].
    clear P. induction (rev js) as [|h t I];[reflexivity|]. cbn [map]. rewrite Nat2Z.id,<- I. reflexivity.
Qed.
Lemma landing e a w ws :
  21000<=e -> 1<=a -> 2<=w -> posz ws -> guard e a w ->
  Cur tm G e true (a::w::ws) ->
  halts tm c0 \/ exists x, (x=2 \/ x=4) /\ reached_at e x (out e a w++ws).
Proof.
  intros E A V P T (J&Q&C). set (k:=Z.to_nat (e-2)).
  assert (K:Z.to_nat e=(k+2)%nat) by (unfold k;lia).
  set (ms:=rev (nl (ws++J))).
  assert (M:pos ms) by (apply pos_rev,pos_nl,posz_app;assumption).
  pose proof (fork_bridge e a w k ltac:(lia) K A V T) as F.
  pose proof (compare_all k ms (Z.to_nat w) (Z.to_nat a) M ltac:(lia) ltac:(lia) F) as H.
  assert (R:reached tm (G (k+2) 1 ((ms++[Z.to_nat w])++[Z.to_nat a]))).
  { rewrite <- K. exact C. }
  destruct H as [H|(js&x&Pj&X&D)].
  - left. eapply halts_evstep;[exact H|exact R].
  - right. exists (Z.of_nat x). split;[lia|].
    destruct (fresh js Pj) as (L&Y). exists (J++map Z.of_nat (rev js)). split;[apply posz_app;assumption|].
    eapply reached_step;[exact R|]. unfold zcfg,qc. rewrite K,Nat2Z.id.
    replace ((out e a w++ws)++J++map Z.of_nat (rev js)) with
      ((out e a w++(ws++J))++map Z.of_nat (rev js)) by (rewrite <- !app_assoc;reflexivity).
    rewrite nl_app, rev_app_distr,Y,nl_app,rev_app_distr. fold ms.
    rewrite (out_bridge e a w k ltac:(lia) K A V).
    exact D.
Qed.

Definition price e (f:bool) := if f then zpz (e-1)+1 else zpz e.
Definition credit x y := exists i, 0<=i /\ x=y+2*i.
Lemma even_cost x y : y<=x -> Z.odd x=Z.odd y -> credit x y.
Proof.
  intros L E. pose proof (Zmod_odd x). pose proof (Zmod_odd y). rewrite E in H.
  exists (x/2-y/2). lia.
Qed.
Lemma pstep e : 1<=e -> zpz e=zpz (e-1)+zb e+1.
Proof. intro E. pose proof (zpz_S (e-1) ltac:(lia)) as K. replace (e-1+1) with e in K by lia. exact K. Qed.
Lemma rise e x ws : 2<=e -> posz ws -> zb e+2<=x ->
  reached_at e x ws -> reached_at (e+1) (x-zb e-1) ws.
Proof.
  intros E P X (J&Q&C).
  pose proof (posz_app _ _ P Q) as W. pose proof (sumz_pos _ W). pose proof (zb_nonneg e).
  exists (J++[sumz (ws++J)+x-1]). split;[apply posz_app; [exact Q|repeat constructor;lia]|].
  rewrite app_assoc. eapply reached_step; [exact C|apply (Z_R tm G machine_rules); [lia|exact W|exact X]].
Qed.
Lemma down e x ws : 2<=e -> posz ws -> 2<=x<=zb e+1 ->
  reached_at e x ws -> exists y, zb e+1<=y<=zb e+2 /\ credit y x /\ reached_at e y ws.
Proof.
  intros E P X (J&Q&C).
  destruct (D_star tm G machine_rules e E (Z.to_nat (zb e+1-x)) x (ws++J)
    (posz_app _ _ P Q) ltac:(lia) ltac:(lia) ltac:(lia)) as (K&y&A&B&D&S).
  exists y. split;[exact B|]. split;[apply even_cost;[lia|exact D]|].
  exists (J++K). split; [apply posz_app;assumption|].
  rewrite app_assoc. eapply reached_step;eassumption.
Qed.
Lemma consume e a ws : 2<=e -> posz ws -> 1<=a ->
  Cur tm G e false (a::ws) -> reached_at (e+1) (a+2) ws.
Proof.
  intros E P A (J&Q&C). pose proof (posz_app _ _ P Q) as W.
  pose proof (Z_Z tm G machine_rules e a (ws++J) E W A) as L.
  cbv zeta in L.
  pose proof (sumz_pos _ W). pose proof (zb_nonneg e). pose proof (zb_nonneg (e+2)).
  exists (J++[sumz (ws++J)+a+zb (e+2);2*(sumz (ws++J)+a)+zb (e+2)+zb e+2]).
  split; [apply posz_app;[exact Q|repeat constructor;lia]|].
  rewrite app_assoc. eapply reached_step;[exact C|exact L].
Qed.
Lemma climb_any fuel e x ws : 8<=e -> 1<=x -> posz ws ->
  (Z.to_nat x <= fuel)%nat -> reached_at e x ws ->
  exists k f, e<=k /\ fib k<=2*(fib e+x) /\ credit (price k f) (zpz (e-1)+x) /\ Cur tm G k f ws.
Proof.
  revert e x. induction fuel as [|n I]; intros e x E X P L R; [lia|].
  pose proof (ratio e E). pose proof (fpos e). pose proof (zb_3 e ltac:(lia)).
  pose proof (pstep e ltac:(lia)).
  destruct (Z.eq_dec x 1) as [->|N].
  - exists e,true. repeat split; try lia; [exists 0;unfold price;lia|exact R].
  - destruct (Z_le_gt_dec (zb e+2) x) as [B|B].
    + destruct (I (e+1) (x-zb e-1) ltac:(lia) ltac:(lia) P ltac:(lia)
        (rise e x ws ltac:(lia) P B R)) as (k&f&K&U&(i&V&T)&C).
      exists k,f. split;[lia|]. split;[unfold fib in *;lia|]. split;[|exact C].
      exists i. replace (e+1-1) with e in T by lia. lia.
    + destruct (down e x ws ltac:(lia) P ltac:(lia) R) as (y&Y&(i&I0&I1)&T).
      destruct (Z.eq_dec y (zb e+1)) as [->|N'].
      * exists e,false. split;[lia|]. split;[lia|]. split;[exists i;unfold price;lia|exact T].
      * replace y with (zb e+2) in T by lia. apply rise in T;try lia;try exact P.
        replace (zb e+2-zb e-1) with 1 in T by lia.
        exists (e+1),true. split; [lia|]. split; [lia|]. split;[|exact T].
        exists i. unfold price. replace (e+1-1) with e by lia. lia.
Qed.
Lemma pop_any e a ws : 8<=e -> 1<=a -> posz ws -> Cur tm G e false (a::ws) ->
  exists k f, e+1<=k /\ fib k<=2*(fib (e+1)+a+2) /\
     credit (price k f) (price e false+a) /\ Cur tm G k f ws.
Proof.
  intros E A P C. pose proof (consume e a ws ltac:(lia) P A C) as R.
  destruct (climb_any (Z.to_nat (a+2)) (e+1) (a+2) ws ltac:(lia) ltac:(lia) P ltac:(lia) R)
    as (k&f&K&U&(i&V&T)&B).
  exists k,f. split;[lia|]. split;[lia|]. split;[|exact B].
  exists (i+1). replace (e+1-1) with e in T by lia. unfold price at 2. lia.
Qed.

Definition turn e := (e mod 3 =? 0).
Definition next e := e+Z.b2z (turn e).
Lemma turn_next e : e<=next e<=e+1 /\ turn (next e) = false.
Proof.
  unfold next,turn. destruct (Z.eqb_spec (e mod 3) 0); cbn [Z.b2z];split;[lia|apply Z.eqb_neq;lia|lia|apply Z.eqb_neq;lia].
Qed.
Lemma cost_next e : 8<=e -> credit (price (next e) (turn e)+1) (price e true).
Proof.
  intro E. unfold price,next,turn.
  pose proof (zb_odd e ltac:(lia)). pose proof (Zmod_odd (zb e)).
  pose proof (pstep e ltac:(lia)). pose proof (zb_nonneg e).
  destruct (Z.eqb_spec (e mod 3) 0);cbn [Z.b2z negb] in *;rewrite H in H0;
    cbn in H0;[replace (e+1-1) with e by lia|rewrite Z.add_0_r]; exists ((zb e+2)/2);lia.
Qed.
Lemma go_even e x ws : 8<=e -> posz ws -> (x=2 \/ x=4) ->
  reached_at e x ws -> Cur tm G (next e) (turn e) ws.
Proof.
  intros E P X C. pose proof (zb_3 e ltac:(lia)).
  destruct (down e x ws ltac:(lia) P ltac:(lia) C) as (y&Y&(i&I&J)&R).
  pose proof (zb_odd e ltac:(lia)) as A. pose proof (Zmod_odd (zb e)) as B.
  rewrite A in B. unfold next,turn.
  destruct (Z.eqb_spec (e mod 3) 0);cbn [negb Z.b2z] in *.
  - replace y with (zb e+2) in R by lia. apply rise in R;try lia;try exact P.
    replace (zb e+2-zb e-1) with 1 in R by lia. exact R.
  - replace y with (zb e+1) in R by lia. rewrite Z.add_0_r. exact R.
Qed.
Lemma compare_any e a w ws :
  21000<=e -> 1<=a -> 2<=w -> posz ws -> guard e a w ->
  Cur tm G e true (a::w::ws) ->
  halts tm c0 \/ Cur tm G (next e) (turn e) (out e a w++ws).
Proof.
  intros E A V P T C. destruct (landing _ _ _ _ E A V P T C) as [H|(x&X&R)];[now left|].
  right. eapply (go_even e x _ ltac:(lia));[|exact X|exact R].
  apply posz_app;[|exact P]. unfold out. destruct (merge e a), (a=?zb e+1);repeat constructor;lia.
Qed.

End Cursor.

(* A comparison at equality can leave an increment on the following word.
   The gaps between successive packets limit when this can happen again. *)
Module Guard.
Import Bounds Cursor.

Definition zoom B D := D=2*B \/ D=4*B \/ D=8*B.
Definition packet B D v :=
  100000<=B /\ zoom B D /\ 1000*(D-B)-B <= 1000*v <= 1000*(D-B)+B.
Lemma size B D v : packet B D v -> 100000<=B /\ 2*B<=D /\ 99000<=v /\ v<=8*B.
Proof. unfold packet,zoom. lia. Qed.
Record spacing v w : Prop := {
  wide : 11*v<=10*w;
  hole1 : 5*w<=7*v \/ 19*v<=10*w;
  hole2 : w<=3*v \/ 10*v<=3*w;
  hole3 : 10*w<=41*v \/ 5*v<=w
}.
Lemma adjacent B D J v w : packet B D v -> packet D J w -> spacing v w.
Proof. unfold packet,zoom. intros. constructor;lia. Qed.

Definition free e a := a<>zb e /\ a+1<>zb (e+2) /\ a<>zb e+1 /\ a<>zb (e+2).
Definition safe e f B v u :=
  0<=u /\ 20*u<=21*B /\ (1<u -> f=true -> turn e=false /\ free e (v+u)).
Definition near v := exists i, 21000<=i /\ v<=fib i<=v+5.

Lemma ratio3 e : 8<=e ->
  8*(zb e+2)<=5*(zb (e+1)+2) /\
  21*(zb (e+1)+2)<=34*(zb e+2) /\
  zb (e+2)=zb e+zb (e+1)+2 /\
  zb (e+1+2)=zb e+2*zb (e+1)+4.
Proof.
  intro E. pose proof (ratio e E). pose proof (fstep e ltac:(lia)).
  pose proof (f3 e ltac:(lia)). replace (e+1+2) with (e+3) by lia.
  unfold fib in *. lia.
Qed.
Lemma guard_small e a v w : 21000<=e -> 99000<=v -> v<=a<=v+2 ->
  spacing v w -> guard e a w.
Proof.
  intros E V A [L H1 H2 H3]. pose proof (ratio3 e ltac:(lia)).
  unfold guard,ok_fork. cbv zeta. split;lia.
Qed.
Lemma guard_free e a w : free e a -> guard e a w.
Proof. unfold free,guard. tauto. Qed.
Lemma free_out e a w : free e a -> out e a w=[a+1;w].
Proof.
  unfold free,out,merge. intros.
  destruct (Z.eqb_spec a (zb e)), (Z.eqb_spec (a+1) (zb (e+2))), (Z.eqb_spec a (zb e+1));
    try lia;reflexivity.
Qed.
Lemma merged_free e a v w : 21000<=e -> 99000<=v -> v<=a<=v+2 ->
  spacing v w -> (a=zb e \/ a+1=zb (e+2)) -> free (e+1) (w+(a+1)).
Proof.
  intros E V A [L H1 H2 H3] J. pose proof (ratio3 e ltac:(lia)).
  unfold free. lia.
Qed.
Lemma kept_free e a v : 21000<=e -> 99000<=v -> v<=a<=v+2 ->
  a=zb e+1 -> free (e+1) a.
Proof. intros. pose proof (ratio3 e ltac:(lia)). unfold free. lia. Qed.
Lemma safe_zero e f B v u : 100000<=B -> 0<=u<=1 -> safe e f B v u.
Proof. unfold safe. lia. Qed.
Lemma safe_merge e a B D v w : 21000<=e -> packet B D v -> v<=a<=v+2 ->
  spacing v w -> (a=zb e \/ a+1=zb (e+2)) ->
  safe (next e) (turn e) D w (a+1).
Proof.
  intros E V A L J. pose proof (size _ _ _ V) as T.
  pose proof (merged_free e a v w E ltac:(lia) A L J) as F.
  unfold safe. split;[lia|]. split;[unfold packet in V; lia|].
  intros _ K. pose proof (turn_next e). split; [tauto|].
  unfold next. rewrite K. exact F.
Qed.

Lemma transfer e a w ws : 21000<=e -> 1<=a -> 2<=w -> posz ws -> free e a ->
  Cur tm G e true (a::w::ws) -> halts tm c0 \/
  Cur tm G (next e) (turn e) ((a+1)::w::ws).
Proof.
  intros E A W P F C. pose proof (compare_any _ _ _ _ E A W P (guard_free e a w F) C) as L.
  rewrite (free_out _ _ _ F) in L. exact L.
Qed.

Definition jump e a v D w ws :=
  exists k f u, k=next e /\ credit (price k f+u) (price e true+a) /\
     safe k f D w u /\ near v /\ Cur tm G k f ((w+u)::ws).
Lemma hit e a B D v w ws : 21000<=e -> packet B D v -> v<=a<=v+2 ->
  2<=w -> spacing v w -> posz ws -> Cur tm G e true (a::w::ws) ->
  halts tm c0 \/ jump e a v D w ws \/
  (a=zb e+1 /\ near v /\ Cur tm G (next e) (turn e) (a::(w+1)::ws)) \/
  Cur tm G (next e) (turn e) ((a+1)::w::ws).
Proof.
  intros E V A W L P C. pose proof (size _ _ _ V) as T.
  destruct (compare_any e a w ws E ltac:(lia) W P (guard_small e a v w E ltac:(lia) A L) C) as [H|H].
  { left;exact H. } right. unfold out in H.
  destruct (merge e a) eqn:M.
  - left. unfold merge in M. apply orb_true_iff in M. rewrite !Z.eqb_eq in M.
    exists (next e),(turn e),(a+1). pose proof (turn_next e).
    split;[lia|]. split.
    + destruct (cost_next e ltac:(lia)) as (i&I&J). exists i. lia.
    + split; [apply (safe_merge _ _ _ _ _ _ E V A L M)|]. split;[|exact H].
      unfold near,fib. destruct M; [exists e|exists (e+2)];lia.
  - right. destruct (Z.eqb_spec a (zb e+1)) as [X|X].
    + left. split;[exact X|]. split;[exists e;unfold fib;lia|exact H].
    + right. exact H.
Qed.
Definition settled e f a v D w ws :=
  (f=true /\ jump e a v D w ws) \/
  exists h b t, e<=h<=e+1 /\ a<=b<=a+2 /\ 0<=t<=1 /\
    credit (price h false+b+t) (price e f+a) /\ (t<>0 -> near v) /\
    Cur tm G h false (b::(w+t)::ws).
Lemma finish e a v D w ws h b t : e<=h<=e+1 -> a<=b<=a+2 -> 0<=t<=1 ->
    credit (price h false+b+t) (price e true+a) -> (t<>0 -> near v) ->
    Cur tm G h false (b::(w+t)::ws) -> settled e true a v D w ws.
Proof. intros. right. exists h,b,t. tauto. Qed.
Lemma settle e f u B D v w ws :
  21000<=e -> packet B D v -> 2<=w -> spacing v w -> posz ws ->
  safe e f B v u -> Cur tm G e f ((v+u)::w::ws) ->
  halts tm c0 \/ settled e f (v+u) v D w ws.
Proof.
  intros E V W L P (U&U'&K) C. set (a:=v+u) in *.
  pose proof (size _ _ _ V) as T.
  destruct f.
  2: { right. right. exists e,a,0. rewrite Z.add_0_r. split;[lia|]. split;[lia|].
       split;[lia|]. split;[exists 0;lia|]. rewrite Z.add_0_r. split;[lia|exact C]. }
  pose proof (turn_next e) as (N&N').
  assert (NN:next (next e)=next e) by (unfold next at 1;rewrite N';apply Z.add_0_r).
  destruct (cost_next e ltac:(lia)) as (i&I&J).
  destruct (Z_le_gt_dec u 1) as [S|S].
  2:{ destruct (K ltac:(lia) eq_refl) as [F A].
      destruct (transfer e a w ws E ltac:(unfold a;lia) W P A C) as [H|H];[left;exact H|].
      rewrite F in J,H. right. apply (finish _ _ _ _ _ _ (next e) (a+1) 0);
        try lia;[exists i;lia|rewrite Z.add_0_r;exact H]. }
  assert (B0:v<=a<=v+1) by (unfold a;lia).
  destruct (hit e a B D v w ws E V ltac:(lia) W L P C) as [H|[H|[(F&R&H)|H]]].
  - left. exact H.
  - right. left. tauto.
  - destruct (turn e) eqn:Y.
    + assert (A:free (next e) a).
      { unfold next. rewrite Y. apply (kept_free e a v);lia. }
      destruct (transfer (next e) a (w+1) ws ltac:(lia) ltac:(lia) ltac:(lia) P A H)
        as [H'|H'];[left;exact H'|].
      destruct (cost_next (next e) ltac:(lia)) as (j&J0&J1).
      rewrite N' in J1,H'. rewrite NN in J1,H'.
      right. apply (finish _ _ _ _ _ _ (next e) (a+1) 1);
        try lia;[exists (i+j);lia|tauto|exact H'].
    + right. apply (finish _ _ _ _ _ _ (next e) a 1);
        try lia;[exists i;lia|tauto|exact H].
  - destruct (turn e) eqn:Y.
    + destruct (hit (next e) (a+1) B D v w ws ltac:(lia) V ltac:(lia) W L P H)
        as [H'|[H'|[(F&R&H')|H']]];[left;exact H'| | |].
      * right. left. split;[reflexivity|].
        destruct H' as (k&f&u'&A&(j&J0&J1)&M&R&C').
        exists k,f,u'. split.
        -- rewrite NN in A. exact A.
        -- split;[exists (i+j);lia|tauto].
      * destruct (cost_next (next e) ltac:(lia)) as (j&J0&J1).
        rewrite N' in J1,H'. rewrite NN in J1,H'.
        right. apply (finish _ _ _ _ _ _ (next e) (a+1) 1);
          try lia;[exists (i+j);lia|tauto|exact H'].
      * destruct (cost_next (next e) ltac:(lia)) as (j&J0&J1).
        rewrite N' in J1,H'. rewrite NN in J1,H'.
        right. apply (finish _ _ _ _ _ _ (next e) (a+1+1) 0);
          try lia;[exists (i+j);lia|rewrite Z.add_0_r;exact H'].
    + right. apply (finish _ _ _ _ _ _ (next e) (a+1) 0);
        try lia;[exists i;lia|rewrite Z.add_0_r;exact H].
Qed.
End Guard.

Module Travel.
Import Bounds Cursor Guard.

Record pointer := Ptr { layer : Z; flag : bool; inc : Z }.
Definition mass s := price (layer s) (flag s)+inc s.
Definition wt s := weight (layer s) (inc s).
Definition live s B v ws :=
  21000<=layer s /\ safe (layer s) (flag s) B v (inc s) /\
    Cur tm G (layer s) (flag s) ((v+inc s)::ws).
Definition hop s := Z.b2z (dlt (layer s) (flag s)).
Definition short s t :=
  inc t=0 /\ layer t=layer s+hop s+1+Z.b2z (flag t).
Record link s B v t : Prop := {
  adv : layer s<=layer t;
  plus : credit (mass t) (mass s+v);
  height : fib (layer t)<=6*fib (layer s)+20*B;
  cleared : inc t<>0 -> near v;
  fast : 16*B<=fib (layer s) -> short s t
}.
Lemma hop_bounds s : 0<=hop s<=1.
Proof. unfold hop. destruct (dlt _ _);cbn;lia. Qed.
Lemma short_le s t : short s t -> layer s+1<=layer t<=layer s+3.
Proof. pose proof (hop_bounds s). unfold short; destruct (flag t);cbn [Z.b2z];lia. Qed.
Lemma high_compare s B v ws : 21000<=layer s -> 100000<=B -> 99000<=v<=8*B ->
  safe (layer s) (flag s) B v (inc s) -> posz ws ->
  16*B<=fib (layer s) -> Cur tm G (layer s) (flag s) ((v+inc s)::ws) ->
  let e:=layer s+hop s in let a:=v+inc s+Z.b2z (flag s)+hop s in
  credit (price e false+a) (mass s+v) /\ Cur tm G e false (a::ws).
Proof.
  destruct s as [e f u]. cbn [layer flag inc]. unfold hop,dlt,mass. cbn [layer flag inc].
  intros E D V (U&U'&_) P L C. unfold fib in L.
  destruct f; cbn [andb Z.b2z].
  2:{ rewrite !Z.add_0_r. split; [exists 0;lia|exact C]. }
  destruct (compare_step tm G machine_rules e (v+u) ws E P ltac:(lia)
    ltac:(unfold xpre;left;lia) C) as (T&F).
  destruct (cost_next e ltac:(lia)) as (i&I&J).
  unfold next,turn in J.
  destruct (Z.eqb_spec (e mod 3) 0) as [Z|Z];cbn [Z.b2z] in *.
  - pose proof (ratio3 e ltac:(lia)).
    destruct (compare_step tm G machine_rules (e+1) (v+u+1) ws ltac:(lia) P ltac:(lia)
      ltac:(unfold xpre;left;lia) (F Z)) as (K&_).
    destruct (cost_next (e+1) ltac:(lia)) as (j&J0&J1).
    unfold next,turn in J1. destruct (Z.eqb_spec ((e+1) mod 3) 0);[lia|].
    cbn [Z.b2z] in J1. rewrite Z.add_0_r in J1. split; [exists (i+j);lia|apply K;lia].
  - split; [exists i;lia|]. rewrite !Z.add_0_r. apply T,Z.
Qed.
Lemma high_move s B D v w ws :
  packet B D v -> 2<=w -> posz ws -> live s B v (w::ws) -> 16*B<=fib (layer s) ->
  exists t, live t D w ws /\ link s B v t.
Proof.
  intros V W P (E&A&C) L. pose proof (size _ _ _ V) as (B'&D'&M).
  pose proof (posz_cons w ws ltac:(lia) P) as P'.
  destruct (high_compare s B v (w::ws) E B' M A P' L C) as [(i&I&J) R].
  set (e:=layer s+hop s) in *. set (a:=v+inc s+Z.b2z (flag s)+hop s) in *.
  pose proof (hop_bounds s). pose proof A as (U&U'&_).
  assert (K:layer s<=e<=layer s+1) by (unfold e;lia).
  assert (X:1<=a<=10*B) by (unfold a;destruct (flag s);cbn [Z.b2z];lia).
  pose proof (fle (layer s) (e+1) ltac:(lia)) as Q.
  pose proof (zpz_S e ltac:(lia)) as F.
  pose proof (pop_step tm G machine_rules e a (w::ws) 1 ltac:(lia) P' ltac:(lia) ltac:(lia)
    ltac:(change (Z.of_nat 1) with 1;unfold fib in Q,L;lia)
    ltac:(change (Z.of_nat 1) with 1;replace (e+1-1) with e by lia;lia) R) as T.
  cbv zeta in T. change (Z.of_nat 1) with 1 in T.
  set (m:=Z.odd (a+zpz (e+1)-zpz e)) in T. set (t:=Ptr (e+1+Z.b2z m) m 0).
  assert (S:short s t) by (unfold short,t,e;cbn;tauto).
  pose proof (short_le s t S) as G1.
  exists t. split.
  - split;[lia|]. split;[apply safe_zero;unfold t;cbn [inc];lia|].
    unfold t. cbn [inc layer flag]. rewrite Z.add_0_r. exact T.
  - constructor;[lia| | |unfold t;cbn [inc];lia|tauto].
    + assert (P0: price (e+1+Z.b2z m) m=zpz (e+1)+Z.b2z m).
      { unfold price. destruct m;cbn [Z.b2z];[replace (e+1+1-1) with (e+1) by lia|rewrite !Z.add_0_r];reflexivity. }
      assert (P1: credit (zpz (e+1)+Z.b2z m) (price e false+a)).
      { unfold price. pose proof (Zmod_odd (a+zpz (e+1)-zpz e)) as Y. fold m in Y.
        unfold fib in Q,L. exists ((zpz (e+1)+Z.b2z m-(zpz e+a))/2).
        destruct m;cbn [Z.b2z] in *;lia. }
      destruct P1 as (j&J0&J1). exists (i+j).
      change (0<=i+j /\ price (e+1+Z.b2z m) m+0=mass s+v+2*(i+j)). lia.
    + pose proof (limits (layer s) ltac:(lia)). pose proof (fle (layer t) (layer s+3) ltac:(lia)). lia.
Qed.

Lemma move s B D v w ws :
  packet B D v -> 2<=w -> spacing v w -> posz ws -> live s B v (w::ws) ->
  halts tm c0 \/ exists t, live t D w ws /\ link s B v t.
Proof.
  intros V W L P C.
  destruct (Z_le_gt_dec (16*B) (fib (layer s))) as [K|K].
  { right. apply (high_move s B D v w ws);assumption. }
  destruct s as [e f u]. cbn [layer] in K. destruct C as (E&U&R). cbn [inc layer flag] in *.
  pose proof (size _ _ _ V) as (B'&D'&M). pose proof U as (U0&U1&_).
  destruct (settle e f u B D v w ws E V W L P U R) as [H|[[-> [k [g [t [J [(i&I&T) [A [N C]]]]]]]]|
     (h&b&t&H&Y&Z&(i&I&T)&F&C)]].
  - left. exact H.
  - right. pose proof (turn_next e) as (X&_). exists (Ptr k g t).
    split;[split;[cbn;lia|split;assumption]|].
    constructor;unfold mass;cbn [inc layer flag];try lia.
    + exists i. lia.
    + pose proof (fle k (e+1) ltac:(lia)). pose proof (ratio e ltac:(lia)).
      pose proof (fpos e). lia.
    + tauto.
  - assert (Pw:posz ((w+t)::ws)) by (apply posz_cons;[lia|exact P]).
    destruct (pop_any h b ((w+t)::ws) ltac:(lia) ltac:(lia) Pw C) as (k&g&J&A&(j&J0&J1)&R').
    right. exists (Ptr k g t).
    split;[split;[cbn;lia|split;[apply safe_zero;cbn [inc];lia|exact R']]|].
    constructor;unfold mass;cbn [inc layer flag];try lia.
    + exists (i+j). lia.
    + pose proof (fle (h+1) (e+2) ltac:(lia)). pose proof (ratio e ltac:(lia)).
      pose proof (fstep e ltac:(lia)). pose proof (fpos e). lia.
    + exact F.
Qed.

Lemma price_mod e f : 8<=e ->
  price e f mod 2=(e/3+Z.b2z f+Z.b2z (dlt e f)) mod 2.
Proof.
  intro E. unfold price,dlt. destruct f;cbn [andb Z.b2z].
  - pose proof (Zmod_odd (zpz (e-1))) as F.
    rewrite zpz_odd in F by lia. rewrite <- Zmod_odd in F.
    destruct (Z.eqb_spec (e mod 3) 0);cbn [Z.b2z];lia.
  - rewrite (Zmod_odd (zpz e)),zpz_odd by lia. rewrite <- Zmod_odd. lia.
Qed.
Lemma short_chi s t v :
  8<=layer s -> short s t -> inc s=0 -> credit (mass t) (mass s+v) ->
  Z.odd v=false ->
  (layer s/3 + Z.b2z (flag s) + hop s) mod 2 =
  (layer t/3 + Z.b2z (flag t) + hop t) mod 2.
Proof.
  intros E K U (i&I&J) R.
  pose proof (short_le s t K).
  destruct K as (D&_). unfold mass in J.
  unfold hop. rewrite <- !price_mod by lia.
  pose proof (Zmod_odd v). rewrite R in H0. lia.
Qed.
Lemma two_short s t r v w B :
  8<=layer s -> link s B v t -> link t (4*B) w r ->
  64*B<=fib (layer s) -> Z.odd v=false -> Z.odd w=false ->
  inc s=0 -> layer r<=layer s+4.
Proof.
  intros E A B' L V W U.
  assert (K:short s t).
  { apply (fast _ _ _ _ A). pose proof (fpos (layer s)). lia. }
  pose proof (short_le s t K) as M. pose proof (fle (layer s) (layer t) ltac:(lia)) as H.
  pose proof (fast _ _ _ _ B' ltac:(lia)) as J.
  pose proof (short_chi _ _ _ E K U (plus _ _ _ _ A) V) as C.
  pose proof (short_chi t r w ltac:(lia) J (proj1 K) (plus _ _ _ _ B') W) as D.
  destruct K as (_&K). destruct J as (_&J).
  unfold hop,dlt in C,D,K,J.
  destruct (flag s),(flag t),(flag r);cbn [andb Z.b2z] in *;
    repeat match goal with H:context[?e mod 3 =? 0] |- _ =>
      destruct (Z.eqb_spec (e mod 3) 0);cbn [Z.b2z] in *;try lia end;lia.
Qed.

Lemma one_cap s t v B D n : 8<=layer s -> packet B D v ->
  cap n (wt s) B -> link s B v t -> cap (n+20) (wt t) D.
Proof.
  intros E V H L. pose proof (size _ _ _ V).
  pose proof (weight_range (layer t) (inc t)) as A. pose proof (fpos (layer t)).
  unfold wt. eapply (single _ _ _ _ _ H);try lia.
  destruct (Z_le_gt_dec (16*B) (fib (layer s))) as [K|K].
  - right. pose proof (fast _ _ _ _ L K) as S.
    pose proof (short_le _ _ S). pose proof (fle (layer t) (layer s+3) ltac:(lia)).
    pose proof (limits _ E). pose proof (weight_range (layer s) (inc s)).
    rewrite (proj1 S). change (weight (layer t) 0) with (fib (layer t)). unfold wt. lia.
  - left. pose proof (height _ _ _ _ L). lia.
Qed.
Definition pair_cost (r:bool) n := if r then n+16 else Z.max 0 (n-3).
Lemma pair_cap s t z v w B n r :
  8<=layer s -> 0<B -> Z.odd v=r -> Z.odd w=r ->
  cap n (wt s) B -> link s B v t -> link t (4*B) w z ->
  cap (pair_cost r n) (wt z) (8*B).
Proof.
  intros E P V W C L M.
  assert (N:0<=wt z) by (unfold wt;pose proof (weight_range (layer z) (inc z));pose proof (fpos (layer z));lia).
  destruct (Z_le_gt_dec (64*B) (fib (layer s))) as [K|K].
  - pose proof (fast _ _ _ _ L ltac:(lia)) as S.
    pose proof (short_le _ _ S) as A. pose proof (fle (layer s) (layer t) ltac:(lia)).
    pose proof (fast _ _ _ _ M ltac:(lia)) as T. pose proof (short_le _ _ T) as F.
    unfold wt. rewrite (proj1 T). destruct r.
    + apply (odd _ _ _ _ C);[unfold wt in N;rewrite (proj1 T) in N;exact N|right].
      apply high_odd;lia.
    + apply (even _ _ _ _ C);[unfold wt in N;rewrite (proj1 T) in N;exact N|right].
      apply high_even; [lia|lia|exact (two_short s t z v w B E L M K V W)].
  - assert (U:wt z<=1024*(8*B)) by (apply (small_pair (layer s) (layer t));[lia|lia|exact (height _ _ _ _ L)|exact (height _ _ _ _ M)]).
    destruct r;[apply (odd _ _ _ _ C)|apply (even _ _ _ _ C)];auto.
Qed.

End Travel.

(* Each flow proves a statement for any well-formed continuation. It
   either halts early or preserves the bound and accounts for the prefix. *)
Module Blocks.
Import Bounds Cursor Guard Travel.

Definition nice B xs := exists v vs D, xs=v::vs /\ packet B D v /\ posz vs.
Definition at_head s B xs :=
  match xs with [] => False | v::vs => live s B v vs end.
Definition flow B n xs D m := forall ys, nice D ys ->
  nice B (xs++ys) /\ forall s, at_head s B (xs++ys) -> cap n (wt s) B ->
    halts tm c0 \/ exists t, at_head t D ys /\ cap m (wt t) D /\
      credit (mass t) (mass s + sumz xs).
Lemma empty B n : flow B n [] B n.
Proof.
  intros ys N. split;[exact N|]. intros s C H. right. exists s.
  split;[exact C|]. split;[exact H|]. exists 0. change (sumz []) with 0. lia.
Qed.
Lemma chain B n xs D m zs F p :
  flow B n xs D m -> flow D m zs F p -> flow B n (xs++zs) F p.
Proof.
  intros X Z ys N. rewrite <- app_assoc. destruct (Z _ N) as [A K].
  destruct (X _ A) as [Y L]. split;[exact Y|]. intros s C H.
  destruct (L _ C H) as [Q|(t&T&U&(i&I&R))];[left;exact Q|].
  destruct (K _ T U) as [Q|(u&V&W&(j&J&S))];[left;exact Q|].
  right. exists u. split;[exact V|]. split;[exact W|].
  exists (i+j). rewrite sumz_app. lia.
Qed.
Lemma atom B D v n : packet B D v -> flow B n [v] D (n+20).
Proof.
  intros V ys (w&ws&J&->&W&P). pose proof (size _ _ _ W) as Q.
  split.
  - exists v,(w::ws),D. split;[reflexivity|]. split;[exact V|]. apply posz_cons; [lia|exact P].
  - intros s C H. cbn [app at_head] in C. pose proof C as (E&_).
    destruct (move s B D v w ws V ltac:(lia) (adjacent _ _ _ _ _ V W) P C) as [L|(t&T&A)].
    + left;exact L.
    + right. exists t. split;[exact T|]. split;[eapply one_cap;eauto;lia|].
      change (sumz [v]) with (v+0). rewrite Z.add_0_r. exact (plus _ _ _ _ A).
Qed.
Definition pair B r v w := packet B (4*B) v /\ packet (4*B) (8*B) w /\ Z.odd v=r /\ Z.odd w=r.
Lemma pair_flow B r v w n : pair B r v w -> flow B n [v;w] (8*B) (pair_cost r n).
Proof.
  intros (V&W&F&G1) ys (z&ws&J&->&Z&P).
  pose proof (size _ _ _ W) as Q. pose proof (size _ _ _ Z) as Q'.
  assert (P':posz (z::ws)) by (apply posz_cons;[lia|exact P]).
  split.
  - exists v,(w::z::ws),(4*B). split;[reflexivity|]. split;[exact V|]. apply posz_cons;[lia|exact P'].
  - intros s C H. cbn [app at_head] in C. pose proof C as (E&_).
    destruct (move s B (4*B) v w (z::ws) V ltac:(lia) (adjacent _ _ _ _ _ V W) P' C)
      as [L|(t&T&A)];[left;exact L|].
    destruct (move t (4*B) (8*B) w z ws W ltac:(lia) (adjacent _ _ _ _ _ W Z) P T)
      as [L|(u&U&M)];[left;exact L|].
    right. exists u. split;[exact U|]. split.
    + exact (pair_cap s t u v w B n r ltac:(lia) ltac:(lia) F G1 H A M).
    + destruct (plus _ _ _ _ A) as (i&I&I'). destruct (plus _ _ _ _ M) as (j&K&K').
      exists (i+j). change (sumz [v;w]) with (v+(w+0)). lia.
Qed.
Definition cost r n i := if r : bool then i+16*n else Z.max 0 (i-3*n).

End Blocks.

End BlocksM.
