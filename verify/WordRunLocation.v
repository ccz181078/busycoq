(** Locating the read head relative to two successive Fibonacci numbers,
    and the check of the two integer witnesses that does it. *)
From BusyCoq Require Import Individual62 WordRunPacked WordRunBlocks WordRunWindow
  WordRunFold WordRunSeries WordRunNum WordRunDigits.
From Coq Require Import ZArith QArith Qpower Psatz Bool List.
Import Series Ratio WordRunBlocks.Bounds WordRunDigits.Digits.
Local Close Scope sym_scope.

(* [h] is where both Fibonacci numbers are computed by addition, [r] a
   shift for which w^m / 2^(E+r) is close to one, its logarithm being
   in [lo,hi] / 10^7.  [start0,start1] bound F(h) 10^9 2^r / s, and
   [first], [second] the two Fibonacci numbers at the head, relative to
   s 2^E / 10^9.  [res] is the class of the head modulo 6. *)
Module Type Place (D : Data).
  Parameter h r lo hi res start0 start1 first0 first1 second0 second1 : Z.
  Parameter signs : (0<=h /\ 0<=r /\ 0<=lo /\ 0<=hi<10000000 /\ 0<start0 /\ 0<start1)%Z.
  Parameter lower : (first0*10000000<=start0*(10000000-hi) /\
    second0*100000000000000<=start0*(10000000-hi)*16180339)%Z.
  Parameter upper : (start1*10000000<=first1*(10000000+lo) /\
    start1*16180340<=second1*(10000000+lo))%Z.
  Parameter fits : (99999*Tail.p D.anchor<=first0*100000 /\
    first1*100000+1<=100001*Tail.p D.anchor /\
    99999*Tail.c D.anchor<=second0*100000 /\
    second1*100000+1<=100001*Tail.c D.anchor)%Z.
  Parameter class : (Tail.idx D.anchor mod 6 = res)%Z.
End Place.

Module LocationM (M : Machine) (D : Data) (L : Place D).
Module F := FoldM M D.
Import M D L.
Local Notation I := inject_Z.
Local Open Scope Z_scope.
Fixpoint pair_at n :=
  match n with
  | O => (2,3)
  | S m => let '(p,q):=pair_at m in (q,p+q)
  end.
Lemma pair_spec n : pair_at n=(fib (Z.of_nat n),fib (Z.of_nat n+1)).
Proof.
  induction n as [|n H];[reflexivity|].
  cbn [pair_at]. rewrite H,Nat2Z.inj_succ. unfold Z.succ. f_equal.
  replace (Z.of_nat n+1+1) with (Z.of_nat n+2) by lia. rewrite fstep by lia. lia.
Qed.

Definition init s C p q :=
  start0*s<=C*p<=start1*s /\
  16180340*start0*s<=10000000*C*q<=16180339*start1*s.
Definition zone s E e :=
  first0*(s*2^E)<=1000000000*fib e<=first1*(s*2^E) /\
  second0*(s*2^E)<=1000000000*fib (e+1)<=second1*(s*2^E).

Local Open Scope Q_scope.
Lemma transition b w a x y : model b w -> 0<=a ->
  side b a x -> side b (a*(w-1)) y ->
  side b (a*w) (x+y) /\ side b (a*w*(w-1)) (x+2*y).
Proof.
  intros (_&_&W) A X Y. destruct b;unfold side in *;
    pose proof (Qmult_le_compat_r _ _ _ W A);split;nra.
Qed.
Lemma propagate b w a c k m : model b w -> 0<=a -> (0<=k)%Z ->
  side b a (c*I (fib k)) -> side b (a*(w-1)) (c*I (fib (k+1))) ->
  (0<=m)%Z ->
  side b (a*w^m) (c*I (fib (k+2*m))) /\
  side b (a*w^m*(w-1)) (c*I (fib (k+2*m+1))).
Proof.
  intros W A K X Y M0. pattern m. apply natlike_ind; [| |exact M0].
  - replace (k+2*0)%Z with k by lia. change (w^0) with 1.
    destruct b;unfold side in *;split;nra.
  - intros j J [U V].
    pose proof (Qpower_0_le w j ltac:(destruct W as [W0 _];lra)).
    destruct (transition b w (a*w^j) _ _ W ltac:(nra) U V) as [L0 R].
    replace (k+2*Z.succ j+1)%Z with (k+2*j+3)%Z by lia.
    replace (k+2*Z.succ j)%Z with (k+2*j+2)%Z by lia.
    rewrite f3,fstep by lia. rewrite !inject_Z_plus,inject_Z_mult.
    destruct b;unfold side in *;rewrite pow_succ by lia;change (I 2) with 2;split;nra.
Qed.

Definition start (b:bool) := if b then start0 else start1.
Definition first (b:bool) := if b then first0 else first1.
Definition second (b:bool) := if b then second0 else second1.

Lemma begin_at s c b w : (0<=s)%Z -> init s c (fib h) (fib (h+1)) -> model b w ->
  side b (I (start b)*I s) (I c*I (fib h)) /\
  side b (I (start b)*I s*(w-1)) (I c*I (fib (h+1))).
Proof.
  intros S H (_&A&_). pose proof (iz_pos _ S). pose proof signs as G.
  assert (0<=I start0 /\ 0<=I start1) by (split;apply iz_pos;lia).
  unfold init in H. rewrite !Zle_Qle,!inject_Z_mult in H.
  change (I 16180340) with 16180340 in H. change (I 16180339) with 16180339 in H.
  change (I 10000000) with 10000000 in H.
  destruct A as [A1 A2].
  assert (P0:0<=I start0*I s /\ 0<=I start1*I s) by (split;apply Qmult_le_0_compat;tauto).
  assert (V0:I start0*I s*(10000000*(w-1))<=I start0*I s*16180340).
  { rewrite (Qmult_comm _ (10000000*(w-1))),(Qmult_comm _ 16180340).
    apply Qmult_le_compat_r;[exact A2|tauto]. }
  assert (V1:I start1*I s*16180339<=I start1*I s*(10000000*(w-1))).
  { rewrite (Qmult_comm _ (10000000*(w-1))),(Qmult_comm _ 16180339).
    apply Qmult_le_compat_r;[exact A1|tauto]. }
  destruct H as [M1 M2].
  destruct b;unfold start,side;split;lra.
Qed.

(* u stands for w^m and t for 2^k *)
Lemma end_at b w u t s x y : model b w -> 0<=s -> 0<=t -> 0<=u ->
  I (10000000-hi)*t<=10000000*u /\ I (10000000+lo)*u<=10000000*t ->
  side b (I (start b)*s*u) x -> side b (I (start b)*s*u*(w-1)) y ->
  side b (I (first b)*(s*t)) x /\ side b (I (second b)*(s*t)) y.
Proof.
  intros (_&R&_) S T U [K1 K2] A B. pose proof signs as G. pose proof lower as P.
  pose proof upper as Q.
  assert (ST:0<=s*t) by nra. assert (SU:0<=s*u) by nra.
  assert (W:16180339*(s*u)<=10000000*(s*u*(w-1))<=16180340*(s*u)) by (split;nra).
  destruct P as [P1 P2]. destruct Q as [Q1 Q2].
  rewrite Zle_Qle,!inject_Z_mult in P1,P2,Q1,Q2.
  assert (Hlo:0<=I (10000000-hi)) by (apply iz_pos;lia).
  assert (Hhi:0<I (10000000+lo)) by (apply (iz_lt 0);lia).
  assert (S0:0<=I start0 /\ 0<=I start1) by (split;apply iz_pos;lia).
  destruct S0 as [S0 S1].
  change (I 10000000) with 10000000 in P1,P2,Q1,Q2.
  change (I 100000000000000) with 100000000000000 in P2.
  change (I 16180339) with 16180339 in P2. change (I 16180340) with 16180340 in Q2.
  destruct b;unfold start,first,second,side in *.
  - assert (X:I first0*(s*t)*10000000<=I start0*(s*u)*10000000).
    { assert (I first0*10000000*(s*t)<=I start0*I (10000000-hi)*(s*t))
        by (apply Qmult_le_compat_r;assumption).
      assert (I start0*s*(I (10000000-hi)*t)<=I start0*s*(10000000*u))
        by (rewrite (Qmult_comm _ (I (10000000-hi)*t)),(Qmult_comm _ (10000000*u));
            apply Qmult_le_compat_r;[exact K1|nra]).
      nra. }
    split;[nra|].
    assert (I second0*100000000000000*(s*t)<=I start0*I (10000000-hi)*16180339*(s*t))
      by (apply Qmult_le_compat_r;assumption).
    assert (I start0*s*(I (10000000-hi)*t)<=I start0*s*(10000000*u))
      by (rewrite (Qmult_comm _ (I (10000000-hi)*t)),(Qmult_comm _ (10000000*u));
          apply Qmult_le_compat_r;[exact K1|nra]).
    nra.
  - assert (Y:I start1*s*(I (10000000+lo)*u)<=I start1*s*(10000000*t))
      by (rewrite (Qmult_comm _ (I (10000000+lo)*u)),(Qmult_comm _ (10000000*t));
          apply Qmult_le_compat_r;[exact K2|nra]).
    split.
    + assert (I start1*10000000*(s*t)<=I first1*I (10000000+lo)*(s*t))
        by (apply Qmult_le_compat_r;assumption).
      assert (I (10000000+lo)*(I start1*(s*u))<=I (10000000+lo)*(I first1*(s*t))) by nra.
      apply (Qmult_le_l _ _ _ Hhi) in H0. nra.
    + assert (I start1*16180340*(s*t)<=I second1*I (10000000+lo)*(s*t))
        by (apply Qmult_le_compat_r;assumption).
      assert (V:I (10000000+lo)*(I start1*(s*u*(w-1)))*10000000
                <=I start1*s*(I (10000000+lo)*u)*16180340).
      { assert (I (10000000+lo)*I start1*(10000000*(s*u*(w-1)))
                <=I (10000000+lo)*I start1*(16180340*(s*u))).
        { rewrite (Qmult_comm _ (10000000*(s*u*(w-1)))),(Qmult_comm _ (16180340*(s*u))).
          apply Qmult_le_compat_r;[exact (proj2 W)|nra]. }
        nra. }
      assert (I (10000000+lo)*(I start1*(s*u*(w-1)))<=I (10000000+lo)*(I second1*(s*t))) by nra.
      apply (Qmult_le_l _ _ _ Hhi) in H0. nra.
Qed.

Lemma both m k s c :
  (0<=s)%Z -> (0<=m)%Z -> init s c (fib h) (fib (h+1)) ->
  (forall b,exists w,model b w /\
     I (10000000-hi)*2^k<=10000000*w^m /\ I (10000000+lo)*w^m<=10000000*2^k) ->
  forall b, side b (I (first b)*(I s*2^k)) (I c*I (fib (h+2*m))) /\
            side b (I (second b)*(I s*2^k)) (I c*I (fib (h+2*m+1))).
Proof.
  intros S M0 C W b. destruct (W b) as (w&A&B).
  destruct (begin_at s c b w S C A) as [X Y].
  pose proof (iz_pos _ S). pose proof signs as G.
  assert (0<=I (start b)) by (apply iz_pos;unfold start;destruct b;lia).
  destruct (propagate b w (I (start b)*I s) (I c) h m A ltac:(nra) ltac:(lia) X Y M0)
    as [P Q].
  apply (end_at b w _ _ _ _ _ A (iz_pos _ S) (Qpower_0_le 2 k ltac:(lra))
    (Qpower_0_le w m ltac:(destruct A as [A0 _];lra)) B P Q).
Qed.

Local Open Scope Z_scope.
Lemma cancel_shift s E j x v y :
  0<=E -> 0<=j ->
  x*(s*2^(E+j)) <= (1000000000*2^j)*v ->
  (1000000000*2^j)*v <= y*(s*2^(E+j)) ->
  x*(s*2^E)<=1000000000*v<=y*(s*2^E).
Proof.
  intros P R. rewrite Z.pow_add_r by lia. intros A B.
  pose proof (Z.pow_pos_nonneg 2 j ltac:(lia) R).
  split;apply (proj2 (Z.mul_le_mono_pos_r _ _ (2^j) H));nia.
Qed.

Lemma locate m E s :
  0<=s -> 0<=m -> 0<=E ->
  init s (1000000000*2^r) (fib h) (fib (h+1)) ->
  (forall b,exists w,model b w /\
     (I (10000000-hi)*2^(E+r)<=10000000*w^m /\ I (10000000+lo)*w^m<=10000000*2^(E+r))%Q) ->
  zone s E (h+2*m).
Proof.
  intros S M0 P C W. pose proof signs as G. assert (R:0<=r) by lia.
  pose proof (both m (E+r) _ _ S M0 C W true) as [A B].
  pose proof (both m (E+r) _ _ S M0 C W false) as [D0 G0].
  unfold side,first,second in A,B,D0,G0. cbn beta iota in A,B,D0,G0.
  assert (L:(2^(E+r)==I (2^(E+r)))%Q) by (symmetry;apply Zpower_Qpower;lia).
  rewrite L,<-!inject_Z_mult,<-Zle_Qle in A,B,D0,G0.
  split;[exact (cancel_shift _ _ _ _ _ _ P R A D0)|exact (cancel_shift _ _ _ _ _ _ P R B G0)].
Qed.

Lemma box s E e : F.Fold.strong s -> 0<=E -> 21000<=e -> e mod 6=res ->
  zone s E e -> F.Fold.location s E.
Proof.
  intros S P H J [A B]. pose proof (F.Fold.large _ _ S P) as G.
  unfold F.Fold.scale in G. set (x:=s*2^E) in *.
  set (u:=x/100000000000000).
  assert (Y:100000000000000*u<=x<100000000000000*(u+1)).
  { unfold u. pose proof (Z.div_mod x 100000000000000 ltac:(lia)).
    pose proof (Z.mod_pos_bound x 100000000000000 ltac:(lia)). lia. }
  pose proof fits as (F1&F2&F3&F4). pose proof class as K. pose proof signs as Sg.
  pose proof range as (R1&R2).
  exists e,u. split;[lia|]. split.
  - split;[exact H|]. split;[congruence|].
    change (Tail.box u (fib e) (Tail.p anchor) /\ Tail.box u (fib (e+1)) (Tail.c anchor)).
    assert (U:100000000000000000<=u) by lia.
    pose proof lower as (L1&L2). pose proof upper as (U1&U2).
    assert (Z0:0<=first0 /\ 0<=second0).
    { split;lia. }
    unfold Tail.box.
    assert (first0*(100000000000000*u)<=first0*x /\ second0*(100000000000000*u)<=second0*x)
      by (split;apply Z.mul_le_mono_nonneg_l;lia).
    assert (0<=first1 /\ 0<=second1) by (split;lia).
    assert (first1*x<=first1*(100000000000000*(u+1)) /\ second1*x<=second1*(100000000000000*(u+1)))
      by (split;apply Z.mul_le_mono_nonneg_l;lia).
    assert (99999*Tail.p anchor*u<=first0*100000*u /\ 99999*Tail.c anchor*u<=second0*100000*u)
      by (split;apply Z.mul_le_mono_nonneg_r;lia).
    assert ((first1*100000+1)*u<=100001*Tail.p anchor*u /\
            (second1*100000+1)*u<=100001*Tail.c anchor*u)
      by (split;apply Z.mul_le_mono_nonneg_r;lia).
    assert (first1*100000<=u /\ second1*100000<=u) by (split;lia).
    repeat split;lia.
  - unfold F.Fold.tight,F.Fold.scale. fold x. lia.
Qed.

Definition root_test M0 a :=
  (0<?M0) && (0<=?a) && (2*(a+1)<=?M0) &&
  let p:=mulZ M0 M0 in
  (5*mulZ a a<=?p) && (p<=?5*mulZ (a+1) (a+1)) &&
  (16180339*M0<=?36180339*a) && (36180340*(a+1)<=?16180340*M0).
Lemma root_ok M0 a : root_test M0 a=true -> Ratio.root M0 a.
Proof.
  unfold root_test,Ratio.root. cbn zeta. rewrite !andb_true_iff,!Z.leb_le,Z.ltb_lt,!mulZ_spec. nia.
Qed.

Definition starting s :=
  let '(p,q):=pair_at (Z.to_nat h) in
  let C:=1000000000*2^r in
  let x:=mulZ C p in
  let y:=10000000*mulZ C q in
  (start0*s<=?x) && (x<=?start1*s) &&
  (16180340*start0*s<=?y) && (y<=?16180339*start1*s).
Lemma starting_ok s : starting s=true ->
  init s (1000000000*2^r) (fib h) (fib (h+1)).
Proof.
  unfold starting. rewrite pair_spec. cbn beta iota zeta.
  rewrite !andb_true_iff,!Z.leb_le,!mulZ_spec. pose proof signs as G.
  rewrite Z2Nat.id by lia. unfold init. rewrite !Z.mul_assoc. tauto.
Qed.

Definition compare_test n a k m :=
  let M0:=2^(bits n) in
  let L0:=log_two n in
  let W0:=twice n a 5 in
  let d:=err n in
  (lo*M0<=?10000000*(mulZ k (L0-d)-mulZ m (W0+d+1))) &&
  (10000000*(mulZ k (L0+d+1)-mulZ m (W0-d))<=?hi*M0).
Lemma compare_ok n a k m : 0<=a -> 1+bits n<WordRunNum.W ->
  compare_test n a k m=true ->
  difference lo hi n (2^(bits n)) k m (binary n (2^(bits n))) (golden n a).
Proof.
  intros A H. unfold compare_test,golden,difference.
  rewrite log_two_ok,(twice_ok n a 5) by (unfold WordRunNum.W in *;lia).
  cbn zeta. rewrite andb_true_iff,!Z.leb_le,!mulZ_spec. tauto.
Qed.

Definition test n a m s E :=
  let M0:=2^(bits n) in
  (2^150<=?s) && (0<=?m) && (21000<=?h+2*m) && ((h+2*m) mod 6=?res) &&
  (1+bits n<?WordRunNum.W) && root_test M0 a && starting s &&
  compare_test n a (E+r) m.

Lemma test_ok n a m s E : test n a m s E=true ->
  F.Fold.strong s /\ (0<=E -> F.Fold.location s E).
Proof.
  unfold test. cbn zeta. rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq,Z.ltb_lt.
  intros (((((((S&D0)&A)&B)&H)&R)&C)&K).
  split;[exact S|]. intro P. pose proof signs as G.
  pose proof (root_ok _ _ R) as U.
  pose proof (compare_ok _ _ _ _ (proj1 (proj2 U)) H K) as L0.
  apply (box s E (h+2*m) S P A B).
  apply (locate m E s ltac:(lia) D0 P (starting_ok _ C)).
  exact (sandwich n (2^(bits n)) a (E+r) m lo hi eq_refl U ltac:(lia) D0
    ltac:(lia) ltac:(lia) L0).
Qed.

Local Opaque F.Fold.summary.
Definition check n a m :=
  match F.Fold.summary with Some (s,e) => test n a m s e | None => false end.
Theorem check_ok n a m : check n a m=true -> halts tm c0.
Proof.
  unfold check. destruct F.Fold.summary as [[s E]|] eqn:C;[|discriminate].
  intro A. destruct (test_ok _ _ _ _ _ A) as [S H]. exact (F.Fold.summary_ok s E C S H).
Qed.
End LocationM.
