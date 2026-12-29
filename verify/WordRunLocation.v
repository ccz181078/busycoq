(** Locating the read head relative to two successive Fibonacci numbers. *)
From BusyCoq Require WordRunBlocks WordRunWindow WordRunFold.
From BusyCoq Require Import WordRunSeries.
From Coq Require Import ZArith QArith Qpower Psatz.
Import Series Ratio WordRunBlocks.Bounds.

Module Location.
Module F := WordRunFold.Fold.
Module T := WordRunWindow.Tail.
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
  35189155*s<=C*p<=35189165*s /\
  16180340*35189155*s<=10000000*C*q<=16180339*35189165*s.
Definition zone s E e :=
  35188800*(s*2^E)<=1000000000*fib e<=35188870*(s*2^E) /\
  56936640*(s*2^E)<=1000000000*fib (e+1)<=56936790*(s*2^E).

Local Open Scope Q_scope.
Lemma transition b w a x y : model b w -> 0<=a ->
  side b a x -> side b (a*(w-1)) y ->
  side b (a*w) (x+y) /\ side b (a*w*(w-1)) (x+2*y).
Proof.
  intros (_&_&W) A X Y. destruct b;unfold side in *;
    pose proof (Qmult_le_compat_r _ _ _ W A);split;nra.
Qed.
Lemma propagate b w a c h m : model b w -> 0<=a -> (0<=h)%Z ->
  side b a (c*I (fib h)) -> side b (a*(w-1)) (c*I (fib (h+1))) ->
  (0<=m)%Z ->
  side b (a*w^m) (c*I (fib (h+2*m))) /\
  side b (a*w^m*(w-1)) (c*I (fib (h+2*m+1))).
Proof.
  intros W A H X Y M. pattern m. apply natlike_ind; [| |exact M].
  - replace (h+2*0)%Z with h by lia. change (w^0) with 1.
    destruct b;unfold side in *;split;nra.
  - intros k K [U V].
    pose proof (Qpower_0_le w k ltac:(destruct W as [L _];lra)).
    destruct (transition b w (a*w^k) _ _ W ltac:(nra) U V) as [L R].
    replace (h+2*Z.succ k+1)%Z with (h+2*k+3)%Z by lia.
    replace (h+2*Z.succ k)%Z with (h+2*k+2)%Z by lia.
    rewrite f3,fstep by lia. rewrite !inject_Z_plus,inject_Z_mult.
    destruct b;unfold side in *;rewrite pow_succ by lia;change (I 2) with 2;split;nra.
Qed.

Definition start b := if b:bool then 35189155 else 35189165.
Definition first b := if b:bool then 35188800 else 35188870.
Definition second b := if b:bool then 56936640 else 56936790.

Lemma begin_at h s c b w : (0<=s)%Z -> init s c (fib h) (fib (h+1)) -> model b w ->
  side b (start b*I s) (I c*I (fib h)) /\
  side b (start b*I s*(w-1)) (I c*I (fib (h+1))).
Proof.
  intros S H (_&A&_). pose proof (iz_pos _ S).
  unfold init in H. rewrite !Zle_Qle,!inject_Z_mult in H.
  change (I 35189155) with 35189155 in H. change (I 35189165) with 35189165 in H.
  change (I 16180340) with 16180340 in H. change (I 16180339) with 16180339 in H.
  change (I 10000000) with 10000000 in H.
  destruct b;unfold start,side;split;nra.
Qed.

Lemma end_at b w u t s x y : model b w -> 0<=s -> 0<=t ->
  999990*t<=1000000*u<=999991*t ->
  side b (start b*s*u) x -> side b (start b*s*u*(w-1)) y ->
  side b (first b*(s*t)) x /\ side b (second b*(s*t)) y.
Proof.
  intros (_&R&_) S T [L H] A B.
  assert (K:999990*(s*t)<=1000000*(s*u)<=999991*(s*t)) by (split;nra).
  assert (J:0<=s*u) by (assert (0<=u) by lra;nra).
  assert (16180339*(s*u)<=10000000*(s*u*(w-1))<=16180340*(s*u)) by (split;nra).
  destruct b;unfold start,first,second,side in *;split;nra.
Qed.

Lemma both h m k s c :
  (0<=s)%Z -> (0<=h)%Z -> (0<=m)%Z -> init s c (fib h) (fib (h+1)) ->
  (forall b,exists w,model b w /\ 999990*2^k<=1000000*w^m<=999991*2^k) ->
  forall b, side b (first b*(I s*2^k)) (I c*I (fib (h+2*m))) /\
            side b (second b*(I s*2^k)) (I c*I (fib (h+2*m+1))).
Proof.
  intros S H M C W b. destruct (W b) as (w&A&B).
  destruct (begin_at h s c b w S C A) as [X Y].
  pose proof (iz_pos _ S).
  destruct (propagate b w (start b*I s) (I c) h m A ltac:(unfold start;destruct b;lra) H X Y M)
    as [P Q].
  apply (end_at b w _ _ _ _ _ A (iz_pos _ S) (Qpower_0_le 2 k ltac:(lra)) B P Q).
Qed.

Local Open Scope Z_scope.
Lemma cancel_shift s E r x v y :
  0<=E -> 0<=r ->
  x*(s*2^(E+r)) <= (1000000000*2^r)*v ->
  (1000000000*2^r)*v <= y*(s*2^(E+r)) ->
  x*(s*2^E)<=1000000000*v<=y*(s*2^E).
Proof.
  intros P R. rewrite Z.pow_add_r by lia. intros A B.
  pose proof (Z.pow_pos_nonneg 2 r ltac:(lia) R).
  split;apply (proj2 (Z.mul_le_mono_pos_r _ _ (2^r) H));nia.
Qed.

Lemma locate h m E r s :
  0<=s -> 0<=h -> 0<=m -> 0<=E -> 0<=r ->
  init s (1000000000*2^r) (fib h) (fib (h+1)) ->
  (forall b,exists w,model b w /\ (999990*2^(E+r)<=1000000*w^m<=999991*2^(E+r))%Q) ->
  zone s E (h+2*m).
Proof.
  intros S H M P R C W.
  pose proof (both h m (E+r) _ _ S H M C W true) as [A B].
  pose proof (both h m (E+r) _ _ S H M C W false) as [D G].
  unfold side,first,second in A,B,D,G. cbn beta iota in A,B,D,G.
  change 35188800%Q with (I 35188800) in A. change 56936640%Q with (I 56936640) in B.
  change 35188870%Q with (I 35188870) in D. change 56936790%Q with (I 56936790) in G.
  assert (L:(2^(E+r)==I (2^(E+r)))%Q) by (symmetry;apply Zpower_Qpower;lia).
  rewrite L,<-!inject_Z_mult,<-Zle_Qle in A,B,D,G.
  split;[exact (cancel_shift _ _ _ _ _ _ P R A D)|exact (cancel_shift _ _ _ _ _ _ P R B G)].
Qed.

Lemma box s E e : F.strong s -> 0<=E -> 21000<=e -> e mod 6=1 ->
  zone s E e -> F.location s E.
Proof.
  intros S P H J [A B]. pose proof (F.large _ _ S P) as G.
  unfold F.scale in G. set (x:=s*2^E) in *.
  set (u:=x/100000000000000).
  assert (Y:100000000000000*u<=x<100000000000000*(u+1)).
  { unfold u. pose proof (Z.div_mod x 100000000000000 ltac:(lia)).
    pose proof (Z.mod_pos_bound x 100000000000000 ltac:(lia)). lia. }
  exists e,u. split;[lia|]. split.
  - split;[exact H|]. split;[symmetry;exact J|].
    change (T.box u (fib e) 35188831 /\ T.box u (fib (e+1)) 56936725).
    unfold T.box. lia.
  - unfold F.tight,F.scale. fold x. lia.
Qed.
End Location.
