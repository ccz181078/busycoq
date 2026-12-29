(** A finite logarithm estimate over Q.  We count powers of 1+1/M,
    bounding the change of an odd polynomial on each step.  No real
    numbers, transcendental functions or rounding oracles are needed. *)
From Coq Require Import ZArith QArith Qpower Psatz.
Local Open Scope Q_scope.

Module Series.
Local Notation I := inject_Z.

Lemma sub_Z a b : I (a-b) == I a-I b.
Proof. unfold Z.sub. rewrite inject_Z_plus,inject_Z_opp. reflexivity. Qed.
Lemma iz_le a b : (a<=b)%Z -> I a<=I b.
Proof. rewrite Zle_Qle. auto. Qed.
Lemma iz_lt a b : (a<b)%Z -> I a<I b.
Proof. rewrite Zlt_Qlt. auto. Qed.
Lemma iz_pos a : (0<=a)%Z -> 0<=I a.
Proof. exact (iz_le 0 a). Qed.
Lemma iz_one a : (1<=a)%Z -> 1<=I a.
Proof. exact (iz_le 1 a). Qed.
Lemma iz_succ a : I (Z.succ a) == I a+1.
Proof. unfold Z.succ. rewrite inject_Z_plus. reflexivity. Qed.
Lemma pow_succ x j : (0<=j)%Z -> x^(Z.succ j)==x^j*x.
Proof. intro H. unfold Z.succ. rewrite Qpower_plus' by lia. rewrite Qpower_1_r. reflexivity. Qed.
Lemma pow_step x j : (0<=j)%Z -> x^(j+2)==x^j*x*x.
Proof.
  intro H. replace (j+2)%Z with (Z.succ (Z.succ j)) by lia. rewrite !pow_succ by lia. reflexivity.
Qed.
Lemma pow_mono x y j : 0<=x<=y -> (0<=j)%Z -> x^j<=y^j.
Proof.
  intros [X Y] H. pattern j. apply natlike_ind;[| |assumption].
  - rewrite !Qpower_0_r. lra.
  - intros i P Q. rewrite !pow_succ by lia.
    apply Qmult_le_compat_nonneg;[split;[apply Qpower_0_le;assumption|assumption]|auto].
Qed.

(* Bounds on secants of monomials and of the sum
     t^j/j + t^(j+2)/(j+2) + ... . *)
Lemma monomial u v j : 0<=u<=v -> (0<=j)%Z ->
  I (j+1)*(v-u)*u^j <= v^(j+1)-u^(j+1) <= I (j+1)*(v-u)*v^j.
Proof.
  intros [U V] H. pattern j. apply natlike_ind;[| |assumption].
  - change (1*(v-u)*1<=v^1-u^1<=1*(v-u)*1). rewrite (Qpower_1_r v),(Qpower_1_r u). lra.
  - intros k K [L R]. change (v^(k+1)) with (v^(Z.succ k)) in L,R.
    change (u^(k+1)) with (u^(Z.succ k)) in L,R.
    change (I (Z.succ k+1)) with (I (Z.succ (k+1))). rewrite iz_succ.
    change (v^(Z.succ k+1)) with (v^(Z.succ (Z.succ k))).
    change (u^(Z.succ k+1)) with (u^(Z.succ (Z.succ k))).
    rewrite !pow_succ in * by lia.
    pose proof (pow_mono u v k (conj U V) K) as A.
    pose proof (Qpower_0_le u k U) as B.
    pose proof (Qmult_le_compat_r _ _ u L U) as C.
    pose proof (Qmult_le_compat_r _ _ v R ltac:(lra)) as D.
    assert (u^k*u<=v^k*v) by (apply Qmult_le_compat_nonneg;auto).
    split; nra.
Qed.

Fixpoint sat (n:nat) (j:Z) (t:Q) : Q :=
  match n with
  | O => 0
  | S n => t^j / I j + sat n (j+2) t
  end.

Lemma first_term u v k : 0<=u<=v -> (0<=k)%Z ->
  (v-u)*u^k <= v^(k+1)/I (k+1) - u^(k+1)/I (k+1) <= (v-u)*v^k.
Proof.
  intros A H. pose proof (monomial _ _ _ A H) as [L R].
  assert (P:0<I (k+1)) by (apply (iz_lt 0);lia).
  setoid_replace (v^(k+1)/I (k+1) - u^(k+1)/I (k+1))
    with ((v^(k+1)-u^(k+1))/I (k+1)) by (unfold Qdiv;ring).
  split; [apply Qle_shift_div_l|apply Qle_shift_div_r];try lra; nra.
Qed.
Definition bits (n:nat) := (2*Z.of_nat n)%Z.
Lemma secant n u v : 0<=u<=v -> 2*v<=1 -> forall k, (0<=k)%Z ->
  let d:=sat n (k+1) v-sat n (k+1) u in
  (v-u)*(u^k-u^(k+bits n)) <= (1-u*u)*d /\
  (1-v*v)*d <= (v-u)*(v^k-v^(k+bits n)).
Proof.
  intros A B. destruct A as [U V]. induction n as [|n H];intros k P;cbn [sat].
  - change (bits 0) with 0%Z. rewrite Z.add_0_r. split;nra.
  - replace (k+1+2)%Z with (k+2+1)%Z by lia.
    specialize (H (k+2)%Z ltac:(lia)). cbn zeta in H. destruct H as [L R].
    replace (k+bits (S n))%Z with (k+2+bits n)%Z by (unfold bits;lia).
    rewrite (pow_step u k) in L by lia. rewrite (pow_step v k) in R by lia.
    destruct (first_term _ _ k (conj U V) P) as [X Y].
    pose proof (Qmult_le_compat_r _ _ (1-u*u) X ltac:(nra)).
    pose proof (Qmult_le_compat_r _ _ (1-v*v) Y ltac:(nra)).
    split;nra.
Qed.

Definition poly n t := 2*sat n 1 t.
Lemma bounds n u v : 0<=u<=v -> 2*v<=1 ->
  2*(v-u)*(1-u^(bits n)) <= (1-u*u)*(poly n v-poly n u) /\
  (1-v*v)*(poly n v-poly n u) <= 2*(v-u).
Proof.
  intros A B. pose proof (secant n u v A B 0%Z ltac:(lia)) as H.
  cbn zeta in H. rewrite Z.add_0_l in H. change (0+1)%Z with 1%Z in H.
  rewrite (Qpower_0_r u),(Qpower_0_r v) in H. unfold poly.
  assert (0<=v^(bits n)) by (apply Qpower_0_le;lra). split;nra.
Qed.
Lemma tail n M u : M==2^(bits n) -> 0<=u -> 2*u<=1 -> M*u^(bits n)<=1.
Proof.
  intros A U B. rewrite A,<-Qmult_power.
  pose proof (pow_mono (2*u) 1 (bits n) ltac:(lra) ltac:(unfold bits;lia)) as H.
  rewrite Qpower_1 in H. exact H.
Qed.
Lemma origin n : poly n 0==0.
Proof.
  assert (K:forall j,(1<=j)%Z -> sat n j 0==0).
  { induction n as [|n H];intros j A;cbn [sat];[reflexivity|].
    rewrite H by lia. rewrite (Qpower_0 j) by lia. unfold Qdiv. ring. }
  unfold poly. rewrite K by lia. ring.
Qed.

(* A step from x to y=x*(1+1/M).  The change of coordinates
   x=(1+u)/(1-u) makes the derivative estimates telescope. *)
Definition coord x u := 0<=u /\ 2*u<=1 /\ x*(1-u)==1+u.
Lemma coordinate x : 1<=x<=3 -> exists u, coord x u.
Proof.
  intros [H J]. exists ((x-1)/(x+1)).
  assert (K:(x+1)*((x-1)/(x+1))==x-1) by (apply Qmult_div_r;lra).
  unfold coord. repeat split;nra.
Qed.
Lemma delta x u y v M : coord x u -> coord y v ->
  M*2*(v-u)==M*(y-x)*(1-u)*(1-v).
Proof.
  intros (_&_&U) (_&_&V).
  setoid_replace (M*(y-x)*(1-u)*(1-v)) with
    (M*(y*(1-v)*(1-u)-x*(1-u)*(1-v))) by ring.
  rewrite U,V. ring.
Qed.

Lemma top n M u v : 0<M -> 0<=u<=v -> 2*v<=1 ->
  M*2*(v-u)<=(1+u)*(1-v) -> M*(poly n v-poly n u)<=1.
Proof.
  intros P A B K. pose proof (proj2 (bounds n u v A B)) as L.
  pose proof (Qmult_le_compat_r _ _ M L ltac:(lra)).
  apply (proj1 (Qmult_le_l _ _ (1-v*v) ltac:(nra))). nra.
Qed.
Lemma bottom n M u v : M==2^(bits n) -> 0<M -> 0<=u<=v -> 2*v<=1 ->
  M*2*(v-u)==(1+u)*(1-v) -> M*(1-M*(poly n v-poly n u))<=4.
Proof.
  intros N P A B K. pose proof (proj1 (bounds n u v A B)) as L.
  pose proof (Qmult_le_compat_r _ _ M L ltac:(lra)) as C.
  assert (H:(1-v)*(1-u^(bits n)) <= (1-u)*M*(poly n v-poly n u)).
  { apply (proj1 (Qmult_le_l _ _ (1+u) ltac:(lra))).
    setoid_replace ((1+u)*((1-v)*(1-u^(bits n)))) with ((1+u)*(1-v)*(1-u^(bits n))) by ring.
    rewrite <-K. nra. }
  pose proof (tail n M u N ltac:(lra) ltac:(lra)) as D.
  assert (G:0<=M*u^(bits n)) by (pose proof (Qpower_0_le u (bits n) ltac:(lra));nra).
  assert (F:M*(v-u)<=1) by nra.
  pose proof (Qmult_le_compat_r _ _ M H ltac:(lra)) as X.
  assert (Y:(1-u)*(M*(1-M*(poly n v-poly n u)))<=2) by nra.
  apply (proj1 (Qmult_le_l _ _ (1-u) ltac:(lra))). lra.
Qed.

Lemma bernoulli r k : 1<=r -> (0<=k)%Z ->
  1+I k*(r-1)<=r^k /\ r^k*(1-I k*(r-1))<=1.
Proof.
  intros R K. pattern k. apply natlike_ind;[| |assumption].
  - change (1+0*(r-1)<=1 /\ 1*(1-0*(r-1))<=1). split;nra.
  - intros j J [L U]. rewrite pow_succ,iz_succ by lia.
    pose proof (iz_pos _ J). pose proof (Qpower_1_le r j R J).
    assert (0<=r^j*(I j+1)) by nra. assert (0<=(r-1)*(r-1)) by nra.
    assert (0<=r^j*(I j+1)*(r-1)*(r-1)) by nra.
    split;nra.
Qed.

Lemma bracket r x h : 1<=r -> 1<=x -> (0<=h)%Z -> x<=r^h ->
  exists k, (0<=k)%Z /\ r^k<=x<=r^(k+1).
Proof.
  intros R A H. pattern h. apply natlike_ind;[| |assumption].
  - intro L. exists 0%Z. split;[lia|]. rewrite (Qpower_0_r r) in L|-*.
    rewrite (Qpower_1_r r). lra.
  - intros i J U L. destruct (Qlt_le_dec (r^i) x).
    + exists i. split;[assumption|]. split;[lra|exact L].
    + apply U. assumption.
Qed.

Section Grid.
Variables (n:nat) (M r:Q).
Hypothesis mm : M==2^(bits n).
Hypothesis pos : 0<M.
Hypothesis step : M*(r-1)==1.
Lemma up : 1<r.
Proof. nra. Qed.
Lemma full x y u v : coord x u -> coord y v -> 1<=x -> y==x*r ->
  M*(1-M*(poly n v-poly n u))<=4 /\ M*(poly n v-poly n u)<=1.
Proof.
  intros X Y A B. pose proof (delta _ _ _ _ M X Y) as K.
  destruct X as (U&C&L),Y as (V&D&H).
  assert (G:M*2*(v-u)==(1+u)*(1-v)).
  { rewrite K,B. setoid_replace (M*(x*r-x)*(1-u)*(1-v)) with
      (M*(r-1)*(x*(1-u))*(1-v)) by ring. rewrite step,L. ring. }
  assert (u<=v) by nra.
  split;[apply bottom|apply top];try assumption;try lra.
Qed.
Lemma partial x y u v : coord x u -> coord y v -> x<=y<=x*r ->
  0<=M*(poly n v-poly n u)<=1.
Proof.
  intros X Y A. pose proof (delta _ _ _ _ M X Y) as K.
  destruct X as (U&C&L),Y as (V&D&H).
  assert (G:0<=M*2*(v-u)<=(1+u)*(1-v)).
  { rewrite K. assert (0<=M*(y-x)<=x).
    { assert (M*(x*r-x)==x) by (setoid_replace (M*(x*r-x)) with (M*(r-1)*x) by ring;rewrite step;ring).
      nra. }
    rewrite <-L. split.
    - assert (0<=M*(y-x)*(1-u)) by nra. nra.
    - assert (M*(y-x)*(1-u)<=x*(1-u)) by nra. nra. }
  assert (u<=v) by nra. split;[|apply top;try lra].
  pose proof (proj1 (bounds n u v ltac:(lra) D)).
  assert (u^(bits n)<=1).
  { pose proof (pow_mono u 1 (bits n) ltac:(lra) ltac:(unfold bits;lia)) as J.
    rewrite Qpower_1 in J. exact J. }
  assert (0<=poly n v-poly n u) by (apply (proj1 (Qmult_le_l _ _ (1-u*u) ltac:(nra)));nra). nra.
Qed.

Lemma walk k : (0<=k)%Z -> r^k<=3 ->
  exists u, coord (r^k) u /\ M*(I k-M*poly n u)<=4*I k /\ M*poly n u<=I k.
Proof.
  intro K. pattern k. apply natlike_ind; [| |assumption].
  - intro L. exists 0. change (r^0) with 1. rewrite origin. change (I 0) with 0.
    unfold coord. repeat split; nra.
  - intros i J H Y. pose proof up.
    pose proof (Qpower_le_compat_l r i (Z.succ i) ltac:(lia) ltac:(lra)).
    pose proof (Qpower_1_le r i ltac:(lra) J).
    destruct (H ltac:(lra)) as (u&X&L&U).
    destruct (coordinate (r^(Z.succ i)) ltac:(lra)) as (v&V).
    destruct (full _ _ _ _ X V ltac:(lra) (pow_succ r i J)) as [D E].
    exists v. split;[exact V|]. rewrite iz_succ. split;nra.
Qed.

Theorem estimate m x t : M==I m -> 1<=x<=3 -> coord x t ->
  exists k, (0<=k)%Z /\ r^k<=x<=r^(k+1) /\ I k-8<=M*poly n t<=I k+1.
Proof.
  intros ZM X T. pose proof up. assert (P:(0<=m)%Z) by
    (rewrite Zle_Qle;change (I 0) with 0;lra).
  pose proof (proj1 (bernoulli r (2*m) ltac:(lra) ltac:(lia))) as A.
  rewrite inject_Z_mult in A. change (I 2) with 2 in A.
  destruct (bracket r x (2*m)%Z ltac:(lra) ltac:(lra) ltac:(lia) ltac:(nra)) as (k&K&G).
  destruct (walk _ K ltac:(lra)) as (u&U&D&B).
  assert (Y:I k<=2*M).
  { pose proof (proj1 (bernoulli r k ltac:(lra) K)) as C.
    assert (I k*(r-1)<=2) by lra.
    apply (proj1 (Qmult_le_r _ _ (r-1) ltac:(lra))). nra. }
  assert (Z:I k-M*poly n u<=8) by (apply (proj1 (Qmult_le_l _ _ M pos));lra).
  exists k. split;[exact K|]. split;[exact G|].
  change (r^(k+1)) with (r^(Z.succ k)) in G. rewrite pow_succ in G by lia.
  pose proof (partial _ _ _ _ U T G). split;nra.
Qed.
End Grid.

(* Fixed point evaluation.  The j-th numerator approximates M*t^j.
   Dividing by c close to 1/t^2 keeps the error uniformly bounded. *)
Fixpoint total (n:nat) (j a c:Z) : Z :=
  match n with
  | O => 0%Z
  | S n => (a / j + total n (j+2) (a/c) c)%Z
  end.
Lemma div_point a j : (1<=j)%Z ->
  I j*I (a/j)<=I a<=I j*I (a/j)+I j.
Proof.
  intro H. pose proof (Z.div_mod a j ltac:(lia)). pose proof (Z.mod_pos_bound a j ltac:(lia)).
  rewrite <-inject_Z_mult,<-inject_Z_plus. split;apply iz_le;lia.
Qed.
Definition close (x y d:Q) := y-d<=x<=y+d.
Lemma truncate x a j : close x (I a) 8 -> (1<=j)%Z -> close (x / I j) (I (a/j)) 9.
Proof.
  intros H P. unfold close in *. pose proof (div_point a j P). pose proof (iz_one _ P).
  split;[apply Qle_shift_div_l|apply Qle_shift_div_r];try lra; nra.
Qed.
Lemma divide M u t a c : 0<=u<=1 -> (5<=c)%Z ->
  close (M*(I c*t*t-1)) 0 10 -> close (M*u) (I a) 8 ->
  close (M*(u*t*t)) (I (a/c)) 8.
Proof.
  intros U C L A. unfold close in *.
  pose proof (div_point a c ltac:(lia)).
  assert (5<=I c) by (apply (iz_le 5);assumption).
  assert (-10<=M*(I c*t*t-1)*u<=10) by (split;nra).
  split;apply (proj1 (Qmult_le_l _ _ (I c) ltac:(lra)));nra.
Qed.
Lemma partial_sum n M t c : 0<=t -> 2*t<=1 -> (5<=c)%Z ->
  close (M*(I c*t*t-1)) 0 10 ->
  forall a j, (1<=j)%Z -> close (M*t^j) (I a) 8 ->
  close (M*sat n j t) (I (total n j a c)) (9*I (Z.of_nat n)).
Proof.
  intros A B C L. induction n as [|n H];intros a j P T;cbn [total sat].
  - change (I (Z.of_nat 0)) with 0. change (I 0) with 0. unfold close;split;nra.
  - pose proof (pow_mono t 1 j ltac:(lra) ltac:(lia)) as U. rewrite Qpower_1 in U.
    pose proof (divide M (t^j) t a c (conj (Qpower_0_le _ _ A) U) C L T) as D.
    unfold close in D. rewrite <-pow_step in D by lia.
    specialize (H (a/c)%Z (j+2)%Z ltac:(lia) D).
    pose proof (truncate _ _ _ T P).
    unfold close,Qdiv in *. rewrite !inject_Z_plus,Nat2Z.inj_succ,iz_succ. split;nra.
Qed.

Definition near (n:nat) k l := (l-(20*Z.of_nat n+10)<=k<=l+(20*Z.of_nat n+10))%Z.
Lemma logarithm n M r x t a c :
  I M==2^(bits n) -> (0<M)%Z -> I M*(r-1)==1 ->
  1<=x<=3 -> coord x t -> (5<=c)%Z ->
  close (I M*(I c*t*t-1)) 0 10 -> close (I M*t) (I a) 8 ->
  exists k, (0<=k)%Z /\ r^k<=x<=r^(k+1) /\ near n k (2*total n 1 a c)%Z.
Proof.
  intros H P R X T C D A.
  destruct (estimate n (I M) r H (iz_lt 0 M P) R M x t (Qeq_refl _) X T) as (k&K&V&L).
  exists k. split;[assumption|]. split;[assumption|]. destruct T as (U&B&_).
  assert (S:close (I M*t^1) (I a) 8) by (unfold close in *;rewrite (Qpower_1_r t);exact A).
  pose proof (partial_sum n (I M) t c U B C D a 1%Z ltac:(lia) S) as Q.
  pose proof (iz_pos (Z.of_nat n) ltac:(lia)).
  unfold near. rewrite !Zle_Qle,sub_Z,!inject_Z_plus,!inject_Z_mult.
  change (I 2) with 2. change (I 20) with 20. change (I 10) with 10.
  unfold close,poly in *. split;nra.
Qed.
End Series.

(** Comparing powers of 2 with powers of the two roots bracketing
    the growth rate of the two-step Fibonacci recurrence. *)
Import Series.
Module Ratio.
Local Notation I := inject_Z.

Definition side (lower:bool) (u v:Q) := if lower then u<=v else v<=u.

Lemma grid M : 0<M -> exists r, M*(r-1)==1 /\ 1<r.
Proof.
  intro P. exists (1+1/M). assert (M*(1/M)==1) by (apply Qmult_div_r;lra).
  split;nra.
Qed.

Lemma lift x r i k : 1<=r -> (0<=k)%Z -> r^i<=x<=r^(i+1) ->
  r^(i*k)<=x^k<=r^((i+1)*k).
Proof.
  intros R K H. rewrite !Qpower_mult.
  pose proof (Qpower_0_le r i ltac:(lra)).
  split;apply pow_mono;try lra;assumption.
Qed.
Lemma diff r i j : 1<=r -> r^j==r^i*r^(j-i).
Proof.
  intro H. rewrite <-Qpower_plus by lra. replace (i+(j-i))%Z with j by lia. reflexivity.
Qed.

(* The exponents in the applications have been shifted so that the ratio
   is close to one.  First-order Bernoulli bounds on the remaining power
   therefore suffice; its logarithm lies in [lo,hi] / 10^7. *)
Lemma upper_power M r d hi : 0<M -> M*(r-1)==1 -> (0<=d)%Z -> (0<=hi<10000000)%Z ->
  10000000*I d<=I hi*M -> I (10000000-hi)*r^d<=10000000.
Proof.
  intros P H D [V W] Y. assert (A:1<=r) by nra.
  assert (X:10000000*I d*(r-1)<=I hi).
  { apply (proj1 (Qmult_le_l _ _ M P)).
    setoid_replace (M*(10000000*I d*(r-1))) with (10000000*I d*(M*(r-1))) by ring.
    rewrite H. lra. }
  pose proof (bernoulli _ _ A D) as [_ U]. pose proof (Qpower_1_le _ _ A D) as Q.
  assert (T:I (10000000-hi)==10000000-I hi) by (rewrite sub_Z; reflexivity).
  pose proof (iz_pos _ V). pose proof (iz_lt _ _ W). change (I 10000000) with 10000000 in *.
  rewrite T.
  assert (Z0:(10000000-I hi)<=10000000*(1-I d*(r-1))) by lra.
  pose proof (Qmult_le_compat_r _ _ (r^d) Z0 ltac:(lra)). nra.
Qed.
Lemma lower_power M r d lo : 0<M -> M*(r-1)==1 -> (0<=d)%Z ->
  I lo*M<=10000000*I d -> I (10000000+lo)<=10000000*r^d.
Proof.
  intros P H D Y. assert (A:1<=r) by nra.
  assert (X:I lo<=10000000*I d*(r-1)).
  { apply (proj1 (Qmult_le_l _ _ M P)).
    setoid_replace (M*(10000000*I d*(r-1))) with (10000000*I d*(M*(r-1))) by ring.
    rewrite H. lra. }
  pose proof (bernoulli _ _ A D) as [U _]. rewrite inject_Z_plus. change (I 10000000) with 10000000.
  nra.
Qed.

Lemma powers M r w m k i j lo hi :
  0<M -> M*(r-1)==1 -> (0<=m)%Z -> (0<=k)%Z -> (0<=lo)%Z -> (0<=hi<10000000)%Z ->
  r^i<=2<=r^(i+1) -> r^j<=w<=r^(j+1) ->
  I lo*M<=10000000*I (i*k-(j+1)*m) ->
  10000000*I ((i+1)*k-j*m)<=I hi*M ->
  I (10000000-hi)*2^k<=10000000*w^m /\ I (10000000+lo)*w^m<=10000000*2^k.
Proof.
  intros P H D K LO HI T W A B. assert (R:1<=r) by nra.
  pose proof (lift _ _ _ _ R D W) as L.
  pose proof (lift _ _ _ _ R K T) as U.
  assert (Y:(0<=i*k-(j+1)*m)%Z).
  { rewrite Zle_Qle;change (I 0) with 0. pose proof (iz_pos _ LO). nra. }
  split.
  - pose proof (upper_power M r ((i+1)*k-j*m) hi P H ltac:(nia) HI B) as X.
    pose proof (Qmult_le_compat_r _ _ (r^(j*m)) X (Qpower_0_le r _ ltac:(lra))) as E.
    rewrite (diff r (j*m) ((i+1)*k) R) in U.
    assert (0<=I (10000000-hi)) by (apply iz_pos; lia). nra.
  - pose proof (lower_power M r _ lo P H Y A) as X.
    pose proof (Qmult_le_compat_r _ _ (r^((j+1)*m)) X (Qpower_0_le r _ ltac:(lra))) as E.
    rewrite (diff r ((j+1)*m) (i*k) R) in U.
    assert (0<=I (10000000+lo)) by (apply iz_pos; lia). nra.
Qed.

Definition err n := (20*Z.of_nat n+10)%Z.
Definition difference lo hi n M k m L W :=
  (lo*M<=10000000*(k*(L-err n)-m*(W+err n+1)) /\
   10000000*(k*(L+err n+1)-m*(W-err n))<=hi*M)%Z.

Lemma compare n M r w k m L W i j lo hi :
  (0<M)%Z -> I M*(r-1)==1 -> (0<=k)%Z -> (0<=m)%Z -> (0<=lo)%Z -> (0<=hi<10000000)%Z ->
  r^i<=2<=r^(i+1) -> near n i L -> r^j<=w<=r^(j+1) -> near n j W ->
  difference lo hi n M k m L W ->
  I (10000000-hi)*2^k<=10000000*w^m /\ I (10000000+lo)*w^m<=10000000*2^k.
Proof.
  intros P H K D LO HI A X B Y E. unfold difference,err in E. unfold near in X,Y.
  apply (powers (I M) r w m k i j lo hi (iz_lt 0 _ P) H D K LO HI A B).
  - change 10000000 with (I 10000000).
    rewrite <-!inject_Z_mult. apply iz_le. nia.
  - change 10000000 with (I 10000000).
    rewrite <-!inject_Z_mult. apply iz_le. nia.
Qed.

(* a <= M / sqrt(5) <= a+1.  For t at the two endpoints, the
   corresponding w=(1+t)/(1-t) brackets the root of w^2-3w+1. *)
Definition root M a :=
  (0<M /\ 0<=a /\ 2*(a+1)<=M /\ 5*a*a<=M*M<=5*(a+1)*(a+1) /\
   16180339*M<=36180339*a /\ 36180340*(a+1)<=16180340*M)%Z.
Definition model b w :=
  1<=w<=3 /\ 16180339<=10000000*(w-1)<=16180340 /\ side b (w*w) (3*w-1).
Definition bound M a t b :=
  0<=t /\ 2*t<=1 /\ close (M*t) a 8 /\ close (M*(5*t*t-1)) 0 10 /\
  16180339<=36180339*t /\ 36180340*t<=16180340 /\ side b (5*t*t) 1.

Lemma choose_t M a b : root M a -> exists t, bound (I M) (I a) t b.
Proof.
  unfold root. rewrite !Zle_Qle,Zlt_Qlt,!inject_Z_mult,!inject_Z_plus.
  change (I 0) with 0. change (I 1) with 1. change (I 2) with 2. change (I 5) with 5.
  change (I 16180339) with 16180339. change (I 36180339) with 36180339.
  change (I 16180340) with 16180340. change (I 36180340) with 36180340.
  intros (P&A&B&[L H]&X&Y).
  set (d:=if b:bool then I a else I a+1). exists (d/I M).
  assert (J:I M*(d/I M)==d) by (apply Qmult_div_r;lra).
  set (t:=d/I M) in *.
  assert (K:I a<=I M*t<=I a+1) by (rewrite J;unfold d;destruct b; lra).
  assert (D:I a*I a<=(I M*t)*(I M*t)<=(I a+1)*(I a+1)) by (split;nra).
  assert (C:close (I M*(5*t*t-1)) 0 10).
  { unfold close. split;apply (proj1 (Qmult_le_l _ _ (I M) P));nra. }
  unfold bound. split;[nra|]. split;[nra|]. split;[unfold close;lra|].
  split;[exact C|]. split;[nra|]. split;[nra|].
  destruct b;cbn [side];unfold d in J;cbn zeta in J;
    apply (proj1 (Qmult_le_l _ _ (I M*I M) ltac:(nra)));
    setoid_replace (I M*I M*(5*t*t)) with (5*(I M*t)*(I M*t)) by ring;rewrite J;nra.
Qed.

Lemma choose_w M a t b : bound M a t b -> exists w, coord w t /\ model b w.
Proof.
  intros (A&B&_&_&L&H&D). exists ((1+t)/(1-t)).
  assert (J:(1-t)*((1+t)/(1-t))==1+t) by (apply Qmult_div_r;lra).
  set (w:=(1+t)/(1-t)) in *.
  split;[unfold coord;repeat split;nra|]. unfold model.
  split;[split;apply (proj1 (Qmult_le_l _ _ (1-t) ltac:(lra)));nra|].
  split;[split;apply (proj1 (Qmult_le_l _ _ (1-t) ltac:(lra)));nra|].
  assert (F:(1-t)*(1-t)*(w*w)==(1+t)*(1+t)).
  { setoid_replace ((1-t)*(1-t)*(w*w)) with (((1-t)*w)*((1-t)*w)) by ring. rewrite J. reflexivity. }
  assert (G:(1-t)*(1-t)*(3*w-1)==3*(1-t)*(1+t)-(1-t)*(1-t)) by nra.
  destruct b;unfold side in *;apply (proj1 (Qmult_le_l _ _ ((1-t)*(1-t)) ltac:(nra)));nra.
Qed.

Definition binary n M := (2*total n 1 (M/3) 9)%Z.
Definition golden n a := (2*total n 1 a 5)%Z.

Theorem sandwich n M a k m lo hi : M=(2^bits n)%Z -> root M a -> (0<=k)%Z -> (0<=m)%Z ->
  (0<=lo)%Z -> (0<=hi<10000000)%Z ->
  difference lo hi n M k m (binary n M) (golden n a) ->
  forall b, exists w, model b w /\
    I (10000000-hi)*2^k<=10000000*w^m /\ I (10000000+lo)*w^m<=10000000*2^k.
Proof.
  intros N H K D LO HI E b. pose proof (proj1 H) as P. pose proof (iz_lt 0 _ P) as Y.
  change (I 0) with 0 in Y.
  assert (A:I M==2^(bits n)).
  { rewrite N,Zpower_Qpower by (unfold bits;lia). reflexivity. }
  destruct (grid _ Y) as (r&R&U).
  assert (T:coord 2 (1#3)) by (unfold coord;repeat split;lra).
  assert (L:close (I M*(I 9*(1#3)*(1#3)-1)) 0 10).
  { change (I 9) with 9. unfold close. split;nra. }
  assert (F:close (I M*(1#3)) (I (M/3)) 8).
  { pose proof (div_point M 3 ltac:(lia)) as C. change (I 3) with 3 in C.
    unfold close. split;lra. }
  destruct (logarithm n M r 2 (1#3) (M/3) 9 A P R ltac:(lra) T ltac:(lia) L F) as (i&_&V&I0).
  destruct (choose_t _ _ b H) as (t&B).
  destruct (choose_w _ _ _ _ B) as (w&C&J).
  destruct B as (_&_&O&Q&_).
  destruct (logarithm n M r w t a 5 A P R (proj1 J) C ltac:(lia) Q O) as (j&_&W&J0).
  exists w. split;[exact J|].
  apply (compare n M r w k m _ _ i j lo hi P R K D LO HI V I0 W J0 E).
Qed.
End Ratio.
