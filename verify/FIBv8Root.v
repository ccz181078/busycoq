(* Root and deleted-row propagation; reduction to signs of the rows. *)
From BusyCoq Require Helper Individual62.
From Coq Require QArith Lqa Lia List ZArith Morphisms Qabs Uint63 Arith.
From BusyCoq Require Import FIBv8Scan.

Module Wave27.
Import QArith Lqa Lia.
Import Series27 Transfer27 Birth27 Low27 Cone27.
Local Open Scope Q_scope.

Fixpoint geom (v:Q) (j:nat) : Q :=
  match j with O => 1 | S i => v*geom v i end.
Local Open Scope fps_scope.
Definition wave := (one-delay (constant (141#100)))*geom (3#2).
Definition smooth A := (one-delay (constant (3#2)))*test*A*geom (141#100).
Lemma geometric v : (one-delay (constant v))*geom v ≡ one.
Proof.
  assert (E:(one-delay (constant v))*geom v ≡ geom v - L*(constant v*geom v)).
  { rewrite <- delay_mul. ring. }
  rewrite E,delay_mul,const_mul. intros [|i]; unfold sub,add,opp,scale; cbn [delay geom].
  - reflexivity.
  - unfold scale. change (v*geom v i+ -(v*geom v i) == 0)%Q. ring.
Qed.
End Wave27.

Module Wave2_27.
Import QArith Lqa Lia List.
Import Series27 Transfer27 Birth27 Low27 Cone27 Wave27 ListNotations.
Local Open Scope Q_scope.
Definition taps : list Z :=
  [0;0;0;0;597;441;207;140;153;152;173;220;282;258;263]%Z.
Definition T (i:nat) := (1#10000)*inject_Z (nth i taps 0%Z)*geom (3#2) i.
Lemma T0 : T O == 0.
Proof. reflexivity. Qed.
Lemma T_end i : (15<=i)%nat -> T i == 0.
Proof.
  intro N. unfold T. rewrite nth_overflow by (change (15<=i)%nat; assumption).
  change ((1#10000)*0*geom (3#2) i==0). ring.
Qed.

Local Open Scope fps_scope.
Definition spiral p := one+delay (tail T*p).
Definition grow := fixed spiral.
Lemma psi : guarded spiral.
Proof.
  intros n p q A [|i] N; [reflexivity|]. unfold spiral,add. cbn [delay].
  f_equal. apply (mul_prefix n); [unfold prefix; intros; reflexivity|exact A|lia].
Qed.
Lemma grow_inv : (one-T)*grow ≡ one.
Proof.
  assert (D:T ≡ L*tail T).
  { rewrite delay_mul. intros [|i]; [exact T0|reflexivity]. }
  assert (U:grow ≡ one+L*(tail T*grow)).
  { rewrite delay_mul. intro i. unfold grow. rewrite (unfold_fixed _ psi i) at 1. reflexivity. }
  transitivity (grow-L*(tail T*grow)).
  - rewrite D at 1. ring.
  - rewrite U at 1. ring.
Qed.
Definition packet := wave*grow.
Definition Enhanced := forall u, pos (power u*packet).
Definition tuned A := (one-T)*smooth A.
Lemma regular_pass : Enhanced -> forall A, pos (tuned A) -> Pass A.
Proof.
  intros W A H0 u.
  eapply transfer; [|apply mul_pos; [exact (W u)|exact H0]].
  unfold packet,tuned,wave,smooth.
  transitivity (test*(power u*A)*
    ((one-delay (constant (141#100)))*geom (141#100))*
    ((one-delay (constant (3#2)))*geom (3#2))*
    ((one-T)*grow)).
  - ring.
  - rewrite !geometric,grow_inv. ring.
Qed.
End Wave2_27.

Module D27.
Import QArith Lqa ZArith Lia Morphisms.
Import Series27 Transfer27 Cone27 Wave27 Wave2_27.
Local Open Scope Q_scope.
Definition qn n := inject_Z (Z.of_nat n).
Definition deriv (p:ser) : ser := fun n=>qn (S n)*p (S n).
Definition theta (p:ser) : ser := fun n=>qn n*p n.
Definition dilate c (p:ser) : ser := fun n=>geom c n*p n.
Lemma qn0 : qn O==0.
Proof. reflexivity. Qed.
Lemma qnS n : qn (S n)==1+qn n.
Proof.
  unfold qn. rewrite Nat2Z.inj_succ.
  replace (Z.succ (Z.of_nat n)) with (1+Z.of_nat n)%Z by lia.
  now rewrite inject_Z_plus.
Qed.
Lemma qnadd i j : qn (i+j)==qn i+qn j.
Proof. unfold qn. now rewrite Nat2Z.inj_add,inject_Z_plus. Qed.
Lemma qn_nneg i : 0<=qn i.
Proof. unfold qn. change (inject_Z 0<=inject_Z (Z.of_nat i)). rewrite <- Zle_Qle. lia. Qed.
Lemma qn_pos i : 0<qn (S i).
Proof. rewrite qnS. pose proof (qn_nneg i). lra. Qed.
Lemma geom_plus x n m : geom x (n+m)==geom x n*geom x m.
Proof. induction n; cbn [geom Nat.add]; [|rewrite IHn];ring. Qed.
Lemma geom_strict x n : 0<x -> 0<geom x n.
Proof. induction n; cbn [geom]; intros; [lra|apply Qmult_lt_0_compat; auto]. Qed.
Lemma dilate_pos c p : 0<c -> pos (dilate c p) -> pos p.
Proof. intros A B n. specialize (B n). unfold dilate in B. pose proof (geom_strict c n A). nra. Qed.

#[global] Instance deriv_mor : Proper (same ==> same) deriv.
Proof. intros p q B n. unfold deriv. now rewrite (B _). Qed.
#[global] Instance theta_mor : Proper (same ==> same) theta.
Proof. intros p q B n. unfold theta. now rewrite (B _). Qed.
#[global] Instance dilate_mor c : Proper (same ==> same) (dilate c).
Proof. intros p q B n. unfold dilate. now rewrite (B _). Qed.

Local Open Scope fps_scope.
Local Notation cst := constant.
Lemma theta_d p : theta p ≡ L*deriv p.
Proof. rewrite delay_mul. intros [|n]; [unfold theta;rewrite qn0;cbn [delay];ring|reflexivity]. Qed.
Lemma next p : p ≡ cst (p O)+L*tail p.
Proof. rewrite delay_mul. intros [|n];unfold add,tail;cbn [delay constant];unfold tail;ring. Qed.
Lemma d_sum p q : deriv (p+q) ≡ deriv p+deriv q.
Proof. intro n. unfold deriv,add. ring. Qed.
Lemma d_sub p q : deriv (p-q) ≡ deriv p-deriv q.
Proof. intro n. unfold deriv,sub,add,opp. ring. Qed.
Lemma d_c x : deriv (cst x) ≡ zero.
Proof. intros [|n]; unfold deriv,zero; cbn [constant]; ring. Qed.
Lemma d_one : deriv one ≡ zero.
Proof. apply d_c. Qed.
Lemma d_L : deriv L ≡ one.
Proof. intros [|n];unfold deriv,L,one; cbn [delay constant];[reflexivity|ring]. Qed.
Lemma d_tail p : deriv p ≡ tail p+L*deriv (tail p).
Proof.
  rewrite delay_mul. intros [|n]; unfold add,deriv,tail; cbn [delay]; unfold deriv,tail;
    rewrite qnS; try rewrite qn0; ring.
Qed.
Lemma prod_tail p q : tail (p*q) ≡ cst (p O)*tail q+tail p*q.
Proof. rewrite const_mul. intro i. reflexivity. Qed.
Lemma d_scale x p : deriv (cst x*p) ≡ cst x*deriv p.
Proof. rewrite !const_mul. intro i. unfold deriv,scale. ring. Qed.
Lemma d_product p q : deriv (p*q) ≡ deriv p*q+p*deriv q.
Proof.
  intro n. induction n as [|n IH] in p|-*.
  - unfold deriv,add. cbn [mul]. unfold deriv,tail. rewrite qnS,qn0. ring.
  - assert (A:deriv (p*q) ≡ tail (p*q)+
      L*(cst (p O)*deriv (tail q)+deriv (tail p*q))).
    { rewrite d_tail at 1. rewrite prod_tail,d_sum,d_scale. reflexivity. }
    assert (B:deriv p*q+p*deriv q ≡ tail (p*q)+
      L*(cst (p O)*deriv (tail q)+(deriv (tail p)*q+tail p*deriv q))).
    { rewrite prod_tail.
      assert (C0:p*deriv q ≡ (cst (p O)+L*tail p)*deriv q) by (rewrite <-next; reflexivity).
      rewrite C0,(d_tail p).
      transitivity ((tail p+L*deriv (tail p))*q+cst (p O)*deriv q+L*tail p*deriv q); [ring|].
      rewrite (d_tail q) at 1. ring. }
    rewrite delay_mul in A,B.
    rewrite (A _),(B _). unfold add. cbn [delay]. rewrite IH. reflexivity.
Qed.
Lemma th_product p q : theta (p*q) ≡ theta p*q+p*theta q.
Proof. rewrite !theta_d,d_product. ring. Qed.
Lemma th_one : theta one ≡ zero.
Proof. rewrite theta_d,d_one. ring. Qed.

Lemma dilate_sum x p q : dilate x (p+q) ≡ dilate x p+dilate x q.
Proof. intro n. unfold dilate,add. ring. Qed.
Lemma dilate_sub x p q : dilate x (p-q) ≡ dilate x p-dilate x q.
Proof. intro n. unfold dilate,sub,add,opp. ring. Qed.
Lemma dilate_c x t : dilate x (cst t) ≡ cst t.
Proof. intros [|n]; unfold dilate; cbn [geom constant]; ring. Qed.
Lemma dilate_one x : dilate x one ≡ one.
Proof. apply dilate_c. Qed.
Lemma dilate_L x : dilate x L ≡ cst x*L.
Proof. rewrite const_mul. intros [|[|n]]; unfold dilate,scale,L,one; cbn [delay geom constant]; ring. Qed.
Lemma dilate_mul x p q : dilate x (p*q) ≡ dilate x p*dilate x q.
Proof.
  intro i. induction i in p|-*.
  - unfold dilate. cbn [mul geom]. ring.
  - assert (T:tail (dilate x p) ≡ scale x (dilate x (tail p))).
    { intro j. unfold dilate,tail,scale. cbn [geom]. ring. }
    change (geom x (S i)*(p O*q (S i)+(tail p*q)%fps i)==
      dilate x p O*dilate x q (S i)+(tail (dilate x p)*dilate x q)%fps i)%Q.
    rewrite (mul_respects _ _ T _ _ (reflexivity (dilate x q)) i),(scaled i).
    unfold scale. rewrite <- IHi. unfold dilate. cbn [geom]. ring.
Qed.
Lemma th_dilate x p : theta (dilate x p) ≡ dilate x (theta p).
Proof. intro n. unfold theta,dilate. ring. Qed.
End D27.

Module Angular27.
Import QArith Lqa ZArith Lia Morphisms.
Import Series27 Transfer27 Cone27 Wave27 Wave2_27 D27.
Local Open Scope Q_scope.
Local Open Scope fps_scope.
Local Notation c := constant.

Definition normed := dilate (2#3).
Definition F := c (4#3)*normed a.
Definition Jn := one-c (1#3)*L+c (1#3)*L*L.
Definition A := one-c (1#3)*L*L.
Definition Cn := Jn-c (1#3)*L*L*F.
Definition D := Jn*Jn-c (2#3)*L*L.
Definition pol := c (1#27)*(c 9-c 12*L+c 6*L*L-L*L*L).
Lemma Fn : Jn*F ≡ one+c (1#6)*L*L*F*F.
Proof.
  assert (H0 : H ≡ L*(c (3#2)-a)) by (rewrite delay_mul;reflexivity).
  pose proof (dilate_mor (2#3) _ _ Arec) as G.
  rewrite H0 in G. unfold normed in *. rewrite !dilate_sum,!dilate_mul,!dilate_sub,
    !dilate_mul,!dilate_sub,!dilate_L,!dilate_c,dilate_one in G.
  unfold F,Jn,normed. transitivity
    (c (4#3)*(dilate (2#3) a-
      (c (3#4)+c (2#3)*L*(c (1#2)*(dilate (2#3) a*
       (one-c (2#3)*L*(c (3#2)-dilate (2#3) a))))))+
     (one+c (1#6)*L*L*(c (4#3)*dilate (2#3) a)*(c (4#3)*dilate (2#3) a))).
  - ring.
  - rewrite G at 1. ring.
Qed.
Lemma discriminant : Cn*Cn ≡ D.
Proof.
  unfold Cn,D.
  transitivity (Jn*Jn-c (2#3)*L*L*(Jn*F-c (1#6)*L*L*F*F)); [ring|].
  rewrite Fn. ring.
Qed.

Definition reci (p:ser) := fixed (fun q=> one-delay (tail p*q)).
Lemma inv_step p : guarded (fun q=> one-delay (tail p*q)).
Proof.
  intros n q t G [|i] N; [reflexivity|]. unfold sub,add,opp. cbn [delay].
  f_equal. f_equal. apply (mul_prefix n); [unfold prefix;intros;reflexivity|assumption|lia].
Qed.
Lemma inv p : p O==1 -> p*reci p ≡ one.
Proof.
  intro G. assert (H0:reci p ≡ one-L*(tail p*reci p)).
  { rewrite delay_mul. intro i. unfold reci. rewrite (unfold_fixed _ (inv_step p) i) at 1.
    reflexivity. }
  assert (J0:p ≡ one+L*tail p).
  { transitivity (c (p O)+L*tail p); [apply next|rewrite G;reflexivity]. }
  transitivity (reci p+L*(tail p*reci p)).
  - rewrite J0 at 1. ring.
  - rewrite H0 at 1. ring.
Qed.
Definition g := reci Cn.
Definition v := A*g-one.
Definition B := pol*g*g*g.
Lemma cinv : Cn*g ≡ one.
Proof. apply inv. reflexivity. Qed.
Lemma dF : Cn*deriv F ≡ (c (1#3)*L*F-deriv Jn)*F.
Proof.
  pose proof (deriv_mor _ _ Fn) as R.
  rewrite !d_sum,!d_product,!d_L,!d_one in R.
  unfold Cn. transitivity
    (deriv Jn*F+Jn*deriv F-c (1#3)*L*L*F*deriv F-deriv Jn*F); [ring|].
  rewrite R. ring.
Qed.
Lemma logF : theta F ≡ v*F.
Proof.
  assert (V:Cn*theta F ≡ (A-Cn)*F).
  { rewrite theta_d.
    transitivity (L*(Cn*deriv F)); [ring|]. rewrite dF.
    unfold Cn,A,Jn. rewrite !d_sum,!d_sub,!d_product,!d_L,!d_one. ring. }
  unfold v. transitivity (g*(Cn*theta F)).
  - transitivity (Cn*g*theta F); [rewrite cinv;ring|ring].
  - rewrite V. transitivity (A*g*F-Cn*g*F); [ring|rewrite cinv;ring].
Qed.
Lemma dv : deriv v ≡ (one-L)*B.
Proof.
  assert (I:deriv g ≡ -deriv Cn*g*g).
  { pose proof (deriv_mor _ _ cinv) as U.
    rewrite d_product,d_one in U.
    transitivity (g*(deriv Cn*g+Cn*deriv g)-deriv Cn*g*g).
    - transitivity (Cn*g*deriv g); [rewrite cinv;ring|ring].
    - rewrite U. ring. }
  assert (D0:deriv D ≡ c 2*Cn*deriv Cn).
  { rewrite <-discriminant,d_product. ring. }
  assert (R : deriv A*D-c (1#2)*A*deriv D ≡ (one-L)*pol).
  { unfold D,Jn,A,pol. repeat first [rewrite d_sum|rewrite d_sub|rewrite d_product|
      rewrite d_L|rewrite d_one|rewrite d_c]. ring. }
  unfold v,B.
  transitivity ((deriv A*D-c (1#2)*A*deriv D)*g*g*g); [|rewrite R;ring].
  rewrite d_sub,d_one,d_product,I,D0,<-discriminant.
  transitivity (deriv A*g*(Cn*g)*(Cn*g)-A*deriv Cn*g*g*(Cn*g)).
  - rewrite cinv. ring.
  - ring.
Qed.
End Angular27.

Module Energy27.
Import QArith Lqa ZArith Lia Morphisms.
Import Series27 Transfer27 Cone27 Wave27 Wave2_27 D27 Angular27.
Local Open Scope Q_scope.
Fixpoint sum (n:nat) (p:ser) : Q :=
  match n with O=>0 | S i=>sum i p+p i end.
Lemma sum_eq n p q : (forall j,(j<n)%nat -> p j==q j) -> sum n p==sum n q.
Proof. induction n; intro H0; [reflexivity|]. cbn [sum]. rewrite IHn,(H0 n) by (auto;intros;apply H0;lia). reflexivity. Qed.
Lemma sum_zero n p : (forall i,(i<n)%nat -> p i==0) -> sum n p==0.
Proof.
  induction n;[reflexivity|]. intros H0. cbn [sum].
  rewrite (H0 n ltac:(lia)),(IHn ltac:(intros;apply H0;lia)). ring.
Qed.

Definition ip n (p q:ser) := sum n (fun i=>p i*q i).
Definition energy (n:nat) f h := ip n h (mul f h).
Definition strong f := forall n h, 0<h O -> 0<energy (S n) f h.
Definition weak f := forall n h, 0<=energy n f h.
Definition form v := sub (tail v) (delay v).
Lemma ip_sym n p q : ip n p q==ip n q p.
Proof. apply sum_eq; intros; ring. Qed.
Lemma ip_eq n p q r t : p≡q -> r≡t -> ip n p r==ip n q t.
Proof. intros E F. apply sum_eq; intros; now rewrite (E _),(F _). Qed.
Lemma ip_sum n p q r : ip n p (add q r)==ip n p q+ip n p r.
Proof. induction n;[reflexivity|]. unfold ip in *. cbn [sum]. rewrite IHn. unfold add. ring. Qed.
Lemma ip_scale n p x q : ip n p (scale x q)==x*ip n p q.
Proof. induction n; [unfold ip;cbn [sum];ring|]. unfold ip in *. cbn [sum]. rewrite IHn. unfold scale. ring. Qed.
Lemma en_eq {n f g h} : f≡g -> energy n f h==energy n g h.
Proof. intro E. apply ip_eq; [reflexivity|now rewrite E]. Qed.
Lemma en_sum n f g h : energy n (add f g) h==energy n f h+energy n g h.
Proof. unfold energy. rewrite (ip_eq _ h h _ _ (reflexivity h) (dist_r _ _ _)). apply ip_sum. Qed.
Lemma en_scale n x f h : energy n (scale x f) h==x*energy n f h.
Proof. unfold energy. rewrite (ip_eq _ h h _ _ (reflexivity h) (scaled)). apply ip_scale. Qed.

#[global] Instance tail_mor : Proper (same ==> same) tail.
Proof. intros p q E i. exact (E (S i)). Qed.
Local Open Scope fps_scope.
Lemma telescope {h v} : v O==0 ->
  theta ((one-L)*h) ≡ v*((one-L)*h) ->
  (one+form v)*h ≡ h+theta ((one-L)*h)+tail (theta ((one-L)*h)).
Proof.
  intros V R. rewrite R.
  assert (E:v*((one-L)*h) ≡ v*h-L*(v*h)) by ring.
  rewrite E.
  assert (T:tail (v*h-L*(v*h)) ≡ tail v*h-v*h).
  { rewrite delay_mul. unfold sub,add,opp. intro i. unfold tail. cbn [delay mul].
    rewrite V. unfold tail. ring. }
  rewrite T. unfold form. rewrite <-delay_mul. ring.
Qed.
Local Close Scope fps_scope.

Lemma balance {h v n} : v O==0 ->
  theta (mul (sub one L) h) ≡ mul v (mul (sub one L) h) ->
  energy (S n) (add one (form v)) h == qn (S n)*h n*h (S n).
Proof.
  intros V R. pose proof (telescope V R) as E.
  assert (K:mul (sub one L) h ≡ sub h (delay h)) by (rewrite <-delay_mul;ring).
  rewrite K in E. unfold energy.
  rewrite (ip_eq _ h h _ _ (reflexivity h) E). unfold ip.
  induction n as [|n IH].
  - cbn [sum]. unfold add,tail,theta,sub,opp,add. cbn [delay]. rewrite qnS,qn0. ring.
  - unfold sum at 1. fold sum. rewrite IH. unfold add,tail,theta,sub,opp,add.
    cbn [delay]. rewrite (qnS (S n)). ring.
Qed.

Theorem launch {h v} : v O==0 ->
  theta (mul (sub one L) h) ≡ mul v (mul (sub one L) h) ->
  0<h O -> strong (add one (form v)) -> pos h.
Proof.
  intros V H0 B C0. assert (A:forall i,0<h i).
  { intro i. induction i as [|i IH]; [assumption|].
    specialize (C0 i h B). rewrite (balance V H0) in C0.
    assert (0<qn (S i)*h i) by (apply Qmult_lt_0_compat; [apply qn_pos|assumption]).
    nra. }
  intro i. specialize (A i). lra.
Qed.

End Energy27.

Module Cov27.
Import QArith Lqa ZArith Lia Morphisms Qabs List.
Import Series27 Transfer27 Cone27 D27 Energy27 HNorm27 ListNotations.
Local Open Scope Q_scope.

Lemma sum_pos n p : (forall j,(j<n)%nat -> 0<=p j) -> 0<=sum n p.
Proof.
  induction n; intro H0; [apply Qle_refl|]. cbn [sum]. apply qplus;[apply IHn|];intros;apply H0;lia.
Qed.
Lemma sum_wide n k p : (n<=k)%nat ->
  (forall i,(n<=i<k)%nat -> p i==0) -> sum k p==sum n p.
Proof.
  induction 1 as [|m L IHle]; [reflexivity|]. intro H0. cbn [sum].
  rewrite (H0 m ltac:(lia)),(IHle ltac:(intros;apply H0;lia)). ring.
Qed.
Lemma sum_abs n p :
  Qabs (sum n p)<=sum n (fun i=>Qabs (p i)).
Proof.
  induction n; [apply Qle_refl|]. cbn [sum]. eapply Qle_trans; [apply Qabs_triangle|].
  apply Qplus_le_compat;[exact IHn|apply Qle_refl].
Qed.

Definition short n (p:ser) := forall j,(n<=j)%nat -> p j==0.
Definition take n (p:ser) : ser := fun j=> if (j <? n)%nat then p j else 0.
Fixpoint shift (n:nat) (p:ser) : ser :=
  match n with O=>p | S j=>delay (shift j p) end.
Definition corr n p k := ip n p (shift k p).
Definition dev p d := sub p (shift d p).
Definition delta (a:ser) d :=
  fun k : nat => 2*a k - a (d+k)%nat - a (k-d+(d-k))%nat.

Lemma take_short n p : short n (take n p).
Proof. intros i I. unfold take. apply Nat.ltb_ge in I. now rewrite I. Qed.
Lemma take_eq n p : prefix n (take n p) p.
Proof. intros i I. unfold take. apply Nat.ltb_lt in I. now rewrite I. Qed.
Lemma use_take n f p : energy n f p==energy n f (take n p).
Proof.
  apply sum_eq. intros i I.
  rewrite (mul_prefix n f f (take n p) p ltac:(intros j _;reflexivity) (take_eq n p) i I).
  now rewrite (take_eq n p _ I).
Qed.
Lemma shift_short n p d : short n p -> short (d+n) (shift d p).
Proof.
  intros A i J. induction d as [|d IH] in i,J|-*;[apply A;lia|].
  destruct i;[lia|]. apply (IH i). lia.
Qed.
Lemma shift_0 i j p : (j<i)%nat -> shift i p j==0.
Proof. induction i in j|-*;[lia|]. destruct j;[reflexivity|]. intro J. apply (IHi j);lia. Qed.
Lemma dev_short n p d : short n p -> short (d+n) (dev p d).
Proof.
  intros H0 i I. unfold dev,sub,add,opp. rewrite (H0 i ltac:(lia)),(shift_short n p d H0 i I). ring.
Qed.
Lemma corr_short n p : short n (corr n p).
Proof.
  intros i I. apply sum_zero. intros j J. rewrite shift_0 by lia. ring.
Qed.
Lemma positive_sq n p : 0<=ip n p p.
Proof. apply sum_pos. intros; nra. Qed.
Lemma ip_wide n m p q : short n p -> (n<=m)%nat -> ip m p q==ip n p q.
Proof.
  intros H0 M. apply sum_wide; [exact M|].
  intros i I. rewrite (H0 i ltac:(lia)). ring.
Qed.
Lemma ip_move n p q : ip (S n) (delay p) (delay q)==ip n p q.
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (ip (S n) (delay p) (delay q)+p n*q n==ip n p q+p n*q n).
  now rewrite IH.
Qed.
Lemma ip_sub n p q r : ip n p (sub q r)==ip n p q-ip n p r.
Proof. induction n;[reflexivity|]. unfold ip in *. cbn [sum]. rewrite IHn. unfold sub,add,opp. ring. Qed.
Lemma ip_left_sub n p q r : ip n (sub p q) r==ip n p r-ip n q r.
Proof. rewrite ip_sym,ip_sub,(ip_sym _ r p),(ip_sym _ r q). reflexivity. Qed.

Lemma cross n p d k : short n p ->
  ip (d+n) (shift d p) (shift k p)==corr n p (k-d+(d-k)).
Proof.
  intro H0. induction d as [|d IH] in k|-*.
  - replace (k-0+(0-k))%nat with k by lia. reflexivity.
  - destruct k.
    + replace (0-S d+(S d-0))%nat with (S d) by lia.
      rewrite ip_sym. apply ip_wide; [assumption|lia].
    + cbn [shift Nat.add]. rewrite ip_move. apply IH.
Qed.
Lemma self_cross n p d : short n p -> ip (d+n) (shift d p) (shift d p)==ip n p p.
Proof.
  intro H0. rewrite cross by assumption.
  replace (d-d+(d-d))%nat with O by lia. reflexivity.
Qed.
Lemma shift_dev d k p : shift k (dev p d) ≡ sub (shift k p) (shift (k+d) p).
Proof.
  induction k as [|k IH];[reflexivity|]. intros [|i];[reflexivity|].
  apply (IH i).
Qed.
Lemma corr_dev n p d k : short n p ->
  corr (d+n) (dev p d) k==delta (corr n p) d k.
Proof.
  intro A. unfold corr at 1. rewrite (ip_eq _ _ _ _ _ (reflexivity (dev p d)) (shift_dev d k p)).
  unfold dev. rewrite ip_left_sub,!ip_sub.
  rewrite !(ip_wide n (d+n) p _ A ltac:(lia)).
  rewrite !(cross _ _ _ _ A).
  replace (k+d-d+(d-(k+d)))%nat with k by lia.
  replace (k+d)%nat with (d+k)%nat by lia.
  unfold delta,corr. ring.
Qed.
Lemma corr_max n p k : short n p -> Qabs (corr n p k)<=corr n p O.
Proof.
  intro A. pose proof (positive_sq (k+n) (dev p k)) as B.
  unfold dev in B. rewrite ip_left_sub,!ip_sub in B.
  rewrite (ip_sym _ (shift k p) p), !(ip_wide n (k+n) p _ A ltac:(lia)),self_cross in B by assumption.
  pose proof (positive_sq (k+n) (add p (shift k p))) as D.
  rewrite !ip_sum,(ip_sym _ (add p (shift k p)) p),
    (ip_sym _ (add p (shift k p)) (shift k p)),!ip_sum in D.
  rewrite (ip_sym _ (shift k p) p), !(ip_wide n (k+n) p _ A ltac:(lia)),self_cross in D by assumption.
  apply Qabs_Qle_condition. change (-ip n p p <= ip n p (shift k p) <= ip n p p).
  split; lra.
Qed.
End Cov27.

Module Gram27.
Import QArith Lqa ZArith Lia Morphisms Qabs List.
Import Series27 D27 Energy27 Cov27 HNorm27 ListNotations.
Local Open Scope Q_scope.

Lemma shift_eq n p q : p≡q -> shift n p ≡ shift n q.
Proof. intro E. induction n; [exact E|]. apply delay_respects. exact IHn. Qed.
Lemma shift_plus n p q : shift n (add p q) ≡ add (shift n p) (shift n q).
Proof.
  induction n; [reflexivity|]. intros [|i]; [reflexivity|apply (IHn i)].
Qed.
Lemma shift_scale n x p : shift n (scale x p) ≡ scale x (shift n p).
Proof.
  induction n; [reflexivity|]. intros [|i]; [change (0==x*0);ring|apply (IHn i)].
Qed.
Lemma shift_more d p : shift d (delay p) = shift (S d) p.
Proof. induction d;[reflexivity|]. cbn [shift]. now rewrite IHd. Qed.
Lemma sum_head n p : sum (S n) p==p O+sum n (tail p).
Proof.
  induction n as [|n IH];[cbn [sum];ring|].
  change (sum (S n) p+p (S n)==p O+(sum n (tail p)+p (S n))). rewrite IH. ring.
Qed.
Lemma products f p : mul f p ≡ add (scale (f O) p) (delay (mul (tail f) p)).
Proof. intros [|i];[change (f O*p O==f O*p O+0);ring|reflexivity]. Qed.
Lemma energy_shift n f p d k : (n<=d+k)%nat ->
  ip n p (shift d (mul f p))==ip k f (fun i=>corr n p (d+i)).
Proof.
  induction k as [|k IH] in f,d|-*; intro G.
  - apply sum_zero. intros i I. rewrite shift_0 by lia. ring.
  - rewrite (ip_eq _ _ _ _ _ (reflexivity p) (shift_eq d _ _ (products f p))).
    rewrite (ip_eq _ _ _ _ _ (reflexivity p) (shift_plus d _ _)),ip_sum.
    rewrite (ip_eq _ _ _ _ _ (reflexivity p) (shift_scale d _ _)),ip_scale.
    rewrite shift_more,(IH (tail f) (S d) ltac:(lia)).
    unfold ip at 3. rewrite sum_head,Nat.add_0_r.
    apply Qplus_comp; [reflexivity|]. apply sum_eq. intros i I. unfold tail.
    now rewrite Nat.add_succ_r,Nat.add_succ_l.
Qed.
Lemma energy_corr n f p k : (n<=k)%nat ->
  energy n f p==ip k f (corr n p).
Proof. apply (energy_shift n f p O k). Qed.
Lemma energy_trim n f p k : short k f ->
  energy n f p==ip k f (corr n p).
Proof.
  intro S0. rewrite (energy_corr n f p (n+k) ltac:(lia)). apply ip_wide; [assumption|lia].
Qed.

(* An explicit square factor generates a nonnegative Toeplitz form.
   Only correlations at nonnegative shifts need to be stored. *)
Fixpoint square (u:list Q) : list Q :=
  match u with []=>[]
  | x::t=>psum ((x*x)::(map (Qmult (2*x)) t)) (square t)
  end.
Lemma sq_next x t :
  poly (square (x::t)) ≡
  add (add (constant (x*x)) (scale (2*x) (delay (poly t)))) (poly (square t)).
Proof.
  cbn [square]. rewrite psum_ok,pcons,pscale.
  apply add_respects; [|reflexivity]. apply add_respects; [reflexivity|].
  intros [|i]; [change (0==2*x*0);ring|reflexivity].
Qed.
Lemma sumsq n p x q :
  ip n (add (scale x p) q) (add (scale x p) q) ==
  x*x*ip n p p+2*x*ip n p q+ip n q q.
Proof. induction n; unfold ip in *; cbn [sum]; [ring|]. rewrite IHn. unfold add,scale. ring. Qed.
Lemma square_ok n p u : short n p ->
  energy n (poly (square u)) p==
  ip (length u+n) (mul (poly u) p) (mul (poly u) p).
Proof.
  intro S0. induction u as [|x t IH].
  - rewrite (en_eq pnil). unfold energy.
    assert (E:mul zero p≡zero) by ring.
    rewrite (ip_eq _ _ _ _ _ (reflexivity p) E).
    assert (G:mul (poly []) p ≡zero) by (rewrite pnil;ring).
    rewrite (ip_eq _ _ _ _ _ G G). cbn [length Nat.add]. apply sum_eq.
    intros [|i] I; unfold zero; cbn [constant];ring.
  - rewrite (en_eq (sq_next x t)),!en_sum,IH,en_scale.
    assert (U:mul (poly (x::t)) p≡add (scale x p) (delay (mul (poly t) p))).
    { rewrite pcons,<-const_mul,<- !delay_mul. ring. }
    rewrite (ip_eq _ _ _ _ _ U U). cbn [length Nat.add].
    rewrite sumsq,ip_move,!(ip_wide n (S (length t+n)) p _ S0 ltac:(lia)).
    unfold energy. rewrite (ip_eq _ _ _ _ _ (reflexivity p) (const_mul _ _)),ip_scale.
    assert (D:mul (delay (poly t)) p≡delay (mul (poly t) p)) by (rewrite <- !delay_mul;ring).
    rewrite (ip_eq _ _ _ _ _ (reflexivity p) D). ring.
Qed.
Lemma square_weak n p u : 0<=energy n (poly (square u)) p.
Proof. rewrite use_take,square_ok by apply take_short. apply positive_sq. Qed.
End Gram27.

Module Delta27.
Import QArith Lqa ZArith Lia Morphisms Qabs List.
Import Series27 D27 Energy27 Cov27 Gram27 HNorm27 ListNotations.
Local Open Scope Q_scope.

Definition edge (C:ser) i := C i-C (S (S i)).
Definition width (C:ser) i := edge C i / qn (S i).
Definition chord (C:ser) := sub (width C) (tail (width C)).
Lemma tail_short n p : short n p -> short n (tail p).
Proof. unfold short,tail. intros A i I. apply A. lia. Qed.
Lemma width_short n C : short n C -> short n (width C).
Proof.
  intros H0 i I. unfold width,edge. rewrite (H0 i I),(H0 (S (S i)) ltac:(lia)).
  unfold Qdiv. ring.
Qed.
Lemma ip_delay n p C : short n C -> ip n (delay p) C==ip n p (tail C).
Proof.
  intro H0. rewrite ip_sym,<- (ip_wide n (S n) _ _ H0 ltac:(lia)),ip_sym.
  unfold ip. rewrite sum_head. unfold tail. cbn [delay]. ring.
Qed.
Lemma edge_form n p C : p O==0 -> short n C ->
  ip n (form p) C == ip n (deriv p) (width C).
Proof.
  intros Z H0. unfold form. rewrite ip_left_sub,ip_delay by assumption.
  assert (B:p ≡ delay (tail p)) by (intros [|i]; [exact Z|reflexivity]).
  rewrite (ip_eq n p _ _ _ B (reflexivity (tail C))),ip_delay by now apply tail_short.
  rewrite ip_sym,(ip_sym n (tail p) (tail (tail C))),<-ip_left_sub.
  apply sum_eq. intros i I. unfold sub,add,opp,tail,deriv,width,edge.
  pose proof (qn_pos i). field. lra.
Qed.
Lemma d_form {n p b C} : p O==0 -> short n C ->
  deriv p ≡ sub b (delay b) ->
  ip n (form p) C==ip n b (chord C).
Proof.
  intros Z H0 E. rewrite edge_form by assumption.
  rewrite (ip_eq n _ _ _ _ E (reflexivity (width C))),ip_left_sub,ip_delay by now apply width_short.
  unfold chord. now rewrite ip_sub.
Qed.

Lemma delta_cauchy n p d k : short n p ->
  Qabs (delta (corr n p) d k)<=delta (corr n p) d O.
Proof.
  intro H0. rewrite <-!(corr_dev _ _ _ _ H0). apply corr_max. now apply dev_short.
Qed.
Lemma dev1 n p i : short n p ->
  Qabs (delta (delta (corr n p) 2) 1 i)<=delta (delta (corr n p) 2) 1 O.
Proof.
  intro H0. pose proof (delta_cauchy (2+n)%nat (dev p 2) 1%nat i (dev_short _ _ _ H0)).
  unfold delta in H1. rewrite !(corr_dev n p 2 _ H0) in H1. exact H1.
Qed.

(* A discrete second derivative bound, with no use of real or
   complex analysis: the covariances are those of a finite vector. *)
Lemma decay (R:ser) :
  (forall j,Qabs (delta R 1 j)<=delta R 1 O) ->
  forall i, R i-R (S i)<=(qn i+(1#2))*delta R 1 O /\
    R O-R i<=(1#2)*qn i*qn i*delta R 1 O.
Proof.
  intro H0. induction i as [|i [IH J]].
  - change (R O-R 1%nat<=(0+(1#2))*(2*R O-R 1%nat-R 1%nat) /\
      R O-R O<=(1#2)*0*0*delta R 1 O). split; lra.
  - specialize (H0 (S i)). apply Qabs_Qle_condition in H0. destruct H0 as [_ V].
    unfold delta at 1 in V. replace (S i-1+(1-S i))%nat with i in V by lia.
    change (2*R (S i)-R (S (S i))-R i<=delta R 1 O) in V.
    rewrite qnS. split; nra.
Qed.

Lemma edge_step C i :
  edge C (S (S i))==edge C i+delta C 2 (S (S i)).
Proof.
  unfold edge,delta. replace (S (S i)-2+(2-S (S i)))%nat with i by lia.
  cbn [Nat.add]. ring.
Qed.
Lemma quadratic (C:ser) :
  let R := delta C 2 in let D := delta R 1 O in
  0<=D -> (forall i,Qabs (R i)<=R O) -> (forall i,Qabs (delta R 1 i)<=D) ->
  forall k, 0<=(1#2)*qn (S k)*R O-edge C k <=
    (1#2)*qn (S k)*(qn k*qn k)*D.
Proof.
  intros R D N A B k. induction k using lt_wf_ind.
  destruct k as [|[|i]].
  - change (0<=(1#2)*1*(2*C O-C 2%nat-C 2%nat)-(C O-C 2%nat)
      <=(1#2)*1*(0*0)*D). split; lra.
  - pose proof (proj2 (decay R B 1)) as G.
    specialize (A 1%nat). apply Qabs_Qle_condition in A.
    assert (T:edge C 1==R 1%nat).
    { change (C 1%nat-C 3%nat==2*C 1%nat-C 3%nat-C 1%nat). ring. }
    rewrite T. change (qn 1%nat) with 1 in *. change (qn 2%nat) with 2.
    fold D in G. split; lra.
  - specialize (H0 i ltac:(lia)).
    assert (E:edge C (S (S i))==edge C i+R (S (S i))) by apply edge_step.
    rewrite E.
    pose proof (proj2 (decay R B (S (S i)))) as G. fold D in G.
    specialize (A (S (S i))). apply Qabs_Qle_condition in A.
    assert (M:qn i*qn i*D<=qn (S (S i))*qn (S (S i))*D).
    { apply Qmult_le_compat_r; [rewrite !qnS; pose proof (qn_nneg i);nra|assumption]. }
    assert (K:qn (S i)*(qn i*qn i*D)<=qn (S i)*(qn (S (S i))*qn (S (S i))*D))
      by (apply mul_le_l; [apply qn_nneg|assumption]).
    assert (0<=qn (S (S i))*qn (S (S i))*D) by nra.
    assert (J:qn (S (S (S i)))==2+qn (S i)) by (rewrite !qnS;ring).
    rewrite J. split; lra.
Qed.
Lemma width_bound C :
  let R := delta C 2 in let D := delta R 1 O in
  0<=D -> (forall i,Qabs (R i)<=R O) -> (forall i,Qabs (delta R 1 i)<=D) ->
  forall k, 0<=(1#2)*R O-width C k<=(1#2)*qn k*qn k*D.
Proof.
  intros R D N A B k. pose proof (quadratic C N A B k) as G. fold R D in G.
  pose proof (qn_pos k) as P.
  assert (E:qn (S k)*width C k==edge C k) by (unfold width;field;lra).
  split; nra.
Qed.
Lemma chord_bound n p k : short n p ->
  let C := corr n p in let D:=delta (delta C 2) 1 O in
  Qabs (chord C k)<=(1#2)*qn (S k)*qn (S k)*D.
Proof.
  intros A C D. pose proof (dev1 n p O A) as N.
  pose proof (Qabs_nonneg D). fold C D in N.
  assert (NN:0<=D) by lra.
  assert (J:forall i, Qabs (delta C 2 i)<=delta C 2 O)
    by (intro i; apply delta_cauchy; assumption).
  assert (P:forall i, Qabs (delta (delta C 2) 1 i)<=D) by (intro i;now apply dev1).
  pose proof (width_bound C NN J P k) as G.
  pose proof (width_bound C NN J P (S k)) as U. fold D in G,U.
  assert (K:qn k*qn k*D<=qn (S k)*qn (S k)*D).
  { apply Qmult_le_compat_r; [rewrite qnS;pose proof (qn_nneg k);nra|assumption]. }
  apply Qabs_Qle_condition. unfold chord,sub,add,opp,tail. split; lra.
Qed.
End Delta27.

Module Perturb27.
Import QArith Lqa ZArith Lia Morphisms Qabs List.
Import Series27 D27 Wave27 Energy27 Cov27 Gram27 Delta27 HNorm27 ListNotations.
Local Open Scope Q_scope.
Definition marker := poly [4;-2;-4;2].
Lemma marker_value n p :
  energy n marker p == delta (delta (corr n p) 2) 1 O.
Proof.
  assert (A:short 4 marker).
  { intros i I. unfold marker,poly. rewrite nth_overflow by assumption. reflexivity. }
  rewrite energy_trim by exact A.
  change (0+4*corr n p O+(-2)*corr n p 1%nat+(-4)*corr n p 2%nat+2*corr n p 3%nat==
    2*(2*corr n p O-corr n p 2%nat-corr n p 2%nat)
     -(2*corr n p 1%nat-corr n p 3%nat-corr n p 1%nat)
     -(2*corr n p 1%nat-corr n p 3%nat-corr n p 1%nat)).
  ring.
Qed.
Lemma marker_pos {n p} : short n p -> 0<=energy n marker p.
Proof.
  intro A. rewrite marker_value. pose proof (dev1 n p O A).
  eapply Qle_trans; [apply Qabs_nonneg|eassumption].
Qed.
Lemma one_value n p : energy n one p==ip n p p.
Proof. apply ip_eq;[reflexivity|ring]. Qed.
Lemma one_ge n p : 0<=energy n one p.
Proof. rewrite one_value. apply positive_sq. Qed.
Lemma one_strict n p : 0<p O -> 0<energy (S n) one p.
Proof.
  intro P. rewrite one_value. unfold ip. rewrite sum_head.
  pose proof (positive_sq n (tail p)) as A.
  change (0<p O*p O+ip n (tail p) (tail p)). nra.
Qed.
Lemma ipg n p f w b :
  0<=w -> 0<=b -> (forall i,Qabs (f i)<=b*geom w i) ->
  Qabs (ip n p f)<=b*norm w n p.
Proof.
  intros W B0 H0. unfold ip. eapply Qle_trans; [apply sum_abs|].
  induction n in p,f,b,H0,B0|-*; [cbn [sum norm];lra|].
  rewrite sum_head. cbn [norm]. rewrite Qabs_Qmult.
  assert (K: forall i,Qabs (tail f i)<=b*w*geom w i).
  { intro i. specialize (H0 (S i)). cbn [geom] in H0. unfold tail. lra. }
  specialize (IHn (tail p) (tail f) (b*w) ltac:(apply Qmult_le_0_compat;assumption) K).
  specialize (H0 O). cbn [geom] in H0.
  pose proof (Qabs_nonneg (p O)).
  change (Qabs (p O)*Qabs (f O)+sum n (fun i=>Qabs (tail p i*tail f i))
    <=b*(Qabs (p O)+w*norm w n (tail p))). nra.
Qed.

Lemma en_abs n f p : short n p ->
  Qabs (energy n f p)<=energy n one p*norm 1 n f.
Proof.
  intro A. rewrite one_value,(energy_corr n f p n ltac:(lia)).
  apply ipg; [lra|apply positive_sq|]. intro i.
  assert (geom 1 i==1) by (induction i;[reflexivity|cbn [geom];rewrite IHi;ring]).
  rewrite H0. rewrite Qmult_1_r. now apply corr_max.
Qed.
Lemma qgrow i : (1#2)*qn (S i)*qn (S i)<=25*geom (6#5) i.
Proof.
  induction i as [|i IH]; [vm_compute;discriminate|].
  destruct (le_dec 11 i) as [E|E].
  - assert (11<=qn i).
    { change (inject_Z 11<=inject_Z (Z.of_nat i)). rewrite <- Zle_Qle;lia. }
    rewrite !qnS in *. cbn [geom]. nra.
  - destruct i as [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]];
      [vm_compute;discriminate..|lia].
Qed.
Lemma relative {n p v B} :
  short n p -> v O==0 -> deriv v ≡ sub B (delay B) ->
  Qabs (energy n (form v) p)<=25*energy n marker p*norm (6#5) n B.
Proof.
  intros A Z E. rewrite (energy_corr n _ p n ltac:(lia)).
  rewrite (d_form Z (corr_short n p) E).
  pose proof (marker_pos A) as D.
  apply ipg; [lra|lra|]. intro i.
  eapply Qle_trans; [apply chord_bound;assumption|].
  rewrite <-marker_value. pose proof (qgrow i). nra.
Qed.

Lemma en_diff n f g p : energy n (sub f g) p==energy n f p-energy n g p.
Proof.
  assert (E:sub f g ≡ add f (scale (-1) g)).
  { rewrite <-const_mul. ring. }
  rewrite (en_eq E),en_sum,en_scale. ring.
Qed.
Lemma form_diff f g : form (sub f g) ≡ sub (form f) (form g).
Proof.
  intros [|i]; unfold form,tail,sub,add,opp; cbn [delay];unfold sub,add,opp;ring.
Qed.
Lemma form_add f g : form (add f g) ≡ add (form f) (form g).
Proof.
  intros [|i]; unfold form,tail,sub,add,opp; cbn [delay];unfold add;ring.
Qed.
Lemma form_scale x f : form (scale x f) ≡ scale x (form f).
Proof.
  intros [|i]; unfold form,tail,sub,add,opp,scale;cbn [delay];unfold scale;ring.
Qed.
Lemma form_norm n v : v O==0 ->
  norm 1 n (form v)<=2*norm 1 (S n) v.
Proof.
  intro Z.
  assert (E:form v ≡ add (tail v) (scale (-1) (delay v))).
  { unfold form. rewrite <-const_mul. ring. }
  rewrite E. eapply Qle_trans; [apply norm_add; lra|].
  rewrite norm_scale.
  pose proof (norm_mono 1 ltac:(lra) n (delay v)) as A.
  rewrite norm_delay in A. pose proof (norm_mono 1 ltac:(lra) n v) as B0.
  cbn [norm] in B0|-*. rewrite Z in *. change (Qabs (-1)) with 1 in *.
  change (Qabs 0) with 0 in *. lra.
Qed.
End Perturb27.

Module Pulse27.
Import QArith Lqa ZArith Lia Morphisms.
Import Series27 Transfer27 Cone27 Wave27 Wave2_27 D27 Angular27 Energy27.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Notation b := (47#50).
Local Open Scope fps_scope.
Definition Tn := normed T.
Definition Zn := normed grow.
Definition w := theta Tn*Zn-c b*L*geom b.
Definition kernel (u:nat) := c (qn u)*v+w.
Definition pulse (u:nat) := normed (power u*packet).

Lemma normed_mul p q : normed (p*q) ≡ normed p*normed q.
Proof. apply dilate_mul. Qed.
Lemma normed_inv : (one-Tn)*Zn ≡ one.
Proof.
  pose proof (dilate_mor (2#3) _ _ grow_inv) as G.
  now rewrite dilate_mul,dilate_sub,dilate_one in G.
Qed.
Lemma step0 : normed wave*(one-L) ≡ one-c b*L.
Proof.
  assert (R:wave*(one-delay (c (3#2))) ≡ one-delay (c (141#100))).
  { unfold wave. transitivity
    ((one-delay (c (141#100)))*((one-delay (c (3#2)))*geom (3#2))); [ring|].
    rewrite geometric. ring. }
  rewrite <- !delay_mul in R.
  pose proof (dilate_mor (2#3) _ _ R) as G.
  rewrite dilate_mul,!dilate_sub,!dilate_mul,!dilate_L,!dilate_c,!dilate_one in G.
  transitivity (normed wave*(one-c (2#3)*L*c (3#2))); [ring|].
  unfold normed. rewrite G. ring.
Qed.
Lemma gen : (one-c b*L)*geom b ≡ one.
Proof. rewrite (comm (c b) L),delay_mul. apply geometric. Qed.
Lemma derivative_Z : theta Zn ≡ theta Tn*Zn*Zn.
Proof.
  pose proof (deriv_mor _ _ normed_inv) as E. rewrite d_product,d_sub,d_one in E.
  rewrite !theta_d.
  transitivity (Zn*L*((zero-deriv Tn)*Zn+(one-Tn)*deriv Zn)+L*deriv Tn*Zn*Zn).
  - transitivity ((one-Tn)*Zn*L*deriv Zn); [rewrite normed_inv;ring|ring].
  - rewrite E. ring.
Qed.
Lemma start : theta ((one-L)*normed packet) ≡ w*((one-L)*normed packet).
Proof.
  assert (G:(one-L)*normed packet ≡ (one-c b*L)*Zn).
  { unfold packet,Zn. rewrite normed_mul,<-step0. ring. }
  rewrite G,th_product,derivative_Z.
  assert (E:theta (one-c b*L) ≡ -c b*L).
  { rewrite theta_d,d_sub,d_product,d_L,!d_one. ring. }
  rewrite E. unfold w.
  transitivity (theta Tn*Zn*(one-c b*L)*Zn - c b*L*((one-c b*L)*geom b)*Zn);
    [rewrite gen;ring|ring].
Qed.

Lemma step1 : theta (normed a) ≡ v*(normed a).
Proof.
  assert (A0:normed a ≡ c (3#4)*F) by (unfold F;ring).
  rewrite A0,th_product,logF.
  assert (E:theta (c (3#4)) ≡ zero) by (rewrite theta_d,d_c;ring).
  rewrite E. ring.
Qed.
Lemma pulsation u : theta ((one-L)*pulse u) ≡ kernel u*((one-L)*pulse u).
Proof.
  induction u as [|u IH].
  - assert (E:pulse O ≡ normed packet).
    { unfold pulse,normed. cbn [power]. rewrite dilate_mul,dilate_one. ring. }
    rewrite E,start. unfold kernel. rewrite qn0. change (w*((one-L)*normed packet) ≡
      (zero*v+w)*((one-L)*normed packet)). ring.
  - assert (E:pulse (S u) ≡ normed a*pulse u).
    { unfold pulse. cbn [power]. rewrite !normed_mul. ring. }
    assert (G:(one-L)*pulse (S u) ≡ normed a*((one-L)*pulse u)) by (rewrite E;ring).
    rewrite G,th_product,step1,IH. unfold kernel. rewrite qnS,plus_c. ring.
Qed.
Lemma kernel0 u : kernel u O==0.
Proof.
  assert (V0:v O==0) by reflexivity.
  unfold kernel,w,sub,add,opp. cbn [mul constant]. rewrite V0.
  change (qn u*0+(qn O*Tn O*Zn O+ -(b*0*1))==0)%Q. rewrite qn0. ring.
Qed.
Lemma initial u : (0<pulse u O)%Q.
Proof.
  assert (A0:a O==3#4) by reflexivity.
  assert (P:packet O==1) by reflexivity.
  unfold pulse,normed,dilate. cbn [geom mul]. rewrite P.
  induction u as [|u IH]; [vm_compute;reflexivity|].
  cbn [power mul]. rewrite A0. lra.
Qed.
Lemma apply_energy u : strong (one+form (kernel u)) -> pos (power u*packet).
Proof.
  intro S0. apply (dilate_pos (2#3) _ ltac:(lra)).
  exact (launch (kernel0 u) (pulsation u) (initial u) S0).
Qed.
End Pulse27.

Module IntPoly27.
Import QArith Lqa ZArith Lia Qabs List.
Import Series27 D27 Energy27 Gram27 HNorm27 ListNotations.
Local Open Scope Z_scope.
Definition vec := list Z.
Definition amps (k:Z) (a:vec):vec := map (Z.mul k) a.
Fixpoint plus (a b:vec) : vec :=
  match a,b with
  | [],_ => b | _,[] => a | x::l,y::t => (x+y)::plus l t
  end.
Definition subtr a b := plus a (amps (-1) b).
Fixpoint prod (a b:vec) : vec :=
  match a with
  | []=>[] | x::t => plus (amps x b) (0::prod t b)
  end.
Fixpoint sqr (a:vec) : vec :=
  match a with
  | []=>[] | x::t => plus ((x*x)::amps (2*x) t) (sqr t)
  end.
Fixpoint zd (i:nat) (a:vec) : vec :=
  match a with []=>[] | x::t => (Z.of_nat i*x)::zd (S i) t end.
Definition zv (a:vec) : vec := List.tl a.
Definition formz a := subtr (zv a) (0::a).
Fixpoint zzero (a:vec) :=
  match a with []=>true | x::t=> Z.eqb x 0 && zzero t end.

Local Open Scope Q_scope.
Local Notation q := inject_Z.
Definition vecq (a:vec) := map q a.
Definition raw a := poly (vecq a).
Definition read x a := scale x (raw a).

Lemma raw_cons x t : raw (x::t) ≡ add (constant (q x)) (delay (raw t)).
Proof. apply pcons. Qed.
Lemma raw_delay t : raw (0%Z::t) ≡ delay (raw t).
Proof. apply pshift. Qed.
Lemma raw_empty : raw [] ≡ zero.
Proof. apply pnil. Qed.
Lemma raw_plus a b : raw (plus a b) ≡ add (raw a) (raw b).
Proof.
  induction a as [|x t IH] in b|-*; destruct b as [|y l]; cbn [plus];
    try (rewrite raw_empty;ring).
  intros [|i]; [change (q (x+y)==q x+q y);now rewrite inject_Z_plus|apply IH].
Qed.
Lemma raw_scale k a : raw (amps k a) ≡ scale (q k) (raw a).
Proof.
  induction a as [|x t IH]; intros [|i]; try (change (0==q k*0);ring).
  - change (q (k*x)==q k*q x). now rewrite inject_Z_mult.
  - apply IH.
Qed.
Lemma raw_prod a b : raw (prod a b) ≡ mul (raw a) (raw b).
Proof.
  induction a as [|x t IH]; cbn [prod]; [rewrite raw_empty;ring|].
  rewrite raw_plus,raw_scale,raw_delay,IH. symmetry. apply decomp.
Qed.
Lemma raw_sqr a : raw (sqr a) ≡ poly (square (vecq a)).
Proof.
  induction a as [|x t IH]; [reflexivity|].
  cbn [sqr]. change (raw (plus ((x*x)%Z::amps (2*x) t) (sqr t))≡poly (square (q x::vecq t))).
  rewrite sq_next,raw_plus,raw_cons,raw_scale,IH,!inject_Z_mult.
  apply add_respects; [|reflexivity]. apply add_respects; [reflexivity|].
  intros [|i]; [change (0==2*q x*0);ring|reflexivity].
Qed.
Lemma raw_diff a b : raw (subtr a b) ≡ sub (raw a) (raw b).
Proof.
  unfold subtr. rewrite raw_plus,raw_scale,<-const_mul.
  change (add (raw a) (mul (constant (-1)) (raw b))≡sub (raw a) (raw b)). ring.
Qed.
Lemma raw_0 a : zzero a=true -> raw a ≡ zero.
Proof.
  induction a as [|x t IH];[intros;apply raw_empty|]. cbn [zzero].
  intro E. apply andb_prop in E as [X T]. apply Z.eqb_eq in X. subst.
  rewrite raw_delay,IH by assumption. rewrite <-delay_mul. ring.
Qed.
Lemma raw_eq a b : zzero (subtr a b)=true -> raw a ≡ raw b.
Proof.
  intro E. apply raw_0 in E. rewrite raw_diff in E.
  transitivity (add (sub (raw a) (raw b)) (raw b)); [ring|rewrite E;ring].
Qed.
Lemma raw_zv a : raw (zv a) ≡ tail (raw a).
Proof.
  destruct a;intros [|i];reflexivity.
Qed.
Lemma raw_form a : raw (formz a) ≡ form (raw a).
Proof. unfold formz. rewrite raw_diff,raw_zv,raw_delay. reflexivity. Qed.
Lemma raw_zd i a j : raw (zd i a) j==qn (i+j)*raw a j.
Proof.
  induction a as [|x t IH] in i,j|-*.
  - assert (U:raw [] j==0) by (destruct j;reflexivity).
    cbn [zd]. rewrite U. ring.
  - destruct j.
    + rewrite Nat.add_0_r. change (q (Z.of_nat i*x)==qn i*q x). now rewrite inject_Z_mult.
    + rewrite Nat.add_succ_r. apply (IH (S i) j).
Qed.
Lemma raw_theta a : raw (zd O a) ≡ theta (raw a).
Proof. intros i. apply raw_zd. Qed.
Lemma raw_deriv a : raw (zd 1 (zv a)) ≡ deriv (raw a).
Proof. intro i. rewrite raw_zd,(raw_zv _ _). reflexivity. Qed.
Lemma sqr_nonnegative x a : 0<=x -> weak (read x (sqr a)).
Proof.
  intros P n f. unfold read. rewrite en_scale,(en_eq (raw_sqr a)).
  apply Qmult_le_0_compat; [assumption|apply square_weak].
Qed.
Lemma bound w x a b : 0<=w ->
  Qabs x*pnorm w (vecq a)<=b ->
  forall n,norm w n (read x a)<=b.
Proof.
  intros W K n. unfold read,raw. rewrite norm_scale.
  eapply Qle_trans; [|exact K]. apply mul_le_l; [apply Qabs_nonneg|apply poly_bound;assumption].
Qed.
End IntPoly27.

Module Factors27.
(* Coefficients generated by fibdec_sos.py. No analytic or
   floating-point computation is part of the proof. *)
Import ZArith List.
Import ListNotations.
Definition pp : list Z := [
  2924187903536794;-2883463570568928;-2529739561697637;2974658726358742;
  -796654532342728;-109450784884651;406290493503418;-52658375427216;
  -19561345200330;69796242596423;2616751200677;-3554950419036;
  12319716469004;2378194284338;-588946426425;2136324115521;
  733961292324;-85998832748;356824276532;179216686182;
  -10150260173;56423058789;38904391850;-621876163;
  8230405474;7790740380;134223944;1048281008;
  1458182288;70548570;97963062;255423928;
  20790433;-238309;41496827;5033982;
  -3363977;6096563;1088205;-1185888;
  757380;216209;-307769;61355;
  39848;-69273;-4176;6790;
  -14194;-3631;1050;-2694;
  -1161;141;-251;-384;
  -289]%Z.
Definition qp : list Z := [
  5399219937798;-5110434106779;-4056675507736;4987904841631;
  -1289603938632;-140795543562;718395804527;-47881119632;
  -3107667041;129589856429;1186677527;-22366935426;
  -8879333381;-28481022697;-20293756847;7019677539;
  32248555687;25202881818;22110338174;20016909060;
  19538379687;18159321633;15795049913;13730116921;
  12436083645;11725691099;11578856409;12024426133;
  12699516538;12995510913;12770732628;11895835115;
  11228455722;10661549098;10107019448;9505289195;
  8934590682;8442786782;8023415932;7652448757;
  7312442895;6986159555;6655280200;6310714396;
  5963498935;5625173459;5310421349;5011890088;
  4727220517;4457244945;4204594108;3968642978;
  3746923035;3537170213;3337934599;3148229006;
  2967489052;2795668164;2633008344;2479448035;
  2334671309;2198068787;2069260177;1947935578;
  1833706303;1726104013;1624650086;1528967253;
  1438715172;1353620837;1273407498;1197849813;
  1126693766;1059718315;996669780;937344773;
  881513694;828999531;779585743;733114703;
  689390264;648283320;609618050;573287320;
  539128594;507052623;476906732;448617441;
  422040052;397116236;373707551;351769377;
  331167201;311869063;293742598;276767471;
  260811197;245864000;231791418;218593935;
  206133883;194422416;183318046;172843793;
  162854363;153386632;144292150;135624412;
  127233012;119191471;111348936;103802665;
  96402724;89273732;82267550;75539276;
  68942305;62664106;56557446;50842004;
  45365075;40376302;35710991;31645078;
  27991811;25045004;22582433;20908793;
  19755744;19433543;19615878;20611726;
  22022233;24144601;26493885;29366132;
  32211859;35336906;38085266;40721188;
  42508910;43794882;43874649;43263336;
  41327258;38747715;34941299;30866950;
  25564983;18448086]%Z.

Import Wave2_27 IntPoly27.
Local Open Scope Z_scope.
Definition dm : vec := [9;-6;1;-2;1].
Definition pm : vec := [9;-12;6;-1].
Definition mm : vec := [4;-2;-4;2].
Definition lin : vec := [50;-47].
Definition l47 : vec := [0;47].
Definition t := subtr [10000] taps.
Definition x1 := prod t lin.
Definition y1 := subtr (prod (zd O taps) lin) (prod l47 t).
Definition v1 := plus (sqr pp) (amps 100000000000000000000000000000 mm).

(* The other four vectors follow from these short recurrences. They
   are only hints for the residual and identity checks in Numeric27. *)
Definition near p q := (2*p+q)/(2*q).
Definition dot (l r:vec) := fold_right Z.add 0 (map (fun x=>fst x*snd x) (combine l r)).
Fixpoint root (n:nat) : vec :=
  match n with
  | O => []
  | S k =>
    let u := root k in
    ((nth n dm 0 * 36^Z.of_nat n / 9 - dot u (rev u))/2) :: u
  end.
Definition cc := Eval vm_compute in
  let c := 1 :: rev (root 49) in
  map (fun i=>near (10^16*nth i c 0) (36^Z.of_nat i)) (seq 0 50).
Fixpoint sums (skip:bool) a b (l:vec) :=
  match l with
  | [] => []
  | x::l => (a+x)::sums skip (if skip then b else a+x) (a+x) l
  end.
Definition vp := Eval vm_compute in firstn 56 (0::sums true 0 0 v1).
Definition bp := Eval vm_compute in firstn 54 (sums false 0 0 (zd 1 (zv vp))).

Fixpoint quotient (n:nat) : vec :=
  match n with
  | O => []
  | S i =>
    let u := quotient i in
    near (10^12*nth i y1 0 - dot u (zv x1)) (hd 0 x1) :: u
  end.
Definition wp := Eval vm_compute in rev (quotient 150).
End Factors27.

Module Numeric27.
Import QArith ZArith List Lia Lqa.
Import Series27 Wave2_27 IntPoly27 Factors27 HNorm27 ListNotations.
Local Open Scope Z_scope.
Definition c1 := subtr cc [10000000000000000].
Definition d1 := subtr (amps 100000000000000000000000000000000 dm) (amps 9 (prod cc cc)).
Definition p1 := subtr (amps 100000000000000000000000000000000000000000000000000000000000000000000000000000000 pm) (amps 27 (prod (prod cc cc) (prod cc bp))).
Definition w1 := subtr (amps 1000000000000 y1) (prod x1 wp).
Definition b1 := subtr
  (plus (plus [97000000000000000000000000000000] (amps 300 (sqr pp))) (amps 100000000000000000000 (formz wp)))
  (amps 100000000 (sqr qp)).
Local Open Scope Q_scope.
Ltac finite := apply bound; [lra|vm_compute;discriminate].
Lemma small_c : forall n, norm (6#5) n (read (1#10000000000000000) c1)<=3#4.
Proof. finite. Qed.
Lemma small_b : forall n, norm (6#5) n (read (1#100000000000000000000000000000000) bp)<=5.
Proof. finite. Qed.
Lemma small_d : forall n, norm (6#5) n (read (1#900000000000000000000000000000000) d1)<=1#1000000000.
Proof. finite. Qed.
Lemma small_p : forall n, norm (6#5) n (read (1#2700000000000000000000000000000000000000000000000000000000000000000000000000000000) p1)<=1#2000000.
Proof. finite. Qed.
Lemma small_w : forall n, norm 1 n (read (1#500000000000000000) w1)<=1#5000.
Proof. finite. Qed.
Lemma small_q : forall n, norm 1 n (read (1#100000000000000000000000000000000) b1)<=1#100.
Proof. finite. Qed.
Lemma form_v : raw (formz vp) ≡ raw v1.
Proof. apply raw_eq. vm_compute. reflexivity. Qed.
Lemma diff_v : raw (zd 1 (zv vp)) ≡ raw (subtr bp (0%Z::bp)).
Proof. apply raw_eq. vm_compute. reflexivity. Qed.
End Numeric27.

Module Strong27.
Import QArith Lqa ZArith Lia Morphisms Qabs List.
Import Series27 Cone27 D27 Wave2_27 Angular27 Energy27 Pulse27
  Cov27 Gram27 Delta27 Perturb27 HNorm27 ListNotations.
Local Open Scope Q_scope.
#[global] Instance form_mor : Proper (same ==> same) form.
Proof. intros x y E. unfold form. rewrite E. reflexivity. Qed.

(* Two explicit squares suffice. The first leaves a small nonnegative
   multiple of the marker to pay an error with a double zero at 1.
   The second has ordinary, unweighted slack. *)
Section Approximation.
Variables (pv pw pb:ser) (f q:ser).
Hypotheses (VF: weak f) (VQ: weak q)
           (FV : form pv ≡ add f (scale (1#1000) marker))
           (D0 : pv O==0)
           (DV : deriv pv ≡ sub pb (delay pb))
           (BV : forall n, norm (6#5) n (sub B pb)<=1#25000)
           (W0 : pw O==0)
           (BW : forall n, norm 1 n (sub w pw)<=1#200)
           (BQ : forall n,
              norm 1 n (sub (add (add (constant (97#100)) (scale 300 f)) (form pw)) q)
                  <=1#100).

Lemma first n p : short n p -> energy n f p<=energy n (form v) p.
Proof.
  intro S0. assert (N:sub v pv O==0).
  { unfold sub,add,opp. rewrite D0. assert (v O==0) by reflexivity. rewrite H0. ring. }
  assert (E:deriv (sub v pv) ≡ sub (sub B pb) (delay (sub B pb))).
  { rewrite d_sub,dv,DV,<- !delay_mul. ring. }
  pose proof (relative S0 N E) as R.
  rewrite (en_eq (form_diff v pv)),en_diff,(en_eq FV),en_sum,en_scale in R.
  apply Qabs_Qle_condition in R. pose proof (marker_pos S0).
  specialize (BV n). nra.
Qed.
Lemma offset {n p} : short n p ->
  energy n (form pw) p <=energy n (form w) p+(1#100)*energy n one p.
Proof.
  intro S0. assert (N:sub w pw O==0).
  { unfold sub,add,opp. rewrite W0. assert (w O==0) by reflexivity. rewrite H0. ring. }
  pose proof (form_norm n _ N) as F.
  pose proof (en_abs n (form (sub w pw)) p S0) as G.
  rewrite (en_eq (form_diff w pw)),en_diff in G.
  apply Qabs_Qle_condition in G. specialize (BW (S n)). pose proof (one_ge n p). nra.
Qed.
Lemma second {n p} : short n p ->
  (1#50)*energy n one p <=energy n one p+300*energy n f p+energy n (form pw) p.
Proof.
  intro S0. specialize (BQ n).
  set (r:= sub (add (add (constant (97#100)) (scale 300 f)) (form pw)) q) in *.
  pose proof (en_abs n r p S0) as G.
  assert (L:-(1#100)*energy n one p<=energy n r p).
  { apply Qabs_Qle_condition in G. pose proof (one_ge n p). nra. }
  assert (K:constant (97#100) ≡ scale (97#100) one) by (rewrite <-const_mul;ring).
  unfold r in L. rewrite en_diff,!en_sum,(en_eq K),!en_scale in L.
  specialize (VQ n p). lra.
Qed.
Lemma high u : (300<=u)%nat -> pos (mul (power u) packet).
Proof.
  intro U. apply apply_energy. intros n p P.
  rewrite use_take. set (s:=take (S n) p).
  assert (R:short (S n) s) by apply take_short.
  pose proof (first _ _ R). pose proof (offset R). pose proof (second R).
  pose proof (one_strict n s P). specialize (VF (S n) s).
  assert (300<=qn u).
  { change (inject_Z 300<=inject_Z (Z.of_nat u)). rewrite <- Zle_Qle. lia. }
  assert (I:form (kernel u) ≡ add (scale (qn u) (form v)) (form w)).
  { unfold kernel. rewrite const_mul,form_add,form_scale. reflexivity. }
  rewrite en_sum,(en_eq I),en_sum,en_scale. nra.
Qed.
End Approximation.
End Strong27.

Module HAng27.
Import QArith Qabs Lqa Lia.
Import Series27 Wave27 D27 Angular27 HNorm27.
Local Open Scope Q_scope.

Definition w := (6#5).
Lemma wnn : 0<=w.
Proof. unfold w; lra. Qed.
Lemma dilated n p : norm w n (normed p) <= norm (5#6) n p.
Proof.
  induction n as [|n IH] in p|-*; [apply Qle_refl|].
  cbn [norm].
  assert (E : same (tail (normed p)) (scale (2#3) (normed (tail p)))).
  { intro i. unfold normed,tail,dilate,scale. cbn [geom]. ring. }
  assert (U : normed p O == p O) by (unfold normed,dilate; cbn [geom]; ring).
  rewrite E, norm_scale, U. change (Qabs (2#3)) with (2#3).
  pose proof (norm_pos (5#6) ltac:(lra) n (tail p)).
  specialize (IH (tail p)). unfold w in *. lra.
Qed.
Lemma F_bound n : norm w n F <= 8#5.
Proof.
  unfold F. rewrite const_mul,norm_scale. change (Qabs (4#3)) with (4#3).
  pose proof (dilated n a). pose proof (H27.a_norm_56 n). lra.
Qed.
Lemma empty n : norm w n (fun _ => 0) == 0.
Proof.
  induction n; [reflexivity|]. cbn [norm]. unfold tail. rewrite IHn; reflexivity.
Qed.

Section Fixed.
Variable n : nat.
Local Notation N := (norm w n).
Lemma base : N one <= 1.
Proof.
  destruct n as [|j]; [cbn [norm]; lra|].
  change (1+w*norm w j (fun _=>0) <= 1). rewrite empty; lra.
Qed.
Lemma lag : N L <= 6#5.
Proof.
  destruct n as [|[|j]]; [cbn [norm]; lra|vm_compute; discriminate|].
  unfold L. rewrite norm_delay.
  change ((6#5)*(1+w*norm w j (fun _=>0)) <= 6#5). rewrite empty; lra.
Qed.
Lemma F_rest : N (sub one F) <= 3#5.
Proof.
  destruct n as [|j]; [cbn [norm]; lra|].
  assert (E : same (tail (sub one F)) (scale (-1) (tail F)))
    by (intro i; change (0 + -F (S i) == -1*F (S i)); ring).
  pose proof (F_bound (S j)) as A. cbn [norm] in A|-*.
  assert (F O == 1) as V0 by reflexivity.
  assert (sub one F O == 0) as U by reflexivity.
  rewrite V0 in A. rewrite U,E,norm_scale.
  change (Qabs (-1)) with 1. change (Qabs 0) with 0. change (Qabs 1) with 1 in A. lra.
Qed.

Lemma mult {p r x y} : N p <= x -> N r <= y -> N (mul p r) <= x*y.
Proof.
  intros P R. eapply Qle_trans; [apply norm_mul; exact wnn|].
  apply Qmult_le_compat_nonneg; split; try assumption; apply norm_pos; exact wnn.
Qed.
Lemma sum p r : N (add p r) <= N p + N r.
Proof. apply norm_add; exact wnn. Qed.
Lemma diff p r : N (sub p r) <= N p+N r.
Proof.
  assert (E : same (sub p r) (add p (scale (-1) r))).
  { intro i. unfold sub,add,opp,scale. ring. }
  rewrite E. eapply Qle_trans; [apply sum|]. rewrite norm_scale.
  change (Qabs (-1)) with 1. lra.
Qed.

Lemma C_bar : N (sub Cn one) <= 7#10.
Proof.
  assert (E : (Cn-one ≡ constant (1#3)*(L*L*(one-F)-L))%fps) by (unfold Cn,Jn;ring).
  rewrite E,const_mul,norm_scale. change (Qabs (1#3)) with (1#3).
  pose proof (mult (mult lag lag) F_rest) as M.
  pose proof (diff (mul (mul L L) (sub one F)) L). pose proof lag. lra.
Qed.
Lemma g_bound : N g <= 4.
Proof.
  assert (E : (g ≡ one-(Cn-one)*g)%fps).
  { transitivity (one-Cn*g+g)%fps; [rewrite cinv; ring|ring]. }
  pose proof (diff one (mul (sub Cn one) g)) as V.
  rewrite <-E in V. pose proof (mult C_bar (Qle_refl (N g))). pose proof base. lra.
Qed.
Lemma enlarge {p x} : N (sub p one) <= x -> N p <= x+1.
Proof.
  intro E. assert (A : (p-one+one ≡ p)%fps) by ring.
  pose proof (sum (sub p one) one) as S0. rewrite A in S0. pose proof base. lra.
Qed.

Lemma C_diff c : N (sub D (mul c c)) <= 1#1000000000 ->
  N (sub c one)<=3#4 ->
  N (sub Cn c) <= 1#500000000.
Proof.
  intros R T. assert (A : N (add (sub Cn one) (sub c one))<=29#20).
  { pose proof (sum (sub Cn one) (sub c one)). pose proof C_bar. lra. }
  assert (E : (D-c*c-((Cn-one)+(c-one))*(Cn-c) ≡ constant 2*(Cn-c))%fps)
    by (rewrite <- discriminant; ring).
  pose proof (diff (sub D (mul c c)) (mul (add (sub Cn one) (sub c one)) (sub Cn c))) as V.
  rewrite E,const_mul,norm_scale in V. change (Qabs 2) with 2 in V.
  pose proof (mult A (Qle_refl (N (sub Cn c)))). lra.
Qed.

Lemma cube_diff c : N (sub D (mul c c)) <= 1#1000000000 ->
  N (sub c one)<=3#4 ->
  N (sub (mul (mul Cn Cn) Cn) (mul (mul c c) c)) <= 1#50000000.
Proof.
  intros R T. pose proof (C_diff _ R T) as K.
  pose proof (enlarge C_bar) as U. pose proof (enlarge T) as V.
  pose proof (mult (mult K U) U) as A.
  pose proof (mult (mult K V) U) as B0.
  pose proof (mult (mult K V) V) as C0.
  assert (E : (Cn*Cn*Cn-c*c*c ≡ (Cn-c)*Cn*Cn+(Cn-c)*c*Cn+(Cn-c)*c*c)%fps) by ring.
  rewrite E. eapply Qle_trans; [apply sum|].
  pose proof (sum ((Cn-c)*Cn*Cn)%fps ((Cn-c)*c*Cn)%fps). lra.
Qed.

Lemma B_diff c b : N (sub D (mul c c)) <= 1#1000000000 ->
  N (sub c one)<=3#4 -> N b<=5 ->
  N (sub pol (mul (mul (mul c c) c) b))<=1#2000000 ->
  N (sub B b)<=1#25000.
Proof.
  intros R T A Q0.
  pose proof (mult (cube_diff _ R T) A) as C0.
  assert (E : N (sub pol (mul (mul (mul Cn Cn) Cn) b)) <= 3#5000000).
  { assert (F0 : (pol-Cn*Cn*Cn*b ≡ pol-c*c*c*b-(Cn*Cn*Cn-c*c*c)*b)%fps) by ring.
    rewrite F0. eapply Qle_trans; [apply diff|]. lra. }
  assert (F0 : (B-b ≡ (pol-Cn*Cn*Cn*b)*g*g*g)%fps).
  { unfold B. transitivity (pol*g*g*g-b*(Cn*g)*(Cn*g)*(Cn*g))%fps;
      [rewrite cinv|]; ring. }
  rewrite F0. pose proof (mult (mult (mult E g_bound)
     g_bound) g_bound). lra.
Qed.
End Fixed.

Theorem approx (c b:ser) :
  (forall n, norm (6#5) n (sub D (mul c c)) <= 1#1000000000) ->
  (forall n, norm (6#5) n (sub c one)<=3#4) ->
  (forall n, norm (6#5) n b<=5) ->
  (forall n, norm (6#5) n (sub pol (mul (mul (mul c c) c) b))<=1#2000000) ->
  forall n, norm (6#5) n (sub B b)<=1#25000.
Proof. intros; apply (B_diff _ c); auto. Qed.
End HAng27.

Module HOmega27.
Import QArith Qabs Lqa ZArith Lia List.
Import Series27 Wave27 Wave2_27 D27 Angular27 Pulse27 HNorm27.
Local Open Scope Q_scope.
Local Notation c := constant.

Lemma Tn_poly : Tn ≡ poly (map (fun x : Z => x # 10000) taps).
Proof.
  intro i. destruct (lt_dec i 15).
  - do 15 (destruct i as [|i]; [vm_compute; reflexivity|]). lia.
  - unfold Tn,normed,dilate,poly. rewrite T_end by lia.
    rewrite nth_overflow by (change (15<=i)%nat; lia). ring.
Qed.
Lemma Tn_bound n : norm 1 n Tn <= 3#10.
Proof.
  rewrite Tn_poly. eapply Qle_trans; [apply poly_bound; lra|vm_compute; discriminate].
Qed.
Lemma unit_bound n : norm 1 n one <= 1.
Proof.
  unfold one. rewrite <- psingle. eapply Qle_trans; [apply poly_bound; lra|vm_compute; discriminate].
Qed.

Lemma inverse_bound {p r x n} :
  same (mul (sub one p) r) one -> norm 1 n p <= x ->
  norm 1 n r <= 1 + x * norm 1 n r.
Proof.
  intros I0 P.
  assert (E : (one+p*r ≡ r)%fps).
  { transitivity ((one-p)*r+p*r)%fps; [rewrite I0|]; ring. }
  pose proof (norm_add 1 ltac:(lra) n one (mul p r)) as S0.
  rewrite E in S0. pose proof (H27.product _ _ _ _ _ P (Qle_refl (norm 1 n r))).
  pose proof (unit_bound n). lra.
Qed.
Lemma Zn_bound n : norm 1 n Zn <= 10#7.
Proof. pose proof (inverse_bound normed_inv (Tn_bound n)). lra. Qed.
Lemma geom_bound n : norm 1 n (geom (47#50)) <= 50#3.
Proof.
  assert (L0 : norm 1 n (mul (c (47#50)) L) <= 47#50).
  { rewrite const_mul,norm_scale. change (Qabs (47#50)) with (47#50).
    destruct n as [|n]; [cbn [norm]; lra|]. unfold L. rewrite norm_delay.
    pose proof (unit_bound n). lra. }
  pose proof (inverse_bound gen L0). lra.
Qed.

Local Open Scope fps_scope.
Definition den := (one-Tn)*(one-c (47#50)*L).
Definition num := theta Tn*(one-c (47#50)*L)-c (47#50)*L*(one-Tn).
Lemma recover b : w-b ≡ (num-den*b)*Zn*geom (47#50).
Proof.
  unfold num,den,w. transitivity
   (theta Tn*Zn*((one-c (47#50)*L)*geom (47#50))-
    c (47#50)*L*geom (47#50)*((one-Tn)*Zn)-
    b*((one-Tn)*Zn)*((one-c (47#50)*L)*geom (47#50))).
  - rewrite gen,normed_inv. ring.
  - ring.
Qed.
Local Close Scope fps_scope.

Theorem approx (b:ser) :
  (forall n,norm 1 n (sub num (mul den b))<=1#5000) ->
  forall n,norm 1 n (sub w b)<=1#200.
Proof.
  intros A n. rewrite recover.
  pose proof (H27.product _ _ _ _ _
    (H27.product _ _ _ _ _ (A n) (Zn_bound n)) (geom_bound n)). lra.
Qed.
End HOmega27.

Module Launch27.
Import QArith ZArith List Lia Lqa.
Import Series27 Cone27 Wave2_27 D27 Angular27 Energy27 Perturb27 Pulse27
  IntPoly27 Factors27 Numeric27 HNorm27 ListNotations.
Local Open Scope Q_scope.
Definition pc := read (1#10000000000000000) cc.
Definition pv := read (1#100000000000000000000000000000000) vp.
Definition pb := read (1#100000000000000000000000000000000) bp.
Definition pw := read (1#1000000000000) wp.
Definition f := read (1#100000000000000000000000000000000) (sqr pp).
Definition q := read (1#1000000000000000000000000) (sqr qp).

Local Notation c := constant.
Local Open Scope fps_scope.
Lemma raw_const k : raw [k] ≡ c (inject_Z k).
Proof. apply psingle. Qed.
Ltac expand :=
  repeat first [rewrite <-const_mul|rewrite raw_diff|rewrite raw_plus|rewrite raw_prod|rewrite raw_scale|
    rewrite raw_const|rewrite raw_form|rewrite raw_theta];
  cbv [inject_Z].
Ltac finite := repeat first [rewrite raw_cons|rewrite raw_empty|rewrite <-delay_mul]; cbv [inject_Z]; ring.

Lemma at_d : read (1#900000000000000000000000000000000) d1 ≡ D-pc*pc.
Proof.
  assert (D1:raw dm ≡ c 9*D) by (unfold dm,D,Jn;finite).
  unfold d1,pc,read. expand. rewrite D1. ring.
Qed.
Lemma at_c : read (1#10000000000000000) c1 ≡ pc-one.
Proof. unfold c1,pc,read. expand. ring. Qed.
Lemma at_p : read (1#2700000000000000000000000000000000000000000000000000000000000000000000000000000000) p1 ≡ pol-pc*pc*pc*pb.
Proof.
  assert (P1:raw pm ≡ c 27*pol) by (unfold pm,pol;finite).
  unfold p1,pc,pb,read. expand. rewrite P1. ring.
Qed.
Lemma at_t : Tn ≡ c (1#10000)*raw taps.
Proof.
  rewrite HOmega27.Tn_poly,const_mul. intro i.
  do 15 (destruct i as [|i];[reflexivity|]). destruct i;reflexivity.
Qed.
Lemma at_y : raw y1 ≡ c 500000*HOmega27.num.
Proof.
  assert (L1:raw lin ≡ c 50-c 47*L) by (unfold lin;finite).
  assert (L2:raw l47 ≡ c 47*L) by (unfold l47;finite).
  unfold y1,HOmega27.num,t. rewrite at_t,th_product,theta_d,d_c.
  rewrite !raw_diff,!raw_prod,raw_theta,raw_diff,raw_const,L1,L2. cbv [inject_Z]. ring.
Qed.
Lemma at_x : raw x1 ≡ c 500000*HOmega27.den.
Proof.
  assert (L1:raw lin ≡ c 50-c 47*L) by (unfold lin;finite).
  unfold x1,HOmega27.den,t. rewrite at_t,raw_prod,raw_diff,raw_const,L1.
  cbv [inject_Z]. ring.
Qed.
Lemma at_w : read (1#500000000000000000) w1 ≡ HOmega27.num-HOmega27.den*pw.
Proof.
  unfold w1,pw,read. expand. rewrite at_x,at_y. ring.
Qed.
Lemma at_q : read (1#100000000000000000000000000000000) b1 ≡ c (97#100)+scale 300 f+form pw-q.
Proof.
  unfold b1,f,pw,q,read. rewrite form_scale. expand. ring.
Qed.
Lemma at_v : form pv ≡ f+scale (1#1000) marker.
Proof.
  unfold pv,f,read. rewrite form_scale,<- !const_mul,<-raw_form,form_v. unfold v1. expand.
  assert (M:raw mm ≡ marker) by reflexivity. rewrite M. ring.
Qed.
Lemma at_dv : deriv pv ≡ pb-delay pb.
Proof.
  unfold pv,pb,read. rewrite <- !const_mul,d_scale,<-raw_deriv,diff_v,
    raw_diff,raw_delay,<- !delay_mul. ring.
Qed.
Local Close Scope fps_scope.
Theorem enhanced_high u : (300<=u)%nat -> pos (mul (power u) packet).
Proof.
  apply (Strong27.high pv pw pb f q).
  - apply sqr_nonnegative. lra.
  - apply sqr_nonnegative. lra.
  - exact at_v.
  - reflexivity.
  - exact at_dv.
  - apply (HAng27.approx pc pb).
    + intro n. rewrite <-at_d. apply small_d.
    + intro n. rewrite <-at_c. apply small_c.
    + exact small_b.
    + intro n. rewrite <-at_p. apply small_p.
  - reflexivity.
  - apply HOmega27.approx. intro n. rewrite <-at_w. apply small_w.
  - intro n. rewrite <-at_q. apply small_q.
Qed.
End Launch27.

Module Glue27.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Machine27 Star27 Clock27 Series27 Transfer27 Birth27 Low27 Cone27
  Window27 Replay27 Entry27 Safety27 ListNotations.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation row := Star27.C.
Local Notation cst := constant.

Export Funds.
Lemma reset_eq p s : p ≡ s -> restart_ok p -> restart_ok s.
Proof. intro E. unfold restart_ok, bed, q2. rewrite (E O), (E 1%nat), (E 2%nat). auto. Qed.
Lemma open_eq p s t : s ≡ t -> opening p s -> opening p t.
Proof.
  intros E [K G]. split; [eapply pass_eq; eauto|].
  unfold lifted,ready,bed,q2,q3 in *. rewrite <- (E O), <- (E 1%nat), <- (E 2%nat),
    <- (E 3%nat). assumption.
Qed.
Definition resetP p := Pass p /\ restart_ok p.
Definition opened s := exists p, known p /\ opening p s.
Definition status (h:list event) p :=
  match h with [] => resetP p | _ => known p end.
Definition before (h:list event) p :=
  match h with [] => resetP p | _ => opened p end.
Definition initial_or (n:nat) (h:list event) p :=
  status h p \/ (n=O /\ h=[] /\ opened p).
Lemma resetP_eq p s : p ≡ s -> resetP p -> resetP s.
Proof. intros E [K R]. split; [eapply pass_eq|eapply reset_eq]; eauto. Qed.
Lemma opened_eq p s : p ≡ s -> opened p -> opened s.
Proof. intros E (r & K & G). exists r. split; [auto|eapply open_eq; eauto]. Qed.
Lemma status_eq h p s : p ≡ s -> status h p -> status h s.
Proof. destruct h; [apply resetP_eq|apply known_eq]. Qed.
Lemma before_eq h p s : p ≡ s -> before h p -> before h s.
Proof. destruct h; [apply resetP_eq|apply opened_eq]. Qed.
Lemma initial_eq n h p s : p ≡ s -> initial_or n h p -> initial_or n h s.
Proof.
  intros E [K|[-> [-> R]]].
  - left. eapply status_eq; eauto.
  - right. split; [auto|]. split; [auto|eapply opened_eq; eauto].
Qed.
Lemma reset_min p : resetP p -> 8193<=p O.
Proof. intros [_ [A0 _]]. auto. Qed.
Lemma opened_min p : opened p -> 3645#2<=p O.
Proof. intros (r & K & G). now apply (lift_min r). Qed.

Local Open Scope Z_scope.
Lemma q24 i : q (i-24) == (q i-24)%Q.
Proof. apply qsub. Qed.
Lemma saved_dim {h r} : Log h r -> 13<=dim r.
Proof.
  intros L0. destruct L0 as [|h r t x v K X E U A0]; [change (13<=13); lia|].
  pose proof (write_bound correct K A0 ltac:(lia)). lia.
Qed.

Lemma log_floor {h d g c t} : Log h (row d g c >> t) -> -1<=c.
Proof. intro K. destruct (log_mass _ _ K) as (b & m & B & _). apply tail_mass in B. lia. Qed.
Lemma blank_row {d g c t} : Log [] (row d g c >> t) ->
  d=13 /\ g=11 /\ c=3 /\ t=blank.
Proof.
  intro K. assert (B: row d g c >> t = blank).
  { remember (row d g c >> t) as s. inversion K; subst; reflexivity. }
  unfold blank in B. rewrite const_unfold in B. unfold A at 1 in B.
  injection B. intros; subst; auto.
Qed.

(* n bounds actual calls of the parent. A prepayment may be requested
   only at physical dimension 3. A nested replay can inherit this request. *)
Record frame (n:nat) h d g c t k gain : Prop := {
  logged : Log h (row d g c >> t);
  bounded : (length h<=n)%nat;
  waits : 0<=k;
  charged : 108*k<=gain;
  even_charge : gain mod 2=0;
  free : k=0 -> gain=0;
  seed_wait : n=O -> k=0;
  physical : 2<=d-2*k
}.

Lemma report n h d g c t : Log h (row d g c >> t) -> (length h<=n)%nat ->
  frame n h d g c t 0 0.
Proof.
  intros K F. pose proof (saved_dim K) as U. cbn [dim] in U.
  constructor; auto; lia.
Qed.

Inductive account (check:list event -> ser -> Prop) n U E : tape -> Prop :=
| packed h d g c t k gain :
  frame n h d g c t k gain ->
  check h (amount J h k gain U E) ->
  account check n U E (row (d-2*k) (g+gain) c >> t).

Definition accepted := account status.
Definition starting n := account (initial_or n) n.

(* The last premise pays the extra cost of ER at the late indices. *)
Definition cut_pass :=
  forall n h d g c t k gain y T b E,
  frame n h d g c t k gain -> (225#2<=y)%Q -> fuel 74 T ->
  Delete b E -> (k<3 -> Wait E -> E=add (EW 0) zero \/ E=add (EW 1) zero) ->
  initial_or n h (invoice J h k gain y T) ->
  Pass (debit J h k gain y T b E).

End Glue27.

Module Export Accounting27.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Machine27 Star27 Clock27 Series27 Transfer27 Birth27 Low27 Cone27
  Window27 Replay27 Entry27 Safety27 ListNotations.
Import Glue27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation row := Star27.C.
Local Notation cst := constant.

Module GlueStep27.
Lemma start_eq n U V0 E t : U ≡ V0 -> starting n U E t -> starting n V0 E t.
Proof.
  intros F [h d g c s k gain R K]. econstructor; [exact R|].
  eapply initial_eq; [|exact K]. unfold amount,unpaid. apply sub_respects; [apply replay_eq|reflexivity]. rewrite F. reflexivity.
Qed.
Lemma accept_eq n U V0 E t : U ≡ V0 -> accepted n U E t -> accepted n V0 E t.
Proof.
  intros F [h d g c s k gain R K]. econstructor; [exact R|].
  eapply status_eq; [|exact K]. unfold amount,unpaid. apply sub_respects; [apply replay_eq|reflexivity]. rewrite F. reflexivity.
Qed.
Lemma accept_start n U E t : accepted n U E t -> starting n U E t.
Proof. intros [h d g c s k gain R K]. econstructor; [exact R|left; assumption]. Qed.

Lemma clean h U : amount J h 0 0 U zero ≡ (replay h U-J)%fps.
Proof.
  unfold amount,unpaid. apply sub_respects; [apply replay_eq|reflexivity].
  change (zero+H*zero+U+zero ≡ U)%fps. ring.
Qed.
Lemma prepare {h k gain y T} :
  amount J h k gain (cst y+L*a*T)%fps zero ≡ invoice J h k gain y T.
Proof.
  unfold amount,invoice,unpaid. rewrite measured.
  apply sub_respects; [apply replay_eq|reflexivity]. unfold stub. liftq. ring.
Qed.

Local Open Scope Z_scope.
Lemma seed_account (check:list event -> ser -> Prop) n U E :
  livepay (dim blank) E -> check [] (U-J)%fps ->
  (forall h p s, p ≡ s -> check h p -> check h s) ->
  account check n U E blank.
Proof.
  intros [_ F] K G. rewrite (F ltac:(change (13<>3); lia)).
  assert (A0:blank=row 13 11 3 >> blank) by apply const_unfold. rewrite A0.
  change (account check n U zero (row (13-2*0) (11+0) 3 >> blank)).
  econstructor.
  - apply report; [rewrite <-A0; exact seed|cbn; lia].
  - eapply G; [symmetry; apply (clean [])|exact K].
Qed.

Lemma shrink m n h d g c t k gain :
  frame n h d g c t k gain -> (n<=m)%nat -> frame m h d g c t k gain.
Proof. destruct 1. constructor; auto; lia. Qed.

Lemma raw_reset {h d g c t k gain n} :
  frame n h d g c t k gain -> h=[] -> k<=5.
Proof.
  intros [G B D F A0 J0 K N] ->. destruct (blank_row G) as (-> & _).
  lia.
Qed.

Lemma full_call n h d g c t k gain y u P :
  frame n h d g c t k gain -> y mod 2=0 ->
  (d-2*k=3 \/ exists b, y=6*b) ->
  initial_or n h (replay h (source (q (gain+y)) (q d) (q u) P) - J)%fps ->
  known (replay h (source (q (gain+y)) (q d) (q u) P) - J)%fps.
Proof.
  intros [K B D F A0 J0 U N] Y Z0. destruct h; [|intros [H0|[_ [H0 _]]]; easy].
  cbn [replay]. intros [[R G]|[-> [_ (s & H0 & [R G])]]].
  - eapply take_reset with (x:=gain+y); [exact R|exact G| |lia].
    unfold sub,add,opp. rewrite source0, q24. coefficient (J O). reflexivity.
  - specialize (U eq_refl). specialize (J0 U). subst k gain.
    destruct (blank_row K) as (-> & _).
    destruct Z0 as [T|[b ->]]; [lia|].
    eapply take_D with (p:=s) (x:=8*b-8) (n:=b); [auto|split; eassumption| |lia].
    destruct G as [G _]. unfold sub,add,opp in G. rewrite source0 in G.
    change (0+6*b) with (6*b) in G. rewrite inject_Z_mult in G.
    assert (E0:J O==24) by reflexivity. rewrite E0 in G. rewrite q24,qsub,inject_Z_mult. unfold inject_Z in *. lra.
Qed.

Lemma close_account n h r P E : Log h r -> (length h<=n)%nat ->
  livepay (dim r) E -> known (replay h P-J)%fps -> h<>[] ->
  accepted n P E r.
Proof.
  intros K B [_ F] A0 G. rewrite F by (pose proof (saved_dim K); lia).
  destruct r as [[d g c] t].
  replace d with (d-2*0) by lia. replace g with (g+0) by lia.
  econstructor; [apply report; eassumption|].
  eapply status_eq; [symmetry; apply clean|]. destruct h; easy.
Qed.

Lemma advance n U E y v r t P E' :
  starting n U E r -> Run y v r t -> 108<=y -> y mod 2=0 -> (v=0 \/ v=2) ->
  (dim r=3 \/ exists b, y=6*b) ->
  (forall d k gain, d-2*k=dim r ->
    source (q (gain+y)) (q d) (q v) P ≡ (unpaid (q gain) (q k) U + E)%fps) ->
  livepay (dim t) E' -> accepted (S n) P E' t.
Proof.
  intros [h d g c s k gain F A0] R Y B V1 D0 L0 W0.
  destruct F as [K N D1 G H0 J0 U1 T]. cbn [dim] in D0,L0.
  pose proof (rebase _ _ _ _ _ _ _ d gain R) as R0.
  replace (g+gain-gain) with g in R0 by lia. replace (y+gain) with (gain+y) in R0 by lia.
  eapply close_account with (h:=Call (gain+y) v (row d g c >> s)::h).
  - eapply fire; [exact K| | |exact V1|exact R0]; lia.
  - cbn; lia.
  - exact W0.
  - apply (full_call n h d g c s k gain y v P); [constructor; auto|auto|auto|].
    eapply initial_eq; [|exact A0]. unfold amount. apply sub_respects; [apply replay_eq|reflexivity].
    symmetry. apply L0. reflexivity.
  - discriminate.
Qed.

Lemma pay_D n y w P r t E' :
  starting n (cst (q y)+L*a*tailP P (q w))%fps zero r ->
  Run y 0 r t -> 108<=y -> (exists b, y=6*b) ->
  livepay (dim t) E' ->
  accepted (S n) (project P (q w) (q w) (q (dim r))) E' t.
Proof.
  intros F R X [b ->] K. eapply advance; [exact F|exact R|auto|lia|auto|right; eauto| |auto].
  intros d k gain A0. rewrite <-A0. rewrite (direct_price d k gain (6*b) w P); ring.
Qed.

Lemma pay_R n y w l P r t E' :
  starting n (cst ((3#4)*q (8*y+4+2*l))+L*a*tailP P (q w))%fps (ER (q l)) r ->
  Run (6*y+4-4*l) 2 r t -> 108<=6*y+4-4*l -> dim r=3 ->
  livepay (dim t) E' ->
  accepted (S n) (project P (q (w+l)) (q (w+5*l-2)) (q (dim r-2*l))) E' t.
Proof.
  intros F R X K B. eapply advance; [exact F|exact R|auto|lia|auto|auto| |auto].
  intros d k gain G. rewrite <-G.
  apply return_price.
Qed.

End GlueStep27.

Module GlueCut27.
Import GlueStep27.
Local Open Scope Z_scope.

Lemma different : one<>a.
Proof.
  intro F. assert (K:one O==a O) by now rewrite F.
  change (1==3#4) in K. discriminate.
Qed.
Lemma no_wait_M : ~Wait EM.
Proof.
  intro F. destruct (wait_coeff _ F) as (_ & G & _).
  vm_compute in G. congruence.
Qed.

Definition output b h s :=
  (b=one /\ status h s) \/ (b=a /\ before h s).

Lemma delete_real :
  cut_pass -> forall n h d g c t k gain z T b E,
  frame n h d g c t k gain -> 150<=z -> fuel 74 T ->
  Delete b E -> (k<3 -> Wait E -> E=add (EW 0) zero \/ E=add (EW 1) zero) ->
  (b=a -> z mod 8=2) ->
  let y := ((3#4)*q z)%Q in
  initial_or n h (invoice J h k gain y T) ->
  output b h (debit J h k gain y T b E).
Proof.
  intros H0 n h d g c t k gain z T b E F Z0 U D0 W0 M0 y A0.
  assert (Y:(225#2<=y)%Q).
  { unfold y. pose proof (qle _ _ Z0) as J0. change (150<=q z)%Q in J0. lra. }
  pose proof (H0 _ _ _ _ _ _ _ _ y _ _ _ F Y U D0 W0 A0) as K.
  assert (A1:h=[] \/ h<>[]) by (destruct h; [left|right]; easy).
  destruct A1 as [->|n0].
  - pose proof (raw_reset F eq_refl) as L0.
    destruct F as [B N D1 G V1 J0 U1 T0].
    change (initial_or n [] (fresh (q gain+y) (q k) T)) in A0.
    assert (R:restart_ok (after b (q gain+y) (q k) T E)).
    { destruct A0 as [[P R]|[-> [_ (r & S0 & O0)]]].
      - apply next_change; [auto|split; [apply qnon|apply (qle _ 5)]; lia|auto|auto].
      - specialize (U1 eq_refl). specialize (J0 U1). subst k gain.
        eapply first_change with (x:=z-8) (p:=r); [exact S0| |exact O0|auto|intros; lia].
        destruct O0 as [_ [G0 _]]. rewrite fresh_x in G0.
        unfold y in G0. rewrite q24, qsub. unfold inject_Z in *. lra. }
    destruct D0; [left|right]; split; [reflexivity|exact (conj K R)|reflexivity|exact (conj K R)].
  - destruct F as [B N D1 G V1 J0 U1 T0].
    assert (P:known (invoice J h k gain y T)).
    { destruct A0 as [A0|[_ [A0 _]]]; [destruct h; easy|congruence]. }
    pose proof (nonempty (q gain+y) (q k) _ B n0 (qnon _ D1)
      ltac:(cbn [dim]; change (q 2*q k<=q d)%Q; rewrite <-inject_Z_mult; apply qle; lia)
      (fuel0 U) D0 P K) as R.
    destruct R as [[-> R]|[-> R]].
    + left. split; [auto|]. destruct h; easy.
    + right. split; [auto|]. destruct h; [easy|]. cbn [before]. eexists. split; [exact P|exact R].
Qed.

Lemma pay_W n y w l P e b p t E :
  cut_pass -> 150<=8*y+4+2*l -> 0<=l<=1 -> 3<e ->
  fuel 74 (tailP P (q w)) ->
  starting n (cst ((3#4)*q (8*y+4+2*l))+L*a*tailP P (q w))%fps zero (row e b p >> t) ->
  livepay (e-2) E ->
  accepted (S n) (project P (q (w+l)) (q (w+5*l)) (q (1-2*l))) E
    (row (e-2) (b+6*y+4-4*l) p >> t).
Proof.
  intros H0 Z0 L0 B U F K. inversion F as [h d g c s k gain R G]; subst. change (match k with 0=>0 | Z.pos i=>Z.pos (xO i) | Z.neg i=>Z.neg (xO i) end) with (2*k) in *.
  assert (W0:Wait (add (EW (q l)) E)) by (eapply pre_wait; eauto).
  assert (Cost:k<3 -> Wait (add (EW (q l)) E) ->
    add (EW (q l)) E=add (EW 0) zero \/ add (EW (q l)) E=add (EW 1) zero).
  { intros A0 _. destruct K as [_ K]. destruct R as [R _].
    pose proof (saved_dim R) as D1. cbn [dim] in D1. assert (T0:E=zero). { apply K. lia. } rewrite T0.
    destruct (Z.eq_dec l 0); [left; subst|right; replace l with 1 by lia]; reflexivity. }
  pose proof (delete_real H0 _ _ _ _ _ _ _ _ _ _ _ _ R Z0 U (pause _ W0) Cost
    ltac:(intro; exfalso; apply different; assumption)
    (initial_eq _ _ _ _ (prepare) G)) as S0.
  destruct S0 as [[_ S0]|[N _]]; [|contradiction different].
  replace (d-2*k-2) with (d-2*(k+1)) by lia.
  replace (g+gain+6*y+4-4*l) with (g+(gain+(6*y+4-4*l))) by lia.
  econstructor 1 with (h:=h).
  - destruct R. constructor; auto; lia.
  - eapply status_eq; [symmetry; apply wait_identity|exact S0].
Qed.

Definition Walk n :=
  forall h r, Log h r -> (length h<=n)%nat ->
  forall P E, plain P -> livepay (dim (Streams.tl r)) E ->
  before h (a*(replay h P-J))%fps ->
  accepted (length h) (action r P) E (Streams.tl r).

Lemma pay_M n y w P e b p t E :
  cut_pass -> Walk n -> 150<=8*y+2 -> fuel 74 (tailP P (q w)) ->
  starting n (cst ((3#4)*q (8*y+2))+L*a*tailP P (q w))%fps zero (row e b p >> t) ->
  livepay (dim t) E ->
  accepted (S n) (project P (q (w+e)) (q (w+b+6*y+4)) (q p)) E t.
Proof.
  intros H0 IH Z0 U F K. inversion F as [h d g c s k gain R G]; subst. change (match k with 0=>0 | Z.pos i=>Z.pos (xO i) | Z.neg i=>Z.neg (xO i) end) with (2*k) in *.
  pose proof (delete_real H0 _ _ _ _ _ _ _ _ _ _ _ _ R Z0 U absorb
    ltac:(intros _ T; contradiction no_wait_M) ltac:(intros; lia)
    (initial_eq _ _ _ _ (prepare) G)) as S0.
  destruct S0 as [[N _]|[_ S0]]; [symmetry in N; contradiction different|].
  set (z:=((3#4)*q (8*y+2))%Q) in *.
  destruct R as [B N A0 D0 V1 J0 U1 T0].
  pose proof (qnon gain ltac:(lia)) as I0.
  assert (Z1:(0<=z)%Q).
  { unfold z. pose proof (qnon (8*y+2) ltac:(lia)) as K0. lra. }
  pose proof (IH _ _ B N _ _ (end_plain _ _ _ _ U I0 (qnon _ A0) Z1)
    K (before_eq _ _ _ (symmetry (merge_identity J _ _ _ _ _)) S0)) as L0.
  assert (Y:q (w+(g+gain)+6*y+4) == (q w+q g+q gain+z+(5#2))%Q).
  { unfold z. rewrite !inject_Z_plus,!inject_Z_mult. unfold inject_Z. ring. }
  assert (W0:q (w+(d-2*k)) == (q w+q d-2*q k)%Q).
  { rewrite inject_Z_plus,qsub,inject_Z_mult. unfold inject_Z. ring. }
  cbn [action Streams.tl] in L0.
  eapply accept_eq with (U:=project (endpoint (tailP P (q w)) (q gain) (q k) z) (q d) (q g) (q p)).
  -
    rewrite <- merging. unfold project. rewrite Y,W0. reflexivity.
  - destruct L0 as [h0 d0 g0 c0 t0 k0 gain0 J1 Q0]. econstructor 1 with (h:=h0); [|exact Q0].
    eapply shrink; [exact J1|lia].
Qed.

End GlueCut27.

Module GlueWalk27.
Import GlueStep27.
Import GlueCut27.
Local Open Scope Z_scope.

Lemma seed_start P E : livepay (dim blank) E -> opened (a*(P-J))%fps ->
  starting O (action blank P) E blank.
Proof.
  intros B K. apply seed_account; [exact B| |apply initial_eq].
  right. repeat split; try reflexivity.
  eapply opened_eq; [symmetry; apply initial|exact K].
Qed.

Lemma shorter n m : Walk n -> (m<=n)%nat -> Walk m.
Proof. intros IH N h r L0 K. apply IH; [auto|lia]. Qed.
Lemma ahead {n h r P E} :
  Walk n -> Log h r -> (length h<=n)%nat ->
  plain P -> livepay (dim (Streams.tl r)) E ->
  opened (a*(replay h P-J))%fps ->
  starting (length h) (action r P) E (Streams.tl r).
Proof.
  intros IH K N G B A0. destruct K.
  - now apply seed_start.
  - apply accept_start, IH; [econstructor| | | |]; eassumption.
Qed.

Lemma read_head n h d g c t x v P E z w :
  Walk n -> Log h (row d g c >> t) -> (length h<=n)%nat ->
  plain P -> livepay (dim t) E -> 108<=x -> 0<=v ->
  x+g-c=z -> 2*w=z+2*c+2*v ->
  opened (a*(replay (Call x v (row d g c >> t)::h) P-J))%fps ->
  starting (length h) (cst ((3#4)*q z)+L*a*tailP P (q w))%fps E t.
Proof.
  intros IH K N G B X V0 Z0 W0 U.
  pose proof (saved_dim K) as D1. cbn [dim] in D1.
  pose proof (push G (qnon x ltac:(lia)) (qnon d ltac:(lia)) (qnon v V0)) as A0.
  pose proof (ahead IH K N A0 B U) as F.
  eapply start_eq; [|exact F]. cbn [action]. eapply head_price; eassumption.
Qed.

Lemma event_step n h x v r t P E :
  cut_pass -> Walk n -> Log h r -> (length h<=n)%nat ->
  Run x v r t -> 108<=x -> (v=0 \/ v=2) ->
  plain P -> livepay (dim (Streams.tl t)) E ->
  opened (a*(replay (Call x v r::h) P-J))%fps ->
  accepted (S (length h)) (action t P) E (Streams.tl t).
Proof.
  intros H0 IH K N R X V0 G B U. destruct R; cbn [action Streams.tl] in *;
    pose proof (log_floor K) as C0.
  - eapply pay_D with (y:=6*n0) (r:=row e h0 p >> t); [|eassumption|lia|eauto|auto].
    eapply start_eq.
    + instantiate (1:=(cst ((3#4)*q (8*n0))+L*a*tailP P (q (4*n0+c+v)))%fps).
      rewrite !inject_Z_mult. unfold inject_Z. liftq. ring.
    + eapply read_head; [exact IH|exact K|auto|auto|apply no_pay| | | | |exact U]; lia.
  - eapply pay_M with (w:=4*n0+1+c+v) (n:=length h) (y:=n0) (e:=e) (b:=h0).
    + exact H0.
    + eapply shorter; eassumption.
    + lia.
    + apply reserve; [auto|lra|apply (qle 74); lia].
    + eapply read_head; [exact IH|exact K|auto|auto|apply no_pay| | | | |exact U]; lia.
    + auto.
  - replace (4*n0+2+c+v+2*l) with (4*n0+2+l+c+v+l) by lia.
    replace (4*n0+2+c+v+6*l) with (4*n0+2+l+c+v+5*l) by lia.
    eapply pay_W; [auto|lia|lia|lia| | |auto].
    + apply reserve; [auto|lra|apply (qle 74); lia].
    + eapply read_head; [exact IH|exact K|auto|auto|apply no_pay| | | | |exact U]; lia.
  - replace (4*n0+2+c+v+2*l) with (4*n0+2+l+c+v+l) by lia.
    replace (4*n0+c+v+6*l) with (4*n0+2+l+c+v+5*l-2) by lia.
    eapply pay_R with (y:=n0) (r:=row e h0 p >> t); [|eassumption|lia|assumption|auto].
    eapply read_head;
      [exact IH|exact K|auto|auto|apply r_pay; cbn [dim]; lia| | | | |exact U]; lia.
Qed.

Theorem histories : cut_pass -> forall n, Walk n.
Proof.
  intros H0 n. induction n as [|n IH]; intros h r K N P E G B U; destruct K;
    cbn [length] in N; try lia.
  - apply seed_account; [exact B| |apply status_eq].
    eapply status_eq; [symmetry; apply initial|exact U].
  - apply seed_account; [exact B| |apply status_eq].
    eapply status_eq; [symmetry; apply initial|exact U].
  - eapply event_step; [exact H0|exact IH|eassumption|lia|eassumption|eassumption|eassumption|auto|auto|exact U].
Qed.

End GlueWalk27.

Module GlueLive27.
Import GlueStep27.
Import GlueCut27.
Import GlueWalk27.
Local Open Scope Z_scope.

Definition entry z t := exists n U E, starting n U E t /\ (U O + E O == q z*(1#2))%Q.
Definition relay x r := forall z t, edge x r z t -> entry z t.
Definition root_entry := forall r, Past r -> relay (drive r) r.

Definition incoming k gain U E := (unpaid (q gain) (q k) U + E)%fps.
Lemma incoming0 k gain (U E:ser) z :
  (U O + E O == q z*(1#2))%Q -> incoming k gain U E O == (q (z+2*gain)*(1#2))%Q.
Proof.
  intro K. unfold incoming,unpaid,add. cbn [mul constant]. coefficient (H O).
  rewrite inject_Z_plus,inject_Z_mult. unfold inject_Z in *. lra.
Qed.
Lemma incoming1 k gain (U E:ser) y :
  (U O + E O == q (2*y)*(1#2))%Q ->
  (incoming k gain U E-J)%fps O == q (y+gain-24).
Proof.
  intro K. unfold sub,add,opp. rewrite incoming0 with (z:=2*y) by exact K.
  rewrite q24,!inject_Z_plus,!inject_Z_mult. coefficient (J O). unfold inject_Z. ring.
Qed.

Lemma offer z t : entry z t -> supplied z t.
Proof.
  intros (n & U & E & [h d g c s k gain R G] & B).
  destruct R as [K N D0 A0 V0 J0 F H0].
  econstructor; [exact K|lia|].
  destruct h as [|b h].
  - change (284<=z+2*gain). set (p:=(incoming k gain U E-J)%fps).
    assert (M:(3645#2<=p O)%Q).
    { destruct G as [G|[_ [_ G]]].
      - pose proof (reset_min p G). lra.
      - apply opened_min. exact G. }
    unfold p,sub,add,opp in M. rewrite (incoming0 _ _ _ _ _ B) in M.
    assert (T:J O==24) by reflexivity. rewrite T in M.
    rewrite Zle_Qle. change (284<=q (z+2*gain))%Q. lra.
  - exists (incoming k gain U E). split; [apply incoming0; exact B|].
    destruct G as [G|[_ [G _]]]; [exact G|discriminate].
Qed.

Inductive actual x : tape -> Prop :=
| assigned n h d g c t k gain (T:ser) :
    frame n h d g c t k gain ->
    T O==q (x+gain) ->
    known (replay h T-J)%fps ->
    actual x (row (d-2*k) (g+gain) c >> t).

Lemma assign y r : entry (2*y) r -> y mod 2=0 ->
  (dim r=3 \/ exists b, y=6*b) -> actual y r.
Proof.
  intros (n & U & E & [h d g c s k gain R G] & B) Y Z0.
  pose proof (incoming1 k gain _ _ _ B) as F.
  eapply assigned with (T:=incoming k gain U E); [exact R| |].
  - unfold sub,add,opp in F. rewrite q24 in F. assert (T:J O==24) by reflexivity.
    rewrite T in F. lra.
  - destruct h; [|destruct G as [G|[_ [G _]]]; [exact G|discriminate]].
    cbn [replay]. destruct R as [K N D0 A0 V0 J0 U1 H0].
    destruct G as [[P R]|[-> [_ (p & G & [P L0])]]].
    + eapply take_reset; [exact P|exact R|exact F|lia].
    + specialize (U1 eq_refl). specialize (J0 U1). subst k gain.
      destruct (blank_row K) as (-> & _). cbn [dim] in Z0.
      destruct Z0 as [Z0|[b ->]]; [lia|].
      eapply take_D with (p:=p) (x:=8*b-8) (n:=b); [auto|split; eassumption| |lia].
      destruct L0 as [A1 _]. change ((incoming 0 0 U E-J)%fps O==(3#4)*p O)%Q in A1.
      rewrite Z.add_0_r,q24,inject_Z_mult in F. rewrite q24,qsub,inject_Z_mult.
      unfold inject_Z in *. lra.
Qed.

Lemma flow n h d g c t k gain x (T:ser) E :
  cut_pass -> 0<=x -> frame n h d g c t k gain -> T O==q (x+gain) ->
  known (replay h T-J)%fps -> livepay (dim t) E ->
  exists U, starting (length h) U E t /\ U O==((3#4)*q (x+(g+gain)-c))%Q.
Proof.
  intros H0 X [K N D0 A0 V0 J0 U1 F] B G Q0.
  destruct (feed G) as (P & R & G0).
  destruct (first_project T P x gain d g c X ltac:(lia) B R) as [D1 W0].
  exists (project (cst (T O)+L*P)%fps (q d) (q g) (q c)). split.
  - apply (ahead (histories H0 n) K N D1 Q0).
    eexists. split; [exact G0|apply start; exact G0].
  - exact W0.
Qed.

Lemma propagate x r : cut_pass -> 0<=x -> actual x r -> relay x r.
Proof.
  intros H0 X [n h d g c t k gain T K B G] z u A0.
  destruct (outgoing A0) as (-> & E & R & Y).
  destruct (flow _ _ _ _ _ _ _ _ _ _ _ H0 X K B G R) as (U & U0 & U1).
  exists (length h),U,E. split; [auto|]. rewrite U1. exact Y.
Qed.

Lemma live_relay : cut_pass -> root_entry -> forall x r, Live x r -> relay x r.
Proof.
  intros H0 Root x r A0. induction A0 as
    [r P|x d g c t y A0 IH B F|x d g c e h p t y l A0 IH B F L0 D0].
  - exact (Root r P).
  - apply propagate; [auto|lia|]. apply assign; [|lia|right; eauto].
    replace (2*(6*y)) with (12*y) by lia. apply IH. apply edgeD; auto.
  - apply propagate; [auto|lia|]. apply assign; [|lia|left; exact D0].
    replace (2*(6*y+4-4*l)) with (12*y+8-8*l) by lia. apply IH. apply edgeR; auto.
Qed.

Theorem provide : cut_pass -> root_entry -> forall z r, Need z r -> supplied z r.
Proof.
  intros H0 Root z r G. apply offer. destruct G;
    match goal with L0:Live _ _ |- _ => apply (live_relay H0 Root _ _ L0) end.
  - apply edgeD; auto.
  - apply edgeR; auto.
  - apply edgeM; auto.
Qed.

Theorem by_replay : cut_pass -> root_entry -> long_safe -> ~halts machine27 c0.
Proof. intros H0 Root. apply by_pressure, provide; auto. Qed.

End GlueLive27.

Module GlueLift27.
Import GlueStep27.
Import GlueCut27.
Import GlueWalk27.
Import GlueLive27.
Lemma plus_reset p d : resetP p -> Pass d -> resetP (add p d).
Proof. intros [H0 K] D0. split; [apply pass_add|apply restart_more]; assumption. Qed.

Lemma plus_known p d : known p -> Pass d -> d O==0 -> known (add p d).
Proof.
  intros [H0 (i & y & B)] D0 Z0. split; [apply pass_add; auto|].
  exists i,y. apply born_more; auto.
Qed.
Lemma plus_open p d : known p -> Pass d -> d O==0 -> opened (add (mul a p) d).
Proof.
  intros G F Z0. exists p. split; [assumption|].
  destruct (start _ G) as [A0 [X [Y R]]].
  pose proof (pass_pos _ F 1%nat) as D1.
  pose proof (pass_pos _ F 3%nat) as D3.
  pose proof (pass_pos _ (pass_a _ F) 3%nat) as D4. rewrite proj3_eq in D4.
  split; [apply pass_add; auto|]. split; [unfold add; lra|]. split; [unfold add; lra|].
  destruct R as [I0 K]. split; [apply bottom_more; assumption|].
  unfold add,q3 in *. split; lra.
Qed.

Lemma plus_empty p d : resetP p -> Pass d -> 8193<=d O -> resetP (add (mul a p) d).
Proof.
  intros [A0 [X [Y B]]] F Z0. pose proof (pass_a _ A0) as R.
  pose proof (pass_pos _ F 1%nat) as D1.
  pose proof (pass_pos _ R O) as U.
  assert (K:span (p O) (p 1%nat)) by (unfold span; repeat split; lra).
  pose proof (lift_long p (mul a p) K B (proj1 (pass_low _ A0))
    ltac:(reflexivity) (Qle_refl _)) as J0.
  destruct J0 as [_ [G [N _]]].
  split; [apply pass_add; auto|]. split; [unfold add; lra|].
  split; [unfold add; lra|apply bottom_more; assumption].
Qed.

Local Open Scope fps_scope.
Lemma delayed n d : Pass d -> Pass (lag n*d).
Proof.
  intro K. eapply pass_eq; [apply comm|]. apply pass_mul; [assumption|].
  induction n; [apply const_pos; lra|].
  eapply transfer; [symmetry; apply lag_step|now apply mul_pos; [|apply lag_pos]].
Qed.

Lemma step_status h p d :
  status h p -> Pass d -> status h (p + lag (length h)*d).
Proof.
  intros K F. pose proof (delayed (length h) _ F) as R.
  destruct h; [apply plus_reset; auto|apply plus_known; auto].
  rewrite lag_mul. reflexivity.
Qed.

Lemma raise_status h T S :
  status h (replay h T-J) -> Pass (S-T) -> status h (replay h S-J).
Proof.
  intros K F. eapply status_eq; [|apply (step_status h _ _ K F)].
  rewrite !replay_formula. ring.
Qed.

Lemma raise_before {h T S} :
  status h (replay h T-J) -> Pass (a*(S-T)) -> (8193<=(a*(S-T))%fps O)%Q ->
  before h (a*(replay h S-J)).
Proof.
  intros G P K. pose proof (delayed (length h) _ P) as R.
  eapply before_eq with (p:=a*(replay h T-J)+lag (length h)*(a*(S-T))).
  - rewrite !replay_formula. ring.
  - destruct h.
    + apply plus_empty; [exact G|exact R|]. rewrite lag_mul. exact K.
    + apply plus_open; [exact G|exact R|]. rewrite lag_mul. reflexivity.
Qed.

Lemma status_known h x v d T :
  (x mod 2=0)%Z ->
  status h (replay h (source (q x) d v T)-J) ->
  known (replay h (source (q x) d v T)-J).
Proof.
  intros N G. destruct h; [|exact G]. destruct G as [B F].
  eapply take_reset; [exact B|exact F| |exact N].
  cbn [replay]. unfold sub,add,opp. rewrite source0,q24. coefficient (J O). reflexivity.
Qed.

End GlueLift27.

Module GluePlan27.
Import GlueStep27.
Import GlueCut27.
Import GlueWalk27.
Import GlueLive27.
Import GlueLift27.
Local Open Scope Z_scope.

Export RootActions.
Record plan (F:tape -> ser) (K:ser) : Prop := {
  first_score : resetP (F base-J)%fps;
  deliver : forall r z s, Past r -> edge (drive r) r z s ->
    F r O == (q z*(1#2))%Q;
  extra : Pass K;
  delay_zero : K O==0;
  sent : forall r y v t k gain, Past r -> send r y v t ->
    0<=k -> 108*k<=gain ->
    13<=dim (Streams.tl t) ->
    gain+y+dim (Streams.tl r)+2*k<=2*dim (Streams.tl t) ->
    Pass (payment F K r y v t k gain);
  held : forall r y t k gain, Past r -> hold r y t -> 0<=k -> 108*k<=gain ->
    Pass (score F K t (k+1) (gain+y) - score F K r k gain)%fps;
  fused : forall r t k gain, Past r -> fuse r t -> 0<=k -> 108*k<=gain ->
    dim (Streams.tl r)<=goods (Streams.tl r)-gain+2 ->
    exists T, plain T /\ action (saved k gain (Streams.tl r)) T ≡ F t /\
      Pass (a*(T-score F K r k gain))%fps /\
      (8193<=(a*(T-score F K r k gain))%fps O)%Q
}.

Inductive credit (F:tape -> ser) (K:ser) (r:tape) : tape -> Prop :=
| credit_at n h d g c t k gain :
    frame n h d g c t k gain ->
    status h (replay h (score F K r k gain)-J)%fps ->
    credit F K r (row (d-2*k) (g+gain) c >> t).
Definition book F K r := credit F K r (Streams.tl r).

Lemma book0 F K : plan F K -> book F K base.
Proof.
  intro A0. unfold book. cbn [base Streams.tl]. unfold blank. rewrite const_unfold at 1.
  change (credit F K base (row (13-2*0) (11+0) 3 >> blank)).
  econstructor 1 with (n:=O) (h:=[]).
  - apply report; [change (Log [] (A >> const A)); rewrite <- (const_unfold _ A); exact seed|cbn; lia].
  - cbn [status replay]. eapply resetP_eq; [|exact (first_score _ _ A0)].
    rewrite score0. reflexivity.
Qed.

Lemma collect F K r : plan F K -> Past r -> book F K r -> relay (drive r) r.
Proof.
  intros A0 P B z s G.
  assert (S0:s=Streams.tl r) by (inversion G; reflexivity).
  pose proof (deliver _ _ A0 _ _ _ P G) as Y. subst s.
  clear G. unfold book in B. generalize dependent (Streams.tl r). intros s B.
  destruct B as [n h d g c t k gain R Q0].
  exists n,(F r+K*cst (q k+(1#2)*q gain))%fps,zero. split.
  - constructor 1 with (h:=h); [exact R|]. left.
    eapply status_eq; [|exact Q0]. unfold amount,score,unpaid.
    apply sub_respects; [apply replay_eq|reflexivity]. ring.
  - unfold add. cbn [mul constant]. rewrite Y,(delay_zero _ _ A0). coefficient (zero O). ring.
Qed.

(* Restore the nonnegative credit depending on the particular history
   selected by the nested replay. Its constant coefficient is zero. *)
Lemma refill {F K r} n : plan F K -> accepted n (F r) zero (Streams.tl r) -> book F K r.
Proof.
  intros A0. unfold book. generalize (Streams.tl r). intros s [h d g c t k gain R G].
  econstructor; [exact R|]. unfold amount in G.
  eapply raise_status; [exact G|]. unfold score.
  eapply pass_eq with (p:=(K*cst (q k+(1#2)*q gain))%fps); [ring|].
  apply pass_mul; [exact (extra _ _ A0)|apply const_pos].
  destruct R as [_ _ D0 N]. pose proof (qnon _ D0). pose proof (qnon gain ltac:(lia)). lra.
Qed.

End GluePlan27.

Module GlueRoot27.
Import GlueStep27.
Import GlueCut27.
Import GlueWalk27.
Import GlueLive27.
Import GlueLift27.
Import GluePlan27.
Local Open Scope Z_scope.

Lemma send_credit F K r t y v s u :
  plan F K -> Past r -> send r y v t -> credit F K r s ->
  s=Streams.tl r -> u=Streams.tl t -> Run y v s u ->
  108<=y -> y mod 2=0 -> (v=0 \/ v=2) ->
  book F K t.
Proof.
  intros A0 P D0 [n h d g c tail k gain R G] S0 U0 R0 Y Z0 V0.
  pose proof (rebase _ _ _ _ _ _ _ d gain R0) as W0.
  replace (g+gain-gain) with g in W0 by lia. replace (y+gain) with (gain+y) in W0 by lia.
  destruct R as [B N D1 X I0 J0 F0 C0].
  pose proof (fire _ _ _ (gain+y) _ B ltac:(lia) ltac:(lia) V0 W0) as L0.
  destruct (write_bound correct B W0 ltac:(lia)) as [H0 _]. cbn [dim] in H0.
  pose proof (saved_dim L0) as H1.
  assert (E0:dim (Streams.tl r)+2*k=d). { rewrite <-S0. cbn [dim]. lia. }
  pose proof (sent _ _ A0 _ _ _ _ k gain P D0 D1 X ltac:(rewrite <-U0; auto)
    ltac:(rewrite <-U0; lia)) as K0. unfold payment in K0. rewrite E0 in K0.
  unfold book. rewrite <-U0. destruct u as [[d0 g0 c0] tail0].
  replace d0 with (d0-2*0) by lia. replace g0 with (g0+0) by lia.
  econstructor 1 with (n:=S n) (h:=Call (gain+y) v (row d g c >> tail)::h).
  - apply report; [exact L0|cbn; lia].
  - cbn [status replay dim]. apply status_known; [lia|].
    eapply raise_status; [exact G|exact K0].
Qed.

Lemma expose {F K r e b p t} :
  credit F K r (row e b p >> t) ->
  exists n h d g k gain, e=d-2*k /\ b=g+gain /\ frame n h d g p t k gain /\
    status h (replay h (score F K r k gain)-J)%fps.
Proof.
  inversion 1 as [n h d g c s k gain B G]. subst.
  exists n,h,d,g,k,gain. split; [reflexivity|]. split; [reflexivity|]. auto.
Qed.

Lemma hold_credit F K r t e b p s y :
  plan F K -> Past r -> hold r y t -> credit F K r (row e b p >> s) ->
  Streams.tl t=row (e-2) (b+y) p >> s ->
  3<e -> 108<=y -> y mod 2=0 -> book F K t.
Proof.
  intros A0 P D0 R T0 E0 Y Z0. destruct (expose R)
    as (n & h & d & g & k & gain & -> & -> & [B N D1 X I0 J0 F0 C0] & G).
  unfold book. rewrite T0.
  replace (d-2*k-2) with (d-2*(k+1)) by lia. replace (g+gain+y) with (g+(gain+y)) by lia.
  econstructor 1 with (h:=h) (n:=S n).
  - constructor; auto; lia.
  - eapply raise_status; [exact G|exact (held _ _ A0 _ _ _ _ _ P D0 D1 X)].
Qed.

Lemma fuse_credit F K r t e b p s :
  cut_pass -> plan F K -> Past r -> fuse r t -> credit F K r (row e b p >> s) ->
  Streams.tl r=row e b p >> s -> Streams.tl t=s -> book F K t.
Proof.
  intros H0 A0 P D0 R T0 T1. destruct (expose R)
    as (n & h & d & g & k & gain & -> & -> & [B N D1 X I0 J0 F0 C0] & G).
  assert (A1:dim (Streams.tl r)<=goods (Streams.tl r)-gain+2).
  { destruct (log_mass _ _ B) as (i & m & U & _). apply tail_mass in U.
    rewrite T0. cbn [goods dim]. lia. }
  destruct (fused _ _ A0 _ _ _ _ P D0 D1 X A1) as (T & U & M0 & Q0 & Q1).
  rewrite T0 in M0. cbn [saved] in M0.
  replace (d-2*k+2*k) with d in M0 by lia. replace (g+gain-gain) with g in M0 by lia.
  pose proof (raise_before G Q0 Q1) as S0.
  pose proof (histories H0 n _ _ B N _ _ U (no_pay _) S0) as L0.
  apply (refill (length h) A0). rewrite T1.
  eapply accept_eq; [exact M0|exact L0].
Qed.

Lemma update F K r t :
  cut_pass -> plan F K -> Past r -> book F K r -> Round r t -> book F K t.
Proof.
  intros H0 A0 P B R0. unfold Round in R0. remember (drive r) as x.
  remember 0 as v. destruct R0; subst x v; cbn [drive] in *.
  - eapply send_credit with (y:=6*n) (v:=0);
      [exact A0|exact P|eapply sendD; eassumption|exact B|
       reflexivity|reflexivity|eassumption|lia|lia|auto].
  - eapply fuse_credit with (e:=e) (b:=h) (p:=p) (s:=t);
      [exact H0|exact A0|exact P|eapply fuseM; eassumption|exact B|reflexivity|reflexivity].
  - eapply hold_credit with (e:=e) (b:=h) (p:=p) (s:=t) (y:=6*n+4-4*l);
      [exact A0|exact P|eapply holdW; eassumption|exact B| |auto|lia|lia].
    cbn [Streams.tl]. replace (h+(6*n+4-4*l)) with (h+6*n+4-4*l) by lia. reflexivity.
  - eapply send_credit with (y:=6*n+4-4*l) (v:=2);
      [exact A0|exact P|eapply sendR; cbn [dim]; eassumption|exact B|
       reflexivity|reflexivity|eassumption|lia|lia|auto].
Qed.

Theorem root_replay F K : cut_pass -> plan F K -> root_entry.
Proof.
  intros H0 A0 r P. eapply collect; [exact A0|exact P|].
  induction P; [apply book0; auto|eapply update; eassumption].
Qed.
Theorem by_plan F K : cut_pass -> plan F K -> long_safe -> ~halts machine27 c0.
Proof. intros H0 A0. apply by_replay; [auto|eapply root_replay; eassumption]. Qed.

End GlueRoot27.

Module GlueLedger27.
Import GlueStep27.
Import GlueCut27.
Import GlueWalk27.
Import GlueLive27.
Import GlueLift27.
Import GluePlan27.
Import GlueRoot27.
Local Open Scope fps_scope.

Module Export RowBill.
(* Move the v term to the following row. Only the newest v remains
   unabsorbed; it belongs to the terminal estimate. *)
Definition last_v h :=
  match h with [] => 0%Q | Call _ v _ :: _ => q v end.
Definition body h := bill h - lag (length h)*(one-H)*cst (last_v h).
Definition ledger h G m := (G*body h)%fps (m+length h)%nat.

Lemma body_next h x v t :
  body (Call x v t::h) ≡ body h + lag (length h)*
    (cst (q x+last_v h) + H*cst (q (dim t)-last_v h)).
Proof.
  unfold body at 1. unfold bill. cbn [replay length]. rewrite lag_step,replay_formula.
  unfold body. change (last_v (Call x v t::h)) with (q v).
  unfold source,V. liftq. ring.
Qed.

Lemma reading h x v t G m :
  ledger (Call x v t::h) G m ==
  (ledger h G (S m)+G (S m)*(q x+last_v h)+(G*H)%fps (S m)*(q (dim t)-last_v h))%Q.
Proof.
  assert (F:G*body (Call x v t::h) ≡ G*body h + lag (length h)*
    (cst (q x+last_v h)*G+cst (q (dim t)-last_v h)*(G*H))).
  { rewrite body_next. ring. }
  unfold ledger. cbn [length]. rewrite Nat.add_succ_r. rewrite (F _).
  unfold add at 1. rewrite lag_mul.
  rewrite (proj2 (Nat.ltb_ge (S (m+length h)) (length h)) ltac:(lia)). replace (S (m+length h)-length h)%nat with (S m) by lia.
  unfold add. rewrite !(const_mul _ _ (S m)). unfold scale. change (S m+length h)%nat with (S (m+length h)). ring.
Qed.

Lemma no_ledger G m : ledger [] G m == 0.
Proof.
  assert (F:G*body [] ≡ zero) by (change (G*(zero-one*(one-H)*zero) ≡ zero); ring).
  unfold ledger. rewrite (F _). destruct (m+length [])%nat; reflexivity.
Qed.

Lemma terminal h X k :
  bill h+lag (length h)*stub X k ≡
  body h + lag (length h)*(cst (X+last_v h) + H*cst (2*k-last_v h)).
Proof. unfold body,stub. liftq. ring. Qed.

Lemma tail_cost J0 h G i X k :
  let j := (i+length h)%nat in
  (G*(bill h+lag (length h)*stub X k-J0))%fps j ==
  (ledger h G i+(X+last_v h)*G i+(2*k-last_v h)*(G*H)%fps i-(G*J0)%fps j)%Q.
Proof.
  intros j.
  assert (F:G*(bill h+lag (length h)*stub X k-J0) ≡
    G*body h+lag (length h)*(cst (X+last_v h)*G+cst (2*k-last_v h)*(G*H))-G*J0).
  { rewrite terminal. ring. }
  rewrite (F j). unfold sub,add,opp. rewrite lag_mul.
  rewrite (proj2 (Nat.ltb_ge j (length h)) ltac:(unfold j; lia)).
  replace (j-length h)%nat with i by (unfold j; lia).
  unfold add. rewrite !(const_mul _ _ i). unfold scale.
  change ((G*body h)%fps j) with (ledger h G i). ring.
Qed.

End RowBill.
Local Close Scope fps_scope.
Lemma last_bounds {h r} : Log h r -> 0<=last_v h<=2.
Proof.
  destruct 1 as [|h r t x v K B Z0 [->| ->] U]; cbn [last_v]; unfold inject_Z; split; lra.
Qed.

(* A reserve can be zero everywhere. An isolated positive HG at j can
   instead be covered by switching r from zero to HG_j at j, provided
   the later coefficients cover that fixed amount. *)
Definition reserve_at (G r:ser) (i:nat) :=
  0<=r i<=r (S i) /\ G (S i)+8*r (S i)<=0 /\
  mul G H (S i)+2*r i<=r (S i).

Lemma pay_mass (G r:ser) i x d v m b w :
  reserve_at G r i -> 0<=v<=2 -> 2<=d<=m+24 -> b<=13 ->
  108<=x -> 2*x+24<=8*w ->
  G (S i)*(w+v) + mul G H (S i)*(d-v) + r i*(m+2*x+d+b) <= r (S i)*m.
Proof.
  intros [[R S0] [N A0]] V0 D0 K X Y.
  assert (U: (mul G H (S i)+r i)*(d-v) <= (r (S i)-r i)*(m+24)).
  { eapply Qle_trans with (y:=(r (S i)-r i)*(d-v)).
    - apply Qmult_le_compat_r; lra.
    - rewrite (Qmult_comm _ (d-v)), (Qmult_comm _ (m+24)).
      apply Qmult_le_compat_r; lra. }
  assert (F:G (S i)*(w+v) <= -r (S i)*(2*x+24)).
  { eapply Qle_trans with (y:=(-8*r (S i))*(w+v)).
    - apply Qmult_le_compat_r; lra.
    - nra. }
  nra.
Qed.

Definition keep h (C:Q) := match (h:list event) with [] => 0 | _ => C end.

Lemma toll {h x v t P} :
  Log h t -> known (replay (Call x v t::h) P-J)%fps ->
  108<=q x -> forall C, C<=1680 ->
  2*q x+24<=8*(q x-(C-keep h C)).
Proof.
  intros B G X C0 U. destruct h as [|a0 h].
  - destruct (minimum _ G) as [K _]. cbn [replay] in K.
    unfold sub,add,opp in K. rewrite source0 in K. assert (E0:J O==24) by reflexivity.
    rewrite E0 in K. cbn [keep]. lra.
  - cbn [keep]. lra.
Qed.

Lemma carried {i h t G r C P} :
  Log h t -> (h<>[] -> known (replay h P-J)%fps) ->
  C<=1680 -> (forall j, (i<=j)%nat -> reserve_at G r j) ->
  exists m a0, Bound a0 m t /\ (-1<=a0)%Z /\
    ledger h G i + r i*q m <= keep h C*G (i+length h)%nat.
Proof.
  intros K. induction K as [|h s t x v K IH X Z0 V0 U] in i,P|-*; intros A0 D0 F.
  - exists 0%Z,3%Z. split; [apply blank_mass|]. split; [lia|].
    rewrite no_ledger. change (q 0) with 0. cbn [keep]. lra.
  - specialize (A0 ltac:(discriminate)).
    destruct (IH (S i) (source (q x) (q (dim s)) (q v) P) ltac:(intros; exact A0)
      D0 ltac:(intros; apply F; lia)) as (m & b & B & N & M).
    assert (T:(2<=dim s<=m+24)%Z).
    { destruct s as [[d g c] t0]. apply tail_mass in B. cbn [dim]. lia. }
    destruct (run_mass _ _ _ _ U ltac:(lia) ltac:(lia) _ _ 0 B ltac:(lia)) as (z & L0 & W0).
    exists (m+2*x+dim s+v+z)%Z,0%Z. split; [exact W0|]. split; [lia|].
    assert (X0:108<=q x) by exact (qle 108 _ X).
    assert (T0:2<=q (dim s)<=q m+24).
    { split; [apply (qle 2); lia|]. pose proof (qle _ _ (proj2 T)) as T1.
      rewrite inject_Z_plus in T1. exact T1. }
    assert (V1:q (v+z)<=13) by (apply (qle _ 13); lia).
    pose proof (pay_mass _ _ _ _ _ _ _ _ _ (F i (le_n _)) (last_bounds K)
      T0 V1 X0 (toll K A0 X0 _ D0)) as J0.
    rewrite reading. cbn [length keep]. rewrite Nat.add_succ_r.
    replace (m+2*x+dim s+v+z)%Z with (m+2*x+dim s+(v+z))%Z by lia.
    rewrite !inject_Z_plus,inject_Z_mult. rewrite inject_Z_plus in J0.
    change (q 2) with 2. change (S i+length h)%nat with (S (i+length h)) in M.
    destruct h as [|a1 h].
    + cbn [keep length] in *. rewrite Nat.add_0_r in *. lra.
    + cbn [keep] in *. lra.
Qed.

Lemma accounted {h t G r C P i} :
  Log h t -> (h<>[] -> known (replay h P-J)%fps) ->
  C<=1680 -> r i==0 -> (forall j, (i<=j)%nat -> reserve_at G r j) ->
  ledger h G i <= keep h C*G (i+length h)%nat.
Proof.
  intros K U D0 R F. destruct (carried K U D0 F) as (m & _ & _ & _ & B).
  rewrite R in B. lra.
Qed.

End GlueLedger27.

Module GlueSigns27.
Import GlueStep27.
Import GlueCut27.
Import GlueWalk27.
Import GlueLive27.
Import GlueLift27.
Import GluePlan27.
Import GlueRoot27.
Import GlueLedger27.
Local Open Scope fps_scope.

Definition Early P G E i :=
  let A0 := G*a in
  let W0 := A0*(one-H) in
  (forall j, (j<=i)%nat -> (0<=A0 j /\ 0<=(A0*H)%fps j /\ 0<=W0 j)%Q) /\
  (0<=(P*E)%fps i+74*W0 i)%Q.

Local Close Scope fps_scope.
Definition toll_at (G:ser) i k v :=
  ((225#2)+108*k+v)*G (S i)+(2*k-v)*mul G H (S i).
Definition margin G P E i k :=
  toll_at G i k 0 <= mul P E i /\ toll_at G i k 2 <= mul P E i.
Definition regular E := E=EM \/ E=add (EW 0) zero \/ E=add (EW 1) zero.
Definition Late P G E i :=
  exists C r, C<=1680 /\ r (S i)==0 /\
  (forall j, (S i<=j)%nat -> reserve_at G r j) /\
  (forall j, (S i<=j)%nat -> C*G j<=mul G J j) /\
  G (S i)<=0 /\ 108*G (S i)+2*mul G H (S i)<=0 /\
  margin G P E i 3 /\ (regular E -> margin G P E i 0).

Definition Signs :=
  forall b E, Delete b E -> forall u i,
  let P := mul test (power u) in let G := mul P (diff b) in
  Early P G E i \/ Late P G E i.

Lemma margin_ok (G:ser) P E i k k0 v :
  k0<=k -> 0<=v<=2 -> 108*G (S i)+2*mul G H (S i)<=0 ->
  margin G P E i k0 -> toll_at G i k v <= mul P E i.
Proof.
  intros K V0 F [X Y]. unfold toll_at in *.
  assert (A0:(k-k0)*(108*G (S i)+2*mul G H (S i))<=0) by nra.
  assert (D0:v*(G (S i)-mul G H (S i))<=0 \/
    v*(G (S i)-mul G H (S i))<=2*(G (S i)-mul G H (S i))).
  { destruct (Qlt_le_dec 0 (G (S i)-mul G H (S i))); [right|left]; nra. }
  destruct D0; lra.
Qed.

Lemma enough_tail i k v P (G:ser) E X :
  (0<=k)%Z -> ((k<3)%Z -> regular E) -> 0<=v<=2 ->
  (225#2)+108*q k<=X -> G (S i)<=0 ->
  108*G (S i)+2*mul G H (S i)<=0 ->
  margin G P E i 3 -> (regular E -> margin G P E i 0) ->
  (X+v)*G (S i)+(2*q k-v)*mul G H (S i) <= mul P E i.
Proof.
  intros A0 K V0 F N D0 U B.
  eapply Qle_trans with (y:=toll_at G i (q k) v).
  - unfold toll_at. nra.
  - destruct (Z_lt_ge_dec k 3) as [J0|J0].
    + apply (margin_ok _ _ _ _ _ _ _ (qnon k A0) V0 D0 (B (K J0))).
    + apply (margin_ok _ _ _ _ _ _ _ (qle 3 k ltac:(lia)) V0 D0 U).
Qed.

Lemma floor_invoice {n h d g c t k gain y T C} :
  frame n h d g c t k gain -> 225#2<=y -> C<=1680 ->
  initial_or n h (invoice J h k gain y T) ->
  (225#2)+108*q k<=q gain+y-(C-keep h C).
Proof.
  intros [B N A0 X I0 F J0 D0] Y U K.
  pose proof (qle _ _ X) as X0. rewrite inject_Z_mult in X0. change (q 108) with 108 in X0.
  destruct h; [|cbn [keep]; lra]. cbn [keep].
  change (initial_or n [] (fresh (q gain+y) (q k) T)) in K.
  destruct K as [R|[-> [_ R]]].
  - pose proof (reset_min _ R) as M0. rewrite fresh_x in M0.
    destruct (blank_row B) as (-> & _).
    pose proof (qle k 5 ltac:(lia)) as Q0. change (q 5) with 5 in Q0. lra.
  - pose proof (opened_min _ R) as M0. rewrite fresh_x in M0.
    specialize (J0 eq_refl). subst k. change (q 0) with 0. lra.
Qed.

End GlueSigns27.

Module GluePass27.
Import GlueStep27.
Import GlueCut27.
Import GlueWalk27.
Import GlueLive27.
Import GlueLift27.
Import GluePlan27.
Import GlueRoot27.
Import GlueLedger27.
Import GlueSigns27.
Local Open Scope fps_scope.

Lemma early_fee i P G E T :
  Early P G E i -> fuel 74 T ->
  (0<=(G*a*T+P*E)%fps i)%Q.
Proof.
  intros [F K] (X & D0 & W & X0 & D1 & W0 & W1 & A0).
  assert (W2:pos (W-cst 74)).
  { intros [|j]; unfold sub,add,opp; cbn [constant]; [lra|].
    specialize (W0 (S j)). lra. }
  assert (R:G*a*T+P*E ≡ X*(G*a)+D0*(G*a*H)+(W-cst 74)*(G*a*(one-H))+
    (P*E+cst 74*(G*a*(one-H)))) by (rewrite A0; ring).
  rewrite (R i). unfold add. rewrite (const_mul 74 _ i). unfold scale.
  apply qplus; [|exact K]. apply qplus.
  - apply qplus.
    + apply pos_limited; [auto|intros j N; exact (proj1 (F _ N))].
    + apply pos_limited; [auto|intros j N; exact (proj1 (proj2 (F _ N)))].
  - apply pos_limited; [auto|intros j N; exact (proj2 (proj2 (F _ N)))].
Qed.

Lemma late_fee n h d g c t k gain y T i G P E :
  frame n h d g c t k gain -> (225#2<=y)%Q ->
  initial_or n h (invoice J h k gain y T) ->
  ((k<3)%Z -> regular E) -> Late P G E i ->
  let j := (S i+length h)%nat in
  ((G*(bill h+lag (length h)*stub (q gain+y) (q k)-J))%fps j <= (P*E)%fps i)%Q.
Proof.
  intros R Y B F (C0 & r & U & Z0 & A0 & J0 & N & D0 & M0 & V0) j.
  pose proof (floor_invoice R Y U B) as X0.
  destruct R as [L0 _ R0].
  pose proof (enough_tail _ _ _ _ _ _ _ R0 F (last_bounds L0) X0 N D0 M0 V0) as K.
  assert (K0:h<>[] -> known (replay h (stub (q gain+y) (q k)+L*a*T)-J)).
  { intro G0. eapply known_eq; [apply measured|].
    destruct B as [B|[_ [B _]]]; [destruct h; easy|easy]. }
  pose proof (accounted L0 K0 U Z0 A0) as A1.
  specialize (J0 j ltac:(unfold j; lia)).
  unfold j in *. rewrite (tail_cost J h G (S i) (q gain+y) (q k)).
  destruct h; cbn [keep length] in *; [rewrite Nat.add_0_r in *|]; lra.
Qed.

Lemma projected u p : Pass p -> pos (test*power u*p).
Proof. intro G0. eapply transfer; [apply assoc|apply G0]. Qed.
Lemma invoice_ok {n h k gain y T} :
  initial_or n h (invoice J h k gain y T) -> Pass (invoice J h k gain y T).
Proof. intros [B|[_ [_ (p & _ & [G0 _])]]]; [destruct h; apply B|auto]. Qed.

Lemma lower_rule P b B n base T E j :
  pos (P*(b*prior J B (lag n) base T)) ->
  (j<n)%nat \/ (exists i, j=(i+n)%nat /\ Early P (P*diff b) E i /\ fuel 74 T) ->
  (0<=(P*cut J b B (lag n) base T E)%fps j)%Q.
Proof.
  intros D0 F.
  assert (V0:P*cut J b B (lag n) base T E ≡
    P*(b*prior J B (lag n) base T)+lag n*((P*diff b)*a*T+P*E)).
  { rewrite cut_lower. ring. }
  rewrite (V0 j). unfold add at 1. apply qplus; [apply D0|].
  rewrite lag_mul. destruct F as [K|(i & -> & K & G0)].
  - rewrite (proj2 (Nat.ltb_lt _ _) K). apply Qle_refl.
  - rewrite (proj2 (Nat.ltb_ge (i+n) n) ltac:(lia)).
    replace (i+n-n)%nat with i by lia. apply early_fee; auto.
Qed.

Lemma upper_rule P b B n base T E i :
  pos (P*prior J B (lag n) base T) ->
  ((P*diff b*(B+lag n*base-J))%fps (S i+n)%nat <= (P*E)%fps i)%Q ->
  (0<=(P*cut J b B (lag n) base T E)%fps (i+n)%nat)%Q.
Proof.
  intros D0 F.
  assert (V0:L*(P*cut J b B (lag n) base T E) ≡
    P*prior J B (lag n) base T-P*diff b*(B+lag n*base-J)+L*(lag n*(P*E))).
  { unfold cut,prior,diff. ring. }
  rewrite !delay_mul in V0. specialize (V0 (S (i+n))).
  unfold sub,add,opp in V0. cbn [delay] in V0. rewrite lag_mul in V0.
  rewrite (proj2 (Nat.ltb_ge (i+n) n) ltac:(lia)) in V0.
  replace (i+n-n)%nat with i in V0 by lia.
  rewrite V0. specialize (D0 (S (i+n))). change (S i+n)%nat with (S (i+n)) in F.
  unfold sub,add,opp in F. lra.
Qed.

Theorem all_cuts : Signs -> cut_pass.
Proof.
  intros A0 n h d g c t k gain y T b E R Y U D0 K N u.
  pose proof (invoice_ok N) as V0.
  set (P:=test*power u).
  assert (V1:pos (P*(b*invoice J h k gain y T))).
  { apply projected. destruct D0.
    - eapply pass_eq; [|exact V0]. ring.
    - apply pass_a. exact V0. }
  eapply transfer; [symmetry; apply assoc|]. intro j.
  destruct (lt_dec j (length h)) as [J0|J0].
  - apply lower_rule; [exact V1|left; exact J0].
  - set (i:=(j-length h)%nat). replace j with (i+length h)%nat by (unfold i; lia).
    destruct (A0 _ _ D0 u i) as [F|F].
    + apply lower_rule; [exact V1|]. right. exists i. auto.
    + apply upper_rule; [exact (projected _ _ V0)|].
      eapply late_fee; [exact R|auto|exact N| |exact F].
      intro Q0. destruct D0; [right; auto|left; reflexivity].
Qed.

Theorem by_signs F K : Signs -> plan F K -> long_safe -> ~halts machine27 c0.
Proof. intros A0 P. apply (by_plan F K); [now apply all_cuts|exact P]. Qed.

End GluePass27.
End Accounting27.

Module GlueNorm27.
Import Individual62.
Import Lia ZArith QArith Lqa Qabs List.
Import Machine27 Star27 Clock27 Series27 Transfer27 Birth27 Low27 Cone27
  Window27 Replay27 Entry27 Safety27 ListNotations.

Import Glue27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation row := Star27.C.
Local Notation cst := constant.

Import GlueStep27.
Import GlueCut27.
Import GlueWalk27.
Import GlueLive27.
Import GlueLift27.
Import GluePlan27.
Import GlueRoot27.
Import GlueLedger27.
Import GlueSigns27.
Import GluePass27 HNorm27.
Definition w := (5#6).
Definition bounded p B := 0<=B /\ forall n, norm w n p<=B.
Lemma w_pos : 0<=w.
Proof. unfold w. lra. Qed.
Lemma lift p q B : p≡q -> bounded p B -> bounded q B.
Proof. intros A0 [B0 N]. split; [auto|]. intro i. rewrite <-A0. auto. Qed.
Lemma weaken p x y : bounded p x -> x<=y -> bounded p y.
Proof. intros [X K] Y. split; [lra|intro n; specialize (K n); lra]. Qed.
Lemma b_add p q x y : bounded p x -> bounded q y -> bounded (add p q) (x+y).
Proof.
  intros [X K] [Y R]. split; [lra|]. intro i.
  eapply Qle_trans; [apply norm_add; exact w_pos|apply Qplus_le_compat; auto].
Qed.
Lemma b_sub p q x y : bounded p x -> bounded q y -> bounded (sub p q) (x+y).
Proof.
  intros P [Y R]. apply b_add; [auto|]. split; [auto|].
  assert (E:opp q ≡ scale (-1) q) by (intros i; unfold opp,scale; ring).
  intro n. rewrite E, norm_scale. change (1*norm w n q<=y). specialize (R n). lra.
Qed.
Lemma b_mul p q x y : bounded p x -> bounded q y -> bounded (mul p q) (x*y).
Proof.
  intros [X K] [Y R]. split; [apply Qmult_le_0_compat; auto|].
  intro i. eapply Qle_trans; [apply norm_mul; exact w_pos|].
  apply Qmult_le_compat_nonneg; split; try apply norm_pos; auto using w_pos.
Qed.

Lemma b_const x y : -y<=x<=y -> bounded (cst x) y.
Proof.
  intros [A0 B]. split; [lra|intro n].
  rewrite <-psingle. eapply Qle_trans; [apply poly_bound; exact w_pos|].
  cbn [pnorm]. assert (Qabs x<=y) by (rewrite Qabs_Qle_condition; split; lra).
  lra.
Qed.

Lemma b_one : bounded one 1.
Proof. apply b_const. split; lra. Qed.
Lemma b_L : bounded L 1.
Proof.
  split; [lra|]. intros [|n]; [cbn [norm]; lra|]. unfold L. rewrite norm_delay.
  pose proof (proj2 b_one n). unfold w in *. lra.
Qed.
Lemma b_zero : bounded zero 0.
Proof. apply b_const. split; lra. Qed.
Lemma b_a : bounded a (6#5).
Proof. split; [lra|apply H27.a_norm_56]. Qed.
Lemma b_H : bounded H (3#2).
Proof.
  split; [lra|]. intro n. eapply Qle_trans; [apply norm_weight; unfold w; split; lra|].
  apply H27.H_norm.
Qed.
Lemma b_C : bounded Series27.C 4.
Proof.
  assert (A0:Series27.C ≡ (one-L+L*H)%fps) by (rewrite delay_mul; reflexivity).
  eapply lift; [symmetry; exact A0|].
  eapply weaken; [apply b_add; [apply b_sub; [apply b_one|apply b_L]|apply b_mul; [apply b_L|apply b_H]]|lra].
Qed.
Lemma b_V : bounded V 3.
Proof.
  eapply weaken; [apply b_mul; [apply b_L|apply b_sub; [apply b_one|apply b_H]]|lra].
Qed.

Lemma b_J : bounded J 270.
Proof.
  assert (B:forall n (s:ser), (forall i, s i==J (n+i)%nat) ->
    forall k, norm w k s<=264+24*q (Z.of_nat n)).
  { intros n s T k. induction k as [|k IH] in n,s,T|-*.
    - cbn [norm]. pose proof (qnon (Z.of_nat n) ltac:(lia)). lra.
    - specialize (IH (S n) (tail s) ltac:(intro i; unfold tail; rewrite T; replace (n+S i)%nat with (S n+i)%nat by lia; reflexivity)).
      cbn [norm]. rewrite T,Nat.add_0_r. destruct (H27.J_bound n) as [A0 U].
      rewrite Qabs_pos by exact A0. rewrite Nat2Z.inj_succ,<-Z.add_1_r, inject_Z_plus in IH.
      change (q 1) with 1 in IH. unfold w in *. lra. }
  split; [lra|]. intro k. specialize (B O J ltac:(reflexivity) k).
  change (q (Z.of_nat O)) with 0 in B. lra.
Qed.

Lemma b_fee l : 0<=l<=1 -> bounded (EW l) 24 /\ bounded (ER l) 32.
Proof.
  intro K. unfold EW,ER,tau.
  pose proof (b_const (1-(11#2)*l) 5 ltac:(split; lra)) as T.
  pose proof (b_const 2 2 ltac:(split; lra)) as D0.
  pose proof (b_mul _ _ _ _ b_H (b_const l 1 ltac:(split; lra))) as H0.
  split.
  - eapply weaken; [apply b_add; [apply b_add; [exact T|exact (b_mul _ _ _ _ D0 b_H)]|
      apply b_mul; [exact b_a|apply b_sub; [apply b_sub; [exact (b_const (5*l) 5 ltac:(split; lra))|exact H0]|
        apply b_mul; [exact b_C|exact (b_const (1-2*l) 1 ltac:(split; lra))]]]]|lra].
  - eapply weaken; [apply b_add; [apply b_add; [exact T|
      apply b_mul; [apply b_mul; [exact b_L|exact b_a]|apply b_add;
        [apply b_sub; [exact (b_const (5*l-2) 3 ltac:(split; lra))|exact H0]|
         apply b_mul; [exact b_C|exact (b_const (2*l) 2 ltac:(split; lra))]]]]|
         exact (b_mul _ _ _ _ D0 b_V)]|lra].
Qed.

Lemma b_prepay E : Prepay E -> bounded E 32.
Proof.
  destruct 1; [eapply weaken; [exact b_zero|lra]|apply b_fee; split; lra|apply b_fee; split; lra].
Qed.
Lemma b_packet {b E} : Delete b E -> bounded (diff b) 3 /\ bounded E 56.
Proof.
  destruct 1.
  - split.
    + eapply weaken; [apply b_sub; [exact b_one|exact (b_mul _ _ _ _ b_one b_L)]|lra].
    + destruct H0; change 56%Q with (24+32)%Q; apply b_add; [apply b_fee|apply b_prepay|apply b_fee|apply b_prepay]; auto; split; lra.
  - split.
    + eapply weaken; [apply b_sub; [exact b_one|exact (b_mul _ _ _ _ b_a b_L)]|lra].
    + eapply weaken; [apply b_mul; [apply (b_const _ 3); split; lra|exact b_a]|lra].
Qed.

Local Open Scope fps_scope.
Definition pole := one-cst (151#100)*L.
Lemma unpole p i : (pole*p)%fps (S i) == (p (S i)-(151#100)*p i)%Q.
Proof.
  assert (F:pole*p ≡ p-cst (151#100)*(L*p)) by (unfold pole; ring).
  rewrite delay_mul,const_mul in F.
  rewrite (F (S i)). unfold sub,add,opp,scale. cbn [delay]. ring.
Qed.
Definition brief := map (pole*test)%fps (seq 0 13).
Lemma finite_filter : pole*test ≡ poly brief.
Proof.
  intro i. destruct (lt_dec i 13) as [F|F].
  - unfold poly,brief.
    replace (nth i (map (pole*test)%fps (seq 0 13)) 0%Q)
      with ((pole*test)%fps (nth i (seq 0 13) O)).
    + rewrite seq_nth; auto. reflexivity.
    + rewrite <- (map_nth (pole*test)%fps (seq 0 13) O i). apply nth_indep. rewrite length_map, length_seq. assumption.
  - replace i with (S (S (11+(i-13)))%nat) by lia. unfold poly.
    rewrite nth_overflow by (unfold brief; rewrite length_map,length_seq; lia).
    rewrite unpole. unfold test,sub,add,opp. rewrite !(delay_mul _ _).
    cbn [delay one constant Nat.add weights].
    change (0 + - ((23#25)*((151#100)*rise (6+(i-13)))%Q) - (151#100)*(0 + - ((23#25)*rise (6+(i-13))))==0)%Q. ring.
Qed.
Lemma filter_size : bounded (pole*test) 5.
Proof.
  split; [lra|]. intro n. rewrite finite_filter.
  eapply Qle_trans; [apply poly_bound; exact w_pos|vm_compute; discriminate].
Qed.

Fixpoint geom (x:Q) n := match n with O => 1%Q | S j => (geom x j*x)%Q end.
Lemma power_size u : bounded (power u) (geom (6#5) u).
Proof. induction u; [exact b_one|apply b_mul; [exact IHu|exact b_a]]. Qed.

End GlueNorm27.

Module GlueTail27.
Import Individual62.
Import Lia ZArith QArith Lqa Qabs List.
Import Machine27 Star27 Clock27 Series27 Transfer27 Birth27 Low27 Cone27
  Window27 Replay27 Entry27 Safety27 ListNotations.

Import Glue27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation row := Star27.C.
Local Notation cst := constant.

Import GlueStep27.
Import GlueCut27.
Import GlueWalk27.
Import GlueLive27.
Import GlueLift27.
Import GluePlan27.
Import GlueRoot27.
Import GlueLedger27.
Import GlueSigns27.
Import GluePass27 HNorm27.
Import GlueNorm27.
Definition growth := geom (6#5).
Lemma grows n : 0<=growth n.
Proof.
  induction n; [apply Qle_refl || cbn; lra|].
  change (0<=growth n*(6#5)). lra.
Qed.
Lemma norm_one n p : Qabs (p n) <= norm w (S n) p * growth n.
Proof.
  induction n as [|n IH] in p|-*.
  - change (Qabs (p O) <= (Qabs (p O)+w*0)*1). lra.
  - specialize (IH (tail p)). change (tail p n) with (p (S n)) in IH.
    change (Qabs (p (S n)) <= (Qabs (p O)+w*norm w (S n) (tail p))*(growth n*(6#5))).
    pose proof (Qmult_le_0_compat _ _ (Qabs_nonneg (p O)) (grows n)).
    unfold w in *. lra.
Qed.

Definition strong (p:ser) B r n := p n + r + 4*B*growth n<=0.
Lemma forward (p:ser) B r n :
  bounded (mul pole p) B -> 0<=r -> strong p B r n -> strong p B r (S n).
Proof.
  intros [U K] R F. specialize (K (S (S n))).
  pose proof (Qmult_le_compat_r _ _ _ K (grows (S n))) as A0.
  pose proof (norm_one (S n) (mul pole p)) as W.
  rewrite (unpole _ _) in W. rewrite Qabs_Qle_condition in W.
  unfold strong in *. change (growth (S n)) with (growth n*(6#5)) in *.
  pose proof (Qmult_le_0_compat _ _ U (grows n)). lra.
Qed.

Lemma negative (p:ser) B r n : 0<=B -> strong p B r n -> p n+r<=0.
Proof.
  unfold strong. intros U T. pose proof (Qmult_le_0_compat _ _ U (grows n)). lra.
Qed.

Local Open Scope fps_scope.
Definition debt G C := cst C*G-G*J.
Definition fee P G E v :=
  cst ((225#2)+v)*G-cst v*(G*H)-L*(P*E).
Definition checkpoint P G E B C r n :=
  strong G (3*B) (8*r) n /\ strong (G*H) (5*B) r n /\
  strong (debt G C) (6000*B) 0 n /\
  strong (fee P G E 0) (500*B) 0 n /\ strong (fee P G E 2) (500*B) 0 n.

Lemma checkpoint_step P b E B C r n :
  bounded (pole*P) B -> Delete b E -> (0<=C<=1680)%Q -> (0<=r)%Q ->
  checkpoint P (P*diff b) E B C r n -> checkpoint P (P*diff b) E B C r (S n).
Proof.
  intros A0 U K R (J0 & J1 & J2 & J3 & J4).
  destruct (b_packet U) as [K0 K1]. pose proof (proj1 A0) as B0.
  set (G:=P*diff b) in *.
  assert (X:bounded (pole*G) (3*B)).
  { unfold G. eapply lift; [symmetry; apply assoc|].
    eapply weaken; [exact (b_mul _ _ _ _ A0 K0)|lra]. }
  assert (Y:bounded (pole*(G*H)) (5*B)).
  { eapply lift; [symmetry; apply assoc|]. eapply weaken; [exact (b_mul _ _ _ _ X b_H)|lra]. }
  assert (D0:bounded (pole*debt G C) (6000*B)).
  { eapply lift with (p:=cst C*(pole*G)-(pole*G)*J); [unfold debt; ring|].
    eapply weaken; [apply b_sub; [apply b_mul; [apply (b_const C 1680); split; lra|exact X]|
      exact (b_mul _ _ _ _ X b_J)]|lra]. }
  assert (V0:forall v, (0<=v<=2)%Q -> bounded (pole*fee P G E v) (500*B)).
  { intros v F. eapply lift with (p:=cst ((225#2)+v)*(pole*G)-cst v*(pole*(G*H))-L*((pole*P)*E)).
    - unfold fee. ring.
    - eapply weaken; [apply b_sub; [apply b_sub;
        [apply b_mul; [apply (b_const _ 115); split; lra|exact X]|
         apply b_mul; [apply (b_const _ 2); split; lra|exact Y]]|
        apply b_mul; [exact b_L|exact (b_mul _ _ _ _ A0 K1)]]|lra]. }
  unfold checkpoint. repeat split; apply forward; try assumption; try lra; apply V0; split; lra.
Qed.

Lemma checkpoint_later {P b E B C r n} :
  bounded (pole*P) B -> Delete b E -> (0<=C<=1680)%Q -> (0<=r)%Q ->
  checkpoint P (P*diff b) E B C r n ->
  forall j, (n<=j)%nat -> checkpoint P (P*diff b) E B C r j.
Proof. intros A0 D0 K R B0 j J0. induction J0; [auto|eapply checkpoint_step; eassumption]. Qed.

Lemma terminal_fee P G E i v :
  ((fee P G E v)%fps (S i)<=0)%Q ->
  (toll_at G i 0 v <= (P*E)%fps i)%Q.
Proof.
  unfold fee,toll_at,sub,add,opp. rewrite (delay_mul _ (S i)), !(const_mul _ _ (S i)).
  unfold scale. cbn [delay]. lra.
Qed.

Local Close Scope fps_scope.
Definition local P (G:ser) E C i :=
  C*G (S i)<=mul G J (S i) /\
  G (S i)<=0 /\ 108*G (S i)+2*mul G H (S i)<=0 /\
  margin G P E i 3 /\ (regular E -> margin G P E i 0).
Lemma checkpoint_local {P G E B C r i} :
  0<=B -> 0<=r -> checkpoint P G E B C r (S i) ->
  local P G E C i /\ G (S i)+8*r<=0 /\ mul G H (S i)+r<=0.
Proof.
  intros B0 R (J0 & J1 & J2 & J3 & J4).
  pose proof (negative _ _ _ _ (Qmult_le_0_compat 3 B ltac:(lra) B0) J0) as X.
  pose proof (negative _ _ _ _ (Qmult_le_0_compat 5 B ltac:(lra) B0) J1) as Y.
  pose proof (negative _ _ _ _ (Qmult_le_0_compat 6000 B ltac:(lra) B0) J2) as D0.
  unfold debt,sub,add,opp in D0. rewrite (const_mul _ _ (S i)) in D0. unfold scale in D0.
  assert (U:margin G P E i 0).
  { split; apply terminal_fee;
      [pose proof (negative _ _ _ _ (Qmult_le_0_compat 500 B ltac:(lra) B0) J3)|
       pose proof (negative _ _ _ _ (Qmult_le_0_compat 500 B ltac:(lra) B0) J4)]; lra. }
  split; [|auto]. split; [lra|]. split; [lra|]. split; [lra|].
  split; [split; apply (margin_ok _ _ _ _ _ 0); auto; try split; lra|auto].
Qed.

Definition prefix P G E e n C r :=
  (forall i, (i<e)%nat -> Early P G E i) /\
  (forall i, (e<=i<n)%nat -> local P G E C i) /\
  (forall i, (S e<=i<n)%nat -> reserve_at G r i).

Lemma above P G E e C r :
  C<=1680 ->
  (forall i, (e<=i)%nat -> local P G E C i) ->
  (forall i, (S e<=i)%nat -> reserve_at G r i) ->
  forall i, (e<=i)%nat -> Late P G E i.
Proof.
  intros B F U i K. exists C,(fun j=>if (j<=?S i)%nat then 0 else r j).
  split; [auto|]. split; [now rewrite Nat.leb_refl|]. split.
  - intros j J0. specialize (U j ltac:(lia)). unfold reserve_at in *.
    rewrite (proj2 (Nat.leb_gt (S j) (S i)) ltac:(lia)).
    destruct (j<=?S i)%nat; [destruct U as [[T0 T1] [T2 T3]]; repeat split; lra|assumption].
  - split.
    + intros [|j] J0; [lia|]. exact (proj1 (F j ltac:(lia))).
    + exact (proj2 (F _ K)).
Qed.

Theorem conclude P b E B e n C (r:ser) :
  bounded (mul pole P) B -> Delete b E -> 0<=C<=1680 -> 0<=r n ->
  prefix P (mul P (diff b)) E e n C r ->
  checkpoint P (mul P (diff b)) E B C (r n) n ->
  forall i, Early P (mul P (diff b)) E i \/ Late P (mul P (diff b)) E i.
Proof.
  intros A0 D0 K R (E0 & F & U) H0 i. destruct (lt_dec i e) as [M|M]; [left; auto|].
  pose proof (checkpoint_later A0 D0 K R H0) as V0.
  right. eapply above with (C:=C) (r:=fun i=>r (Nat.min i n)) (e:=e); [lra| | |lia].
  - intros j J0. destruct (lt_dec j n) as [N|N]; [apply F; lia|].
    exact (proj1 (checkpoint_local (proj1 A0) R (V0 (S j) ltac:(lia)))).
  - intros j J0. unfold reserve_at. destruct (lt_dec j n) as [N|N].
    + rewrite Nat.min_l by lia. rewrite Nat.min_l by lia. apply U. lia.
    + rewrite !Nat.min_r by lia.
      destruct (checkpoint_local (proj1 A0) R (V0 (S j) ltac:(lia))) as (_ & X & Y).
      repeat split; lra.
Qed.

End GlueTail27.

Module GlueWord27.
Import Lia ZArith List Uint63.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation val := Uint63.to_Z.

Definition digits := list int.
Fixpoint value (l:digits) : Z :=
  match l with []=>0 | x::xs=>val x+wB*value xs end.
Definition single x : digits := if Uint63.eqb x 0 then [] else [x].
Fixpoint succ_nat (l:digits) : digits :=
  match l with
  | []=>[1%uint63]
  | x::xs=>match Uint63.addc x 1 with
      | C0 y=>y::xs | C1 y=>y::succ_nat xs end
  end.
Fixpoint plus_nat (l r:digits) (b:bool) : digits :=
  match l,r with
  | [],_=>if b then succ_nat r else r
  | _,[]=>if b then succ_nat l else l
  | x::xs,y::ys=>
    match (if b then Uint63.addcarryc x y else Uint63.addc x y) with
    | C0 z=>z::plus_nat xs ys false | C1 z=>z::plus_nat xs ys true end
  end.
Fixpoint scale_nat (k c:int) (l:digits) : digits :=
  match l with
  | []=>single c
  | x::xs=>
    let '(u,v):=Uint63.mulc k x in
    match Uint63.addc v c with
    | C0 z=>z::scale_nat k u xs
    | C1 z=>z::scale_nat k (Uint63.add u 1) xs
    end
  end.
Fixpoint isZero (l:digits) :=
  match l with []=>true | x::xs=>if Uint63.eqb x 0 then isZero xs else false end.
Fixpoint ge_nat (l r:digits) (strict:bool) : bool :=
  match l,r with
  | [],_=>if strict then false else isZero r
  | _,[]=>if strict then negb (isZero l) else true
  | x::xs,y::ys=>
    ge_nat xs ys (match Uint63.compare x y with Lt=>true | Eq=>strict | Gt=>false end)
  end.

Lemma value_nonneg l : 0<=value l.
Proof. induction l; cbn [value]; [lia|pose proof (to_Z_bounded a); unfold wB, size in *; lia]. Qed.
Lemma single_ok x : value (single x)=val x.
Proof.
  unfold single. destruct (eqbP x 0); cbn [value]; [rewrite to_Z_0 in *; lia|ring].
Qed.
Lemma succ_ok l : value (succ_nat l)=value l+1.
Proof.
  induction l as [|x xs IH]; cbn [succ_nat value].
  - rewrite to_Z_1. ring.
  - pose proof (addc_spec x 1). rewrite to_Z_1 in H.
    destruct (Uint63.addc x 1); cbn [value interp_carry] in *; lia.
Qed.
Definition bitZ (b:bool) : Z := if b then 1 else 0.
Lemma plus_ok l r b : value (plus_nat l r b)=value l+value r+bitZ b.
Proof.
  induction l as [|x xs IH] in r,b|-*; destruct r as [|y ys]; destruct b;
    cbn [value plus_nat bitZ]; try rewrite succ_ok; cbn [value]; try rewrite to_Z_1; try ring.
  - pose proof (addcarryc_spec x y). destruct (Uint63.addcarryc x y);
      cbn [interp_carry value] in *; rewrite IH; cbn [bitZ]; lia.
  - pose proof (addc_spec x y). destruct (Uint63.addc x y);
      cbn [interp_carry value] in *; rewrite IH; cbn [bitZ]; lia.
Qed.

Lemma scale_ok k c l : value (scale_nat k c l)=val k*value l+val c.
Proof.
  induction l as [|x xs IH] in c|-*; cbn [scale_nat value]; [rewrite single_ok; ring|].
  pose proof (mulc_spec k x) as T. destruct (Uint63.mulc k x) as [u v]. cbn [fst snd] in T.
  assert (K:val (Uint63.add u 1)=val u+1).
  { rewrite add_spec,to_Z_1. apply Z.mod_small.
    pose proof (to_Z_bounded k) as B. pose proof (to_Z_bounded x) as A0.
    pose proof (to_Z_bounded v). pose proof (to_Z_bounded u).
    assert (val k*val x<=(wB-1)*(wB-1)) by nia.
    unfold wB,size in *. lia. }
  pose proof (addc_spec v c). destruct (Uint63.addc v c); cbn [value interp_carry] in *;
    rewrite IH; try rewrite K; nia.
Qed.

Lemma zero_ok l : isZero l=true <-> value l=0.
Proof.
  induction l as [|x xs IH]; cbn [isZero value]; [easy|].
  pose proof (value_nonneg xs). pose proof (to_Z_bounded x).
  destruct (eqbP x 0); rewrite to_Z_0 in *; [rewrite IH|]; unfold wB,size in *; split; intros; try lia; discriminate.
Qed.
Lemma ge_ok l r b : ge_nat l r b=true <-> value r+bitZ b<=value l.
Proof.
  induction l as [|x xs IH] in r,b|-*; destruct r as [|y ys].
  - destruct b; cbn [ge_nat bitZ value isZero]; split; intros; try easy; lia.
  - pose proof (value_nonneg (y::ys)). destruct b; cbn [ge_nat bitZ];
      [cbn [value] in *; split; [discriminate|lia]|rewrite zero_ok; cbn [value] in *; lia].
  - pose proof (value_nonneg (x::xs)). destruct b; cbn [ge_nat bitZ];
      [rewrite Bool.negb_true_iff,<-Bool.not_true_iff_false,zero_ok|];
      cbn [value] in *; split; intros; try reflexivity; lia.
  - cbn [ge_nat value]. rewrite IH,Uint63.compare_spec.
    pose proof (to_Z_bounded x). pose proof (to_Z_bounded y).
    destruct (Z.compare_spec (val x) (val y)); destruct b; cbn [bitZ]; unfold wB,size in *; lia.
Qed.

Definition digit (x:int) (l:digits) := match l with []=>single x | _=>x::l end.
Lemma digit_ok x l : value (digit x l)=val x+wB*value l.
Proof. destruct l; cbn [digit value]; [rewrite single_ok; ring|reflexivity]. Qed.

Fixpoint divide_nat (k:int) (l:digits) : digits*int :=
  match l with
  | []=>([],0%uint63)
  | x::xs =>
      let '(t,u):=divide_nat k xs in
      let '(q,r):=Uint63.diveucl_21 u x k in
      (digit q t,r)
  end.
Lemma divide_ok k l : 0<val k ->
  let '(t,u):=divide_nat k l in
  value l=val k*value t+val u /\ val u<val k.
Proof.
  intro K. induction l as [|x xs IH]; cbn [divide_nat].
  - rewrite to_Z_0. cbn [value]. split; lia.
  - destruct (divide_nat k xs) as [t u]. destruct IH as [T U].
    pose proof (diveucl_21_spec u x k) as W.
    destruct (Uint63.diveucl_21 u x k) as [q r]. cbn [value]. rewrite digit_ok,T.
    pose proof (Z.div_mod (val u*wB+val x) (val k) ltac:(lia)) as D0.
    pose proof (Z.mod_pos_bound (val u*wB+val x) (val k) K) as V0.
    unfold Z.div,Z.modulo in *. destruct (Z.div_eucl _ _) as [q0 r0] eqn:F.
    destruct (W U) as [-> ->]. split; nia.
Qed.

(* A signed value is a difference of two natural numbers. Both halves
   are divided separately. The quotient is accepted only when the
   remainders agree, which also handles non-canonical representations. *)
Definition big := (digits*digits)%type.
Definition read (a:big) := value (fst a) - value (snd a).
Definition natword (k:int) : big := (single k,[]).
Definition i0 : big := ([],[]).
Definition plus (a b:big) : big :=
  (plus_nat (fst a) (fst b) false, plus_nat (snd a) (snd b) false).
Definition minus (a b:big) : big :=
  (plus_nat (fst a) (snd b) false, plus_nat (snd a) (fst b) false).
Definition times (k:int) (a:big) : big :=
  (scale_nat k 0 (fst a),scale_nat k 0 (snd a)).
Definition sign (a:big) := ge_nat (fst a) (snd a) false.
Definition le (a b:big) := sign (minus b a).
Definition quotient (k:int) (a:big) : option big :=
  let '(p,r):=divide_nat k (fst a) in let '(q,s):=divide_nat k (snd a) in
  if Uint63.eqb r s then Some (p,q) else None.
Lemma natword_ok k : read (natword k)=val k.
Proof. unfold natword,read. cbn [fst snd value]. rewrite single_ok. lia. Qed.
Lemma plus_spec a b : read (plus a b)=read a+read b.
Proof. unfold plus,read. cbn [fst snd]. rewrite !plus_ok. cbn [bitZ]. ring. Qed.
Lemma minus_spec a b : read (minus a b)=read a-read b.
Proof. unfold minus,read. cbn [fst snd]. rewrite !plus_ok. cbn [bitZ]. ring. Qed.
Lemma times_spec k a : read (times k a)=val k*read a.
Proof. unfold times,read. cbn [fst snd]. rewrite !scale_ok. ring. Qed.
Lemma sign_spec a : sign a=true <-> 0<=read a.
Proof. unfold sign,read. rewrite ge_ok. cbn [bitZ]. lia. Qed.
Lemma le_spec a b : le a b=true <-> read a<=read b.
Proof. unfold le. rewrite sign_spec,minus_spec. lia. Qed.
Lemma quotient_spec {k a q} : 0<val k -> quotient k a=Some q -> val k*read q=read a.
Proof.
  intro K. unfold quotient. pose proof (divide_ok _ (fst a) K) as T.
  pose proof (divide_ok _ (snd a) K) as U.
  destruct (divide_nat k (fst a)) as [b r],(divide_nat k (snd a)) as [c s].
  destruct (eqbP r s); [|discriminate]. inversion 1; subst q.
  unfold read. cbn [fst snd]. rewrite (proj1 T),(proj1 U). lia || nia.
Qed.

(* Borrow propagation before any rounding is essential: the two unsigned
   limbs in a recurrence value can almost cancel. *)
Fixpoint gap (l r:digits) (b:bool) :=
  match l with
  | []=>[]
  | x::xs=>let y:=hd 0%uint63 r in
    match (if b then Uint63.subcarryc x y else Uint63.subc x y) with
    | C0 z=>digit z (gap xs (tl r) false)
    | C1 z=>digit z (gap xs (tl r) true)
    end
  end.
Lemma gap_ok l r b :
  value r+bitZ b<=value l -> value (gap l r b)=value l-value r-bitZ b.
Proof.
  induction l as [|x xs IH] in r,b|-*.
  - pose proof (value_nonneg r). destruct b; cbn [gap value bitZ];lia.
  - assert (R:value r=val (hd 0%uint63 r)+wB*value (tl r)).
    { destruct r; cbn [value hd tl]; [rewrite to_Z_0;ring|reflexivity]. }
    set (y:=hd 0%uint63 r) in *. rewrite R. cbn [gap value]. fold y. intro N.
    pose proof (to_Z_bounded y). pose proof (to_Z_bounded x).
    destruct b; cbn [bitZ] in *.
    + pose proof (subcarryc_spec x y) as U. destruct (subcarryc x y) as [z|z].
      all: pose proof (to_Z_bounded z); cbn [interp_carry] in U; rewrite digit_ok,IH;
        cbn [bitZ]; unfold wB,size in *;lia.
    + pose proof (subc_spec x y) as U. destruct (subc x y) as [z|z].
      all: pose proof (to_Z_bounded z); cbn [interp_carry] in U; rewrite digit_ok,IH;
        cbn [bitZ]; unfold wB,size in *;lia.
Qed.

End GlueWord27.

Module GlueArray27.
Import Lia ZArith List QArith Lqa.
Import Uint63.
Import ListNotations Series27 Cone27 GlueWord27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.
Definition arr := list big.
Definition get (a:arr) i := nth i a i0.
Definition num (x:big) := q (read x).
Definition atn a i := num (get a i).

Lemma plus_num x y : num (plus x y)==num x+num y.
Proof. unfold num. rewrite plus_spec, inject_Z_plus. reflexivity. Qed.
Lemma minus_num x y : num (minus x y)==num x-num y.
Proof. unfold num. rewrite minus_spec. unfold Z.sub. rewrite inject_Z_plus,inject_Z_opp. reflexivity. Qed.
Lemma times_num k y : num (times k y)==q (Uint63.to_Z k)*num y.
Proof. unfold num. rewrite times_spec,inject_Z_mult. reflexivity. Qed.
Lemma quotient_num k x y : (0<Uint63.to_Z k)%Z -> quotient k x=Some y ->
  q (Uint63.to_Z k)*num y==num x.
Proof.
  intros K E. unfold num. rewrite <-(quotient_spec K E),inject_Z_mult. reflexivity.
Qed.
Lemma le_num x y : le x y=true <-> num x<=num y.
Proof. unfold num. rewrite le_spec,Zle_Qle. reflexivity. Qed.
Lemma sign_num x : sign x=true <-> 0<=num x.
Proof. unfold num. rewrite sign_spec,Zle_Qle. reflexivity. Qed.
Lemma zero_num : num i0==0.
Proof. reflexivity. Qed.
Lemma nat_num k : num (natword k)==q (Uint63.to_Z k).
Proof. unfold num. rewrite natword_ok. reflexivity. Qed.

Ltac machine :=
  repeat first [rewrite plus_num|rewrite minus_num|rewrite times_num|
      rewrite nat_num|rewrite zero_num];
  repeat match goal with
  | |- context [q (Uint63.to_Z ?k)] =>
    let v:=eval vm_compute in (q (Uint63.to_Z k)) in
    change (q (Uint63.to_Z k)) with v
  end.

Fixpoint magnitude i := match i with O=>1 | S j=>100*magnitude j end.
Definition model (s:Q) n a (p:ser) :=
  forall i, (i<n)%nat -> atn a i==s*magnitude i*p i.
Lemma unit_mag n : 0<magnitude n.
Proof. induction n; cbn [magnitude]; lra. Qed.
Lemma model_eq s n A p q0 : p ≡ q0 -> model s n A p -> model s n A q0.
Proof. intros F W i N. rewrite <-(F i). auto. Qed.
Lemma model_le s n m A p : model s n A p -> (m<=n)%nat -> model s m A p.
Proof. intros W M i N. apply W. lia. Qed.

Definition boost P := (cst (4#3)*a*P)%fps.

Lemma relation P :
  (boost P+cst (3#4)*(L*(L*boost P))-cst (1#2)*(L*boost P) ≡
    P+cst (3#8)*(L*(L*boost (boost P))))%fps.
Proof.
  unfold boost.
  transitivity (cst (4#3)*P*(HAlg27.D*a))%fps; [unfold HAlg27.D; ring|].
  rewrite HAlg27.quadratic. ring.
Qed.
Lemma relation_j P i :
  boost P (S (S i))+(3#4)*boost P i-(1#2)*boost P (S i) ==
  P (S (S i))+(3#8)*boost (boost P) i.
Proof.
  pose proof (relation P) as G0.
  rewrite !delay_mul,!const_mul in G0. specialize (G0 (S (S i))).
  exact G0.
Qed.

Definition canon z : big :=
  if sign z then (gap (fst z) (snd z) false,[]) else ([],gap (snd z) (fst z) false).
Lemma canon_ok z : num (canon z)==num z.
Proof.
  unfold canon,num. destruct (sign z) eqn:F.
  - rewrite GlueWord27.sign_spec in F. unfold read in *. cbn [fst snd value].
    rewrite gap_ok by (cbn [bitZ];lia). cbn [bitZ]. now rewrite !Z.sub_0_r.
  - assert (~(0<=read z)%Z) by (rewrite <- GlueWord27.sign_spec; congruence).
    unfold read in *. cbn [fst snd value]. rewrite gap_ok by (cbn [bitZ];lia).
    cbn [bitZ]. replace (0-(value (snd z)-value (fst z)-0))%Z with
      (value (fst z)-value (snd z))%Z by lia. reflexivity.
Qed.
Definition next A B :=
  quotient 3750%uint63 (canon (minus (plus (get B 2) (times 7500%uint63 (get B 0)))
                     (plus (get A 2) (times 50%uint63 (get B 1))))).
Fixpoint climb n A B : option arr :=
  match n with
  | O=>Some []
  | S m=>match next A B with
     | Some x=>option_map (cons x) (climb m (tl A) (tl B))
     | None=>None end
  end.
Lemma next_ok {n A B D0} : climb n A B=Some D0 ->
  forall i, (i<n)%nat ->
  3750*atn D0 i==atn B (S (S i))+7500*atn B i-atn A (S (S i))-50*atn B (S i).
Proof.
  induction n as [|n IH] in A,B,D0|-*; [intros; lia|].
  cbn [climb]. destruct (next A B) as [x|] eqn:F; [|discriminate].
  destruct (climb n _ _) as [D1|] eqn:K; [|discriminate].
  intros E [|i] N. all: inversion E; subst D0.
  - unfold next in F. pose proof (quotient_num 3750%uint63 _ _ ltac:(reflexivity) F) as U.
    change (q (Uint63.to_Z 3750%uint63)) with 3750 in U. rewrite canon_ok,minus_num,!plus_num,!times_num in U.
    change (q (Uint63.to_Z 7500%uint63)) with 7500 in U. change (q (Uint63.to_Z 50%uint63)) with 50 in U.
    change (atn (x::D1) O) with (num x). unfold atn. lra.
  - specialize (IH _ _ _ K i ltac:(lia)).
    destruct A, B, i; exact IH.
Qed.

Theorem climb_ok s n A B D0 P :
  model s (S (S n)) A P -> model s (S (S n)) B (boost P) ->
  climb n A B=Some D0 -> model s n D0 (boost (boost P)).
Proof.
  intros U V0 K i N. pose proof (next_ok K i N) as X.
  rewrite (U (S (S i)) ltac:(lia)), (V0 (S (S i)) ltac:(lia)), (V0 i ltac:(lia)),
    (V0 (S i) ltac:(lia)) in X. cbn [magnitude] in X.
  pose proof (relation_j P i) as E.
  assert (G0:s*magnitude i*(boost P (S (S i))+(3#4)*boost P i-(1#2)*boost P (S i)) ==
    s*magnitude i*(P (S (S i))+(3#8)*boost (boost P) i)) by (rewrite E; reflexivity).
  lra.
Qed.

End GlueArray27.

Module GlueSeed27.
Import Lia ZArith List QArith Lqa.
Import Uint63.
Import ListNotations Series27 Cone27 GlueWord27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.
Import D27 GlueArray27.
Local Open Scope fps_scope.
Local Notation j0 := HAlg27.D.
Definition F := cst (4#3)*a.
Definition disc := j0*j0-cst (3#2)*L*L.
Definition rad := j0-L*L*a.

Lemma disc_eq : rad*rad ≡ disc.
Proof.
  unfold disc,rad.
  transitivity (j0*j0-cst 2*L*L*(j0*a-cst (1#2)*L*L*a*a));
    [ring|rewrite HAlg27.quadratic; ring].
Qed.
Lemma derive : cst 2*disc*theta rad ≡ theta disc*rad.
Proof.
  rewrite <- disc_eq, th_product. ring.
Qed.
Lemma shortened P Q0 : L*P ≡ L*Q0 -> P ≡ Q0.
Proof. rewrite !delay_mul. intros E i. apply (E (S i)). Qed.
Lemma law : cst 2*disc*(cst 2*F+theta F)-theta disc*F ≡ cst 4-cst 3*(L*L).
Proof.
  apply shortened,shortened. transitivity
    (L*(L*(cst 2*disc*(cst 2*F+theta F)-theta disc*F))+
      cst (4#3)*(cst 2*disc*theta rad-theta disc*rad)).
  - rewrite derive. ring.
  - unfold rad,disc,F,HAlg27.D. rewrite !theta_d.
    repeat first [rewrite d_sum|rewrite d_sub|rewrite d_product|rewrite d_L|rewrite d_c|rewrite d_one].
    ring.
Qed.

Definition block v := cst 2*theta F+cst v*F.
Lemma shape : block 4-L*block 3+cst (1#4)*(L*(L*block 2))-
  cst (3#4)*(L*(L*(L*block 1)))+cst (9#16)*(L*(L*(L*(L*block 0)))) ≡
  cst 4-cst 3*(L*L).
Proof.
  rewrite <-law. unfold block,disc,HAlg27.D. rewrite !theta_d.
  repeat first [rewrite d_sum|rewrite d_sub|rewrite d_product|rewrite d_L|rewrite d_c|rewrite d_one].
  ring.
Qed.
Local Close Scope fps_scope.
Lemma block_at v i : block v i == (2*qn i+v)*F i.
Proof.
  unfold block, add. rewrite !(const_mul _ _ i). unfold scale,theta. ring.
Qed.
Lemma linear i :
  (2*qn i+12)*F (S (S (S (S i)))) ==
  (2*qn i+9)*F (S (S (S i)))-(1#4)*(2*qn i+6)*F (S (S i))+
  (3#4)*(2*qn i+3)*F (S i)-(9#16)*(2*qn i)*F i.
Proof.
  pose proof shape as W. rewrite !delay_mul,!const_mul in W.
  specialize (W (S (S (S (S i))))). unfold sub,add,opp,scale in W. cbn [delay constant L one] in W.
  rewrite !block_at,!qnS in W. lra.
Qed.

End GlueSeed27.

Module GlueGen27.
Import Lia ZArith List QArith Lqa.
Import Uint63.
Import ListNotations Series27 Cone27 GlueWord27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.
Import D27 GlueArray27.
Import GlueSeed27.
Definition mul (i:nat) (k:Z) := Uint63.of_Z (2*Z.of_nat i+k).
Definition gen i a0 b c d :=
  quotient (mul i 12) (minus
    (plus (times 100%uint63 (times (mul i 9) d)) (times 750000%uint63 (times (mul i 3) b)))
    (plus (times 2500%uint63 (times (mul i 6) c)) (times 56250000%uint63 (times (mul i 0) a0)))).
Definition slot i x := num x==magnitude i * F i.

Lemma modulus i k : (i<4096)%nat -> (0<=k<=12)%Z ->
  q (Uint63.to_Z (mul i k)) == 2*qn i+q k.
Proof.
  intros U K. unfold mul,qn. rewrite of_Z_spec,Z.mod_small by (unfold wB,size; lia).
  rewrite inject_Z_plus,inject_Z_mult. reflexivity.
Qed.

Lemma gen_ok i a0 b c d e :
  (i<4096)%nat ->
  slot i a0 -> slot (S i) b -> slot (S (S i)) c -> slot (S (S (S i))) d ->
  gen i a0 b c d=Some e -> slot (S (S (S (S i)))) e.
Proof.
  intros U A0 B C0 D0 T. unfold gen in T.
  assert (V0:(0<Uint63.to_Z (mul i 12))%Z) by (unfold mul; rewrite of_Z_spec,Z.mod_small; unfold wB,size; lia).
  pose proof (quotient_num _ _ _ V0 T) as G0.
  unfold slot in *.
  rewrite minus_num,!plus_num,!times_num,A0,B,C0,D0 in G0.
  rewrite !(modulus i _ U) in G0 by lia.
  change (q (Uint63.to_Z 100%uint63)) with 100 in G0.
  change (q (Uint63.to_Z 2500%uint63)) with 2500 in G0.
  change (q (Uint63.to_Z 750000%uint63)) with 750000 in G0.
  change (q (Uint63.to_Z 56250000%uint63)) with 56250000 in G0.
  change (q 12) with 12 in G0. change (q 9) with 9 in G0.
  change (q 6) with 6 in G0. change (q 3) with 3 in G0. change (q 0) with 0 in G0.
  cbn [magnitude] in *.
  apply (Qmult_inj_l _ _ (2*qn i+12)); [pose proof (qn_nneg i); lra|].
  rewrite G0. transitivity (100000000*magnitude i*((2*qn i+12)*F (S (S (S (S i)))))); [rewrite linear; ring|ring].
Qed.

Fixpoint generate n i a0 b c d : option arr :=
  match n with
  | O=>Some [a0;b;c;d]
  | S m=>match gen i a0 b c d with
    | None=>None
    | Some e=>option_map (cons a0) (generate m (S i) b c d e)
    end
  end.
Definition initial n := generate n 0 (natword 1%uint63) (natword 50%uint63)
    (minus i0 (natword 1250%uint63)) (minus i0 (natword 62500%uint63)).

Lemma generate_ok n i a0 b c d z :
  (i+n<4096)%nat ->
  slot i a0 -> slot (S i) b -> slot (S (S i)) c -> slot (S (S (S i))) d ->
  generate n i a0 b c d=Some z ->
  forall j, (j<n+4)%nat -> slot (j+i) (get z j).
Proof.
  induction n as [|n IH] in i,a0,b,c,d,z|-*; intros U A0 B C0 D0 T j W.
  - inversion T; subst z. destruct j as [|[|[|[|j]]]]; [exact A0|exact B|exact C0|exact D0|lia].
  - cbn [generate] in T. destruct (gen i a0 b c d) as [e|] eqn:F0; [|discriminate].
    destruct (generate _ _ _ _ _ _) as [z0|] eqn:G; [|discriminate].
    inversion T; subst z. destruct j; [exact A0|].
    replace (S j+i)%nat with (j+S i)%nat by lia.
    exact (IH (S i) _ _ _ _ _ ltac:(lia) B C0 D0 (gen_ok i _ _ _ _ _ ltac:(lia) A0 B C0 D0 F0)
      G j ltac:(lia)).
Qed.

Theorem initial_ok n z : (n<4096)%nat ->
  initial n=Some z -> model 1 (n+4) z F.
Proof.
  intros U G i W. unfold initial in G.
  pose proof (generate_ok n O (natword 1%uint63) (natword 50%uint63)
    (minus i0 (natword 1250%uint63)) (minus i0 (natword 62500%uint63)) _ U ltac:(vm_compute; reflexivity)
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
    ltac:(vm_compute; reflexivity) G i W) as T.
  rewrite Nat.add_0_r in T. unfold slot in T. unfold atn. rewrite T. ring.
Qed.

End GlueGen27.

Module GlueFilter27.
Import Lia ZArith List QArith Lqa.
Import Uint63.
Import ListNotations Series27 Cone27 GlueWord27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.
Import D27 GlueArray27.
Import GlueSeed27.
Import GlueGen27 GlueNorm27 HNorm27.
(* The denominator of coefficient i in the finite mask is 25*100^i.
   The final four numerators require two limbs. *)
Inductive tap := base (a:int) | wide (a:int) | neg (a:int).
Definition combine v x :=
  match v with
  | base a => times a x
  | wide a => times 1000000000000%uint63 (times a x)
  | neg a => minus i0 (times a x)
  end.
Definition val v :=
  match v with
  | base a => q (Uint63.to_Z a)
  | wide a => 1000000000000*q (Uint63.to_Z a)
  | neg a => -q (Uint63.to_Z a)
  end.
Lemma combine_num v x : num (combine v x)==val v*num x.
Proof. destruct v; cbn [combine val]; machine; ring. Qed.
(* Coefficients of the finite filter in the 100^i convention.
   Its first 13 entries are integral in these units. *)
Definition mask := Eval vm_compute in
  map (fun i =>
    let r := geom 100 i * (pole*test)%fps i in
    Z.div (Qnum r) (Z.pos (Qden r))) (seq 0 13).
Local Open Scope Z_scope.
Definition digit k :=
  if k <? 0 then neg (Uint63.of_Z (-k))
  else if k <? 10^18 then base (Uint63.of_Z k)
       else wide (Uint63.of_Z (k/10^12)).
Definition taps := Eval vm_compute in map (fun k=>digit (25*k)) mask.
Local Close Scope Z_scope.
Fixpoint coeffs (s:Q) (vs:list tap) :=
  match vs with []=>[] | v::u=>s*val v::coeffs (s*(1#100)) u end.
Lemma packed_filter : poly (coeffs (1#25) taps) ≡ (pole*test)%fps.
Proof.
  rewrite finite_filter. intro i. destruct (lt_dec i 13).
  - do 13 (destruct i as [|i]; [vm_compute; reflexivity|]). lia.
  - unfold poly. rewrite !nth_overflow;
      [reflexivity|change (13<=i)%nat|change (13<=i)%nat]; lia.
Qed.

Fixpoint packet vs a i :=
  match vs with
  | []=>i0
  | v::u=>match i with
    | O=>combine v (get a O)
    | S j=>plus (combine v (get a (S j))) (packet u a j)
    end
  end.
Lemma packet_ok vs n a0 p i : model 1 n a0 p -> (i<n)%nat ->
  forall s, s*num (packet vs a0 i)==magnitude i*Series27.mul (poly (coeffs s vs)) p i.
Proof.
  intros K X. induction vs as [|v vs IH] in i,X|-*; intros s.
  - cbn [packet]. rewrite zero_num.
    assert (F:(poly [] *p ≡ zero)%fps) by (rewrite pnil; ring).
    rewrite (F _). destruct i; cbn [zero constant]; ring.
  - cbn [coeffs]. rewrite (mul_respects _ _ (pcons _ _) _ _ (reflexivity p) i).
    assert (T: ((cst (s*val v)+delay (poly (coeffs (s*(1#100)) vs)))*p ≡
      cst (s*val v)*p+L*(poly (coeffs (s*(1#100)) vs)*p))%fps) by (rewrite <- delay_mul; ring).
    rewrite (T _). unfold add. rewrite (const_mul _ _ i), (delay_mul _ i). unfold scale.
    specialize (K i X). unfold atn in K.
    destruct i; cbn [packet delay]; [rewrite combine_num,K; ring|].
    specialize (IH i ltac:(lia) (s*(1#100))). rewrite plus_num,combine_num,K.
    cbn [magnitude]. lra.
Qed.

Fixpoint apply_at n a0 i last : arr :=
  match n with
  | O => []
  | S m => let x:=plus (packet taps a0 i) (times 151%uint63 last) in
      x::apply_at m a0 (S i) x
  end.
Definition apply_filter n a0 := apply_at n a0 O i0.

Lemma residual {n a0 p} i : model 1 n a0 p -> (i<n)%nat ->
  num (packet taps a0 i) == 25*magnitude i*(pole*(test*p))%fps i.
Proof.
  intros K N. pose proof (packet_ok taps _ _ _ _ K N (1#25)) as U.
  rewrite (mul_respects _ _ packed_filter _ _ (reflexivity p) i), <-(assoc _ _ _ i) in U.
  lra.
Qed.

Lemma apply_next n a0 i last j : (S j<n)%nat ->
  atn (apply_at n a0 i last) (S j)==num (packet taps a0 (S (j+i)))+151*atn (apply_at n a0 i last) j.
Proof.
  induction j in n,i,last|-*; destruct n as [|[|n]]; intro K; try lia.
  - unfold atn,get. cbn [apply_at nth]. machine. reflexivity.
  - replace (S (S j+i))%nat with (S (j+S i)) by lia.
    apply (IHj (S n) (S i) (plus (packet taps a0 i) (times 151%uint63 last))). lia.
Qed.

Lemma apply_ok n a0 p : model 1 n a0 p -> model 25 n (apply_filter n a0) (test*p)%fps.
Proof.
  intros K i N. pose proof (residual _ K N) as V0.
  unfold apply_filter. induction i in N,V0|-*.
  - destruct n; [lia|]. unfold atn,get. cbn [apply_at nth]. machine.
    assert (T:pole O==1) by reflexivity. change ((pole*(test*p))%fps O) with (pole O*(test*p)%fps O) in V0. rewrite T in V0. lra.
  - rewrite (apply_next n a0 O i0 i N),Nat.add_0_r.
    pose proof (IHi ltac:(lia) (residual i K ltac:(lia))) as W.
    rewrite unpole in V0. cbn [magnitude] in *. lra.
Qed.
Definition unit n := natword 1%uint63 :: repeat i0 n.
Lemma unit_ok n : model 1 n (unit n) one.
Proof.
  intros [|i] N; [reflexivity|].
  change (num (nth i (repeat i0 n) i0)==1*magnitude (S i)*0).
  rewrite nth_repeat,zero_num. ring.
Qed.

End GlueFilter27.

Module HRoll27.
Import Lia ZArith List QArith Lqa Qabs.
Import Uint63.
Import ListNotations Series27 Cone27 HNorm27 GlueWord27 GlueArray27 GlueSeed27.
Import GlueNorm27 GlueTail27 Wave27 Wave2_27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.
(* Keep the scaled taps in two parts, reusing the signed finite
   convolution from the filter. A lag of one is factored out. *)
Section Lag.
Import GlueFilter27.
(* Unshifted T, in units 10^4 * 100^i.  Split only after removing
   the constant coefficient and the common denominator. *)
Local Open Scope Z_scope.
Definition scaled_T := Eval vm_compute in
  map (fun p=>snd p * 150 ^ Z.of_nat (fst p)) (List.combine (seq 0 15) Wave2_27.taps).
Definition limb := map (fun z=>z/10000) (tl scaled_T).
Definition lop := Eval vm_compute in map (fun z=>base (Uint63.of_Z (z mod 10^12))) limb.
Definition hip := Eval vm_compute in map (fun z=>wide (Uint63.of_Z (z/10^12))) limb.
Local Close Scope Z_scope.
Definition tissue := add (poly (coeffs 1 lop)) (poly (coeffs 1 hip)).
Lemma tissue_ok : tissue ≡ scale 100 (tail T).
Proof.
  intro i. destruct (lt_dec i 14).
  - do 14 (destruct i as [|i]; [vm_compute; reflexivity|]). lia.
  - unfold tissue,add,scale,tail,poly. rewrite !nth_overflow;
      try (change (14<=i)%nat; lia).
    rewrite T_end by lia. ring.
Qed.

Definition tap_at a i := plus (packet lop a i) (packet hip a i).
Lemma tap_ok {n a0 p} i : model 1 n a0 p -> (i<n)%nat ->
  num (tap_at a0 i) == magnitude (S i)*mul T p (S i).
Proof.
  intros M I. unfold tap_at. rewrite plus_num.
  pose proof (packet_ok lop _ _ _ _ M I 1) as A.
  pose proof (packet_ok hip _ _ _ _ M I 1) as B.
  pose proof (mul_respects _ _ tissue_ok _ _ (reflexivity p) i) as E.
  unfold tissue in E. rewrite (dist_r _ _ _ i), (scaled i) in E. unfold add,scale in E.
  assert (U : mul T p (S i) == mul (tail T) p i).
  { cbn [mul]. rewrite T0. ring. }
  rewrite U. setoid_replace (mul (tail T) p i) with
    ((1#100)*(mul (poly (coeffs 1 lop)) p i+mul (poly (coeffs 1 hip)) p i)) by lra.
  cbn [magnitude]. lra.
Qed.
End Lag.

Definition remove a i :=
  match i with
  | O => get a O
  | S j => minus (get a (S j)) (tap_at a j)
  end.
Lemma remove_ok {n x p} i : model 1 n x p -> (i<n)%nat ->
   num (remove x i) == magnitude i * mul (sub one T) p i.
Proof.
  intros M I. assert (E : same (mul (sub one T) p) (sub p (mul T p))) by ring.
  rewrite (E i). unfold sub,add,opp.
  pose proof (M i I) as P. unfold atn in P.
  destruct i; cbn [remove]; [cbn [mul]; rewrite T0; lra|].
  rewrite minus_num,(tap_ok i M ltac:(lia)). lra.
Qed.

Definition advance A X i :=
  plus (minus (plus (get A (S i)) (times 150%uint63 (remove X i)))
    (times 141%uint63 (get A i))) (tap_at X i).
Fixpoint roll (n:nat) A : arr :=
  match n with
  | O => []
  | S j =>
    let X:=roll j A in
    X ++ [match j with O=>get A O | S k=>advance A X k end]
  end.

Local Open Scope fps_scope.
Lemma kernel p : (one-delay (constant (3#2)))*((one-T)*(packet*p)) ≡
   (one-delay (constant (141#100)))*p.
Proof.
  unfold packet,wave.
  transitivity (((one-T)*grow)*((one-delay (constant (3#2)))*geom (3#2))*
   ((one-delay (constant (141#100)))*p)).
  - ring.
  - rewrite grow_inv,geometric. ring.
Qed.
Local Close Scope fps_scope.

Lemma kernel_at p i :
  mul packet p (S i) == p (S i) +
    (3#2)*mul (sub one T) (mul packet p) i -
    (141#100)*p i + mul T (mul packet p) (S i).
Proof.
  assert (E : forall v f, ((one-delay (constant v))*f ≡ f-delay (scale v f))%fps).
  { intros v f. rewrite <-const_mul, <- !delay_mul. ring. }
  pose proof (kernel p) as K. rewrite !E in K.
  specialize (K (S i)).
  assert (F : same (mul (sub one T) (mul packet p))
    (sub (mul packet p) (mul T (mul packet p)))) by ring.
  specialize (F (S i)). unfold sub,add,opp in F,K |- *.
  cbn [delay] in K. unfold scale in K. lra.
Qed.

Lemma advance_ok a0 p x i :
  model 1 (S (S i)) a0 p -> model 1 (S i) x (mul packet p) ->
  num (advance a0 x i) == 1*magnitude (S i)*mul packet p (S i).
Proof.
  intros A X. pose proof (A i ltac:(lia)) as P.
  pose proof (A (S i) ltac:(lia)) as Q0. unfold atn in P,Q0.
  unfold advance. machine.
  rewrite (tap_ok i X ltac:(lia)),(remove_ok i X ltac:(lia)),kernel_at.
  cbn [magnitude] in *. lra.
Qed.
Lemma roll_len n a0 : length (roll n a0)=n.
Proof. induction n; [reflexivity|]. cbn [roll]. rewrite app_length, IHn. cbn. lia. Qed.
Lemma roll_ok n a0 p :
  model 1 n a0 p -> model 1 n (roll n a0) (mul packet p).
Proof.
  induction n as [|n IH]; intros A i I; [lia|].
  specialize (IH (model_le _ _ n _ _ A ltac:(lia))).
  unfold atn,get. cbn [roll].
  destruct (lt_dec i n) as [J0|J0].
  - rewrite app_nth1 by (rewrite roll_len; lia). now apply IH.
  - rewrite app_nth2 by (rewrite roll_len; lia). rewrite roll_len.
    replace (i-n)%nat with O by lia. replace i with n by lia. cbn [nth].
    destruct n as [|n]; [|now apply advance_ok].
    pose proof (A O (le_n _)) as R. change (num (get a0 O)==1*1*(packet O*p O)).
    assert (packet O == 1) by reflexivity. rewrite H0.
    change (num (get a0 O)==1*1*p O) in R. lra.
Qed.

Definition start n :=
  option_map (fun v => (roll n (GlueFilter27.unit n), roll n v)) (GlueGen27.initial n).
Lemma start_ok {n x y} : (n<4096)%nat -> start n=Some (x,y) ->
  model 1 n x packet /\ model 1 n y (boost packet).
Proof.
  intros N. unfold start. destruct (GlueGen27.initial n) as [v|] eqn:E; [|discriminate].
  inversion 1; subst. split.
  - eapply model_eq; [|apply roll_ok,GlueFilter27.unit_ok]. ring.
  - eapply model_eq; [|apply roll_ok; eapply model_le;
      [exact (GlueGen27.initial_ok _ _ N E)|lia]]. unfold F,boost. ring.
Qed.

End HRoll27.

Module HGrowth27.
Import Lia ZArith List QArith Lqa Qabs.
Import Uint63.
Import ListNotations Series27 Cone27 HNorm27 GlueWord27 GlueArray27 GlueSeed27.
Import GlueNorm27 GlueTail27 Wave27 Wave2_27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.

Import HRoll27.
Local Open Scope fps_scope.

Definition rate := one-delay (cst (3#2)).
Definition stripped p := (one-T)*p.
Definition anchor p b := bounded (rate*stripped p) b.
Lemma base_anchor : anchor packet 3.
Proof.
  assert (A : rate*stripped packet ≡ one-delay (cst (141#100))).
  { transitivity (rate*stripped (packet*one)).
    - unfold stripped. ring.
    - transitivity ((one-delay (cst (141#100)))*one); [exact (kernel one)|ring]. }
  unfold anchor. eapply lift; [symmetry;exact A|].
  eapply lift with (p:=(one-L*cst (141#100))); [rewrite delay_mul; reflexivity|].
  eapply weaken; [apply b_sub; [apply b_one|apply b_mul;
    [apply b_L|apply (b_const _ (141#100)); split; lra]]|lra].
Qed.
Lemma push_anchor {p b} : anchor p b -> anchor (boost p) ((8#5)*b)%Q.
Proof.
  intro A. unfold anchor in *.
  eapply lift with (p:=(cst (4#3)*a*(rate*stripped p)));
    [unfold boost,stripped; ring|].
  eapply weaken; [apply b_mul; [apply b_mul; [apply (b_const _ (4#3)); split;lra|apply b_a]|exact A]|].
  lra.
Qed.
Lemma unrate p i : (rate*p)%fps (S i) == (p (S i)-(3#2)*p i)%Q.
Proof.
  assert (E : rate*p ≡ p-delay (scale (3#2) p)).
  { unfold rate. rewrite <- const_mul, <- !delay_mul. ring. }
  rewrite (E _). reflexivity.
Qed.
Local Close Scope fps_scope.

Lemma persistent {p b n} : anchor p b -> 4*b*growth n <= stripped p n ->
  forall i, (n<=i)%nat -> 0<=stripped p i.
Proof.
  intros [U K] H0 i I.
  assert (F : 4*b*growth i <= stripped p i).
  { induction I as [|i I IH]; [exact H0|].
    pose proof (Qmult_le_compat_r _ _ _ (K (S (S i))) (grows (S i))) as A0.
    pose proof (norm_one (S i) (mul rate (stripped p))) as W.
    rewrite unrate in W. rewrite Qabs_Qle_condition in W.
    change (growth (S i)) with (growth i*(6#5)) in *. lra. }
  pose proof (Qmult_le_0_compat _ _ U (grows i)). lra.
Qed.

Lemma Tpos : pos T.
Proof.
  intro i. destruct (lt_dec i 15).
  - do 15 (destruct i as [|i]; [vm_compute; discriminate|]). lia.
  - rewrite T_end by lia. apply Qle_refl.
Qed.

Lemma combine p b n : anchor p b ->
  4*b*growth n <= stripped p n -> (forall i, (i<=n)%nat -> 0<=p i) -> pos p.
Proof.
  intros A F R i. induction i using lt_wf_ind. destruct (le_dec i n); [auto|].
  assert (E : same (stripped p) (sub p (mul T p))) by (unfold stripped;ring).
  pose proof (persistent A F i ltac:(lia)) as G0.
  rewrite (E _) in G0. unfold sub,add,opp in G0.
  destruct i; [lia|]. cbn [mul] in G0. rewrite T0 in G0.
  pose proof (pos_limited _ p i (pos_tail _ Tpos) ltac:(intros; apply H0;lia)). lra.
Qed.

Definition ready m d x := (forallb sign x && le d (remove x m))%bool.
Definition mark m d b := num d == magnitude m*(4*b*growth m).
Lemma ready_ok n x p d m b :
  (m<n)%nat -> model 1 n x p -> anchor p b -> mark m d b ->
  ready m d x=true -> pos p.
Proof.
  intros N A F D0 E. apply andb_prop in E as [Q R].
  eapply (combine p b m); [exact F| |].
  - apply le_num in R. unfold mark in D0.
    rewrite (remove_ok _ A N), D0 in R.
    apply (Qmult_le_l _ _ _ (unit_mag m)). exact R.
  - intros i I. pose proof (A i ltac:(lia)) as P. unfold atn in P.
    assert (K : 0<=num (get x i)).
    { apply sign_num. unfold get. destruct (lt_dec i (length x)) as [L0|L0].
      - rewrite forallb_forall in Q. apply Q,nth_In; auto.
      - rewrite nth_overflow by lia. reflexivity. }
    rewrite P in K. apply (Qmult_le_l _ _ _ (unit_mag i)). lra.
Qed.
End HGrowth27.

Module HBatch27.
Import Lia ZArith List QArith Lqa Qabs.
Import Uint63.
Import ListNotations Series27 Cone27 HNorm27 GlueWord27 GlueArray27 GlueSeed27.
Import GlueNorm27 GlueTail27 Wave27 Wave2_27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.

Import HRoll27.
Import HGrowth27.
Fixpoint first n :=
  match n with
  | O => natword 12%uint63
  | S i => times 120%uint63 (first i)
  end.
Definition bump d := quotient 5%uint63 (times 8%uint63 d).
Lemma first_ok n : mark n (first n) 3.
Proof.
  unfold mark. induction n as [|n IH].
  - reflexivity.
  - cbn [first]. machine. rewrite IH.
    change (growth (S n)) with (growth n * (6#5)).
    cbn [magnitude]. ring.
Qed.
Lemma bump_ok {m d b e} : mark m d b -> bump d=Some e -> mark m e ((8#5)*b).
Proof.
  intros M E. unfold bump in E.
  pose proof (quotient_num 5%uint63 _ _ ltac:(reflexivity) E) as A.
  rewrite times_num in A. change (q (Uint63.to_Z 5%uint63)) with 5 in A.
  change (q (Uint63.to_Z 8%uint63)) with 8 in A. unfold mark in *. lra.
Qed.

(* Check consecutive powers, losing two known coefficients at each
   step of the quadratic power recurrence and keeping the cutoff fixed. *)
Fixpoint pass (k m n:nat) d A B :=
  if ready m d A then
    match k with
    | O => true
    | S j =>
      match climb (n-2) A B, bump d with
      | Some C, Some e => pass j m (n-2) e B C
      | _,_ => false
      end
    end
  else false.

Lemma pass_ok k m n d A B b p :
  (m+2*k<n)%nat -> model 1 n A p -> model 1 n B (boost p) ->
  anchor p b -> mark m d b -> pass k m n d A B=true ->
  forall i, (i<=k)%nat -> pos (mul (power i) p).
Proof.
  induction k as [|k IH] in p,b,A,B,d,n|-*; intros N X Y K M R [|i] I;
    try lia; cbn [pass] in R; destruct (ready m d A) eqn:U; try discriminate.
  - eapply transfer; [|apply (ready_ok n A p d m b ltac:(lia) X K M U)]. cbn [power]. ring.
  - eapply transfer; [|apply (ready_ok n A p d m b ltac:(lia) X K M U)]. cbn [power]. ring.
  - destruct (climb (n-2) A B) as [C|] eqn:V; [|discriminate].
    destruct (bump d) as [e|] eqn:W; [|discriminate].
    assert (C0 : model 1 (n-2) C (boost (boost p))).
    { eapply climb_ok; [| |exact V]; replace (S (S (n-2))) with n by lia; assumption. }
    pose proof (IH (n-2)%nat e B C ((8#5)*b) (boost p) ltac:(lia)
      (model_le _ _ (n-2)%nat _ _ Y ltac:(lia)) C0
      (push_anchor K) (bump_ok M W) R i ltac:(lia)) as P.
    eapply transfer; [|apply mul_pos; [apply (const_pos (3#4)); lra|exact P]].
    cbn [power]. unfold boost. ring.
Qed.

Definition run k m :=
  let n:=(m+2*k+1)%nat in
  match start n with
  | Some (A,B) => pass k m n (first m) A B
  | None => false
  end.

Theorem run_ok k m :
  (m+2*k+1<4096)%nat -> run k m=true ->
  forall u, (u<=k)%nat -> pos (mul (power u) packet).
Proof.
  intro N. unfold run. set (n:=(m+2*k+1)%nat) in *.
  destruct (start n) as [[A B]|] eqn:E; [|discriminate].
  destruct (start_ok N E) as [X Y].
  apply (pass_ok k m n _ _ _ _ _ ltac:(unfold n;lia) X Y base_anchor (first_ok m)).
Qed.
End HBatch27.

Module HLow27.
Import Lia.
Import Series27 Cone27 Wave2_27 HBatch27.
Theorem enhanced_low u : (u<=300)%nat -> pos (mul (power u) packet).
Proof.
  apply (run_ok 300 400); [lia|Helper.native_check_eq].
Qed.
End HLow27.

Module HCode27.
Import Lia ZArith QArith Lqa Qabs List.
Import Series27 Transfer27 Cone27 Wave27 HNorm27 H27 ListNotations.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.

(* Coefficients of d*f(100L) are integers. Keep the denominator shared,
   and a separate, conservative absolute norm bound for the tail. *)
Definition size := 72%nat.
Definition vec := list Z.
Definition get (v:vec) n := nth n v 0%Z.

Local Open Scope Z_scope.
Fixpoint sum (u v:vec) : vec :=
  match u,v with
  | [],_ => v | _,[] => u
  | x::l,y::m => (x+y)::sum l m
  end.
Definition times (a:Z) := map (Z.mul a).
Fixpoint prod (u v:vec) : vec :=
  match u with
  | [] => []
  | x::l => sum (times x v) (0::prod l v)
  end.
Lemma sum_get u v i : get (sum u v) i = get u i + get v i.
Proof.
  induction u as [|x u IH] in v,i|-*; destruct v,i; cbn [sum get nth]; try lia; apply IH.
Qed.
Lemma times_get a u i : get (times a u) i = a * get u i.
Proof.
  induction u as [|x u IH] in i|-*; destruct i; unfold times,get; cbn [map nth]; try lia; apply IH.
Qed.
Lemma prod0 u v : get (prod u v) O = get u O * get v O.
Proof.
  destruct u as [|x u]; [reflexivity|]. cbn [prod].
  rewrite sum_get, times_get. unfold get. cbn [nth]. lia.
Qed.
Lemma prodS u v i : get (prod u v) (S i) =
  get u O * get v (S i) + get (prod (tl u) v) i.
Proof.
  destruct u as [|x u].
  - destruct i; reflexivity.
  - cbn [prod]. rewrite sum_get,times_get. reflexivity.
Qed.

Record pack := mk { den: positive; data: vec; mag: Z }.
Definition enc (x:Q) := mk (Qden x) [Qnum x] (Z.abs (Qnum x)).
Definition ell := mk 1 [0;100] 1.
Definition plus a b := mk (den a*den b)
  (sum (times (Z.pos (den b)) (data a)) (times (Z.pos (den a)) (data b)))
  (mag a + mag b).
Definition neg a := mk (den a) (times (-1) (data a)) (mag a).
Definition minus a b := plus a (neg b).
Definition mult a b := mk (den a*den b)
  (firstn size (prod (data a) (data b))) (mag a * mag b).
Definition ds d := q (Z.pos d).
Local Close Scope Z_scope.

Definition sees n (p:ser) (d:positive) (v:vec) :=
  forall i, (i<n)%nat -> q (get v i) == ds d * geom 100 i * p i.
Definition exacts n p a := sees n p (den a) (data a).
Definition valid p a :=
  exacts size p a /\ forall i, norm 1 i p <= q (mag a).

Lemma ds_mul d e : ds (d*e) == ds d * ds e.
Proof. unfold ds. rewrite <- inject_Z_mult. reflexivity. Qed.
Lemma ds_pos d : 0 < ds d.
Proof. change (q 0 < q (Z.pos d)). rewrite <- Zlt_Qlt. lia. Qed.
Lemma geom_pos i : 0 < geom 100 i.
Proof.
  induction i; cbn [geom]; lra.
Qed.

Lemma sees_add n p r a b : exacts n p a -> exacts n r b ->
  exacts n (add p r) (plus a b).
Proof.
  intros A B i I. cbn [plus data den]. rewrite sum_get,!times_get,
   inject_Z_plus,!inject_Z_mult,(A i I),(B i I),ds_mul. unfold ds,add. ring.
Qed.
Lemma sees_neg n p a : exacts n p a -> exacts n (opp p) (neg a).
Proof.
  intros A i I. cbn [neg data den]. rewrite times_get,inject_Z_mult,(A i I).
  change (q (-1)) with (-1). unfold opp. ring.
Qed.
Lemma get_tl u i : get (tl u) i = get u (S i).
Proof. destruct u,i; reflexivity. Qed.
Lemma sees_prod n p r d e u v :
  sees (S n) p d u -> sees (S n) r e v ->
  q (get (prod u v) n) == ds (d*e) * geom 100 n * mul p r n.
Proof.
  induction n as [|n IH] in p,u|-*; intros A B.
  - rewrite prod0, inject_Z_mult, (A O ltac:(lia)), (B O ltac:(lia)),ds_mul.
    cbn [geom mul]. ring.
  - assert (F : sees (S n) (scale 100 (tail p)) d (tl u)).
    { intros i I. rewrite get_tl,(A (S i) ltac:(lia)). cbn [geom]. unfold scale,tail. ring. }
    rewrite prodS, inject_Z_plus, inject_Z_mult,(A O ltac:(lia)), (B (S n) ltac:(lia)),
      (IH _ _ F ltac:(intros j J0; apply B; lia)), (scaled _), ds_mul.
    cbn [geom mul]. unfold scale. ring.
Qed.

Lemma get_first n u i : (i<n)%nat -> get (firstn n u) i = get u i.
Proof.
  induction n as [|n IH] in i,u|-*; [lia|].
  destruct i,u; intro A; try reflexivity. apply (IH _ i); lia.
Qed.
Lemma sees_mult n p r a b : (n<=size)%nat -> exacts n p a -> exacts n r b ->
  exacts n (mul p r) (mult a b).
Proof.
  intros N A B i I. cbn [mult den data]. rewrite get_first by lia.
  apply sees_prod; [intros j T; apply A|intros j T; apply B]; lia.
Qed.
Lemma valid_plus p r a b : valid p a -> valid r b -> valid (add p r) (plus a b).
Proof.
  intros [A M] [B N]. split; [now apply sees_add|intro i].
  cbn [mag plus]. rewrite inject_Z_plus. eapply Qle_trans;
    [apply norm_add; lra|apply Qplus_le_compat; auto].
Qed.
Lemma valid_mult p r a b : valid p a -> valid r b -> valid (mul p r) (mult a b).
Proof.
  intros [A M] [B N]. split; [apply sees_mult; auto|intro i].
  cbn [mag mult]. rewrite inject_Z_mult. apply product; auto.
Qed.
Lemma valid_neg p a : valid p a -> valid (opp p) (neg a).
Proof.
  intros [A M]. split; [now apply sees_neg|intro i].
  assert (E : same (opp p) (scale (-1) p)) by (intro j; unfold opp,scale; ring).
  rewrite E,norm_scale. cbn [mag neg]. change (Qabs (-1)) with 1. specialize (M i). lra.
Qed.
Lemma valid_minus p r a b : valid p a -> valid r b -> valid (sub p r) (minus a b).
Proof. intros; apply valid_plus; [auto|now apply valid_neg]. Qed.

Lemma norm_empty n : norm 1 n (fun _ => 0) == 0.
Proof.
  induction n; [reflexivity|]. cbn [norm]. unfold tail. rewrite IHn. reflexivity.
Qed.
Lemma valid_enc x : valid (constant x) (enc x).
Proof.
  split.
  - intros [|[|i]] I; cbn [enc den data constant get nth]; try ring.
    destruct x as [z d]. change (z*(1*1*Z.pos d)=Z.pos d*1*z*1)%Z. ring.
  - intro n. cbn [mag enc]. destruct n.
    + change (q 0 <= q (Z.abs (Qnum x))). rewrite <- Zle_Qle. lia.
    + change (Qabs x+1*norm 1 n (fun _=>0) <= q (Z.abs (Qnum x))).
      rewrite norm_empty,Qmult_0_r,Qplus_0_r.
      destruct x as [z d]. unfold Qle,Qabs. cbn. nia.
Qed.
Lemma valid_ell : valid L ell.
Proof.
  split.
  - intros [|[|[|i]]] I; try reflexivity.
    change (0 == ds 1 * geom 100 (S (S (S i))) * 0). ring.
  - intros [|[|n]]; try (vm_compute; discriminate).
    change (0 + 1*(1 + 1*norm 1 n (fun _=>0)) <= 1).
    rewrite norm_empty. lra.
Qed.

Lemma valid_same p r a : same p r -> valid r a -> valid p a.
Proof.
  intros E [A M]. split; [intros i I; rewrite (E i); apply A; exact I|].
  intro i. rewrite E. apply M.
Qed.

End HCode27.

Module HPrefix27.
Import Lia ZArith QArith Lqa Qabs List.
Import Series27 Transfer27 Cone27 Wave27 HNorm27 H27 ListNotations.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.

Import HCode27.
Definition matchp (x y:pack) :=
  forallb (fun i => Z.eqb (get (data x) i * Z.pos (den y))
                       (get (data y) i * Z.pos (den x))) (seq 0 size).
Lemma exacts_eq n p x y : (n<=size)%nat -> matchp x y = true ->
  exacts n p y -> exacts n p x.
Proof.
  intros N A B i I. unfold matchp in A. rewrite forallb_forall in A.
  specialize (A i ltac:(apply in_seq; lia)). apply Z.eqb_eq in A.
  apply (f_equal inject_Z) in A. rewrite !inject_Z_mult in A. fold (ds (den y)) (ds (den x)) in A.
  assert (E: q (get (data x) i)*ds (den y)==q (get (data y) i)*ds (den x)) by now rewrite A.
  rewrite (B i I) in E. apply (Qmult_inj_r _ _ (ds (den y)) ltac:(pose proof (ds_pos (den y)); lra)).
  rewrite E. ring.
Qed.
Lemma exacts_short n p x : (n<=size)%nat -> exacts size p x -> exacts n p x.
Proof. intros N A i I. apply A. lia. Qed.
Lemma exacts_cut n p x : (n<=size)%nat -> valid p x -> exacts n p x.
Proof. intros N [A M]. now apply exacts_short. Qed.

Definition shift x := mk (den x) (0%Z::times 100 (data x)) (mag x).
Lemma shift_ok n p x : exacts n p x -> exacts (S n) (delay p) (shift x).
Proof.
  intros A [|i] I.
  - change (0 == ds (den x)*1*0). ring.
  - change (q (get (times 100 (data x)) i) == ds (den x)*(100*geom 100 i)*p i).
    rewrite times_get,inject_Z_mult,(A i ltac:(lia)). change (q 100) with 100. ring.
Qed.

(* First n+1 coefficients of 4a(100L), newest first.  The recurrence
   supplies candidates only: coeff_a checks the original equation. *)
Local Open Scope Z_scope.
Fixpoint terms (n:nat) : list Z :=
  match n with
  | O => [3]
  | S k =>
      let u := terms k in
      let p := Factors27.dot (List.tl u) (rev u) in
      (50*hd 0 u-7500*hd 0 (List.tl u)+1250*p)::u
  end.
Local Close Scope Z_scope.
Definition ap := Eval vm_compute in mk 4 (rev (terms (pred size))) 2.

Definition nextA :=
  plus (enc (3#4)) (shift (mult (enc (1#2))
    (mult ap (minus (enc 1) (mult ell (minus (enc (3#2)) ap)))))).
Lemma coeff_a : matchp ap nextA = true.
Proof. vm_compute. reflexivity. Qed.

Lemma exact_a n : (n<=size)%nat -> exacts n a ap.
Proof.
  induction n as [|n IH]; intro N; [intros i I; lia|].
  apply (exacts_eq _ _ _ _ N coeff_a).
  assert (E : same a (add (cst (3#4)) (delay (mul (cst (1#2))
    (mul a (sub one (mul L (sub (cst (3#2)) a)))))))).
  { rewrite (delay_mul (sub _ _)), <- (delay_mul _). exact Arec. }
  assert (T : forall i, (i<=size)%nat -> exacts i (cst (3#4)) (enc (3#4)))
    by (intros; apply exacts_cut; [auto|apply valid_enc]).
  specialize (IH ltac:(lia)).
  assert (A : exacts (S n) (add (cst (3#4)) (delay (mul (cst (1#2))
    (mul a (sub one (mul L (sub (cst (3#2)) a))))))) nextA).
  { apply sees_add; [apply T; auto|]. apply shift_ok.
    apply sees_mult; [lia|apply exacts_cut; [lia|apply valid_enc]|].
    apply sees_mult; [lia|assumption|]. apply sees_add; [apply exacts_cut; [lia|apply valid_enc]|].
    apply sees_neg,sees_mult; [lia|apply exacts_cut; [lia|apply valid_ell]|].
    apply sees_add; [apply exacts_cut; [lia|apply valid_enc]|]. apply sees_neg; exact IH. }
  intros i I. rewrite (E i). auto.
Qed.
Lemma valid_a : valid a ap.
Proof.
  split; [apply exact_a; lia|intro n]. change (norm 1 n a <= 2).
  pose proof (a_norm n). lra.
Qed.

End HPrefix27.

Module HRoot27.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Machine27 Star27 Clock27 Series27 Transfer27 Birth27 Low27 Cone27
  Window27 Replay27 Entry27 Safety27 ListNotations.

Import Glue27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation row := Star27.C.
Local Notation cst := constant.

(* Z0 = one-L*z and G is its formal inverse. *)
Local Open Scope fps_scope.
Definition z := cst 2 - cst (9#8)*L*(one-L).
Definition Gstep x := one + delay (z*x).
Definition G := fixed Gstep.
Definition invF := one - cst (1#2)*L*(one-H).
Definition ia := cst (4#3)*invF.
Definition U := G*invF.
Definition K := G*((one-cst (3#2)*L)*H - cst (3#4)*L*(one-cst 3*L)).
Definition LK := L*K.
Definition R0 := cst (3#4)*L*U*(one-cst 3*L).

Lemma Gguard : guarded Gstep.
Proof.
  intros n p r A0 [|i] E; [reflexivity|].
  unfold Gstep,add. cbn [delay]. f_equal.
  apply (mul_prefix n); [intros j _; reflexivity|assumption|lia].
Qed.
Lemma Ginv : G*(one-L*z) ≡ one.
Proof.
  assert (E : G ≡ one+L*(z*G)).
  { rewrite delay_mul. intro i. unfold G at 1.
    rewrite (unfold_fixed _ Gguard i). reflexivity. }
  transitivity (G-L*(z*G)); [ring|rewrite E at 1; ring].
Qed.
Lemma ainv : a*ia ≡ one.
Proof.
  unfold ia, invF.
  transitivity (cst (4#3)*(a-L*(cst (1#2)*(a*(one-H)))));
    [ring|rewrite Arec at 1; ring].
Qed.
Lemma K1 : LK ≡ cst 2*(U-cst (3#2)*L*U-one).
Proof.
  transitivity (cst 2*(U-cst (3#2)*L*U-G*(one-L*z))).
  - unfold LK,K,U,invF,z. ring.
  - rewrite Ginv. reflexivity.
Qed.
Lemma KH : H ≡ K+R0-cst (1#2)*LK.
Proof.
  transitivity (G*(one-L*z)*H).
  - rewrite Ginv. ring.
  - unfold LK,K,R0,U,invF,z. ring.
Qed.

Definition mid y c e := U*(y+cst (9#4)*L*c)+K*e.
Definition lshift l := cst (3#4)*(cst 9*l-cst 2).
Definition pre l :=
  (one-cst (11#2)*l)*(one+cst (1#2)*LK)+cst 2*V+
  L*U*(lshift l - cst (9#2)*L*l).
Definition balance y c e k b s :=
  b+H*(cst 2*k)+(mid y c e+s)+LK*(k+cst (1#2)*b).

Lemma sent_eq y c e e' k b d f v u :
  let s := d*(one+cst (1#2)*LK)+v*V+L*U*(f+cst (9#4)*L*u) in
  (b+y+d)+H*(e+cst 2*k)+V*v+
    L*mid (cst (3#2)*y+cst (9#4)*c-cst (3#4)*e+f) (e+u) e'
    - balance y c e k b s ≡
  LK*(e' - cst (1#2)*(b+y+d+e+cst 2*k)).
Proof.
  cbv zeta. unfold balance,mid. rewrite KH. unfold R0.
  transitivity (LK*(e' - cst (1#2)*(b+y+d+e+cst 2*k)) +
    y*(one-U+cst (3#2)*L*U+cst (1#2)*LK)).
  - unfold LK. ring.
  - rewrite K1. ring.
Qed.

Definition perturb l s :=
  s + U*(cst (1#4)+cst (5#4)*l+L*(cst (9#4)+cst (15#4)*l)-cst (9#2)*L*L).
Definition W0 := U*(one-L).
Lemma held_eq {y c} e k b l s :
  balance (cst (3#2)*y+cst (9#4)*c+cst (3#4)*(cst 9*l-one))
    (one-cst 2*l) (e-cst 2) (k+one) (b+(y+(one-cst (11#2)*l))) s
    - balance y c e k b zero ≡
  W0*(cst (3#2)*y+cst (9#4)*c)+perturb l s.
Proof.
  unfold balance,mid,perturb,W0. rewrite KH. unfold R0. rewrite K1. ring.
Qed.

(* After the merge h is the unshifted value; b is the cumulative
   shift. f is the physical dimension of the exposed third row. *)
Definition newY y c e h b p := cst (3#4) *
    (cst 3*y+cst 3*c+cst 2*e+h+b-p+cst (5#2)).
Definition newF y c e h b p f s := mid (newY y c e h b p) p f + s.
Definition terminal y c e h b p f k s :=
  ia*newF y c e h b p f s + H*(e+cst 2*k)-h+C*p.
Definition surplus y c e h b p f k s :=
  a*(terminal y c e h b p f k s-balance y c e k b zero).

Lemma terminal_eq y c e h b p f k s :
  a*(terminal y c e h b p f k s+h-H*(e+cst 2*k)-C*p) ≡
  newF y c e h b p f s.
Proof.
  unfold terminal. transitivity ((a*ia)*newF y c e h b p f s);
   [ring|rewrite ainv; ring].
Qed.

Definition Ty := cst (9#4)*ia*U.
Definition Te := cst (3#2)*ia*U+H.
Definition Th := cst (3#4)*ia*U-one.
Definition Tb := cst (3#4)*ia*U.
Definition Tp := ia*(cst (9#4)*L*U-cst (3#4)*U)+C.
Definition Tf := ia*K.
Definition Tcst s := ia*(cst (15#8)*U+s)-Ty-cst 2*Th-Tp.
Definition Dy := cst (9#4)*U-a*U.
Definition Dc := cst (9#4)*U-cst (9#4)*a*L*U.
Definition De := cst (3#2)*U + a*(H-K).
Definition Dh := cst (3#4)*U-a.
Definition Db := cst (3#4)*U-a*(one+cst (1#2)*LK).
Definition Dp := cst (9#4)*L*U-cst (3#4)*U+a*C.
Definition Dcst s := cst (15#8)*U+s-Dc-cst 2*Dh-Dp.

Definition tpart y c e h b p f s :=
  Ty*(y-cst 100000)+Ty*(c+one)+Te*e+Th*(h+cst 2)+Tb*b+
  Tp*(p+one)+Tf*f+(cst 100000*Ty+Tcst s).
Definition dpart y c e h b p f k s :=
  Dy*(y-cst 100000)+(cst 100000*Dy+Dcst s)+
  (cst 2*Dc+De+Dh)*(cst (1#2)*(c+one))+
  (De+Dh)*(e-cst (1#2)*(c+one))+Dh*(h+cst 2-e)+
  Db*(b-cst 108*k)+(cst 108*Db-a*LK)*k+Dp*(p+one)+K*f.

Lemma expand_t y c e h b p f k s :
  terminal y c e h b p f k s ≡ tpart y c e h b p f s+H*(cst 2*k).
Proof.
  unfold terminal,newF,newY,mid,tpart,Tcst,Ty,Te,Th,Tb,Tp,Tf. ring.
Qed.
Lemma expand_d y c e h b p f k s :
  surplus y c e h b p f k s ≡ dpart y c e h b p f k s.
Proof.
  transitivity (newF y c e h b p f s+
    a*(H*(e+cst 2*k)-h+C*p-balance y c e k b zero)).
  - unfold surplus,terminal.
    transitivity ((a*ia)*newF y c e h b p f s+
      a*(H*(e+cst 2*k)-h+C*p-balance y c e k b zero)).
    + ring.
    + rewrite ainv. ring.
  - unfold newF,newY,balance,mid,dpart,Dcst,Dy,Dc,De,Dh,Db,Dp. ring.
Qed.

End HRoot27.

Module HTail27.
Import Lia ZArith QArith Lqa Qabs List.
Import Series27 Transfer27 Cone27 Wave27 HNorm27 H27 ListNotations.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.

Import HCode27.
Import HPrefix27 HRoot27.
Local Open Scope fps_scope.
Definition fac x := one-delay (cst x).
Definition den0 := one-L*z.
Definition reduce1 (f:ser) := fac 1 * f.
Definition reduce2 f := fac 1 * reduce1 f.
Definition reduce3 f := fac (151#100) * reduce2 f.
Definition reduce4 f := fac (141#100) * reduce3 f.
Definition num f := den0 * reduce4 f.

Lemma restore p r f : p ≡ (one-L*r)*f -> f ≡ p+delay (r*f).
Proof. intro E. rewrite E, <- delay_mul. ring. Qed.
Local Close Scope fps_scope.

Definition zp := minus (enc 2) (mult (mult (enc (9#8)) ell) (minus (enc 1) ell)).
Lemma valid_z : valid z zp.
Proof.
  apply valid_minus; [apply valid_enc|].
  apply valid_mult; [apply valid_mult|apply valid_minus]; first [apply valid_enc|apply valid_ell].
Qed.

Definition match_rec x y f := matchp x (plus y (shift (mult f x))).
Lemma recur r f p x y k :
  valid r k -> exacts size p y -> match_rec x y k = true ->
  same p (mul (sub one (mul L r)) f) -> exacts size f x.
Proof.
  intros R P A E. apply restore in E.
  enough (forall n, (n<=size)%nat -> exacts n f x) by auto.
  induction n as [|n IH]; intros N; [intros i I; lia|].
  eapply exacts_eq; [exact N|exact A|].
  assert (B : exacts (S n) (add p (delay (mul r f))) (plus y (shift (mult k x)))).
  { apply sees_add; [now apply exacts_short|]. apply shift_ok.
    apply sees_mult; [lia|apply exacts_cut; [lia|exact R]|apply IH; lia]. }
  intros i I. rewrite (E i). auto.
Qed.
Lemma geom_rec v f x y :
  exacts size (mul (fac v) f) y -> match_rec x y (enc v) = true -> exacts size f x.
Proof.
  intros A B. eapply recur; [apply valid_enc|exact A|exact B|].
  rewrite delay_mul. reflexivity.
Qed.

Definition eventually (p:ser) := forall i, (size<=i)%nat -> 0<=p i.
Definition rise n (p:ser) :=
  (3#2)*p n<=p (S n) /\ p (S n)<=2*p n.

Lemma continued p (b:Q) :
  (forall n, Qabs (mul den0 p n) <= b) ->
  10*b<=p 71%nat ->
  rise 69%nat p -> rise 70%nat p -> eventually p.
Proof.
  intros M H0 R T.
  assert (B : 0<=b) by (eapply Qle_trans; [apply Qabs_nonneg|apply (M O)]).
  assert (E : same (mul den0 p)
    (sub p (delay (sub (scale 2 p)
      (delay (scale (9#8) (sub p (delay p)))))))).
  { unfold den0,z. rewrite <- !const_mul, <- !delay_mul. ring. }
  assert (S0 : forall n, (69<=n)%nat ->
    rise n p /\ rise (S n) p /\ 10*b<=p (S (S n))).
  { intros n N. induction N as [|n G [A [C D]]]; [auto|].
    split; [auto|]. specialize (M (S (S (S n)))).
    apply Qabs_Qle_condition in M. rewrite (E _) in M.
    unfold sub,add,opp,scale in M. cbn [delay] in M.
    unfold rise in *. repeat split; lra. }
  intros [|[|n]] I; unfold size in I; try lia.
  specialize (S0 n ltac:(lia)). destruct S0 as [_ [_ H1]]. lra.
Qed.

Lemma eventual_fac v f : 0 <= v -> 0 <= f 71%nat ->
  eventually (mul (fac v) f) -> eventually f.
Proof.
  intros V0 A M.
  assert (E : same (mul (fac v) f) (sub f (delay (scale v f)))).
  { unfold fac. rewrite <- !delay_mul, <- const_mul. ring. }
  enough (T:forall i, (71<=i)%nat -> 0<=f i)
    by (intros i I; apply T; unfold size in I; lia).
  intros i I. induction I as [|i I IH]; [exact A|].
  specialize (M (S i) ltac:(unfold size; lia)).
  rewrite (E _) in M. unfold sub,add,opp,scale in M. cbn [delay] in M.
  pose proof (Qmult_le_0_compat _ _ V0 IH). lra.
Qed.

Definition sign x n := Z.leb 0 (get (data x) n).
Definition fast x n := (Z.leb (150*get (data x) n) (get (data x) (S n)) &&
                         Z.leb (get (data x) (S n)) (200*get (data x) n))%bool.
Definition large y x :=
  Z.leb (10*mag y*Z.pos (den x)*100^71) (get (data x) 71%nat).
Lemma sign_ok {p x n} : exacts size p x -> (n<size)%nat -> sign x n=true -> 0<=p n.
Proof.
  intros A N S0. unfold sign in S0. apply Z.leb_le in S0.
  rewrite Zle_Qle,(A n N) in S0.
  apply (Qmult_le_l _ _ (ds (den x)*geom 100 n)); [apply Qmult_lt_0_compat; [apply ds_pos|apply geom_pos]|].
  change (q 0) with 0 in S0. lra.
Qed.
Lemma fast_ok p x n : exacts size p x -> (S n<size)%nat -> fast x n=true -> rise n p.
Proof.
  intros A N S0. unfold fast in S0. apply andb_prop in S0 as [B C].
  apply Z.leb_le in B,C.
  rewrite Zle_Qle,inject_Z_mult,(A n ltac:(lia)),(A _ N) in B,C.
  change (q 150) with 150 in B. change (q 200) with 200 in C. cbn [geom] in B,C.
  unfold rise. split; apply (Qmult_le_l _ _ (ds (den x)*geom 100 n));
    try (apply Qmult_lt_0_compat; [apply ds_pos|apply geom_pos]); lra.
Qed.
Lemma large_ok {p x y} : exacts size p x -> large y x=true -> 10*q (mag y)<=p 71%nat.
Proof.
  intros A S0. unfold large in S0. apply Z.leb_le in S0.
  rewrite Zle_Qle, !inject_Z_mult,(A _ (ltac:(unfold size;lia): (71<size)%nat)) in S0.
  assert (E : q (100^71) == geom 100 71) by (vm_compute; reflexivity).
  rewrite E in S0. change (q 10) with 10 in S0. fold (ds (den x)) in S0.
  apply (Qmult_le_l _ _ (ds (den x)*geom 100 71)).
  - apply Qmult_lt_0_compat; [apply ds_pos|apply geom_pos].
  - lra.
Qed.
(* Integer solvers are untrusted: match_rec checks the full equations
   again through all 72 coefficients, including the three seed terms. *)
Local Open Scope Z_scope.
Fixpoint solve n u v w l :=
  match n with
  | O => []
  | S m => let x:= hd 0 l+200*u-11250*v+1125000*w in
           x :: solve m x u v (tl l)
  end.
Fixpoint undo b u l :=
  match l with
  | [] => []
  | x::t => let y:=x+b*u in y::undo b y t
  end.
Definition change_data l a := mk (den a) l 0.
Definition solvep a := change_data (solve size 0 0 0 (data a)) a.
Definition undop b a := change_data (undo b 0 (data a)) a.
Local Close Scope Z_scope.

Definition bundle y w r s t x :=
  (match_rec w y zp && fast w 69 && fast w 70 && large y w &&
   match_rec r w (enc (141#100)) && sign r 71 &&
   match_rec s r (enc (151#100)) && sign s 71 &&
   match_rec t s (enc 1) && sign t 71 &&
   match_rec x t (enc 1) && forallb (sign x) (seq 0 size))%bool.
Definition wslot y := solvep y.
Definition rslot y := undop 141 (wslot y).
Definition sslot y := undop 151 (rslot y).
Definition tslot y := undop 100 (sslot y).
Definition xslot y := undop 100 (tslot y).
Definition check y := bundle y (wslot y) (rslot y) (sslot y) (tslot y) (xslot y).

Lemma checked p y w r s t x : valid (num p) y ->
  bundle y w r s t x=true -> pos p.
Proof.
  intros [P Y] Ch. unfold bundle in Ch.
  repeat rewrite Bool.andb_true_iff in Ch.
  destruct Ch as [[[[[[[[[[[Eq A] B] C] R] R0] S0] S1] T] T0] X] X0].
  pose proof (recur _ (reduce4 p) _ _ _ _ valid_z P Eq (reflexivity _)) as E.
  assert (U : eventually (reduce4 p)).
  { apply (continued _ (q (mag y))).
    - intro n. eapply Qle_trans; [apply norm_single|apply Y].
    - exact (large_ok E C).
    - eapply fast_ok; [exact E|unfold size;lia|exact A].
    - eapply fast_ok; [exact E|unfold size;lia|exact B]. }
  pose proof (geom_rec _ (reduce3 p) _ _ E R) as Er.
  pose proof (geom_rec _ (reduce2 p) _ _ Er S0) as Es.
  pose proof (geom_rec _ (reduce1 p) _ _ Es T) as Et.
  pose proof (geom_rec _ p _ _ Et X) as Ex.
  assert (L: (71<size)%nat) by (unfold size;lia).
  pose proof (eventual_fac (141#100) _ ltac:(lra) (sign_ok Er L R0) U) as Ur.
  pose proof (eventual_fac (151#100) _ ltac:(lra) (sign_ok Es L S1) Ur) as Us.
  pose proof (eventual_fac 1 _ ltac:(lra) (sign_ok Et L T0) Us) as Ut.
  assert (F : forall i, (i<size)%nat -> 0<=p i).
  { intros i I. apply (sign_ok Ex I).
    rewrite forallb_forall in X0. apply X0,in_seq. lia. }
  intro i. destruct (lt_dec i size) as [I|I]; [auto|].
  apply (eventual_fac 1 _ ltac:(lra) (F 71%nat L) Ut i). lia.
Qed.

Lemma sound p y : valid (num p) y -> check y=true -> pos p.
Proof. exact (checked p y (wslot y) (rslot y) (sslot y) (tslot y) (xslot y)). Qed.
End HTail27.

Module HSigns27.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Machine27 Star27 Clock27 Series27 Transfer27 Birth27 Low27 Cone27
  Window27 Replay27 Entry27 Safety27 ListNotations.

Import Glue27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation row := Star27.C.
Local Notation cst := constant.

Import HRoot27.
Local Open Scope fps_scope.
Inductive bits : Q -> Prop := lo : bits 0 | hi : bits 1.
Inductive tips : ser -> Prop :=
| no_tip : tips zero
| tip l : bits l -> tips (pre (cst l)).

(* A finite list of explicit kernels. Each Pass still quantifies over
   arbitrary orders and indices; no finite test is used in its place. *)
Record Signs : Prop := {
  py : Pass Dy;
  pceh : Pass (cst 2*Dc+De+Dh);
  peh : Pass (De+Dh);
  ph : Pass Dh;
  pb : Pass Db;
  pp : Pass Dp;
  pk : Pass K;
  pw : Pass W0;
  pinitial : Pass ((cst 100000*U-J)*(one-L));
  pshift : Pass (cst 108*Db-a*LK);
  ptip : forall s, tips s -> Pass (cst 100000*Dy+Dcst s);
  pwait : forall l s, bits l -> tips s -> Pass (cst 100000*W0+perturb (cst l) s);
  ty : pos Ty;
  te : pos Te;
  th : pos Th;
  tb : pos Tb;
  tp : pos Tp;
  tf : pos Tf;
  ttip : forall s, tips s -> pos (cst 100000*Ty+Tcst s)
}.

Lemma unlag A : Pass (A*(one-L)) -> Pass A.
Proof.
  intro P. set (w:=fun _:nat => 1%Q).
  assert (E : (one-L)*w ≡ one).
  { transitivity (w-delay w); [rewrite <-delay_mul; ring|].
    intros [|i]; reflexivity. }
  eapply pass_eq; [|apply (pass_mul _ w P); intro i; unfold w; lra].
  rewrite <- assoc,E. ring.
Qed.
Lemma pLK : Signs -> Pass LK.
Proof.
  intro S0. eapply pass_eq; [apply comm|]. apply pass_mul; [apply pk; auto|apply lag_pos].
Qed.

Local Close Scope fps_scope.
Section SignsProof.
Variable sig : Signs.

Lemma initial_pass y : 100000 <= y ->
  Pass (mid (cst y) (cst 3) (cst 13) + zero - J)%fps.
Proof.
  intro Y. assert (PU : Pass U) by (apply unlag, pw; exact sig).
  eapply pass_eq with (p:=(U*cst (y-100000)+(cst 100000*U-J)+
    U*(L*cst (27#4))+K*cst 13)%fps).
  - unfold mid. liftq. ring.
  - apply pass_add; [apply pass_add; [apply pass_add|]|].
    + apply pass_mul; [auto|apply const_pos; lra].
    + apply unlag, pinitial; auto.
    + apply pass_mul; [auto|apply mul_pos; [apply lag_pos|apply const_pos; lra]].
    + apply pass_mul; [apply pk; auto|apply const_pos; lra].
Qed.

Lemma wait_pass y c l s :
  100000 <= (3#2)*y+(9#4)*c -> bits l -> tips s ->
  Pass (W0*(cst (3#2)*cst y+cst (9#4)*cst c)+perturb (cst l) s)%fps.
Proof.
  intros Y A B.
  eapply pass_eq with (p:=(W0*cst ((3#2)*y+(9#4)*c-100000)+
    (cst 100000*W0+perturb (cst l) s))%fps).
  - liftq. ring.
  - apply pass_add; [apply pass_mul; [apply pw; auto|apply const_pos; auto; lra]|].
    apply pwait; auto.
Qed.

Variable rate:Q.
Hypotheses (rate_ok:0<=rate) (shift:Pass (cst rate*Db-a*LK)%fps).
Variables y c e h b p f k : Q.
Variable s : ser.
Hypotheses (Y : 750000 <= y) (C0 : 0<=c+1<=2*e) (E : e<=h+2)
           (B : rate*k<=b) (K0 : 0<=k) (P : 0<=p+1) (F : 0<=f) (T : tips s).

Lemma merge_plain :
  plain (terminal (cst y) (cst c) (cst e) (cst h) (cst b) (cst p) (cst f) (cst k) s).
Proof.
  assert (Hb:0<=b) by nra.
  set (A:=(Ty*cst (y-100000)+Ty*cst (c+1)+Te*cst e+Th*cst (h+2)+Tb*cst b+
    Tp*cst (p+1)+Tf*cst f+(cst 100000*Ty+Tcst s))%fps).
  assert (M : pos A).
  { unfold A. apply plus_pos; [apply plus_pos; [apply plus_pos; [apply plus_pos; [apply plus_pos; [apply plus_pos; [apply plus_pos|]|]|]|]|]|].
    all: first [apply ttip; auto |
      apply mul_pos; [first [apply ty|apply te|apply th|apply tb|apply tp|apply tf]; exact sig
        |apply const_pos; lra]]. }
  exists A, (cst (2*k)), zero. split; [exact M|]. split; [apply const_pos; lra|].
  split; [apply const_pos; lra|]. split; [apply Qle_refl|].
  rewrite expand_t. unfold A,tpart. liftq. ring.
Qed.

Lemma merge_pass :
  Pass (surplus (cst y) (cst c) (cst e) (cst h) (cst b) (cst p) (cst f) (cst k) s).
Proof.
  eapply pass_eq with (p:=(Dy*cst (y-100000)+(cst 100000*Dy+Dcst s)+
    (cst 2*Dc+De+Dh)*cst ((1#2)*(c+1))+
    (De+Dh)*cst (e-(1#2)*(c+1))+Dh*cst (h+2-e)+
    Db*cst (b-rate*k)+(cst rate*Db-a*LK)*cst k+Dp*cst (p+1)+K*cst f)%fps).
  - rewrite expand_d. unfold dpart. liftq. ring.
  - apply pass_add; [apply pass_add; [apply pass_add; [apply pass_add; [apply pass_add; [apply pass_add; [apply pass_add; [apply pass_add|]|]|]|]|]|]|].
    all: first [apply ptip; auto |
      apply pass_mul; [first [apply py|apply pceh|apply peh|apply ph|apply pb|
        exact shift|apply pp|apply pk]; try exact sig|apply const_pos; lra]].
Qed.

End SignsProof.
End HSigns27.

Module HOrd27.
Import Lia ZArith QArith Lqa Qabs List.
Import Series27 Transfer27 Cone27 Wave27 HNorm27 H27 ListNotations.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.

Import HCode27.
Import HPrefix27 HRoot27.
Import HTail27 HSigns27.
Local Open Scope fps_scope.
Definition from_a := L*(cst (3#2)-a).
Definition up := invF.
Definition kp := (one-cst (3#2)*L)*H - cst (3#4)*L*(one-cst 3*L).
Definition dsmall := fac (141#100)*fac (151#100)*fac 1*fac 1.
Lemma num_eq A B : den0*A ≡ B -> num A ≡ dsmall*B.
Proof.
  intro E. rewrite <- E. unfold num,dsmall,reduce4,reduce3,reduce2,reduce1. ring.
Qed.
Lemma dG : den0*G ≡ one.
Proof. rewrite comm. apply Ginv. Qed.
Lemma dU : den0*U ≡ up.
Proof. unfold U,up. rewrite (assoc den0), dG. ring. Qed.
Lemma dK : den0*K ≡ kp.
Proof. unfold K,kp. rewrite (assoc den0), dG. ring. Qed.
Lemma hd : H ≡ from_a.
Proof. unfold from_a. rewrite delay_mul. reflexivity. Qed.
Lemma cd : C ≡ one-L+L*H.
Proof. rewrite delay_mul. reflexivity. Qed.
Lemma factor v : fac v ≡ one-L*cst v.
Proof. rewrite delay_mul. reflexivity. Qed.

Ltac encodes :=
  repeat first [
    match goal with
    | |- valid (add _ _) _ => apply valid_plus
    | |- valid (sub _ _) _ => apply valid_minus
    | |- valid (mul _ _) _ => apply valid_mult
    | |- valid (constant _) _ => apply valid_enc
    | |- valid one _ => apply valid_enc
    | |- valid zero _ => apply valid_enc
    | |- valid L _ => apply valid_ell
    | |- valid a _ => apply valid_a
    | |- valid z _ => apply valid_z
    | |- valid H _ => eapply valid_same; [exact hd|unfold from_a]
    | |- valid C _ => eapply valid_same; [exact cd|]
    | |- valid (fac _) _ => eapply valid_same; [apply factor|]
    end].
Ltac evaluate :=
  unfold dsmall,up,kp,invF,ia,den0,LK,V;
  unfold invF;
  encodes.
Ltac ordinary B :=
  eapply sound;
  [eapply valid_same; [apply (num_eq _ B)|evaluate]
  | Helper.native_check_eq].

Lemma positive_y : pos Ty.
Proof.
  ordinary (cst (9#4)*ia*up).
  unfold Ty. rewrite <- dU. ring.
Qed.

Lemma positive_e : pos Te.
Proof.
  ordinary (cst (3#2)*ia*up+den0*H).
  unfold Te. rewrite <- dU. ring.
Qed.
Lemma positive_h : pos Th.
Proof.
  ordinary (cst (3#4)*ia*up-den0).
  unfold Th. rewrite <- dU. ring.
Qed.
Lemma positive_b : pos Tb.
Proof.
  ordinary (cst (3#4)*ia*up).
  unfold Tb. rewrite <- dU. ring.
Qed.
Lemma positive_p : pos Tp.
Proof.
  ordinary (ia*(cst (9#4)*L*up-cst (3#4)*up)+den0*C).
  unfold Tp. rewrite <- dU. ring.
Qed.
Lemma positive_f : pos Tf.
Proof.
  ordinary (ia*kp).
  unfold Tf. rewrite <- dK. ring.
Qed.

Definition prescaled l :=
  (one-cst (11#2)*l)*(den0+cst (1#2)*L*kp)+cst 2*den0*V+
  L*up*(lshift l-cst (9#2)*L*l).
Lemma dpre l : den0*pre l ≡ prescaled l.
Proof. unfold pre,prescaled,LK. rewrite <- dU, <- dK. ring. Qed.
Definition Tfull s :=
  cst 99999*(cst (9#4)*ia*up) + ia*(cst (15#8)*up+s) -
  cst 2*(cst (3#4)*ia*up-den0) -
  (ia*(cst (9#4)*L*up-cst (3#4)*up)+den0*C).
Lemma dtfull s t : den0*s ≡ t ->
  den0*(cst 100000*Ty+Tcst s) ≡ Tfull t.
Proof. intro E. unfold Tfull,Tcst,Ty,Th,Tp. rewrite <- E, <- dU. ring. Qed.
Lemma positive_tip s : tips s -> pos (cst 100000*Ty+Tcst s).
Proof.
  intros [|l []].
  - eapply sound; [eapply valid_same; [apply num_eq, (dtfull zero zero); ring|unfold Tfull; evaluate]|Helper.native_check_eq].
  - eapply sound; [eapply valid_same; [apply num_eq, dtfull, dpre|unfold Tfull,prescaled,lshift; evaluate]|Helper.native_check_eq].
  - eapply sound; [eapply valid_same; [apply num_eq, dtfull, dpre|unfold Tfull,prescaled,lshift; evaluate]|Helper.native_check_eq].
Qed.

End HOrd27.

Module HTune27.
Import Lia ZArith QArith Lqa Qabs List.
Import Series27 Transfer27 Cone27 Wave27 HNorm27 H27 ListNotations.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.

Import HCode27.
Import HPrefix27 HRoot27.
Import HTail27 HSigns27.
Import HOrd27 Wave2_27.
Lemma cut_norm {p n} k : (forall i, (n<=i)%nat -> p i==0) ->
  norm 1 k p <= norm 1 n p.
Proof.
  induction k as [|k IH] in n,p|-*; intros A.
  - apply (norm_pos 1 ltac:(lra) n p).
  - destruct n.
    + assert (E : same p (fun _ => 0)) by (intro i; apply A; lia).
      rewrite E, norm_empty. apply Qle_refl.
    + change (Qabs (p O)+1*norm 1 k (tail p) <= Qabs (p O)+1*norm 1 n (tail p)).
      apply Qplus_le_compat; [apply Qle_refl|apply mul_le_l; [lra|]].
      apply IH. intros i N. apply A. lia.
Qed.

Lemma valid_short p d v b :
  (forall i, (length v<=i)%nat -> p i==0) ->
  sees (length v) p d v ->
  norm 1 (length v) p <= q b ->
  valid p (mk d v b).
Proof.
  intros Z0 E N. split.
  - intros i I. destruct (lt_dec i (length v)) as [J0|J0]; [apply E;auto|].
    cbn [data den]. unfold get. rewrite nth_overflow by lia.
    rewrite Z0 by lia. change (q 0) with 0. ring.
  - intro k. eapply Qle_trans; [apply (cut_norm k Z0)|exact N].
Qed.

Definition testN := mul (fac (151#100)) test.
Definition testp := mk 1 GlueFilter27.mask 10.
Definition tsp := mk 10000 HRoll27.scaled_T 22.

Lemma testN_tail i : (13<=i)%nat -> testN i==0.
Proof.
  intro I. assert (E : testN ≡ (GlueNorm27.pole*test)%fps).
  { unfold testN,fac,GlueNorm27.pole. rewrite <-delay_mul. ring. }
  rewrite GlueNorm27.finite_filter in E. rewrite (E i).
  unfold poly. rewrite nth_overflow; [reflexivity|exact I].
Qed.

Lemma valid_T : valid T tsp.
Proof.
  unfold tsp. apply valid_short.
  - apply T_end.
  - intros i I0. change (i<15)%nat in I0.
    do 15 (destruct i as [|i]; [vm_compute; reflexivity|]). lia.
  - vm_compute. discriminate.
Qed.

Lemma valid_test : valid testN testp.
Proof.
  unfold testp. apply valid_short.
  - apply testN_tail.
  - intros i I0. change (i<13)%nat in I0.
    do 13 (destruct i as [|i]; [vm_compute; reflexivity|]). lia.
  - vm_compute. discriminate.
Qed.

Local Open Scope fps_scope.
Definition main := (one-T)*fac (3#2)*testN.
Definition mainp := mult (mult (minus (enc 1) tsp)
  (minus (enc 1) (mult ell (enc (3#2))))) testp.
Lemma valid_main : valid main mainp.
Proof.
  apply valid_mult; [|apply valid_test]. apply valid_mult.
  - apply valid_minus; [apply valid_enc|apply valid_T].
  - eapply valid_same; [apply factor|]. apply valid_minus;
      [apply valid_enc|apply valid_mult; [apply valid_ell|apply valid_enc]].
Qed.

Lemma numerator A B : fac 1*fac 1*(den0*A) ≡ B -> num (tuned A) ≡ main*B.
Proof.
  intro E. rewrite <- E. unfold num,reduce4,reduce3,reduce2,reduce1,tuned,smooth,main,testN.
  transitivity ((one-T)*fac (3#2)*(fac (151#100)*test)*
    (fac 1*fac 1*(den0*A))* (fac (141#100)*geom (141#100))).
  - unfold fac. ring.
  - unfold fac. rewrite geometric. ring.
Qed.
Lemma pos_by A B x : den0*A ≡ B -> valid (fac 1*fac 1*B) x ->
  check (mult mainp x) = true -> pos (tuned A).
Proof.
  intros E M C0. eapply sound; [|exact C0]. eapply valid_same.
  - apply numerator. rewrite E. reflexivity.
  - now apply valid_mult; [apply valid_main|].
Qed.
Ltac actual B :=
  eapply (pos_by _ B); [|evaluate|Helper.native_check_eq].

Definition sy := cst (9#4)*up-a*up.
Definition sc := cst (9#4)*up-cst (9#4)*a*L*up.
Definition se := cst (3#2)*up + a*(den0*H-kp).
Definition sh := cst (3#4)*up-a*den0.
Definition sb := cst (3#4)*up-a*(den0+cst (1#2)*L*kp).
Definition sp := cst (9#4)*L*up-cst (3#4)*up+a*den0*C.
Definition sw := up*(one-L).
Definition scaledtip s := cst (15#8)*up+s-sc-cst 2*sh-sp.
Definition scaledwait l s :=
  s+up*(cst (1#4)+cst (5#4)*l+L*(cst (9#4)+cst (15#4)*l)-cst (9#2)*L*L).

Ltac decon :=
  unfold sy,sc,se,sh,sb,sp,sw;
  try rewrite <- dU;
  try rewrite <- dK;
  unfold Dy,Dc,De,Dh,Db,Dp,W0,LK; ring.

End HTune27.

Module HPlan27.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Machine27 Star27 Clock27 Series27 Transfer27 Birth27 Low27 Cone27
  Window27 Replay27 Entry27 Safety27 ListNotations.

Import Glue27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation row := Star27.C.
Local Notation cst := constant.

Import HRoot27.
Import GlueLive27 GluePlan27 HSigns27.
Definition Y (w:Z) := (3#4)*q w.
Definition select (w e:Z) :=
  if Z.eqb e 3 then
    if Z.eqb (w mod 8) 4 then pre zero else
    if Z.eqb (w mod 8) 6 then pre one else zero
  else zero.
Definition F r :=
  match r with row d g c >> t =>
    (mid (cst (Y (2*d+g-c))) (cst (q c)) (cst (q (dim t)))+
     select (2*d+g-c) (dim t))%fps
  end.

Lemma selection w e : tips (select w e).
Proof.
  unfold select. destruct (Z.eqb e 3); [|constructor].
  destruct (Z.eqb (w mod 8) 4); [apply (tip 0),lo|].
  destruct (Z.eqb (w mod 8) 6); [apply (tip 1),hi|constructor].
Qed.

Lemma skip w e : (e <> 3)%Z -> select w e = zero.
Proof. intros A. unfold select. now rewrite (proj2 (Z.eqb_neq _ _) A). Qed.
Lemma mod8 n i : (0<=i<8)%Z -> ((8*n+i) mod 8=i)%Z.
Proof.
  intros N. replace (8*n+i)%Z with (i+n*8)%Z by lia.
  rewrite Z.mod_add by lia. now apply Z.mod_small.
Qed.
Lemma skipD n e : select (8*n) e = zero.
Proof.
  unfold select. replace (8*n)%Z with (8*n+0)%Z by lia.
  rewrite mod8 by lia. destruct (Z.eqb e 3); reflexivity.
Qed.
Lemma skipM n e : select (8*n+2) e = zero.
Proof. unfold select. rewrite mod8 by lia. destruct (Z.eqb e 3); reflexivity. Qed.
Lemma selectR n l : (0<=l<=1)%Z ->
  select (8*n+4+2*l) 3 = pre (cst (q l)).
Proof.
  intro A. unfold select. rewrite Z.eqb_refl, <- Z.add_assoc, mod8 by lia.
  assert (l=0 \/ l=1)%Z by lia. destruct H0 as [->| ->]; reflexivity.
Qed.

Lemma mid0 y c e : mid (cst y) (cst c) (cst e) O == y.
Proof.
  unfold mid,add. cbn [mul constant].
  coefficient (U O). coefficient (K O). coefficient (L O). ring.
Qed.
Lemma pre0 l : pre (cst l) O == 1-(11#2)*l.
Proof.
  unfold pre,lshift,sub,add,opp. cbn [mul constant].
  coefficient (one O). coefficient (LK O). coefficient (V O). coefficient (L O). ring.
Qed.
Lemma tip_min s : tips s -> -5 <= s O.
Proof.
  intros [|l []]; [change (-5<=0); lra|rewrite pre0; lra|rewrite pre0; lra].
Qed.
Ltac qlift := repeat first [rewrite qsub|rewrite inject_Z_plus|rewrite inject_Z_mult].
Ltac qcalc := qlift; unfold inject_Z; ring.

Lemma deliver r w s : edge (drive r) r w s -> F r O == q w*(1#2).
Proof.
  inversion 1; subst; cbn [F drive] in *; unfold add at 1; rewrite mid0;
    match goal with A0 : (2*_+_-_ = _)%Z |- _ => rewrite A0 end.
  - rewrite skipD. unfold Y. coefficient (zero O). qcalc.
  - match goal with A0 : dim _ = 3%Z |- _ => rewrite A0 end.
    rewrite selectR by lia. rewrite pre0. unfold Y. qcalc.
  - rewrite skipM. coefficient (zero O). unfold Y. qcalc.
Qed.

Lemma first : Signs -> resetP (F base-J)%fps.
Proof.
  intro S0. change (resetP (mid (cst (Y (2*296822059+670817815-3))) (cst 3)
    (cst 13)+zero-J)%fps).
  split; [apply initial_pass; [auto|vm_compute; discriminate]|].
  unfold restart_ok, bed, q2. repeat split; vm_compute; discriminate.
Qed.

Lemma ledger d g c t k b :
  score F LK (row d g c >> t) k b ≡
  balance (cst (Y (2*d+g-c))) (cst (q c)) (cst (q (dim t))) (cst (q k))
    (cst (q b)) (select (2*d+g-c) (dim t)).
Proof. unfold score,unpaid,balance. cbn [F]. liftq. reflexivity. Qed.

Definition diff e' x d := q e' - (1#2)*(q x+q d).
Lemma payment_eq {r y v t} k b :
  send r y v t -> (11<=dim (Streams.tl t))%Z ->
  payment F LK r y v t k b ≡
    (LK*cst (diff (dim (Streams.tl t)) (b+y) (dim (Streams.tl r)+2*k)))%fps.
Proof.
  intros E N. unfold payment,source. rewrite score0.
  destruct E as [d g c t n u E|d g c t n l u E L0 A0]; cbn [Streams.tl] in *;
    rewrite ledger; cbn [F]; rewrite E.
  - rewrite skipD, skip by lia.
    pose proof (sent_eq (cst (Y (8*n))) (cst (q c)) (cst (q (dim t))) (cst (q (dim u)))
      (cst (q k)) (cst (q b)) zero zero zero zero) as R.
    cbv zeta in R. etransitivity; [|etransitivity; [exact R|]].
    all: unfold source,balance,mid,diff,Y; qlift; unfold inject_Z; liftq; ring.
  - rewrite A0,selectR by assumption. rewrite skip by lia.
    pose proof (sent_eq (cst (Y (8*n+4+2*l))) (cst (q c)) (cst 3) (cst (q (dim u)))
      (cst (q k)) (cst (q b)) (one-cst (11#2)*cst (q l))%fps
      (lshift (cst (q l))) (cst 2) (zero-cst 2*cst (q l))%fps) as R.
    cbv zeta in R. etransitivity; [|etransitivity; [exact R|]].
    all: unfold source,balance,mid,diff,Y,pre,lshift; qlift; unfold inject_Z; liftq; ring.
Qed.

Lemma paid r y v t k b :
  Signs -> send r y v t -> (11<=dim (Streams.tl t))%Z ->
  (b+y+dim (Streams.tl r)+2*k<=2*dim (Streams.tl t))%Z ->
  Pass (payment F LK r y v t k b) /\ payment F LK r y v t k b O==0.
Proof.
  intros sig E N B. pose proof (payment_eq k b E N) as R.
  split; [|rewrite (R O); cbn [mul]; coefficient (LK O); ring].
  eapply pass_eq; [symmetry; exact R|].
  apply pass_mul; [apply pLK; auto|apply const_pos].
  pose proof (qle (b+y+(dim (Streams.tl r)+2*k)) (2*dim (Streams.tl t)) ltac:(lia)) as M.
  rewrite inject_Z_plus, inject_Z_mult in M. unfold diff, inject_Z in *. lra.
Qed.

Section SharedRoot.
Context {lo dbl rate slack bd bg bc:Z} {init:tape}
  (law:Sweep.sound lo dbl rate slack bd bg bc init).
Lemma root_data d g c e h p t : Sweep.Past lo dbl init (row d g c >> row e h p >> t) ->
  750000 <= Y (2*d+g-c) /\ 0 <= q c+1 <= 2*q e /\
  0 <= q p+1 /\ 0 <= q (dim t).
Proof.
  intro P. pose proof (qle _ _ (Sweep.guard law _ _ _ _ P)) as R.
  destruct (Sweep.capped law _ P) as (_ & m & A0 & _).
  do 2 (apply (Sweep.mass_tail law) in A0; destruct A0 as (? & ? & ? & ? & ? & ? & ? & ? & A0)).
  assert (2 <= dim t)%Z by (destruct t as [[f x u] t]; apply (Sweep.mass_tail law) in A0; cbn [dim]; lia).
  pose proof (qle (-1) c ltac:(lia)).
  pose proof (qle (c+1) (2*e) ltac:(lia)) as T.
  rewrite inject_Z_plus,inject_Z_mult in T.
  pose proof (qle (-1) p ltac:(lia)). pose proof (qnon (dim t) ltac:(lia)).
  unfold Y, inject_Z in *. repeat split; lra.
Qed.

Lemma hold_ok r y t k b : Signs -> Sweep.Past lo dbl init r -> hold r y t ->
  Pass (score F LK t (k+1) (b+y) - score F LK r k b)%fps.
Proof.
  intros S0 P A. destruct A as [d g c e h p t n l E N A0].
  destruct (root_data _ _ _ _ _ _ _ P) as (M & Q0 & _).
  set (s:=select (2*(4*n+2+c+0+2*l)+(4*n+2+c+0+6*l)-(1-2*l)) (e-2)).
  eapply pass_eq; [|apply (wait_pass S0 (Y (2*d+g-c)) (q c) (q l) s);
   [lra|assert (l=0 \/ l=1)%Z by lia; destruct H0 as [->| ->]; constructor|apply selection]].
  symmetry. etransitivity; [|apply (held_eq (cst (q e)) (cst (q k)) (cst (q b)))].
  rewrite !ledger. cbn [dim]. rewrite (skip _ e ltac:(lia)).
  fold s. rewrite E. unfold balance,mid,Y. qlift. unfold inject_Z. liftq. ring.
Qed.

Lemma merge_low y c e h b p f k s :
  750000<=y -> 0<=c+1<=2*e -> tips s ->
  8193 <= surplus (cst y) (cst c) (cst e) (cst h) (cst b)
    (cst p) (cst f) (cst k) s O.
Proof.
  intros M E A0. pose proof (tip_min _ A0).
  unfold surplus,terminal,newF,newY,balance,mid,sub,add,opp.
  cbn [mul constant].
  coefficient (a O). coefficient (ia O). coefficient (H O).
  coefficient (Series27.C O). coefficient (U O). coefficient (L O).
  coefficient (K O). coefficient (LK O). coefficient (zero O). lra.
Qed.

Lemma fuse_ok (positive:0<=q rate) (slope:Pass (cst (q rate)*Db-a*LK)%fps) r t k b :
  Signs -> Sweep.Past lo dbl init r -> fuse r t -> (0<=k)%Z -> (rate*k<=b)%Z ->
  (dim (Streams.tl r)<=goods (Streams.tl r)-b+2)%Z ->
  exists T, plain T /\ action (saved k b (Streams.tl r)) T ≡ F t /\
    Pass (a*(T-score F LK r k b))%fps /\
    8193<=(a*(T-score F LK r k b))%fps O.
Proof.
  intros S0 P A N D0 G0. destruct A as [d g c e h p t n E].
  cbn [Streams.tl dim goods] in G0.
  destruct (root_data _ _ _ _ _ _ _ P) as (M & Q0 & J0 & F0).
  set (s:=select (2*(4*n+1+c+0+e)+(4*n+1+c+0+h+6*n+4)-p) (dim t)).
  assert (G1 : q e <= q (h-b)+2).
  { pose proof (qle _ _ G0) as A. rewrite inject_Z_plus in A. exact A. }
  assert (D1 : q rate*q k<=q b).
  { pose proof (qle _ _ D0) as A. rewrite inject_Z_mult in A. exact A. }
  pose proof (qnon _ N).
  exists (terminal (cst (Y (2*d+g-c))) (cst (q c)) (cst (q e))
    (cst (q (h-b))) (cst (q b)) (cst (q p)) (cst (q (dim t))) (cst (q k)) s).
  split; [apply (merge_plain S0 (q rate) positive); auto; apply selection|]. split.
  - cbn [Streams.tl saved action F]. fold s. unfold project.
    rewrite (inject_Z_plus e), (inject_Z_mult 2 k),plus_c,times_c.
    rewrite terminal_eq. unfold newF,newY,mid,Y. rewrite E. qlift.
    unfold inject_Z. liftq. ring.
  - pose proof (ledger d g c (row e h p >> t) k b) as A.
    assert (Z0 : select (2*d+g-c) e = zero) by (rewrite E; apply skipM).
    cbn [dim] in A. rewrite Z0 in A.
    assert (R : forall T, same (mul a (sub T (score F LK (row d g c >> row e h p >> t) k b)))
      (mul a (sub T (balance (cst (Y (2*d+g-c))) (cst (q c)) (cst (q e)) (cst (q k))
        (cst (q b)) zero)))) by (intro T; rewrite A; reflexivity).
    split.
    + eapply pass_eq; [symmetry; apply R|]. apply (merge_pass S0 (q rate) slope); auto; apply selection.
    + rewrite (R _ O). apply merge_low; auto; apply selection.
Qed.

End SharedRoot.

Theorem realize : Signs -> plan F LK.
Proof.
  intro S0. constructor.
  - now apply first.
  - intros; eapply deliver; eauto.
  - now apply pLK.
  - reflexivity.
  - intros r y v t k b _ E _ _ N B. exact (proj1 (paid r y v t k b S0 E ltac:(lia) B)).
  - intros; apply (hold_ok Clock27.correct); auto.
  - intros; eapply (fuse_ok Clock27.correct ltac:(change (0<=108); lra) (pshift S0)); eauto.
Qed.

End HPlan27.

Module Export RootProof27.
Import Lia ZArith QArith Lqa Qabs List.
Import Series27 Transfer27 Cone27 Wave27 HNorm27 H27 ListNotations.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.
Import HCode27.
Import HPrefix27 HRoot27.
Import HTail27 HSigns27.
Import HOrd27 Wave2_27.
Import HTune27.

Module HMain27.
Local Open Scope fps_scope.
Ltac basic B :=
  eapply (pos_by _ B);
    [decon|unfold sy,sc,se,sh,sb,sp,sw; evaluate|Helper.native_check_eq].
Lemma check_y : pos (tuned Dy).
Proof. basic sy. Qed.
Lemma check_ceh : pos (tuned (cst 2*Dc+De+Dh)).
Proof. basic (cst 2*sc+se+sh). Qed.
Lemma check_eh : pos (tuned (De+Dh)).
Proof. basic (se+sh). Qed.
Lemma check_h : pos (tuned Dh).
Proof. basic sh. Qed.
Lemma check_b : pos (tuned Db).
Proof. basic sb. Qed.
Lemma check_p : pos (tuned Dp).
Proof. basic sp. Qed.
Lemma check_k : pos (tuned K).
Proof. basic kp. Qed.
Lemma check_w : pos (tuned W0).
Proof. basic sw. Qed.
Lemma check_shift : pos (tuned (cst 108*Db-a*LK)).
Proof. basic (cst 108*sb-a*L*kp). Qed.
End HMain27.

Module HAdjust27.
Local Open Scope fps_scope.

Definition Jnumer := cst 24 - cst (21#2)*L - cst (9#2)*L*L +
    (cst 7*L*L - cst 13*L)*a.
Definition Ninitial :=
  (cst 100000*(one-L)*(one-L)*up-den0*Jnumer)*(one-L).
Lemma init_eq :
  fac 1*fac 1*(den0*((cst 100000*U-J)*(one-L))) ≡ Ninitial.
Proof.
  assert (E : (one-L)*(one-L)*J ≡ Jnumer) by exact HAlg27.J_num.
  unfold Ninitial. rewrite <- E, <- dU, factor.
  change (cst 1) with one. ring.
Qed.

Lemma tip_eq s t : den0*s ≡ t ->
  den0*(cst 100000*Dy+Dcst s) ≡ cst 100000*sy+scaledtip t.
Proof.
  intro E. unfold Dcst,scaledtip. rewrite <- E. decon.
Qed.
Lemma wait_eq s t l : den0*s ≡ t ->
  den0*(cst 100000*W0+perturb l s) ≡ cst 100000*sw+scaledwait l t.
Proof.
  intro E. unfold perturb,scaledwait. rewrite <- E. decon.
Qed.

Lemma check_initial : pos (tuned ((cst 100000*U-J)*(one-L))).
Proof.
  eapply sound;
    [eapply valid_same; [exact (numerator _ _ init_eq)|apply valid_mult;
        [apply valid_main|unfold Ninitial,Jnumer; evaluate]]
    |Helper.native_check_eq].
Qed.

Ltac tcert B :=
  eapply (pos_by _ (cst 100000*sy+scaledtip B));
    [apply tip_eq; first [apply dpre|ring]
    |unfold scaledtip,sy,sc,sh,sp,prescaled,lshift; evaluate
    |Helper.native_check_eq].
Lemma check_tip s : tips s -> pos (tuned (cst 100000*Dy+Dcst s)).
Proof.
  intros [|l []].
  - tcert zero.
  - tcert (prescaled zero).
  - tcert (prescaled one).
Qed.
End HAdjust27.

Module HHold27.
Import HAdjust27.
Local Open Scope fps_scope.
Ltac wcert l B :=
  eapply (pos_by _ (cst 100000*sw+scaledwait l B));
    [apply wait_eq; first [apply dpre|ring]
    |unfold scaledwait,sw,prescaled,lshift; evaluate
    |Helper.native_check_eq].

Lemma check_wait l s : bits l -> tips s ->
   pos (tuned (cst 100000*W0+perturb (cst l) s)).
Proof.
  intros [] [|j []].
  - wcert zero zero.
  - wcert zero (prescaled zero).
  - wcert zero (prescaled one).
  - wcert one zero.
  - wcert one (prescaled zero).
  - wcert one (prescaled one).
Qed.
End HHold27.

Module HRealize27.
Import HMain27 HAdjust27 HHold27.
Theorem signs : Enhanced -> Signs.
Proof.
  intro E. constructor.
  - apply regular_pass; [exact E|exact check_y].
  - apply regular_pass; [exact E|exact check_ceh].
  - apply regular_pass; [exact E|exact check_eh].
  - apply regular_pass; [exact E|exact check_h].
  - apply regular_pass; [exact E|exact check_b].
  - apply regular_pass; [exact E|exact check_p].
  - apply regular_pass; [exact E|exact check_k].
  - apply regular_pass; [exact E|exact check_w].
  - apply regular_pass; [exact E|exact check_initial].
  - apply regular_pass; [exact E|exact check_shift].
  - intros; apply regular_pass; [exact E|now apply check_tip].
  - intros; apply regular_pass; [exact E|now apply check_wait].
  - exact positive_y.
  - exact positive_e.
  - exact positive_h.
  - exact positive_b.
  - exact positive_p.
  - exact positive_f.
  - exact positive_tip.
Qed.

Theorem root_plan : Enhanced -> GluePlan27.plan HPlan27.F LK.
Proof. intro E. apply HPlan27.realize, signs. exact E. Qed.
End HRealize27.
End RootProof27.

Module Export Finite27.
Import Lia List QArith Lqa ZArith.
Import Uint63.
Import ListNotations Series27 Transfer27 Low27 Cone27 GlueWord27 GlueArray27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.

Module GlueVec27.
Definition vector n A p := model 1 n A p.
Fixpoint both (op:big->big->big) (A B:arr) : arr :=
  match A,B with
  | [],_=>map (op i0) B
  | x::xs,[]=>op x i0 :: both op xs []
  | x::xs,y::ys=>op x y::both op xs ys
  end.

Lemma map_at f (A:arr) i : num (f i0)==0 ->
  atn (map f A) i == num (f (get A i)).
Proof.
  intros Z0. induction i as [|i IH] in A|-*; destruct A; [symmetry; auto|reflexivity|symmetry; auto|apply IH].
Qed.
Lemma both_at op A B i : num (op i0 i0)==0 ->
  atn (both op A B) i == num (op (get A i) (get B i)).
Proof.
  intro Z0. induction i as [|i IH] in A,B|-*; destruct A as [|x A].
  - apply map_at. auto.
  - destruct B; reflexivity.
  - apply map_at. auto.
  - destruct B; [destruct i; apply IH|apply IH].
Qed.

End GlueVec27.

Module GlueScan27.
Import GlueLedger27 GlueNorm27 GlueSigns27 GlueTail27.
Lemma undo d x y : 0<d -> d*x<=d*y -> x<=y.
Proof. intros; nra. Qed.
Definition full P b E := forall i,
  Early P (P*diff b)%fps E i \/ Late P (P*diff b)%fps E i.

End GlueScan27.

Module GlueScale27.
Import GlueVec27 GlueSigns27 GlueLedger27 GlueNorm27 GlueTail27.
Local Open Scope Q_scope.

Import GlueScan27.
Definition related x (P R:ser) := forall i, P i==x*R i.
Lemma thru {x P R} Q0 : related x P R -> related x (P*Q0)%fps (R*Q0)%fps.
Proof.
  intro E. assert (T:same P (scale x R)) by exact E.
  intro i. rewrite (mul_respects _ _ T _ _ (reflexivity Q0) i),(Series27.scaled i).
  reflexivity.
Qed.
Lemma scaled_early {x P R G T i E} :
  0<x -> related x P R -> related x G T ->
  Early P G E i -> Early R T E i.
Proof.
  intros X A0 B [D0 V0]. pose proof (thru a B) as U. split.
  - intro j. intros K. specialize (D0 _ K). destruct D0 as (D0 & D1 & D2).
    rewrite (U j) in D0. rewrite (thru H U j) in D1.
    rewrite (thru (one-H)%fps U j) in D2. repeat split; apply (undo _ _ _ X); lra.
  - rewrite (thru _ A0 i),(thru _ U i) in V0. apply (undo _ _ _ X). lra.
Qed.
Lemma scaled_margin x P R G T i E k :
  0<x -> related x P R -> related x G T ->
  margin G P E i k -> margin T R E i k.
Proof.
  intros X A0 B U. unfold margin,toll_at in *.
  rewrite (B (S i)), (thru _ A0 i),(thru _ B (S i)) in U.
  split; apply (undo _ _ _ X); lra.
Qed.

Lemma scaled_late {x P R G T i E} :
  0<x -> related x P R -> related x G T ->
  Late P G E i -> Late R T E i.
Proof.
  intros X A0 B (C0 & r & K & Z0 & F & U & V0 & D0 & M0 & N).
  set (s:=fun j=>r j/x).
  assert (R0:forall j, r j==x*s j) by (intro j; unfold s; field; lra).
  exists C0,s. split; [auto|]. split; [unfold s; rewrite Z0; field; lra|]. split.
  - intros j L0. specialize (F j L0). unfold reserve_at in *.
    rewrite (R0 j),(R0 (S j)),(B (S j)),(thru _ B (S j)) in F.
    repeat split; apply (undo _ _ _ X); lra.
  - split.
    + intros j L0. specialize (U j L0). rewrite (B j),(thru J B j) in U.
      apply (undo _ _ _ X); lra.
    + rewrite (B (S i)) in V0,D0. rewrite (thru H B (S i)) in D0.
      split; [apply (undo _ _ _ X); lra|]. split; [apply (undo _ _ _ X); lra|].
      split; [|intro E0]; eapply scaled_margin; eauto.
Qed.

Lemma scaled_full x P R b E :
  0<x -> related x P R -> full P b E -> full R b E.
Proof.
  intros X A0 F i. destruct (F i) as [V0|V0].
  - left. exact (scaled_early X A0 (thru _ A0) V0).
  - right. exact (scaled_late X A0 (thru _ A0) V0).
Qed.

Definition base_size u := 25*geom (4#3) u.
Definition rowP u := (cst (base_size u)*(test*power u))%fps.
Lemma base_positive u : 0<base_size u.
Proof. induction u; unfold base_size in *; cbn [geom] in *; lra. Qed.
Lemma row_next u : same (rowP (S u)) (boost (rowP u)).
Proof.
  unfold rowP,base_size,boost. cbn [power geom]. liftq. ring.
Qed.
Lemma row_unscale u b E : full (rowP u) b E -> full (test*power u)%fps b E.
Proof.
  eapply scaled_full; [apply base_positive|].
  intros i. unfold rowP. rewrite (const_mul _ _ i). reflexivity.
Qed.

End GlueScale27.

Module GlueTable27.
Import GlueVec27 GlueSigns27 GlueLedger27 GlueNorm27 GlueTail27.
Local Open Scope Q_scope.

Import GlueScan27.
Import GlueFilter27 GlueScale27.
Fixpoint threshold0 (n:nat) :=
  match n with O=>natword 2000%uint63 | S j=>times 120%uint63 (threshold0 j) end.
Lemma threshold0_ok n : num (threshold0 n)==2000*magnitude n*growth n.
Proof.
  induction n; [reflexivity|]. cbn [threshold0]. machine. rewrite IHn.
  change (growth (S n)) with (growth n*(6#5)). cbn [magnitude]. ring.
Qed.
Definition row_ok u := forall b E, Delete b E -> full (test*power u)%fps b E.
End GlueTable27.
End Finite27.

Module Close27.
Import Individual62.
Import Lia Arith.
Theorem enhanced : Wave2_27.Enhanced.
Proof.
  intro u. destruct (le_dec u 300).
  - apply HLow27.enhanced_low; assumption.
  - apply Launch27.enhanced_high; lia.
Qed.

Theorem by_split : GlueSigns27.Signs -> ~halts Machine27.machine27 c0.
Proof.
  intro G. apply (GluePass27.by_signs HPlan27.F HRoot27.LK).
  - exact G.
  - exact (HRealize27.root_plan enhanced).
  - exact Long27.long_safe.
Qed.

Theorem by_rows :
  (forall u, GlueTable27.row_ok u) -> ~halts Machine27.machine27 c0.
Proof. intros A. apply by_split. intros b E B u. exact (A u b E B). Qed.
End Close27.
