(* Rational coefficient bounds for the common kernel. *)
From Coq Require QArith ZArith Qabs Lqa Lia Morphisms List Arith.
From BusyCoq Require Import FIBv8Scan FIBv8Root.

Module Lift27.
Import QArith ZArith Qabs Lqa Lia Morphisms.
Import Series27 Wave27 HNorm27.

(* Elementary, finite-norm substitute for division at the positive root.
   This projection is deliberately only approximate: a dual inequality
   needs any positive tolerance, never a limiting real number. *)
Local Open Scope Q_scope.
Definition N (p:ser) (b:Q) := forall n,norm 1 n p<=b.
#[global] Instance N_mor : Proper (same ==> Qeq ==> iff) N.
Proof. intros p q E b c F. unfold N. setoid_rewrite E. setoid_rewrite F. reflexivity. Qed.
Lemma weaken p b c : N p b -> b<=c -> N p c.
Proof. intros X K n. exact (Qle_trans _ _ _ (X n) K). Qed.
Lemma n_pos {p b} : N p b -> 0<=b.
Proof. intro X. exact (X O). Qed.
Lemma single {p b} : N p b -> forall i, Qabs (p i)<=b.
Proof. intros X i. exact (Qle_trans _ _ _ (norm_single i p) (X (S i))). Qed.
Lemma n_tail {p b} : N p b -> N (tail p) b.
Proof.
  intros X n. specialize (X (S n)). cbn [norm] in X.
  pose proof (Qabs_nonneg (p O)). lra.
Qed.
Lemma n_zero : N zero 0.
Proof.
  intro n. induction n as [|n IH];[apply Qle_refl|].
  assert (Z:tail zero≡zero) by (intros [|i];reflexivity).
  cbn [norm]. rewrite Z. change (0+1*norm 1 n zero<=0). lra.
Qed.
Lemma n_sum p q b d : N p b -> N q d -> N (add p q) (b+d).
Proof.
  intros X Y n. eapply Qle_trans;[apply norm_add;lra|].
  exact (Qplus_le_compat _ _ _ _ (X n) (Y n)).
Qed.
Lemma n_scale {p b k} u : N p b -> Qabs k<=u -> N (scale k p) (u*b).
Proof.
  intros X K n. rewrite norm_scale. apply Qmult_le_compat_nonneg.
  - split;[apply Qabs_nonneg|exact K].
  - split;[apply norm_pos;lra|apply X].
Qed.
Lemma n_sub p q b d : N p b -> N q d -> N (sub p q) (b+d).
Proof.
  intros X Y. assert (E:sub p q ≡ add p (scale (-1) q)) by (rewrite <-const_mul;ring).
  rewrite E. replace d with d by reflexivity.
  apply n_sum; [exact X|]. eapply weaken;[apply (n_scale 1 Y);apply Qle_refl|lra].
Qed.
Lemma n_prod {p q b d} : N p b -> N q d -> N (mul p q) (b*d).
Proof.
  intros X Y n. eapply Qle_trans;[apply norm_mul;lra|].
  apply Qmult_le_compat_nonneg; split; try (apply norm_pos;lra); auto.
Qed.
Local Open Scope fps_scope.
Local Notation c := constant.
Definition divi := one-c (8#7)*L.
Lemma split k p b : N p b ->
  exists (a:Q) u r, p≡c a+divi*u+r /\
    (Qabs a<=8*b)%Q /\ N u (8*b) /\ N r (geom (7#8) k*b).
Proof.
  induction k as [|k IH] in p|-*.
  - intro X. exists 0,zero,p. pose proof (n_pos X).
    split; [unfold divi;ring|]. change (0<=8*b /\ N zero (8*b) /\ N p (1*b))%Q.
    split;[lra|]. split;[eapply weaken;[exact n_zero|lra]|eapply weaken;[exact X|lra]].
  - intro X. destruct (IH _ (n_tail X)) as (a & u & r & E & A & U & R).
    exists (p O+(7#8)*a)%Q,(c (7#8)*(u-tail p)),(c (7#8)*r).
    split.
    + assert (G : p ≡ c (p O)+L*tail p).
      { rewrite delay_mul. intros [|i]; unfold add;cbn [delay constant];unfold tail;ring. }
      transitivity (c (p O)+L*tail p+c (7#8)*(c a+divi*u+r-tail p)).
      * rewrite <-E at 1. rewrite G at 1. ring.
      * unfold divi. assert (F:c (p O+(7#8)*a) ≡ c (p O)+c (7#8)*c a).
        { rewrite const_mul. intros [|i];unfold add,scale;cbn [constant];ring. }
        rewrite F. ring.
    + split.
      * pose proof (single X O). apply Qabs_Qle_condition in H0.
        apply Qabs_Qle_condition in A. apply Qabs_Qle_condition. lra.
      * rewrite !const_mul. split.
        -- eapply weaken;[apply (n_scale (7#8) (n_sub _ _ _ _ U (n_tail X)));
             apply Qle_refl|]. pose proof (n_pos X). lra.
        -- cbn [geom]. eapply weaken;[apply (n_scale (7#8) R);apply Qle_refl|lra].
Qed.
End Lift27.

Module Aim27.
Import ZArith List IntPoly27 ListNotations.
Local Open Scope Z_scope.

(* The following approximations are just hints.  Range27 checks the
   defining equations, including the residual after truncation. *)
(* Rescale both short polynomials from 1/100 to 1/151. *)
Definition lift n (v:vec) : vec :=
  map (fun p=>snd p*151^(n-Z.of_nat (fst p)))
      (List.combine (seq 0 (S (Z.to_nat n))) v).
Definition pz := Eval vm_compute in lift 12 GlueFilter27.mask.
Definition tz := Eval vm_compute in
  lift 14 (10000 :: map Z.opp (tl HRoll27.scaled_T)).
Definition dz : vec := [4678970409;-3098655900;513022500;-1019250000;506250000].
Definition rz : vec := [68403;0;-22500].
Definition gz := prod (prod pz tz) [151;-150].

Module Generate.
Definition unit := 10^80.
Definition zero := 87666513059794219093283745452650158720609466349137874565979377952363048336600209.
Definition slope := 15181581081235909217360015835802625664904478101452900637502519369195364023189127.
Definition scale := 43226862947038579029794161688704398647305135796666238841163501868037318040861741.

(* With t=x/151, v+1=A/sqrt D.  Differentiate once:
   X theta(v+1) + Y(v+1) = 0, X=AD, Y=A(theta D)/2-D(theta A).
   Compute forward, retaining the prefix in reverse order. *)
Fixpoint dot (x y:list Z) :=
  match x,y with a::r,b::s=>a*b+dot r s | _,_=>0 end.
Definition prefix n initial (step:Z->list Z->Z) :=
  rev_append (fold_left (fun l i=>step (Z.of_nat i) l::l)
              (seq 0 n) initial) [].
Definition v :=
  let terms := [(-100,-50);(-5000,17500);(0,-2250000);
                (37500000,131250000);(5625000000,-2812500000);
                (-421875000000,0)] in
  tl (prefix 499 [unit] (fun j a=>
    let xs:=map (fun i=>let '(x,y):=nth i terms (0,0) in
       ((j-Z.of_nat i)*x+y)*151^(5-Z.of_nat i)) (seq 0 6) in
    - dot xs a / ((j+1)*151^6))).

Definition division n b w p :=
  prefix n [] (fun j a=>
    (unit*nth (Z.to_nat j) p 0 + dot w a)/b).
Definition solve n := division n slope v.
Definition round d z := (10^d*z+unit/2)/unit.
Definition mz := solve 500 (map (fun x=>unit*x / hd 1 gz) gz).
Definition cz := division 140 unit (map Z.opp v) [unit;0;-7500*unit/151^2].
Definition kz := solve 120 [unit;-unit*unit/zero].
Definition yz := solve 120 (subtr [unit] (map (fun t=>scale*t/unit) (firstn 120 mz))).
End Generate.

Definition lz := 15181581081235909217360015835803.
Definition az := 432268629.
Definition vz := Eval native_compute in 0 :: map (Generate.round 32) (firstn 139 Generate.v).
Definition cz := Eval native_compute in map (Generate.round 32) Generate.cz.
Definition mz := Eval native_compute in map (Generate.round 32) Generate.mz.
Definition kz := Eval native_compute in map (Generate.round 9) Generate.kz.
Definition yz := Eval native_compute in map (Generate.round 9) Generate.yz.
End Aim27.

Module Range27.
Import QArith ZArith Qabs Lqa List.
Import Series27 HNorm27 IntPoly27 Lift27 Aim27 ListNotations.
Local Open Scope Z_scope.

(* All scales are explicit.  N checks the entire finite vector. *)
Definition dzv := subtr [lz] vz.
Definition ev := subtr (amps 68403 (prod cz (plus [100000000000000000000000000000000] vz))) (amps 10000000000000000000000000000000000000000000000000000000000000000 rz).
Definition ec := subtr (amps 4678970409 (prod cz cz)) (amps 10000000000000000000000000000000000000000000000000000000000000000 dz).
Definition ek := subtr (amps 7 (prod dzv kz)) (amps 100000000000000000000000000000000000000000 [7;-8]).
Definition ey := subtr (plus (prod dzv yz) (amps az mz)) [100000000000000000000000000000000000000000].
Definition em := subtr (amps 679794391043905094785232678574476242654961808938601922765510000 (prod dzv mz)) (amps 10000000000000000000000000000000000000000000000000000000000000000 gz).
Local Open Scope Q_scope.
Definition r := read (1#68403) rz.
Definition d := read (1#4678970409) dz.
Definition v0 := read (1#100000000000000000000000000000000) vz.
Definition c0 := read (1#100000000000000000000000000000000) cz.
Definition lam0 := (lz#100000000000000000000000000000000).
Definition alpha := (az#1000000000).
Definition k := read (1#1000000000) kz.
Definition y := read (1#1000000000) yz.
Definition m := read (1#100000000000000000000000000000000) mz.
Definition pt := read (1#140515219945627518837736801) pz.
Definition tt := read (1#32038875299802530570192367996010000) tz.
Definition g := read (1#679794391043905094785232678574476242654961808938601922765510000) gz.
Definition eC := read (1#46789704090000000000000000000000000000000000000000000000000000000000000000) ec.
Definition eV := read (1#684030000000000000000000000000000000000000000000000000000000000000000) ev.
Definition eK := read (1#700000000000000000000000000000000000000000) ek.
Definition eY := read (1#100000000000000000000000000000000000000000) ey.
Definition eM := read (1#6797943910439050947852326785744762426549618089386019227655100000000000000000000000000000000000000000000000000000000000000000000) em.
Ltac short := unfold N; apply bound;[lra|vm_compute;discriminate].
Lemma v_small : N v0 1.
Proof. short. Qed.
Lemma c_small : N (read (1#100000000000000000000000000000000) (subtr cz [100000000000000000000000000000000%Z])) (3#5).
Proof. short. Qed.
Lemma k_small : N k 50.
Proof. short. Qed.
Lemma y_small : N y 400.
Proof. short. Qed.
Lemma m_small : N m 20.
Proof. short. Qed.
Lemma ec_small : N eC (1#100000000000000000000000000000).
Proof. short. Qed.
Lemma ev_small : N eV (1#100000000000000000000000000000).
Proof. short. Qed.
Lemma ek_small : N eK (1#300).
Proof. short. Qed.
Lemma ey_small : N eY (1#300).
Proof. short. Qed.
Lemma em_small : N eM (1#1000000000000000000000000).
Proof. short. Qed.
End Range27.

Module Shoot27.
Import QArith ZArith Qabs Lqa Lia Morphisms.
Import Series27 Wave27 HNorm27 Lift27.
Local Open Scope Q_scope.
Definition initial := (1#100000000000000000000000).
Definition tol := (1#10000000000000000000).
Local Notation c := constant.
Local Open Scope fps_scope.

Section Newton.
Variables (D m g k y:ser) (alpha:Q).
Hypotheses (small : N (D*m-g) initial)
 (bk : N k 50) (by0 : N y 400) (ba : (Qabs alpha<=1)%Q)
 (ik : N (D*k-divi) (1#200))
 (iy : N (D*y+c alpha*m-one) (1#200)).

Lemma invert {p e} : N p e ->
  exists h b, N h (4000*e) /\ (Qabs b<=8*e)%Q /\
    N (D*h+c b*m-p) ((1#5)*e).
Proof.
  intro X. destruct (Lift27.split 32 _ _ X) as (a & u & r & E & A & U & R).
  exists (k*u+c a*y),(a*alpha)%Q.
  pose proof (n_pos X) as P.
  split.
  - rewrite (const_mul a). eapply weaken;
      [apply (n_sum _ _ _ _ (n_prod bk U) (n_scale _ by0 A))|lra].
  - split.
    + rewrite Qabs_Qmult. pose proof (Qabs_nonneg a). nra.
    + assert (G : c (a*alpha) ≡ c a*c alpha).
      { rewrite const_mul. intros [|i]; unfold scale; cbn [constant]; ring. }
      assert (B : D*(k*u+c a*y)+c (a*alpha)*m-p ≡
        (D*k-divi)*u+c a*(D*y+c alpha*m-one)-r).
      { rewrite G,E. ring. }
      assert (T : (geom (7#8) 32<=1#20)%Q) by (vm_compute;discriminate).
      rewrite B,(const_mul a). eapply weaken.
      * apply n_sub;[apply n_sum;[exact (n_prod ik U)|exact (n_scale _ iy A)]|].
        exact R.
      * nra.
Qed.

Definition tracks e (a:Q) h :=
  N ((D+c a)*(m+h)-g) e /\
  (Qabs a+20*e<=tol)%Q /\ N h (tol-10000*e).

Lemma step {e a h} : tracks e a h -> exists b u, tracks ((1#2)*e) b u.
Proof.
  intros (X & A & H0). destruct (invert X) as (t & b & T & B & R).
  pose proof (n_pos X). pose proof (Qabs_nonneg a).
  exists (a-b)%Q,(h-t). unfold tracks. split.
  - assert (G:c (a-b)≡c a-c b) by (intros [|i]; unfold sub,add,opp; cbn [constant]; ring).
    assert (E:(D+c (a-b))*(m+(h-t))-g ≡
      zero-((D*t+c b*m-((D+c a)*(m+h)-g))+c b*(h-t)+c a*t)).
    { rewrite G. ring. }
    rewrite E,(const_mul b (h-t)),(const_mul a t).
    eapply weaken.
    + apply n_sub;[exact n_zero|]. apply n_sum.
      * apply n_sum; [exact R|exact (n_scale _ (n_sub _ _ _ _ H0 T) B)].
      * exact (n_scale _ T (Qle_refl (Qabs a))).
    + unfold tol in *. nra.
  - split.
    + pose proof (Qabs_triangle a (-b)) as K. rewrite Qabs_opp in K. unfold Qminus. lra.
    + eapply weaken;[exact (n_sub _ _ _ _ H0 T)|lra].
Qed.

Lemma iterate n : exists b u, tracks (geom (1#2) n*initial) b u.
Proof.
  induction n.
  - exists 0,zero. cbn [geom]. unfold tracks,initial,tol.
    assert (E : (D+c 0)*(m+zero)-g ≡ D*m-g) by ring.
    rewrite E. split.
    + unfold initial in small. eapply weaken;[exact small|lra].
    + split;[vm_compute;discriminate|eapply weaken;[exact n_zero|lra]].
  - destruct IHn as (b & u & T). cbn [geom].
    destruct (step T) as (d & v & K). exists d,v. unfold tracks.
    rewrite <- !(Qmult_assoc (1#2) (geom (1#2) n) initial). exact K.
Qed.

End Newton.

Local Close Scope fps_scope.
Lemma huge x : 0<x -> exists n, 1<=inject_Z (Z.of_nat n)*x.
Proof.
  destruct x as [p q]. intro P. exists (Pos.to_nat q).
  rewrite positive_nat_Z. change (0<p*1)%Z in P.
  change (Z.pos q<=Z.pos q*p*1)%Z. nia.
Qed.

Lemma shrink n : 0<=geom (1#2) n /\
  (inject_Z (Z.of_nat n)+1)*geom (1#2) n<=1.
Proof.
  induction n as [|n IH];[vm_compute;split;discriminate|].
  cbn [geom]. rewrite Nat2Z.inj_succ, <- Z.add_1_r,inject_Z_plus.
  change (inject_Z 1) with 1.
  assert (K:0<=inject_Z (Z.of_nat n)).
  { change (inject_Z 0<=inject_Z (Z.of_nat n)). rewrite <-Zle_Qle. lia. }
  destruct IH. split;nra.
Qed.

Local Open Scope fps_scope.
Theorem solve {D m g k y alpha} :
  N (D*m-g) initial -> N k 50 -> N y 400 -> (Qabs alpha<=1)%Q ->
  N (D*k-divi) (1#200) -> N (D*y+c alpha*m-one) (1#200) ->
  forall x, (0<x)%Q ->
  exists b u, N ((D+c b)*(m+u)-g) x /\ (Qabs b<=tol)%Q /\ N u tol.
Proof.
  intros X K Y A I J x Hx.
  destruct (huge x Hx) as (n & Hn).
  destruct (iterate _ _ _ _ _ _ X K Y A I J n) as (b & u & R & S0 & U).
  pose proof (n_pos R). exists b,u. split.
  - eapply weaken;[exact R|]. destruct (shrink n). unfold initial. nra.
  - split;[lra|eapply weaken;[exact U|lra]].
Qed.
End Shoot27.

Module Match27.
Import QArith Lqa ZArith Qabs List Lia.
Import Series27 Wave27 Wave2_27 D27 IntPoly27 Lift27 Aim27 Range27 HNorm27 ListNotations.
Local Open Scope Q_scope.
Local Open Scope fps_scope.
Local Notation c := constant.
Local Notation dr := (dilate (150#151)).
Local Notation dx := (dilate (100#151)).
Definition dh := c lam0-v0.

Lemma e_c : eC ≡ c0*c0-d.
Proof. unfold eC,c0,d,ec,read. Launch27.expand. ring. Qed.
Lemma e_v : eV ≡ c0*(one+v0)-r.
Proof. unfold eV,c0,v0,r,ev,read. Launch27.expand. ring. Qed.
Lemma e_k : eK ≡ dh*k-divi.
Proof.
  assert (G:raw [7;-8]%Z ≡ c 7-c 8*L) by Launch27.finite.
  unfold eK,ek,dh,k,dzv,v0,lam0,lz,divi,read. Launch27.expand. rewrite G. ring.
Qed.
Lemma e_y : eY ≡ dh*y+c alpha*m-one.
Proof. unfold eY,ey,dh,y,alpha,dzv,v0,m,lam0,lz,az,read. Launch27.expand. ring. Qed.
Lemma e_m : eM ≡ dh*m-g.
Proof. unfold eM,em,dh,m,dzv,v0,lam0,lz,g,read. Launch27.expand. ring. Qed.
Lemma c0_near : N (c0-one) (3#5).
Proof.
  assert (G:read (1#100000000000000000000000000000000) (subtr cz [100000000000000000000000000000000%Z]) ≡ c0-one).
  { unfold c0,read. Launch27.expand. ring. }
  rewrite <-G. exact c_small.
Qed.
Lemma d_match : d ≡ dr Angular27.D.
Proof.
  unfold d,read,dz,Angular27.D,Angular27.Jn.
  rewrite !dilate_sub,!dilate_mul,!dilate_sum,!dilate_sub,!dilate_mul,
    !dilate_L,!dilate_one,!dilate_c,<- !const_mul.
  Launch27.finite.
Qed.
Lemma a_match : r ≡ dr Angular27.A.
Proof.
  unfold r,read,rz,Angular27.A.
  rewrite dilate_sub,!dilate_mul,!dilate_L,!dilate_one,!dilate_c,<- !const_mul.
  Launch27.finite.
Qed.
Lemma pt_match : pt ≡ dx HTune27.testN.
Proof.
  intro i. do 13 (destruct i as [|i];[vm_compute; reflexivity|]).
  unfold dilate. rewrite HTune27.testN_tail by lia.
  destruct i; rewrite Qmult_0_r;reflexivity.
Qed.
Lemma tt_match : tt ≡ one-dx T.
Proof.
  intro i. do 15 (destruct i as [|i];[vm_compute; reflexivity|]).
  unfold sub,add,opp,dilate. rewrite T_end by lia.
  destruct i; rewrite Qmult_0_r;reflexivity.
Qed.
Lemma g_match : g ≡ pt*tt*(one-c (150#151)*L).
Proof.
  assert (G:raw [151;-150]%Z ≡ c 151-c 150*L) by Launch27.finite.
  unfold g,pt,tt,gz,read. Launch27.expand. rewrite G. ring.
Qed.
End Match27.

Module Cases27.
Import QArith.
Import Series27 Transfer27 Cone27 Wave27 Wave2_27 D27.
Local Open Scope Q_scope.
Local Open Scope fps_scope.
Local Notation c := constant.
Definition V := dilate (150#151) Angular27.v.
Definition W := dilate (150#151) (Pulse27.w + L*geom 1).
Definition h0 := c (3#2)-a.
Definition mask (k:nat) :=
  match k with
  | 0%nat => one
  | 1%nat => h0
  | 2%nat => a
  | 3%nat => a*h0
  | 4%nat => a*(one-H)
  | 5%nat => one
  | 6%nat => one-c (23#20)*L
  | _ => one+c (1#25)*L*geom 1
  end.
Definition D0 b k := diff b*mask k.
Definition late (k:nat) := match k with 2%nat | 3%nat | 4%nat | 5%nat => false | _ => true end.
Definition offset (k:nat) : Q :=
  match k with 0%nat | 1%nat | 7%nat => 0 | 3%nat => 199#100 | _ => 99#100 end.
End Cases27.

Module Gauge27.
Import QArith ZArith Qabs Lqa Lia List.
Import Series27 Wave27 D27 HNorm27 Lift27 Aim27 Range27 Match27 Cases27.
Local Open Scope Q_scope.

Lemma contraction z p n w : 0<=z<=1 -> 0<=w ->
  norm w n (dilate z p)<=norm w n p.
Proof.
  intros Z W. induction n as [|n IH] in p|-*; [apply Qle_refl|].
  assert (E:tail (dilate z p)≡scale z (dilate z (tail p))).
  { intro i. unfold tail,scale,dilate. cbn [geom]. ring. }
  assert (F:dilate z p O==p O) by (unfold dilate;cbn [geom];ring).
  cbn [norm]. rewrite E,F,norm_scale. rewrite (Qabs_pos z) by lra.
  apply Qplus_le_compat;[apply Qle_refl|]. apply mul_le_l;[assumption|].
  specialize (IH (tail p)). pose proof (norm_pos w W n (dilate z (tail p))). nra.
Qed.
Lemma lower w n p : 1<=w -> norm 1 n p<=norm w n p.
Proof.
  intro W. induction n as [|n IH] in p|-*;[apply Qle_refl|].
  cbn [norm]. specialize (IH (tail p)). pose proof (norm_pos 1 ltac:(lra) n (tail p)). nra.
Qed.
Local Notation dr := (dilate (150#151)).
Local Notation C := (dr Angular27.Cn).
Local Notation G := (dr Angular27.g).
Local Notation ww := (6#5).
Lemma G_big n : norm ww n G<=4.
Proof.
  eapply Qle_trans;[apply contraction;lra|apply HAng27.g_bound].
Qed.
Lemma nc : N (sub C one) (7#10).
Proof.
  intro n. rewrite <- (dilate_one (150#151)),<-dilate_sub.
  eapply Qle_trans; [apply (lower ww);lra|].
  eapply Qle_trans; [apply contraction;lra|apply HAng27.C_bar].
Qed.
Lemma ng : N G 4.
Proof.
  intro n. eapply Qle_trans; [apply (lower ww);lra|apply G_big].
Qed.
Lemma r_big : forall n, norm ww n r<=2.
Proof. apply IntPoly27.bound;[lra|vm_compute;discriminate]. Qed.
Lemma n_diff n p q : norm 1 n (sub p q)<=norm 1 n p+norm 1 n q.
Proof.
  assert (E:sub p q≡add p (scale (-1) q)) by (rewrite <-const_mul;ring).
  rewrite E. eapply Qle_trans;[apply norm_add;lra|].
  rewrite norm_scale. change (Qabs (-1)) with 1. lra.
Qed.
Local Open Scope fps_scope.
Lemma gi : C*G ≡ one.
Proof. rewrite <-dilate_mul,Angular27.cinv,dilate_one. reflexivity. Qed.
Lemma vi : one+V ≡ r*G.
Proof. unfold V,Angular27.v. rewrite dilate_sub,dilate_mul,dilate_one,a_match. ring. Qed.
Lemma cv : C*(one+V)≡r.
Proof. rewrite vi. transitivity (r*(C*G));[ring|rewrite gi;ring]. Qed.
Lemma c2 : C*C ≡ d.
Proof. rewrite d_match,<-dilate_mul,Angular27.discriminant. reflexivity. Qed.
Lemma c_err : N (C-c0) (1#10000000000000000000000000000).
Proof.
  intro n. set (e:=norm 1 n (C-c0)).
  assert (R : scale 2 (C-c0) ≡ zero-eC-((C-one)+(c0-one))*(C-c0)).
  { rewrite <-const_mul,e_c,<-c2. ring. }
  assert (X : (norm 1 n (scale 2 (C-c0)%fps) <=
      0+(1#100000000000000000000000000000)+((7#10)+(3#5))*e)%Q).
  { rewrite R. eapply Qle_trans; [apply n_diff|].
    apply Qplus_le_compat;[exact (n_sub _ _ _ _ n_zero ec_small n)|].
    eapply Qle_trans; [apply norm_mul;lra|].
    apply Qmult_le_compat_nonneg;split;try (apply norm_pos;lra).
    - exact (n_sum _ _ _ _ nc c0_near n).
    - apply Qle_refl. }
  rewrite norm_scale in X. change (Qabs 2) with 2 in X. unfold e in *. lra.
Qed.
Lemma n_one : N one 1.
Proof. intro n. eapply Qle_trans; [apply (lower ww);lra|apply HAng27.base]. Qed.
Lemma v_err : N (V-v0) (1#1000000000000000000000000000).
Proof.
  assert (E:V-v0≡(zero-eV-(C-c0)*(one+v0))*G).
  { rewrite e_v,<-cv.
    transitivity ((V-v0)*(C*G));[rewrite gi|];ring. }
  rewrite E. eapply weaken.
  - exact (n_prod (n_sub _ _ _ _ (n_sub _ _ _ _ n_zero ev_small)
      (n_prod c_err (n_sum _ _ _ _ n_one v_small))) ng).
  - lra.
Qed.
Local Close Scope fps_scope.
Lemma v_large n : norm ww n V<=100.
Proof.
  assert (E:V ≡ sub (mul r G) one).
  { transitivity (sub (add one V) one);[ring|rewrite vi;reflexivity]. }
  rewrite E. eapply Qle_trans; [apply HAng27.diff|].
  pose proof (HAng27.mult _ (r_big n) (G_big n)). pose proof (HAng27.base n).
  unfold HAng27.w in *. lra.
Qed.
End Gauge27.

Module Pick27.
Import ZArith List.
Local Open Scope Z_scope.
Definition round (z:Z) := (z+50000000000000000000)/100000000000000000000.
Definition la := round Aim27.lz.
Definition vs := map round Aim27.vz.
End Pick27.

Module HPeak27.
(* Near the infinite-power limit, x = (151/100)L.
   Tables use integers scaled by 10^12, with error at most one unit. *)
Import QArith ZArith Qabs List.
Import Series27 Cone27 D27 HNorm27.
Local Open Scope Q_scope.

Definition near (a:Z) (x:Q) := Qabs (inject_Z a - 1000000000000*x) <= 1.
Definition close (t:list Z) (p:ser) := forall j, (j<200)%nat ->
  near (nth j t 0%Z) (p j).

Record kernel (h lam:Q) (v w:ser) (la:Z) (vs ws:list Z) : Prop := {
  range_h : 0<h<=1#10000000;
  range_lam : 0<=lam<=1;
  near_lam : near la lam;
  near_v : close vs v;
  near_w : close ws w;
  v_big : forall n, norm (6#5) n v<=100;
  v_first : forall n, norm 1 n (theta v)<=13#10;
  v_null : v O==0;
  w_item : forall j, 0<=w j<=2;
  w_sum : forall n, norm 1 n w<=200
}.

Record shape (h lam:Q) (v S0 A:ser) (xs:list Z) : Prop := {
  near_A : close xs A;
  bounded_A : forall j, 0<=A j<=60;
  early_A : norm 1 100 A<=250;
  tail_A : forall j, (100<=j)%nat -> 9#10<=A j<=11#10;
  tail_S : forall j, (100<=j)%nat -> S0 j<= -(1#400);
  residual : forall j, Qabs (lam*A j - mul v A j - S0 j) <= (1#10000)*h
}.

End HPeak27.

Module Slope27.
Import ZArith QArith Qabs Lqa Lia List.
Import Series27 Wave27 D27 HNorm27 HPeak27 Lift27 Shoot27 Aim27 Range27 Gauge27
  Cases27 Pick27.
Local Open Scope Q_scope.
Local Notation w := (6#5).
Lemma damp n : (100<=n)%nat -> qn n<=(1#100000)*geom w n.
Proof.
  intro N. induction N as [|j J IH]; [vm_compute;discriminate|].
  rewrite qnS. cbn [geom].
  assert (A:100<=qn j).
  { change (inject_Z 100<=qn j). unfold qn. rewrite <-Zle_Qle. lia. }
  lra.
Qed.
Lemma linear n : qn n<=100+(1#100000)*geom w n.
Proof.
  destruct (le_dec 100 n) as [K|K].
  - pose proof (damp n K). lra.
  - assert (A:qn n<=100).
    { change (qn n<=inject_Z 100). unfold qn. rewrite <-Zle_Qle. lia. }
    pose proof (geom_strict w n ltac:(lra)). lra.
Qed.
Lemma th_aux p j n : norm 1 n (fun i=>qn (i+j)*p i)<=
  100*norm 1 n p+(1#100000)*geom w j*norm w n p.
Proof.
  induction n as [|n IH] in p,j|-*; [cbn [norm];lra|].
  cbn [norm Nat.add]. rewrite Qabs_Qmult,(Qabs_pos (qn j) (qn_nneg j)).
  assert (E:tail (fun i=>qn (i+j)*p i) ≡ (fun i=>qn (i+S j)*tail p i)).
  { intro i. unfold tail. rewrite Nat.add_succ_r. reflexivity. }
  rewrite E. specialize (IH (tail p) (S j)). cbn [geom] in IH.
  pose proof (Qmult_le_compat_r _ _ (Qabs (p O)) (linear j) (Qabs_nonneg (p O))). lra.
Qed.
Lemma th_bound n p : norm 1 n (theta p)<=100*norm 1 n p+(1#100000)*norm w n p.
Proof.
  assert (E:theta p≡(fun i=>qn (i+O)*p i)) by (intro i;rewrite Nat.add_0_r;reflexivity).
  rewrite E. pose proof (th_aux p O n). cbn [geom] in H0. lra.
Qed.
Lemma v0_big : forall n, norm w n v0<=10.
Proof. apply IntPoly27.bound;[lra|vm_compute;discriminate]. Qed.
Lemma v0_th : N (theta v0) (5#4).
Proof.
  assert (E:theta v0≡IntPoly27.read (1#100000000000000000000000000000000) (IntPoly27.zd O vz)).
  { unfold v0,IntPoly27.read. rewrite <- !const_mul,IntPoly27.raw_theta,th_product,
      (theta_d (constant _)),d_c. ring. }
  rewrite E. unfold N. apply IntPoly27.bound;[lra|vm_compute;discriminate].
Qed.
Lemma v_first n : norm 1 n (theta V)<=13#10.
Proof.
  assert (E:theta V≡add (theta v0) (theta (sub V v0))).
  { intro i. unfold theta,sub,add,opp. ring. }
  rewrite E. eapply Qle_trans; [apply norm_add;lra|].
  pose proof (th_bound n (sub V v0)). pose proof (v_err n).
  pose proof (HAng27.diff n V v0). unfold HAng27.w in *.
  pose proof (v0_big n). pose proof (v_large n). pose proof (v0_th n). lra.
Qed.
Lemma v_close : close vs V.
Proof.
  assert (G:forallb
    (fun i=>Qle_bool (Qabs (inject_Z (nth i vs 0%Z) - 1000000000000*v0 i)) (3#4)) (seq 0 200)=true)
    by (vm_compute;reflexivity).
  intros j J. rewrite forallb_forall in G. specialize (G j ltac:(apply in_seq;lia)).
  apply Qle_bool_iff in G. apply Qabs_Qle_condition in G.
  pose proof (single v_err j) as A. apply Qabs_Qle_condition in A.
  unfold sub,add,opp in A. unfold near. apply Qabs_Qle_condition. lra.
Qed.
Lemma l_close b : Qabs b<=tol -> near la (lam0+b) /\ 0<=lam0+b<=1.
Proof.
  intro B. unfold tol in B. apply Qabs_Qle_condition in B.
  assert (A:Qabs (inject_Z la-1000000000000*lam0)<=3#4) by (vm_compute;discriminate).
  assert (R:1#10<=lam0<=1#5) by (vm_compute;split;discriminate).
  apply Qabs_Qle_condition in A. unfold near. split;[apply Qabs_Qle_condition|];lra.
Qed.
End Slope27.

Module Apex27.
Import QArith Lqa ZArith Qabs Lia.
Import Series27 D27 HNorm27 HPeak27 Lift27 Shoot27 Range27 Match27 Gauge27
  Cases27 Pick27.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Open Scope fps_scope.
Definition D := c lam0-V.
Lemma origin : N (D*m-g) initial.
Proof.
  assert (E:D*m-g≡eM-(V-v0)*m) by (unfold D;rewrite e_m; unfold dh;ring).
  rewrite E. eapply weaken;[exact (n_sub _ _ _ _ em_small (n_prod v_err m_small))|].
  unfold initial. lra.
Qed.
Lemma key1 : N (D*k-divi) (1#200).
Proof.
  assert (E:D*k-divi≡eK-(V-v0)*k) by (unfold D;rewrite e_k; unfold dh;ring).
  rewrite E. eapply weaken;[exact (n_sub _ _ _ _ ek_small (n_prod v_err k_small))|lra].
Qed.
Lemma key2 : N (D*y+c alpha*m-one) (1#200).
Proof.
  assert (E:D*y+c alpha*m-one≡eY-(V-v0)*y) by (unfold D;rewrite e_y;unfold dh;ring).
  rewrite E. eapply weaken;[exact (n_sub _ _ _ _ ey_small (n_prod v_err y_small))|lra].
Qed.

(* An arbitrary, common rational accuracy; no axiom of choice, real
   algebraic root, or convergence hypothesis is needed. *)
Theorem basis e : (0<e)%Q ->
  exists l u, N ((c l-V)*(m+u)-g) e /\ N u tol /\
    HPeak27.near Pick27.la l /\ (0<=l<=1)%Q.
Proof.
  intro E. assert (A:(Qabs alpha<=1)%Q) by (vm_compute;discriminate).
  destruct (Shoot27.solve origin k_small y_small A key1 key2 _ E)
    as (b & u & G & B & U).
  exists (lam0+b)%Q,u. split; [|split;[exact U|apply Slope27.l_close;exact B]].
  assert (Y:c (lam0+b)-V≡D+c b).
  { unfold D. assert (R:c (lam0+b)≡c lam0+c b).
    { intros [|i];unfold add;cbn [constant];ring. }
    rewrite R. ring. }
  rewrite Y. exact G.
Qed.
End Apex27.

Module HShape27.
Import QArith.
Import Series27 Wave27 D27.
Local Open Scope Q_scope.
Definition factors (b:ser) (k:nat) (sigma:Q) (p:ser) :=
  mul (constant sigma) (mul (mul (geom 1) (geom (141#151)))
    (mul p (dilate (100#151) (Cases27.D0 b k)))).
End HShape27.

Module Octet27.
Import QArith Lqa ZArith Qabs Lia.
Import Series27 Transfer27 Cone27 Wave27 D27 HNorm27 Lift27 Gauge27 Cases27 HShape27.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Notation dx := (dilate (100#151)).
Lemma geom_tail x : tail (geom x)≡scale x (geom x).
Proof. intro i;reflexivity. Qed.
Lemma geo_bound x : 0<=x<=19#20 -> N (geom x) 20.
Proof.
  intros X n. induction n; [cbn[norm];lra|].
  cbn [norm]. rewrite geom_tail,norm_scale,(Qabs_pos x) by lra.
  change (1+1*(x*norm 1 n (geom x))<=20). pose proof (norm_pos 1 ltac:(lra) n (geom x)). nra.
Qed.
Lemma prefix n p : Qabs (mul (geom 1) p n)<=norm 1 (S n) p.
Proof.
  rewrite (comm _ _ n). induction n as [|n IH] in p|-*.
  - cbn [norm mul geom]. rewrite Qmult_1_r. lra.
  - cbn [norm mul]. assert (E:geom 1 (S n)==1).
    { generalize (S n). intro j. induction j;[reflexivity|cbn[geom];rewrite IHj;ring]. }
    rewrite E,Qmult_1_r. eapply Qle_trans;[apply Qabs_triangle|].
    specialize (IH (tail p)). cbn [norm] in IH. lra.
Qed.
Lemma geom_d : dx (geom 1) ≡ geom (100#151).
Proof.
  intro i. unfold dilate. assert (geom 1 i==1) by (induction i;[reflexivity|cbn[geom];rewrite IHi;ring]).
  rewrite H0. ring.
Qed.
Lemma n_dilate p b : N p b -> N (dx p) b.
Proof. intros X n. eapply Qle_trans;[apply contraction;lra|apply X]. Qed.
Lemma n_lag : N L 1.
Proof.
  intros [|n]; [apply Qle_refl || (cbn [norm];lra)|].
  unfold L. rewrite norm_delay. pose proof (n_one n). lra.
Qed.
Lemma n_const x : N (c x) (Qabs x).
Proof.
  intro n. assert (G:c x≡scale x one) by (rewrite <-const_mul;ring).
  rewrite G,norm_scale. pose proof (n_one n). pose proof (Qabs_nonneg x). nra.
Qed.
Lemma n_h : N h0 3.
Proof.
  unfold h0. eapply weaken;[exact (n_sub _ _ _ _ (n_const _) H27.a_norm)|vm_compute;discriminate].
Qed.
Lemma n_mask j : N (dx (mask j)) 10.
Proof.
  destruct j as [|[|[|[|[|[|[|j]]]]]]];cbn [mask].
  - apply n_dilate. eapply weaken;[exact n_one|lra].
  - apply n_dilate. eapply weaken;[exact n_h|lra].
  - apply n_dilate. eapply weaken;[exact H27.a_norm|lra].
  - apply n_dilate. eapply weaken;[exact (n_prod H27.a_norm n_h)|lra].
  - apply n_dilate. eapply weaken;
      [exact (n_prod H27.a_norm (n_sub _ _ _ _ n_one H27.H_norm))|lra].
  - apply n_dilate. eapply weaken;[exact n_one|lra].
  - apply n_dilate. eapply weaken;[exact (n_sub _ _ _ _ n_one
      (n_prod (n_const _) n_lag))|vm_compute;discriminate].
  - rewrite dilate_sum,dilate_one,dilate_mul,geom_d.
    eapply weaken;[exact (n_sum _ _ _ _ n_one (n_prod
       (n_dilate _ _ (n_prod (n_const _) n_lag)) (geo_bound (100#151) ltac:(lra))))|].
    vm_compute;discriminate.
Qed.
Lemma n_diff_b b : b=one \/ b=a -> N (dx (diff b)) 3.
Proof.
  intros K. apply n_dilate. unfold diff. destruct K as [->| ->].
  - eapply weaken;[exact (n_sub _ _ _ _ n_one (n_prod n_one n_lag))|lra].
  - eapply weaken;[exact (n_sub _ _ _ _ n_one (n_prod H27.a_norm n_lag))|lra].
Qed.
Lemma n_D {b j} : b=one \/ b=a -> N (dx (D0 b j)) 30.
Proof.
  intro K. unfold D0. rewrite dilate_mul. eapply weaken;[exact (n_prod (n_diff_b _ K) (n_mask j))|lra].
Qed.
Lemma match_err b j sigma p e i : b=one \/ b=a -> 0<sigma<=20 ->
  N p e -> Qabs (factors b j sigma p i)<=12000*e.
Proof.
  intros K R P. assert (E:factors b j sigma p ≡
     mul (geom 1) (scale sigma (mul (geom (141#151)) (mul p (dx (D0 b j)))))).
  { unfold factors. rewrite <-const_mul. ring. }
  rewrite (E i). eapply Qle_trans; [apply prefix|].
  assert (U:Qabs sigma<=20) by (rewrite Qabs_pos;lra).
  eapply Qle_trans;[exact (n_scale _ (n_prod (geo_bound (141#151) ltac:(lra))
    (n_prod P (n_D K))) U (S i))|lra].
Qed.
End Octet27.

Module Peak27.
Import QArith Qabs ZArith Lqa List.
Import Series27 Transfer27 Cone27 Wave27 Wave2_27 D27 HNorm27 Lift27 Shoot27
  Range27 Match27 Cases27 Pick27 HShape27 HPeak27.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Notation dx := (dilate (100#151)).
Local Open Scope fps_scope.

Lemma packet_eq : dx packet * g ≡
  dx test*(one-L)*(one-c (141#151)*L).
Proof.
  assert (J:dx (one-delay (c (151#100)))≡one-L).
  { rewrite <-delay_mul,dilate_sub,dilate_mul,dilate_L,dilate_c,dilate_one. ring. }
  assert (U:dx (one-delay (c (3#2)))≡one-c (150#151)*L).
  { rewrite <-delay_mul,dilate_sub,dilate_mul,dilate_L,dilate_c,dilate_one. ring. }
  assert (T0:dx (one-delay (c (141#100)))≡one-c (141#151)*L).
  { rewrite <-delay_mul,dilate_sub,dilate_mul,dilate_L,dilate_c,dilate_one. ring. }
  assert (Y:dx grow*tt≡one).
  { rewrite tt_match,comm,<- (dilate_one (100#151)),<-dilate_sub,<-dilate_mul,grow_inv,
      dilate_one. reflexivity. }
  assert (K:dx (geom (3#2))*(one-c (150#151)*L)≡one).
  { rewrite <-U,comm,<-dilate_mul,geometric,dilate_one. reflexivity. }
  assert (E:pt≡(one-L)*dx test).
  { rewrite pt_match. unfold HTune27.testN,HTail27.fac. rewrite dilate_mul,J. reflexivity. }
  unfold packet,wave. rewrite g_match,!dilate_mul,T0,E.
  transitivity (dx test*(one-L)*(one-c (141#151)*L)*
    (dx grow*tt)*(dx (geom (3#2))*(one-c (150#151)*L))).
  - ring.
  - rewrite Y,K. ring.
Qed.

Lemma equation b j sigma :
  dx packet * factors b j sigma g ≡ c sigma*dx (test*D0 b j).
Proof.
  assert (G:(one-L)*geom 1≡one) by apply geometric.
  assert (I:(one-c (141#151)*L)*geom (141#151)≡one).
  { rewrite (comm (c _) L),delay_mul. apply geometric. }
  unfold factors. rewrite dilate_mul.
  transitivity (c sigma*(dx packet*g)*geom 1*geom (141#151)*dx (D0 b j));[ring|].
  rewrite packet_eq.
  transitivity (c sigma*dx test*((one-L)*geom 1)*
    ((one-c (141#151)*L)*geom (141#151))*dx (D0 b j));[ring|].
  rewrite G,I. ring.
Qed.
Local Close Scope fps_scope.

Definition all_err h l u := forall b j sigma, b=one \/ b=a -> 0<sigma<=20 ->
   let A:=factors b j sigma (add m u) in
   let S0:=factors b j sigma g in
   forall i, Qabs (l*A i-mul V A i-S0 i)<=(1#10000)*h.

Theorem solve (ws:list Z) :
  close ws W -> (forall j, 0<=W j<=2) -> (forall n, norm 1 n W<=200) ->
  forall h, 0<h<=1#10000000 ->
  exists l u, N u tol /\ kernel h l V W la vs ws /\ all_err h l u.
Proof.
  intros X P Y h D.
  destruct (Apex27.basis ((1#1000000000)*h) ltac:(lra))
    as (l & u & R & U & L0 & L1).
  exists l,u. split;[exact U|]. split.
  - constructor;try assumption.
    + apply Slope27.v_close.
    + apply Gauge27.v_large.
    + apply Slope27.v_first.
    + reflexivity.
  - intros b j sigma B S0 A s i.
    set (p:=((c l-V)*(m+u)-g)%fps) in *.
    assert (E:(factors b j sigma p ≡ c l*A-V*A-s)%fps) by (unfold p,A,s,factors;ring).
    pose proof (Octet27.match_err b j sigma _ _ i B S0 R) as T0.
    rewrite (E i) in T0. unfold sub,add,opp in T0. rewrite (const_mul _ _ i) in T0.
    unfold scale in T0. unfold Qminus. eapply Qle_trans;[exact T0|lra].
Qed.
End Peak27.

Module WBound27.
Import QArith Qabs Lqa Lia Arith.
Import Series27 Cone27 Wave27 Wave2_27 D27 Angular27 Pulse27 HNorm27.
Local Open Scope Q_scope.

Lemma tap_bounds i :
  0 <= Tn i /\ 0 <= theta Tn i /\ theta Tn i <= 2#5 /\ theta Tn i <= 14*Tn i.
Proof.
  destruct (lt_dec i 15) as [K|K].
  - do 15 (destruct i as [|i]; [repeat split; vm_compute; discriminate|]). lia.
  - unfold theta, Tn, normed, dilate. rewrite T_end by lia.
    repeat split; lra.
Qed.

Lemma Zn_nonneg : pos Zn.
Proof.
  assert (E : (Zn ≡ one + L*(tail Tn * Zn))%fps).
  { assert (D : (Tn ≡ L * tail Tn)%fps).
    { rewrite delay_mul. intros [|i]; reflexivity. }
    transitivity ((one-Tn)*Zn + Tn*Zn)%fps; [ring|].
    rewrite normed_inv. rewrite D at 1. ring. }
  rewrite delay_mul in E.
  intros i. induction i using lt_wf_ind. rewrite (E i).
  destruct i as [|i].
  - change (0<=1+0). lra.
  - change (0<=0+mul (tail Tn) Zn i).
    apply qplus; [lra|]. apply pos_limited.
    + apply pos_tail. intro j. exact (proj1 (tap_bounds j)).
    + intros j K. apply H0. lia.
Qed.

Lemma coeff_bound p q i :
  pos p -> (forall j, q j <= 2#5) ->
  mul p q i <= (2#5)*norm 1 (S i) p.
Proof.
  intros P Q0. revert p P. induction i as [|i IH]; intros p P.
  - cbn [mul norm]. rewrite Qabs_pos by apply P.
    pose proof (mul_le_l _ _ _ (P O) (Q0 O)). lra.
  - cbn [mul]. change (p O*q (S i)+mul (tail p) q i <=
      (2#5)*(Qabs (p O)+1*norm 1 (S i) (tail p))).
    rewrite Qabs_pos by apply P.
    pose proof (mul_le_l _ _ _ (P O) (Q0 (S i))).
    pose proof (IH _ (pos_tail _ P)). lra.
Qed.

Definition core := mul (theta Tn) Zn.

Lemma core_item j : 0 <= core j <= 1.
Proof.
  unfold core. split.
  - apply mul_pos; [intro i; apply (proj1 (proj2 (tap_bounds i)))|apply Zn_nonneg].
  - rewrite (comm _ _ j).
    pose proof (coeff_bound Zn (theta Tn) j Zn_nonneg
      (fun i => proj1 (proj2 (proj2 (tap_bounds i))))) as A.
    pose proof (HOmega27.Zn_bound (S j)). lra.
Qed.

Lemma norm_order p q n :
  (forall i, 0 <= p i <= q i) -> norm 1 n p <= norm 1 n q.
Proof.
  revert p q. induction n as [|n IH]; intros p q E; [apply Qle_refl|].
  cbn [norm]. apply Qplus_le_compat.
  - specialize (E O). rewrite !Qabs_pos by lra. lra.
  - apply mul_le_l; [lra|apply IH]. intro i. apply (E (S i)).
Qed.

Lemma core_sum n : norm 1 n core <= 6.
Proof.
  assert (A : norm 1 n (theta Tn) <= 14*(3#10)).
  { eapply Qle_trans with (y:=norm 1 n (scale 14 Tn)).
    - apply norm_order. intro i. unfold scale.
      destruct (tap_bounds i) as [_ [P [_ B]]]. split; assumption.
    - rewrite norm_scale. change (Qabs 14) with 14.
      apply mul_le_l; [lra|apply HOmega27.Tn_bound]. }
  unfold core.
  eapply Qle_trans; [exact (H27.product _ _ _ _ _ A (HOmega27.Zn_bound n))|lra].
Qed.
Lemma geom_one j : geom 1 j == 1.
Proof. induction j; [reflexivity|]. cbn [geom]. rewrite IHj. ring. Qed.

Lemma geom_range x j : 0 <= x <= 1 -> 0 <= geom x j <= 1.
Proof.
  intro X. induction j as [|i IH]; [cbn [geom]; lra|].
  cbn [geom]. split; [apply Qmult_le_0_compat; lra|].
  eapply Qle_trans; [apply mul_le_l; [apply X|exact (proj2 IH)]|lra].
Qed.

Lemma w_expression j :
  Cases27.W j == geom (150#151) j * (core j + 1 - geom (47#50) j).
Proof.
  assert (D : (constant (47#50)*L*geom (47#50) ≡ geom (47#50)-one)%fps).
  { transitivity (geom (47#50)-(one-constant (47#50)*L)*geom (47#50))%fps.
    - ring.
    - rewrite gen. reflexivity. }
  assert (E : (L*geom 1 ≡ geom 1-one)%fps).
  { rewrite delay_mul. intros [|i]; unfold sub,add,opp; cbn [delay geom].
    - change (0==1+ -1). ring.
    - change (geom 1 i == 1*geom 1 i + -0). ring. }
  unfold Cases27.W,dilate,Pulse27.w.
  unfold sub,add,opp. rewrite (D j),(E j).
  unfold core,sub,add,opp. rewrite geom_one. ring.
Qed.

Lemma envelope j : 0 <= Cases27.W j <= core j + geom (150#151) j.
Proof.
  rewrite w_expression.
  pose proof (core_item j) as C.
  pose proof (geom_range (150#151) j ltac:(lra)) as A.
  pose proof (geom_range (47#50) j ltac:(lra)) as B.
  split; [apply Qmult_le_0_compat; lra|].
  pose proof (mul_le_l _ _ _ (proj1 A) (proj1 B)).
  pose proof (Qmult_le_compat_r _ _ _ (proj2 A) (proj1 C)). lra.
Qed.

Lemma geom_mass n : norm 1 n (geom (150#151)) <= 151.
Proof.
  induction n as [|n IH]; [cbn [norm]; lra|].
  cbn [norm]. change (tail (geom (150#151))) with (scale (150#151) (geom (150#151))).
  rewrite norm_scale. change (Qabs (150#151)) with (150#151).
  change (Qabs (geom (150#151) O)) with 1. lra.
Qed.

Theorem w_item : forall j, 0 <= Cases27.W j <= 2.
Proof.
  intro j. pose proof (envelope j). pose proof (core_item j).
  pose proof (geom_range (150#151) j ltac:(lra)). split; lra.
Qed.

Theorem w_sum : forall n, HNorm27.norm 1 n Cases27.W <= 200.
Proof.
  intro n. eapply Qle_trans with (y:=norm 1 n (add core (geom (150#151)))).
  - apply norm_order. exact envelope.
  - eapply Qle_trans; [apply norm_add; lra|].
    pose proof (core_sum n). pose proof (geom_mass n). lra.
Qed.
End WBound27.

Module WNear27.
(* Generate the rounded logarithmic coefficients, then bound the error
   of their finite recurrence by multiplication with the inverse series. *)
Import QArith ZArith Lqa Qabs Lia List.
Import Series27 Wave27 Wave2_27 D27 Pulse27 HNorm27 HPeak27 IntPoly27 WBound27 ListNotations.
Local Open Scope Z_scope.
Definition M := 100000000000000000000.
Fixpoint dot (l x:vec) :=
  match l,x with a::l',b::x' => a*b+dot l' x' | _,_ => 0 end.
Fixpoint coeffs (j:nat) : vec :=
  match j with
  | O=>[]
  | S i=>let t:=coeffs i in
     ((Z.of_nat i*nth i taps 0*M+dot (tl taps) t+5000)/10000)::t
  end.
Definition zs := Eval vm_compute in rev (coeffs 200).
Definition error := subtr (plus (amps M (zd O taps)) (prod taps zs)) (amps 10000 zs).
Local Open Scope Q_scope.
Local Notation c := constant.
Definition aprox := read (1#100000000000000000000) zs.

Lemma Tn_eq : Tn ≡ read (1#10000) taps.
Proof.
  intro j. rewrite (HOmega27.Tn_poly j). unfold read,scale,raw,poly,vecq.
  induction taps as [|x t IH] in j|-*; destruct j; [reflexivity|reflexivity| |apply IH].
  change (x#10000 == (1#10000)*inject_Z x). destruct x;reflexivity.
Qed.

Local Open Scope fps_scope.
Lemma error_eq :
  core-aprox ≡ read (1#1000000000000000000000000) error * Zn.
Proof.
  transitivity ((theta Tn-(one-Tn)*aprox)*Zn).
  - unfold core. transitivity (theta Tn*Zn - aprox*((one-Tn)*Zn)).
    + rewrite normed_inv. ring.
    + ring.
  - apply mul_respects; [|reflexivity].
    unfold error,aprox. rewrite Tn_eq.
    unfold read. rewrite <- !const_mul,raw_diff,raw_plus,raw_prod,!raw_scale,<- !const_mul,raw_theta.
    rewrite th_product,(theta_d (c _)),d_c. unfold M,inject_Z. ring.
Qed.
Local Close Scope fps_scope.
Lemma near_core j : (j<200)%nat -> Qabs (core j-aprox j) <= 1#10000000000000.
Proof.
  intro J.
  assert (A:norm 1 200 (read (1#1000000000000000000000000) error)<=1#1000000000000000)
    by (unfold read;rewrite norm_scale;vm_compute;discriminate).
  change (Qabs (sub core aprox j)<=1#10000000000000).
  rewrite (error_eq j).
  eapply Qle_trans; [apply norm_single|].
  eapply Qle_trans; [apply H27.product;[|apply HOmega27.Zn_bound]|].
  - eapply Qle_trans; [|exact A]. clear -J.
    unfold lt in J. induction J;[apply Qle_refl|]. eapply Qle_trans;[apply IHJ|apply norm_mono;lra].
  - lra.
Qed.

Local Open Scope Z_scope.
Fixpoint rounded (l:vec) (y z:Z) : vec :=
  match l with
  | [] => []
  | x::t => ((y*(x+M-z)+50000000*M)/(100000000*M))::
              rounded t ((150*y)/151) ((47*z)/50)
  end.
Definition ws := Eval vm_compute in rounded zs M M.
Local Open Scope Q_scope.
Definition estimated j := geom (150#151) j * (aprox j+1-geom (47#50) j).
Lemma tested :
  forallb (fun j=>Qle_bool
    (Qabs (inject_Z (nth j ws 0%Z) - 1000000000000*estimated j)) (3#4))
    (seq O 200)=true.
Proof. vm_compute. reflexivity. Qed.

Theorem w_close : close ws Cases27.W.
Proof.
  intros j J. pose proof tested as T. rewrite forallb_forall in T.
  specialize (T j ltac:(apply in_seq;lia)). apply Qle_bool_iff in T.
  apply Qabs_Qle_condition in T.
  pose proof (near_core j J) as G. apply Qabs_Qle_condition in G.
  pose proof (geom_range (150#151) j ltac:(lra)) as K.
  assert (E:-(1#10000000000000) <= geom (150#151) j * (core j-aprox j) <= 1#10000000000000)
    by nra.
  unfold near. rewrite w_expression. apply Qabs_Qle_condition.
  unfold estimated in T. lra.
Qed.
End WNear27.

(* Dual certificates for all orders at least ten million. *)

Module HRational27.
(* First-order comparison with a coefficientwise positive denominator. *)
Import QArith ZArith Qabs Lqa Lia List.
Import Series27 Cone27 D27 HNorm27 HPeak27.
Local Open Scope Q_scope.

Definition sg (late:bool):Q := if late then 1 else -1.
Definition answer (late:bool) (h lam c:Q) (v w S0:ser) :=
  exists A:ser, pos A /\ forall j,
    0<=sg late*((lam+h*(c-qn j))*A j - mul v A j - h*mul w A j - S0 j).

End HRational27.

Module HBalance27.
Import QArith ZArith Qabs Lqa Lia List.
Import Series27 Cone27 D27 HNorm27 HPeak27 HRational27.
Local Open Scope Q_scope.

Definition together (p q:ser) : ser := fun i=>p i*q i.
Definition down h (m:ser) (A:ser):ser := fun i=>A i/(1+h*m i).
Definition balance lam c v w m B j :=
  (c-qn j-lam*m j)*B j + mul v (together m B) j - mul w B j.

Definition flat c v w (S0 m A B:ser) h j :=
  (c-qn j)*A j-m j*S0 j + mul v (together m B) j
    -m j*mul v B j - (1+h*m j)*mul w B j.

Definition entry (late:bool) lam c v w h (m A:ser) j :=
   (1#1000)<=sg late*(1+h*m j)*balance lam c v w m (down h m A) j.

Definition plateau (late:bool) (m:ser) :=
  pos m /\ (forall i, (i<100)%nat -> m i <= if late then 2000000 else 100000) /\
  (forall i, (100<=i)%nat -> m i == if late then 1000*(qn i+1800) else 0).

Lemma down_at h m A : 0<=h -> pos m ->
  forall j, (1+h*m j)*down h m A j == A j.
Proof.
  intros H0 P j. unfold down. specialize (P j).
  field. nra.
Qed.

Lemma down_bound h m A : 0<=h -> pos m -> pos A ->
  forall j, 0<=down h m A j<=A j.
Proof.
  intros H0 P X j. pose proof (down_at h m A H0 P j).
  specialize (X j). specialize (P j).
  assert (1<=1+h*m j) by nra. remember (1+h*m j) as b in *.
  assert (0<=down h m A j) by nra. nra.
Qed.

Lemma split_at h m A : 0<=h -> pos m ->
   A ≡ add (down h m A) (scale h (together m (down h m A))).
Proof.
  intros H0 P j. unfold add,scale,together. rewrite <- (down_at h m A H0 P j) at 1. ring.
Qed.

Lemma split_mul h m A v j : 0<=h -> pos m ->
   mul v A j == mul v (down h m A) j + h*mul v (together m (down h m A)) j.
Proof.
  intros H0 P. rewrite (comm v A j),
    (mul_respects _ _ (split_at h m A H0 P) _ _ (reflexivity v) j),
    (dist_r _ _ _ j). unfold add. rewrite (scaled j). unfold scale.
  rewrite (comm v _ j), (comm v (together _ _) j). reflexivity.
Qed.

Definition defect lam v (S0 A:ser) j := lam*A j-mul v A j-S0 j.
Definition gap h lam c v w (S0 B:ser) j :=
  (lam+h*(c-qn j))*B j - mul v B j - h*mul w B j - S0 j.

Lemma dual_gap h lam c v w S0 A m j : 0<=h -> pos m ->
  gap h lam c v w S0 (down h m A) j ==
    defect lam v S0 A j + h*balance lam c v w m (down h m A) j.
Proof.
  intros H0 P. unfold gap, defect, balance.
  rewrite (split_mul h m A v j H0 P), <- (down_at h m A H0 P j) at 1. ring.
Qed.

Lemma flat_gap h lam c v w S0 A m j : 0<=h -> pos m ->
  (1+h*m j)*gap h lam c v w S0 (down h m A) j ==
    defect lam v S0 A j + h*flat c v w S0 m A (down h m A) h j.
Proof.
  intros H0 P. unfold gap, defect, flat.
  rewrite (split_mul h m A v j H0 P). rewrite <- (down_at h m A H0 P j) at 1 2. ring.
Qed.

Lemma gap_small late h lam c v w S0 A m j xs :
  0<h<=1#10000000 -> pos m -> m j<=2000000 ->
  shape h lam v S0 A xs -> entry late lam c v w h m A j ->
  0<=sg late*gap h lam c v w S0 (down h m A) j.
Proof.
  intros H0 P M X K. unfold entry in K.
  rewrite dual_gap by (try lra;assumption).
  assert (R: 0<=1+h*m j<=2) by (specialize (P j); nra).
  assert (U: (1#2000)<=sg late*balance lam c v w m (down h m A) j).
  { destruct late; cbn [sg] in *; nra. }
  assert (D: Qabs (defect lam v S0 A j) <= (1#10000)*h) by exact (residual _ _ _ _ _ _ X j).
  apply Qabs_Qle_condition in D. clear K R. destruct late; cbn [sg] in *; nra.
Qed.
End HBalance27.

Module HResidual27.
Import QArith ZArith Qabs Lqa Lia List.
Import Series27 Cone27 D27 Wave27 HNorm27 HPeak27 HRational27 HBalance27.
Local Open Scope Q_scope.

Lemma norm_last p n : norm 1 (S n) p == norm 1 n p + Qabs (p n).
Proof.
  induction n in p|-*; [cbn [norm];ring|].
  change (Qabs (p O)+1*norm 1 (S n) (tail p) ==
    Qabs (p O)+1*norm 1 n (tail p)+Qabs (p (S n))).
  rewrite IHn. unfold tail. ring.
Qed.

Lemma norm_trunc p n : norm 1 (Nat.min 100 (S n)) p ==
  norm 1 (Nat.min 100 n) p + (if Nat.ltb n 100 then Qabs (p n) else 0).
Proof.
  destruct (Nat.ltb_spec n 100).
  - rewrite !Nat.min_r by lia. apply norm_last.
  - rewrite !Nat.min_l by lia. ring.
Qed.

Lemma product_comparison n p q F A u t :
  (forall k l, (k+l=n)%nat ->
   p k*q l <= u*Qabs (F k) + t*(if Nat.ltb l 100 then Qabs (A l) else 0)) ->
  mul p q n <= u*norm 1 (S n) F + t*norm 1 (Nat.min 100 (S n)) A.
Proof.
  induction n in p,F|-*; intro B.
  - specialize (B O O eq_refl). cbn [mul norm Nat.min Nat.ltb Nat.leb] in *; lra.
  - rewrite norm_trunc. specialize (IHn (tail p) (tail F)).
    assert (K:mul (tail p) q n <=
      u*norm 1 (S n) (tail F)+t*norm 1 (Nat.min 100 (S n)) A).
    { apply IHn. intros k l T. unfold tail. apply B. lia. }
    specialize (B O (S n) eq_refl). cbn [mul].
    change (p O*q (S n)+mul (tail p) q n <=
      u*(Qabs (F O)+1*norm 1 (S n) (tail F))+
      t*(norm 1 (Nat.min 100 (S n)) A+
        (if Nat.ltb (S n) 100 then Qabs (A (S n)) else 0))).
    lra.
Qed.

Lemma norm_term p n r : 0<=r -> geom r n*Qabs (p n) <= norm r (S n) p.
Proof.
  intro R. induction n in p|-*.
  - cbn [norm geom]. lra.
  - specialize (IHn (tail p)). pose proof (mul_le_l _ _ _ R IHn) as K.
    pose proof (Qabs_nonneg (p O)).
    change ((r*geom r n)*Qabs (tail p n)<=Qabs (p O)+r*norm r (S n) (tail p)).
    lra.
Qed.

Lemma large_geo k : (100<=k)%nat -> 80000000 <= geom (6#5) k.
Proof.
  intro K. induction K.
  - vm_compute. discriminate.
  - change (80000000<=(6#5)*geom (6#5) m). lra.
Qed.

Lemma tiny v k :
  (forall n, norm (6#5) n v<=100) -> (100<=k)%nat -> Qabs (v k) <= 1#800000.
Proof.
  intros V K. specialize (V (S k)).
  pose proof (norm_term v k (6#5) ltac:(lra)).
  pose proof (large_geo k K). pose proof (Qabs_nonneg (v k)). nra.
Qed.

Definition gapcol (t:Q) (m B:ser):ser := fun i=>(t-m i)*B i.
Lemma gapcol_at v t m B n : mul v (gapcol t m B) n ==
   t*mul v B n - mul v (together m B) n.
Proof.
  induction n in v|-*; cbn [mul]; unfold gapcol,together in *; [ring|].
  rewrite IHn. ring.
Qed.

Section Tail.
Variables (h lam:Q) (v w S0 A m B:ser) (la:Z) (vs ws xs:list Z).
Hypothesis K : kernel h lam v w la vs ws.
Hypothesis X : shape h lam v S0 A xs.
Hypothesis U : forall i, 0<=B i<=A i.
Variable j:nat.
Hypothesis J : (200<=j)%nat.
Let vk := v_big _ _ _ _ _ _ _ K.
Let v1 := v_first _ _ _ _ _ _ _ K.
Let wi := w_item _ _ _ _ _ _ _ K.
Let w1 := w_sum _ _ _ _ _ _ _ K.
Let x0 := early_A _ _ _ _ _ _ X.
Let xi := tail_A _ _ _ _ _ _ X.

Lemma w_bound : 0<=mul w B j<=720.
Proof.
  split.
  - apply mul_pos. intro k;apply wi. intro k;apply U.
  - assert (L:mul w B j <= (11#10)*norm 1 (S j) w + 2*norm 1 (Nat.min 100 (S j)) A).
    { apply product_comparison. intros k l N.
      pose proof (wi k) as V. pose proof (U l) as D. rewrite Qabs_pos by lra.
      destruct (Nat.ltb_spec l 100) as [H0|H0].
      - rewrite Qabs_pos by lra. nra.
      - pose proof (xi l H0). nra. }
    rewrite Nat.min_l in L by lia. pose proof (w1 (S j)). lra.
Qed.

Lemma v_early : plateau false m -> mul v (together m B) j <= 32.
Proof.
  intros [P [M T]].
  assert (L:mul v (together m B) j <= 0*norm 1 (S j) v + (1#8)*norm 1 (Nat.min 100 (S j)) A).
  { apply product_comparison. intros k l N. unfold together.
    destruct (Nat.ltb_spec l 100) as [H0|H0].
    - pose proof (tiny _ k vk ltac:(lia)) as Q. apply Qabs_Qle_condition in Q.
      specialize (M l H0). specialize (P l). pose proof (U l).
      rewrite (Qabs_pos (A l)) by lra.
      assert (v k*m l<=1#8) by nra. nra.
    - rewrite (T l H0). lra. }
  rewrite Nat.min_l in L by lia. lra.
Qed.

Lemma v_late : plateau true m ->
   mul v (gapcol (m j) m B) j <= 1430+(1#3200)*m j.
Proof.
  intros [P [M T]].
  assert (L:mul v (gapcol (m j) m B) j <=
    1100*norm 1 (S j) (theta v) + ((1#800000)*m j)*norm 1 (Nat.min 100 (S j)) A).
  { apply product_comparison. intros k l N. unfold gapcol.
    pose proof (Qabs_nonneg (theta v k)) as Y.
    pose proof (U l) as B0.
    destruct (Nat.ltb_spec l 100) as [H0|H0].
    - pose proof (tiny _ k vk ltac:(lia)) as Q. apply Qabs_Qle_condition in Q.
      specialize (M l H0). specialize (P l). rewrite (Qabs_pos (A l)) by lra.
      assert (200<=qn j).
      { change (qn 200<=qn j). unfold qn. rewrite <- Zle_Qle. lia. }
      pose proof (T j ltac:(lia)). cbn beta iota in *.
      assert (v k*(m j-m l)<=(1#800000)*m j) by nra.
      assert (v k*(m j-m l)*B l<=(1#800000)*m j*B l) by nra. nra.
    - assert (E:m j-m l==1000*qn k).
      { rewrite (T j ltac:(lia)), (T l H0), <-N, qnadd. ring. }
      rewrite E. pose proof (xi l H0).
      pose proof (Qle_Qabs (theta v k)). unfold theta in *. nra. }
  rewrite Nat.min_l in L by lia.
  pose proof (v1 (S j)). specialize (P j). nra.
Qed.
End Tail.

Lemma flat_tail late h lam c v w S0 A m B la vs ws xs j :
  kernel h lam v w la vs ws -> shape h lam v S0 A xs -> 0<=c<=10 ->
  plateau late m -> (forall i, 0<=B i<=A i) -> (200<=j)%nat ->
  (1#1000)<=sg late*flat c v w S0 m A B h j.
Proof.
  intros K X C0 P U J.
  pose proof (w_bound h lam v w S0 A B la vs ws xs K X U j J) as W.
  pose proof (tail_A _ _ _ _ _ _ X j ltac:(lia)) as AT.
  assert (Q:200<=qn j).
  { change (qn 200<=qn j). unfold qn. rewrite <- Zle_Qle. lia. }
  destruct late; unfold flat,sg.
  - pose proof (v_late h lam v w S0 A m B la vs ws xs K X U j J P) as V.
    rewrite gapcol_at in V.
    pose proof (tail_S _ _ _ _ _ _ X j ltac:(lia)) as ST.
    pose proof (range_h _ _ _ _ _ _ _ K) as H0.
    pose proof (proj2 (proj2 P) j ltac:(lia)) as T. cbn beta iota in T.
    assert (1+h*m j<=1+(1#10000000)*m j) by nra.
    assert ((1+h*m j)*mul w B j <= (1+(1#10000000)*m j)*720) by nra.
    nra.
  - pose proof (v_early h lam v w S0 A m B la vs ws xs K X U j J P) as V.
    rewrite (proj2 (proj2 P) j ltac:(lia)). nra.
Qed.

Theorem range_answer late h lam c v w S0 A m la vs ws xs :
  kernel h lam v w la vs ws -> shape h lam v S0 A xs -> 0<=c<=10 ->
  plateau late m ->
  (forall j, (j<200)%nat -> entry late lam c v w h m A j) ->
  answer late h lam c v w S0.
Proof.
  intros K X C0 P E.
  pose proof (range_h _ _ _ _ _ _ _ K) as H0.
  pose proof (proj1 P) as M.
  assert (AP: pos A) by (intro j;apply (bounded_A _ _ _ _ _ _ X)).
  pose proof (down_bound h m A ltac:(lra) M AP) as U.
  exists (down h m A). split; [intro j;apply U|]. intro j.
  change (0<=sg late*gap h lam c v w S0 (down h m A) j).
  destruct (Nat.lt_ge_cases j 200) as [J|J].
  - eapply gap_small; [exact H0|exact M| |exact X|apply E;assumption].
    destruct P as [_ [N T]].
    destruct (Nat.lt_ge_cases j 100) as [L|L].
    + specialize (N j L). destruct late; lra.
    + assert (qn j<=200).
      { change (qn j<=qn 200). unfold qn. rewrite <- Zle_Qle. lia. }
      rewrite (T j L). destruct late; lra.
  - pose proof (flat_tail late h lam c v w S0 A m _ la vs ws xs j K X C0 P U J) as F.
    pose proof (flat_gap h lam c v w S0 A m j ltac:(lra) M) as R.
    assert (D: Qabs (defect lam v S0 A j) <= (1#10000)*h)
      by exact (residual _ _ _ _ _ _ X j).
    apply Qabs_Qle_condition in D.
    assert (1<=1+h*m j) by (specialize (M j);nra).
    remember (1+h*m j) as b in *.
    destruct late; unfold sg in *; nra.
Qed.
End HResidual27.

Module HArc27.
(* Integer lower bounds for the coefficients of a rational comparison.
   The multiplier m uses four decimals; other input tables use twelve. *)
Import QArith ZArith Qabs Lqa Lia List.
Import Series27 Cone27 D27 HNorm27 HPeak27 HRational27 HBalance27 HResidual27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Definition readm (m:Z) := q m*(1#10000).
Definition readx (x:Z) := q x*(1#1000000000000).
Definition value x := q x*(1#1000000000000000000000000000000000000000).

Local Open Scope Z_scope.
Definition raw (late:bool) (m v w a:Z) :=
  let x:=(v*m-w*10000)*a in if late then x else -x.
Definition arc (n m x:Z) := x*100000000000+Z.min 0 ((n-m)*x).
Local Close Scope Z_scope.

Lemma value_add x y : value (x+y) == value x+value y.
Proof. unfold value. rewrite inject_Z_plus. ring. Qed.

Lemma prod_close x y X Y :
  0<=x<=60 -> -5000000<=y<=5000000 ->
  -(1#1000000000000)<=X-x<=1#1000000000000 ->
  -(3#1000000)<=Y-y<=3#1000000 ->
  -(1#5000)<=Y*X-y*x<=1#5000.
Proof.
  intros. assert (-1<=X<=61) by lra.
  assert (-(1#200000)<=y*(X-x)<=1#200000) by nra.
  assert (-(183#1000000)<=(Y-y)*X<=183#1000000) by nra. lra.
Qed.

Lemma inject_Z_minus x y : q (x-y)==q x-q y.
Proof. unfold Z.sub. rewrite inject_Z_plus,inject_Z_opp. reflexivity. Qed.

Lemma raw_close late m V W A v w a :
  near V v -> near W w -> near A a ->
  0<=readm m<=2000000 -> -2<=v<=2 -> -210<=w<=210 -> 0<=a<=60 ->
  -(1#5000)<= q (raw late m V W A)*(1#10000000000000000000000000000)
                   -sg late*((v*readm m-w)*a)<=1#5000.
Proof.
  intros NV NW NA M H0 G B.
  assert (T: forall i x, near i x ->
     -(1#1000000000000)<=readx i-x<=1#1000000000000).
  { intros i x E. unfold near in E. apply Qabs_Qle_condition in E. unfold readx. lra. }
  pose proof (T _ _ NV) as NV0. pose proof (T _ _ NW) as NW0. pose proof (T _ _ NA) as NA0.
  assert (Y: -(3#1000000)<= (readx V*readm m-readx W)-(v*readm m-w)<=3#1000000).
  { assert (-(2#1000000)<=(readx V-v)*readm m<=2#1000000) by nra. lra. }
  pose proof (prod_close _ (v*readm m-w) _ _ B ltac:(nra) NA0 Y) as L0.
  unfold readx,readm in *. clear -L0. destruct late; unfold raw,sg.
  - rewrite !inject_Z_mult,inject_Z_minus,!inject_Z_mult. change (q 10000) with 10000. lra.
  - rewrite inject_Z_opp,!inject_Z_mult,inject_Z_minus,!inject_Z_mult.
    change (q 10000) with 10000. lra.
Qed.

Lemma least y : q (Z.min 0 y) <= 0 /\ q (Z.min 0 y) <= q y.
Proof.
  change (q (Z.min 0 y)<=q 0 /\ q (Z.min 0 y)<=q y). rewrite <-!Zle_Qle. lia.
Qed.

Lemma factor_bound h n m :
  0<h<=1#10000000 -> 0<=readm n<=2000000 -> 0<=readm m<=2000000 ->
  0<=(1+h*readm n)/(1+h*readm m)<=6#5.
Proof.
  intros H0 N M.
  assert (1<=1+h*readm m<=6#5) by nra.
  assert (1<=1+h*readm n<=6#5) by nra.
  assert (T:(1+h*readm m)*((1+h*readm n)/(1+h*readm m))==1+h*readm n)
    by (field; lra).
  remember (1+h*readm m) as b in *. nra.
Qed.

Lemma arc_le {h n m x} :
  0<h<=1#10000000 -> 0<=readm m<=2000000 ->
  value (arc n m x) <= ((1+h*readm n)/(1+h*readm m))*
     (q x*(1#10000000000000000000000000000)).
Proof.
  intros H0 M.
  pose proof (least ((n-m)*x)) as [A B]. rewrite inject_Z_mult,inject_Z_minus in B.
  assert (F:(1+h*readm m)*((1+h*readm n)/(1+h*readm m))==1+h*readm n)
    by (field; nra).
  assert (G:1<=1+h*readm m) by nra.
  assert (T: q (Z.min 0 ((n-m)*x)) <= h*10000000*((q n-q m)*q x)).
  { remember ((q n-q m)*q x) as z in *. nra. }
  assert (U:(1+h*readm m)*q (Z.min 0 ((n-m)*x)) <= q (Z.min 0 ((n-m)*x))) by nra.
  set (r:=(1+h*readm n)/(1+h*readm m)) in *.
  assert (D:(1+h*readm m)*(r-1)*q x==h*(readm n-readm m)*q x).
  { assert (E:(1+h*readm m)*(r-1)==h*(readm n-readm m)) by lra. rewrite E. ring. }
  unfold arc,value. rewrite inject_Z_plus,inject_Z_mult.
  change (q 100000000000) with 100000000000.
  unfold readm in D,U,T,G|-*. remember (1+h*(q m*(1#10000))) as y in *.
  assert (J:y*(q (Z.min 0 ((n-m)*x))-100000000000*(r-1)*q x)<=0) by lra.
  nra.
Qed.

Lemma arc_ok late h n m V W A v w a :
  0<h<=1#10000000 -> 0<=readm n<=2000000 -> 0<=readm m<=2000000 ->
  near V v -> near W w -> near A a ->
  -2<=v<=2 -> -210<=w<=210 -> 0<=a<=60 ->
  value (arc n m (raw late m V W A)) <=
    sg late*(1+h*readm n)*(v*(readm m*(a/(1+h*readm m))) - w*(a/(1+h*readm m))) + (3#10000).
Proof.
  intros H0 N M NV NW NA V0 W0 A0.
  eapply Qle_trans; [apply (arc_le H0 M)|].
  pose proof (raw_close late _ _ _ _ _ _ _ NV NW NA M V0 W0 A0) as R.
  pose proof (factor_bound h n m H0 N M) as F.
  assert (E:sg late*(1+h*readm n)*(v*(readm m*(a/(1+h*readm m))) - w*(a/(1+h*readm m))) ==
    (1+h*readm n)/(1+h*readm m)*(sg late*((v*readm m-w)*a))) by (unfold Qdiv;ring).
  rewrite E.
  remember ((1+h*readm n)/(1+h*readm m)) as t in *.
  clear - F R. nra.
Qed.
End HArc27.

Module HCheck27.
Import QArith ZArith Qabs Lqa Lia List.
Import Series27 Cone27 D27 HNorm27 HPeak27 HRational27 HBalance27 HResidual27 HArc27.
Local Open Scope Z_scope.
Definition item (xs:list Z) j := nth j xs 0.
Definition tab (late:bool) (ms:list Z) j :=
  if Nat.ltb j 100 then item ms j else if late then (Z.of_nat j+1800)*10000000 else 0.
Definition limit (late:bool) (ms:list Z) j :=
  (Z.leb 0 (item ms j) && Z.leb (item ms j) (if late then 20000000000 else 1000000000))%bool.
Fixpoint check (n:nat) (f:nat->bool) :=
  match n with O=>true | S i=>(f i && check i f)%bool end.
Definition box late m vs ws xs ms k j :=
  let n:=tab late ms j in arc m n (raw late n (item vs k) (item ws k) (item xs j)).
Fixpoint trace late m vs ws xs ms k j :=
  let u:=box late m vs ws xs ms k j in
  match j with O=>u | S i=>u + trace late m vs ws xs ms (S k) i end.
Definition diag late cent la xs ms j :=
  let n:=tab late ms j in arc n n
    (raw late n (-la) ((100*Z.of_nat j-cent)*10000000000) (item xs j)).
Definition row late cent la vs ws xs ms j :=
  Z.leb 80000000000000000000000000000000000000
    (diag late cent la xs ms j + trace late (tab late ms j) vs ws xs ms O j).
Definition cert (late:bool) (cent la:Z) (vs ws xs ms:list Z) :=
  (check 100 (limit late ms) && check 200 (row late cent la vs ws xs ms))%bool.
Local Close Scope Z_scope.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Definition line late ms : ser := fun i=>readm (tab late ms i).

Lemma check_ok n f : check n f=true -> forall i, (i<n)%nat -> f i=true.
Proof.
  induction n; intros H0 i K; [lia|].
  cbn [check] in H0. apply Bool.andb_true_iff in H0 as [A B].
  destruct (Nat.eq_dec n i); [subst;assumption|]. apply IHn; [exact B|lia].
Qed.

Lemma line_tail late ms j : (100<=j)%nat ->
  line late ms j == if late then 1000*(qn j+1800) else 0.
Proof.
  intro J. unfold line,tab. destruct (Nat.ltb_spec j 100); [lia|].
  unfold readm. destruct late; [|reflexivity]. rewrite inject_Z_mult,inject_Z_plus.
  unfold qn. change (q 1800) with 1800. change (q 10000000) with 10000000. ring.
Qed.

Lemma limit_bound late ms j : check 100 (limit late ms)=true -> (j<100)%nat ->
  0<=line late ms j<= if late then 2000000 else 100000.
Proof.
  intros K J. pose proof (check_ok _ _ K j J) as U. unfold limit in U.
  apply Bool.andb_true_iff in U as [X Y]. apply Z.leb_le in X,Y.
  rewrite Zle_Qle in X,Y. unfold line,tab,readm.
  destruct (Nat.ltb_spec j 100); [|lia]. change (q 0) with 0 in X.
  destruct late; [change (q 20000000000) with 20000000000 in Y|
    change (q 1000000000) with 1000000000 in Y]; lra.
Qed.
Lemma line_ready {late ms} : check 100 (limit late ms)=true -> plateau late (line late ms).
Proof.
  intro K. repeat split.
  - intro j. destruct (Nat.lt_ge_cases j 100) as [J|J].
    + apply (limit_bound late ms j K J).
    + rewrite line_tail by assumption. pose proof (qn_nneg j). destruct late; lra.
  - intros j J. apply (limit_bound late ms j K J).
  - apply line_tail.
Qed.

Lemma tab_bound {late ms} j : check 100 (limit late ms)=true -> (j<200)%nat ->
   0<=readm (tab late ms j)<=2000000.
Proof.
  intros K J. change (0<=line late ms j<=2000000).
  destruct (Nat.lt_ge_cases j 100) as [I|I].
  - pose proof (limit_bound late ms j K I). destruct late; lra.
  - rewrite line_tail by assumption. pose proof (qn_nneg j).
    assert (qn j<=200) by (change (qn j<=qn 200); unfold qn; rewrite <- Zle_Qle;lia).
    destruct late;lra.
Qed.

Lemma vshort {h lam v w la vs ws} k : kernel h lam v w la vs ws -> -2<=v k<=2.
Proof.
  intro K. destruct k as [|k].
  - rewrite (v_null _ _ _ _ _ _ _ K);lra.
  - pose proof (v_first _ _ _ _ _ _ _ K (S (S k))) as R.
    pose proof (norm_single (S k) (theta v)) as T.
    pose proof (Qle_trans _ _ _ T R) as X. clear T R. rename X into T.
    unfold theta in T. apply Qabs_Qle_condition in T.
    rewrite qnS in T. pose proof (qn_nneg k). nra.
Qed.

Definition shift (p:ser) k : ser := fun i=>p (k+i)%nat.
Lemma sh_tail p k : shift p (S k) ≡ tail (shift p k).
Proof.
  intro i. unfold shift,tail. replace (S k+i)%nat with (k+S i)%nat by lia. reflexivity.
Qed.

Section Verify.
Variables (late:bool) (cent la:Z) (vs ws xs ms:list Z).
Variables (h lam c:Q) (v w S0 A:ser).
Hypothesis K : kernel h lam v w la vs ws.
Hypothesis X : shape h lam v S0 A xs.
Hypothesis N : check 100 (limit late ms)=true.
Hypothesis C0 : 0<=c<=10.
Hypothesis C1 : c==q cent*(1#100).
Let m := line late ms.
Let B := down h m A.
Let er := (3#10000).
Let h0 := range_h _ _ _ _ _ _ _ K.

Lemma one_box k j n : (k+j<200)%nat -> (n<200)%nat ->
  value (box late (tab late ms n) vs ws xs ms k j) <=
    sg late*(1+h*m n)*(v k*(m j*B j)-w k*B j)+er.
Proof.
  intros J I. unfold box,B,down,m,line.
  apply (arc_ok _ _ _ _ _ _ _ _ _ _ h0 (tab_bound _ N I) (tab_bound j N ltac:(lia))).
  - apply (near_v _ _ _ _ _ _ _ K); lia.
  - apply (near_w _ _ _ _ _ _ _ K); lia.
  - apply (near_A _ _ _ _ _ _ X); lia.
  - exact (vshort k K).
  - pose proof (w_item _ _ _ _ _ _ _ K k);lra.
  - apply (bounded_A _ _ _ _ _ _ X).
Qed.

Lemma trace_ok k j n : (k+j<200)%nat -> (n<200)%nat ->
  value (trace late (tab late ms n) vs ws xs ms k j) <=
    sg late*(1+h*m n)*(mul (shift v k) (together m B) j - mul (shift w k) B j)
      +qn (S j)*er.
Proof.
  induction j as [|j IH] in k|-*; intros J I; pose proof (one_box k _ n J I) as L0.
  - cbn [trace mul]. unfold shift,together. rewrite !Nat.add_0_r.
    rewrite qnS,qn0. lra.
  - specialize (IH (S k) ltac:(lia) I).
    rewrite (mul_respects _ _ (sh_tail v k) _ _ (reflexivity _) j),
      (mul_respects _ _ (sh_tail w k) _ _ (reflexivity _) j) in IH.
    cbn [trace mul]. rewrite value_add, (qnS (S j)).
    change (shift v k O) with (v (k+0)%nat).
    change (shift w k O) with (w (k+0)%nat).
    rewrite !Nat.add_0_r. unfold together in *. lra.
Qed.

Lemma diag_ok j : (j<200)%nat ->
  value (diag late cent la xs ms j) <=
    sg late*(1+h*m j)*((c-qn j-lam*m j)*B j)+er.
Proof.
  intro J. assert (N0:near (-la) (-lam)).
  { pose proof (near_lam _ _ _ _ _ _ _ K) as Q. unfold near in *.
    rewrite inject_Z_opp. apply Qabs_Qle_condition in Q. apply Qabs_Qle_condition. lra. }
  assert (N1:near ((100*Z.of_nat j-cent)*10000000000) (qn j-c)).
  { unfold near,qn. rewrite inject_Z_mult,inject_Z_minus,inject_Z_mult.
    change (q 100) with 100. change (q 10000000000) with 10000000000.
    apply Qabs_Qle_condition. lra. }
  pose proof (range_lam _ _ _ _ _ _ _ K).
  pose proof (qn_nneg j).
  assert (qn j<=200) by (change (qn j<=qn 200); unfold qn; rewrite <- Zle_Qle;lia).
  pose proof (tab_bound _ N J) as I.
  pose proof (arc_ok late _ _ _ _ _ _ _ _ _ h0 I I N0 N1
    (near_A _ _ _ _ _ _ X j J) ltac:(lra) ltac:(lra) (bounded_A _ _ _ _ _ _ X j)) as F.
  unfold diag,B,down,m,line,er,item. lra.
Qed.

Lemma row_ok j : (j<200)%nat -> row late cent la vs ws xs ms j=true ->
  entry late lam c v w h m A j.
Proof.
  intros J T. unfold row in T. apply Z.leb_le in T.
  assert (Z0: (8#100) <=value (diag late cent la xs ms j+
     trace late (tab late ms j) vs ws xs ms O j)).
  { rewrite Zle_Qle in T.
    change (q 80000000000000000000000000000000000000)
      with 80000000000000000000000000000000000000 in T.
    unfold value. lra. }
  rewrite value_add in Z0.
  pose proof (trace_ok O j j J J) as Y. pose proof (diag_ok j J) as G.
  change (shift v O) with v in Y. change (shift w O) with w in Y.
  assert (qn (S j)<=200) by (change (qn (S j)<=qn 200); unfold qn; rewrite <- Zle_Qle;lia).
  unfold entry,balance. fold B. unfold er in *. lra.
Qed.
End Verify.

Theorem sound late cent la vs ws xs ms h lam c v w S0 A :
  kernel h lam v w la vs ws ->
  shape h lam v S0 A xs ->
  cert late cent la vs ws xs ms=true ->
  0<=c<=10 -> c==q cent*(1#100) ->
  answer late h lam c v w S0.
Proof.
  intros K X T C0 C1. unfold cert in T. apply Bool.andb_true_iff in T as [N R].
  eapply range_answer; [exact K|exact X|exact C0|exact (line_ready N)|].
  intros j J. eapply row_ok; [exact K|exact X|exact N|exact C0|exact C1|exact J|].
  apply (check_ok _ _ R j J).
Qed.
End HCheck27.

Module HPack27.
Import QArith ZArith Qabs Lqa Lia List.
Import Series27 Wave27 D27 HNorm27 Lift27 IntPoly27 ListNotations.
Local Open Scope Q_scope.
Local Notation q := inject_Z.

Record frac := mk {den:positive; nums:vec}.
Definition enc z b := mk b [z].
Definition cel (b:Z) := mk 1 [0;b]%Z.
Definition amt x := read (1#den x) (nums x).
Definition times x y := mk (den x*den y) (prod (nums x) (nums y)).
Definition plusf x y := mk (den x*den y)
  (plus (amps (Zpos (den y)) (nums x)) (amps (Zpos (den x)) (nums y))).
Definition minusf x y := mk (den x*den y)
  (subtr (amps (Zpos (den y)) (nums x)) (amps (Zpos (den x)) (nums y))).

Lemma ctimes x y : constant (x*y) ≡ mul (constant x) (constant y).
Proof. rewrite const_mul. intros [|i];[reflexivity|]. change (0==x*0);ring. Qed.
Lemma prod_eq x y : amt (times x y) ≡ mul (amt x) (amt y).
Proof.
  unfold amt,times,read; cbn [den nums]. rewrite <- !const_mul,raw_prod.
  change (1#(den x*den y)) with ((1#den x)*(1#den y)).
  rewrite ctimes. ring.
Qed.
Lemma divide_eq (x y:positive) : (1#(x*y))*q (Zpos y) == (1#x).
Proof.
  unfold Qeq; cbn. rewrite Pos.mul_1_r. now rewrite Pos.mul_comm.
Qed.
Lemma divide_eq' (x y:positive) : (1#(x*y))*q (Zpos x) == (1#y).
Proof. rewrite Pos.mul_comm. apply divide_eq. Qed.
Lemma sum_eq x y : amt (plusf x y) ≡ add (amt x) (amt y).
Proof.
  unfold amt,plusf,read; cbn [den nums]. rewrite <- !const_mul,raw_plus,!raw_scale,!const_mul.
  intro i. unfold add,scale. rewrite Qmult_plus_distr_r,!Qmult_assoc,divide_eq,divide_eq'. ring.
Qed.
Lemma diff_eq x y : amt (minusf x y) ≡ sub (amt x) (amt y).
Proof.
  unfold amt,minusf,read; cbn [den nums]. rewrite <- !const_mul,raw_diff,!raw_scale,!const_mul.
  intro i. unfold sub,add,opp,scale. rewrite Qmult_plus_distr_r.
  assert (E: forall x y:Q, x*(-y)== -(x*y)) by (intros;ring).
  rewrite E,!Qmult_assoc,divide_eq,divide_eq'. ring.
Qed.
Lemma enc_eq x y : amt (enc x y) ≡ constant (x#y).
Proof.
  unfold amt,enc,read; cbn [den nums].
  intros [|i].
  - change ((1#y)*q x == x#y). destruct x; unfold Qeq; cbn; try rewrite Pos.mul_1_r; reflexivity.
  - change ((1#y)*raw [] i==0). rewrite (raw_empty i). destruct i;cbn [zero constant]; ring.
Qed.
Lemma lag_eq : amt (cel 1) ≡ L.
Proof.
  unfold amt,cel,read; cbn [den nums]. rewrite <-const_mul,raw_delay,<-delay_mul.
  assert (E:raw [1%Z] ≡ one) by apply psingle. rewrite E. ring.
Qed.

Fixpoint cost (v:vec) : Z :=
  match v with []=>0%Z | x::t=>(Z.abs x+cost t)%Z end.
Definition narrow x n := mk (den x) (firstn n (nums x)).
Definition test (x:frac) (b:Q) :=
  Z.leb (cost (nums x)*Zpos (Qden b)) (Qnum b*Zpos (den x)).

Lemma cost_eq x : pnorm 1 (vecq x) == q (cost x).
Proof.
  induction x as [|n l IH]; [reflexivity|].
  change (Qabs (q n)+1*pnorm 1 (vecq l) == q (Z.abs n+cost l)).
  rewrite IH,inject_Z_plus. assert (E:Qabs (q n)==q (Z.abs n)) by reflexivity. rewrite E. ring.
Qed.
Lemma test_sound x b : test x b=true -> N (amt x) b.
Proof.
  intros T. unfold test in T. apply Z.leb_le in T.
  unfold N,amt. apply bound; [lra|]. rewrite cost_eq.
  unfold Qle. cbn. rewrite Pos.mul_1_r. destruct (cost (nums x)); exact T.
Qed.

Lemma prefix_amt x n i : (i<n)%nat -> amt (narrow x n) i==amt x i.
Proof.
  intros I0. destruct x as [d p]. unfold amt,narrow,read,scale; cbn [den nums].
  apply Qmult_comp; [reflexivity|].
  induction n in i,p,I0|-*; [lia|]. destruct p as [|z p]; [reflexivity|].
  destruct i; [reflexivity|]. apply (IHn p i); lia.
Qed.

Lemma force_prefix {k p p'} : (forall i, (i<k)%nat -> p i==p' i) ->
   norm 1 k p==norm 1 k p'.
Proof.
  induction k in p,p'|-*; intro E; [reflexivity|].
  cbn [norm]. rewrite (E O ltac:(lia)). rewrite (IHk (tail p) (tail p')).
  - reflexivity.
  - intros i I0. apply E; lia.
Qed.

Lemma test_short {x b n} : test (narrow x n) b=true -> norm 1 n (amt x)<=b.
Proof.
  intro U. rewrite <- (force_prefix (prefix_amt x n)).
  apply (test_sound _ _ U).
Qed.
End HPack27.

Module HDelta27.
Import QArith ZArith Qabs Lqa Lia List.
Import Series27 Wave27 D27 HNorm27 Lift27 IntPoly27 HPack27 ListNotations.
Local Open Scope Q_scope.
Local Open Scope Z_scope.
Definition denomZ := 10^27.
Definition az := Eval vm_compute in
  let u := rev (HPrefix27.terms 100) in
  mk 1000000000000000000000000000 (map (fun i =>
    Factors27.near (denomZ*nth i u 0) (4*151^Z.of_nat i)) (seq 0 101)).
Definition gz := Eval vm_compute in
  mk 1000000000000000000000000000 (map (fun i =>
    Factors27.near (denomZ*100^Z.of_nat i) (151^Z.of_nat i)) (seq 0 153)).
Local Close Scope Z_scope.
Definition lz := times (enc 100 151) (cel 1).
Definition ar := minusf (minusf az (enc 3 4))
  (times (times (enc 1 2) lz)
    (times az (minusf (enc 1 1) (times lz (minusf (enc 3 2) az))))).
Definition gr := minusf (times (minusf (enc 1 1) lz) gz) (enc 1 1).

Lemma ar_small : N (amt ar) (1#1000000000000000000000000).
Proof. apply test_sound; vm_compute; reflexivity. Qed.
Lemma gr_small : N (amt gr) (1#1000000000000000000000000).
Proof. apply test_sound; vm_compute; reflexivity. Qed.
Lemma az_small : N (amt (minusf az (enc 3 4))) (1#2).
Proof. apply test_sound; vm_compute; reflexivity. Qed.

Local Notation dx := (dilate (100#151)).
Local Notation g := (geom (100#151)).
Local Notation c := constant.
Local Open Scope fps_scope.
Definition e := c (100#151)*L.
Lemma eval_l : amt lz ≡ e.
Proof. unfold lz,e. rewrite prod_eq,lag_eq,enc_eq. reflexivity. Qed.
Lemma gd : (one-e)*g ≡ one.
Proof. unfold e. rewrite (comm _ L),delay_mul. apply geometric. Qed.
Lemma dgeo : dx (geom 1) ≡ g.
Proof.
  intro i. unfold dilate. assert (T:(geom 1 i==1)%Q).
  { induction i;cbn [geom]; [reflexivity|lra]. } rewrite T. ring.
Qed.
Lemma row_a : dx a ≡ c (3#4)+c (1#2)*e*(dx a*(one-e*(c (3#2)-dx a))).
Proof.
  pose proof (dilate_mor (100#151) _ _ Arec) as G.
  assert (E:H≡L*(c (3#2)-a)) by (rewrite delay_mul;reflexivity).
  rewrite E,!dilate_sum,!dilate_mul,!dilate_sub,!dilate_mul,!dilate_sub,
    !dilate_L,!dilate_one,!dilate_c in G. unfold e. rewrite G at 1. ring.
Qed.
Lemma n_c x : N (c x) (Qabs x).
Proof.
  intros [|i]; [apply Qabs_nonneg|].
  assert (Z:tail (c x) ≡ zero) by (intros [|j]; reflexivity).
  cbn [norm]. rewrite Z. pose proof (n_zero i). change (Qabs x+1*norm 1 i zero<=Qabs x)%Q. lra.
Qed.
Lemma n_1 : N one 1. Proof. apply (n_c 1). Qed.
Lemma n_e : N e (2#3).
Proof.
  unfold e. rewrite const_mul. assert (T:N L 1).
  { intros [|i]; [cbn [norm];lra|]. unfold L. rewrite norm_delay.
    pose proof (n_1 i). lra. }
  eapply weaken;[apply (n_scale (100#151) T);apply Qle_refl|lra].
Qed.
Lemma ng : N g 3.
Proof.
  intro i. induction i as [|i IH]; [cbn [norm]; lra|].
  assert (T:tail g ≡ scale (100#151) g) by (intro j;reflexivity).
  cbn [norm]. rewrite T,norm_scale. change (1+1*((100#151)*norm 1 i g)<=3)%Q. lra.
Qed.
Lemma ndilt n p : (norm 1 n (dx p)<=norm 1 n p)%Q.
Proof.
  induction n in p|-*; [apply Qle_refl|].
  assert (E:tail (dx p) ≡ scale (100#151) (dx (tail p))).
  { intro i. unfold tail,dilate,scale. cbn [geom]. ring. }
  cbn [norm]. rewrite E,norm_scale.
  assert (V:(dx p O==p O)%Q) by (unfold dilate; cbn [geom]; ring). rewrite V.
  change (Qabs (100#151)) with (100#151).
  specialize (IHn (tail p)). pose proof (norm_pos 1 ltac:(lra) n (dx (tail p))). lra.
Qed.
Lemma da0 : N (dx a-c (3#4)) (3#4).
Proof.
  intros [|i];[cbn [norm];lra|].
  assert (E:tail (dx a-c (3#4)) ≡ tail (dx a)).
  { intro j. change (dx a (S j)+ -0==dx a (S j))%Q. ring. }
  pose proof (Qle_trans _ _ _ (ndilt (S i) a) (H27.a_norm (S i))) as U.
  cbn [norm] in U|-*. rewrite E.
  change ((3#4)+1*norm 1 i (tail (dx a)) <= 3#2)%Q in U.
  assert (F:(Qabs ((dx a-c (3#4))%fps O)==0)%Q) by reflexivity. rewrite F. lra.
Qed.

Definition eps := (1#100000000000000000000000)%Q.
Lemma a_close : N (dx a-amt az) eps.
Proof.
  set (u:= c (1#2)*e*(one+e*((dx a-c (3#4))+(amt az-c (3#4))))).
  pose proof az_small as V. rewrite diff_eq,enc_eq in V.
  assert (U:N u (2#3)).
  { unfold u. eapply weaken;[apply (n_prod (n_prod (n_c _) n_e)
     (n_sum _ _ _ _ n_1 (n_prod n_e (n_sum _ _ _ _ da0 V))))|].
    change (Qabs (1#2)) with (1#2). lra. }
  assert (T:dx a-amt az ≡ u*(dx a-amt az)-amt ar).
  { unfold ar,u. rewrite !diff_eq,!prod_eq,!diff_eq,!prod_eq,!diff_eq,!enc_eq,!eval_l.
    rewrite row_a at 1. ring. }
  intro n. pose proof (H27.product n _ (dx a-amt az) _ _ (U n) (Qle_refl _)) as B.
  pose proof (norm_add 1 ltac:(lra) n (u*(dx a-amt az)) (scale (-1) (amt ar))) as G.
  rewrite norm_scale in G. change (Qabs (-1)) with 1 in G.
  assert (T':u*(dx a-amt az)+scale (-1) (amt ar) ≡ dx a-amt az).
  { rewrite <-const_mul. rewrite T at 2. ring. }
  rewrite T' in G. pose proof (ar_small n).
  unfold eps. lra.
Qed.
Lemma g_close : N (g-amt gz) eps.
Proof.
  assert (E:g-amt gz ≡ zero-g*amt gr).
  { unfold gr. rewrite !diff_eq,!prod_eq,!diff_eq,!eval_l,!enc_eq.
    transitivity (g-((one-e)*g)*amt gz); [rewrite gd;ring|ring]. }
  rewrite E. eapply weaken;[apply (n_sub _ _ _ _ n_zero (n_prod ng gr_small))|].
  unfold eps. lra.
Qed.
End HDelta27.

Module HMasks27.
Import QArith ZArith Qabs Lqa Lia List Morphisms.
Import Series27 Transfer27 Wave27 D27 HNorm27 Lift27 HPack27 HDelta27 Cases27.
Local Open Scope Q_scope.
Local Notation dx := (dilate (100#151)).
Local Notation c := constant.
Local Open Scope fps_scope.
Definition pack p t b d := N p b /\ N (p-amt t) d.
Lemma exact_pack p x b : p ≡ amt x -> N p b -> pack p x b 0.
Proof.
  intros E T. unfold pack. rewrite <-E. split; [exact T|].
  assert (F:p-p≡zero) by ring. rewrite F;apply n_zero.
Qed.
Lemma pack_a : pack (dx a) az 2 eps.
Proof.
  split; [|exact a_close].
  eapply weaken; [exact (fun n=>Qle_trans _ _ _ (ndilt n a) (H27.a_norm n))|lra].
Qed.
Lemma pack_g : pack (geom (100#151)) gz 3 eps.
Proof. split;[exact ng|exact g_close]. Qed.
Lemma pack_e : pack e lz 1 0.
Proof. apply exact_pack;[symmetry;apply eval_l|eapply weaken;[apply n_e|lra]]. Qed.
Lemma pack_one : pack one (enc 1 1) 1 0.
Proof. apply exact_pack;[symmetry;apply enc_eq|exact n_1]. Qed.
Lemma pack_c n d : pack (c (n#d)) (enc n d) (Qabs (n#d)) 0.
Proof. apply exact_pack;[symmetry;apply enc_eq|apply n_c]. Qed.
Lemma pack_prod p q t u b d f g : pack p t b d -> pack q u f g ->
  pack (p*q) (times t u) (b*f) (b*g+(f+g)*d).
Proof.
  intros [P D] [Q G]. unfold pack. rewrite prod_eq.
  split;[apply (n_prod P Q)|].
  assert (U:N (amt u) (f+g)).
  { assert (E:amt u ≡ q-(q-amt u)) by ring. rewrite E. exact (n_sub _ _ _ _ Q G). }
  assert (E:p*q-amt t*amt u ≡ p*(q-amt u)+amt u*(p-amt t)) by ring.
  rewrite E. exact (n_sum _ _ _ _ (n_prod P G) (n_prod U D)).
Qed.
Lemma pack_sum p q t u b d f g : pack p t b d -> pack q u f g ->
  pack (p+q) (plusf t u) (b+f) (d+g).
Proof.
  intros [P D] [Q G]. unfold pack. rewrite sum_eq.
  split;[apply (n_sum _ _ _ _ P Q)|].
  assert (E:p+q-(amt t+amt u) ≡ p-amt t+(q-amt u)) by ring.
  rewrite E. exact (n_sum _ _ _ _ D G).
Qed.
Lemma pack_diff p q t u b d f g : pack p t b d -> pack q u f g ->
  pack (p-q) (minusf t u) (b+f) (d+g).
Proof.
  intros [P D] [Q G]. unfold pack. rewrite diff_eq.
  split;[apply (n_sub _ _ _ _ P Q)|].
  assert (E:p-q-(amt t-amt u) ≡ p-amt t-(q-amt u)) by ring.
  rewrite E. exact (n_sub _ _ _ _ D G).
Qed.
Lemma pack_relax p t x y b d : pack p t x y ->
  (x<=b)%Q -> (y<=d)%Q -> pack p t b d.
Proof.
  intros [X Y] U V. exact (conj (weaken _ _ _ X U) (weaken _ _ _ Y V)).
Qed.

Definition base (b:bool) := if b then a else one.
#[local] Instance pack_mor : Proper (same ==> eq ==> eq ==> eq ==> iff) pack.
Proof. intros p r E t t' -> b b' -> d d' ->. unfold pack. now rewrite E. Qed.
Local Open Scope nat_scope.
Definition ma (k:nat) :=
  let t := minusf (enc 3 2) az in
  match k with
  | O => enc 1 1
  | 1 => t
  | 2 => az
  | 3 => times az t
  | 4 => times az (minusf (enc 1 1) (times lz t))
  | 5 => enc 1 1
  | 6 => minusf (enc 1 1) (times (enc 23 20) lz)
  | _ => plusf (enc 1 1) (times (times (enc 1 25) lz) gz)
  end.
Definition da (b:bool) k :=
  times (minusf (enc 1 1) (times (if b then az else enc 1 1) lz)) (ma k).

Local Close Scope nat_scope.
Lemma mask_approx k : pack (dx (mask k)) (ma k) 10 (10*eps).
Proof.
  assert (E:H ≡ L*(c (3#2)-a)) by (rewrite delay_mul;reflexivity).
  destruct k as [|[|[|[|[|[|[|k]]]]]]]; cbn [mask ma]; try unfold h0.
  all: repeat first [rewrite (dilate_mor _ _ _ E)|rewrite dilate_mul|rewrite dilate_sum|
      rewrite dilate_sub|rewrite dilate_L|rewrite dilate_one|rewrite dilate_c|rewrite dgeo].
  all: try fold e.
  all: eapply pack_relax;
    [repeat first [apply pack_a|apply pack_one|apply pack_c|apply pack_g|apply pack_e|
      eapply pack_prod|eapply pack_diff|eapply pack_sum]
    |vm_compute;discriminate|vm_compute;discriminate].
Qed.
Lemma d_approx b k : pack (dx (D0 (base b) k)) (da b k) 30 (1#1000000000000000000000).
Proof.
  unfold D0, da, diff. rewrite dilate_mul,dilate_sub,dilate_mul,dilate_one,dilate_L. fold e.
  assert (T:pack (dx (base b)) (if b then az else enc 1 1) 2 eps).
  { destruct b; [apply pack_a|]. unfold base. rewrite dilate_one.
    eapply pack_relax;[apply pack_one|lra|unfold eps;lra]. }
  eapply pack_relax; [eapply pack_prod;[eapply pack_diff;
    [apply pack_one|eapply pack_prod;[exact T|exact pack_e]]|exact (mask_approx k)]
    |lra|unfold eps;lra].
Qed.
End HMasks27.

Module HDamp27.
Import QArith ZArith Qabs Lqa Lia List.
Import Series27 Wave27 D27 HNorm27 Lift27 HPack27 HDelta27 HMasks27 HShape27 Cases27.
Local Open Scope Q_scope.
Local Notation dx := (dilate (100#151)).
Local Notation c := constant.
Definition mz := mk 100000000000000000000000000000000 Aim27.mz.
Definition gz := mk 679794391043905094785232678574476242654961808938601922765510000 Aim27.gz.
Lemma m20 : N (amt mz) 20. Proof. exact Range27.m_small. Qed.
Lemma g20 : N (amt gz) 20. Proof. apply test_sound;vm_compute;reflexivity. Qed.
Definition q := (141#151).
Definition rate := minusf (enc 1 1) (times (enc 141 151) (cel 1)).
Definition sz (s:Z) := (s#10000).
Definition check_d b k d := test (minusf (da b k) d) (1#1000000000000000000000).
Definition defect (s:Z) p d x := minusf (times (enc s 10000) (times p d)) (times rate x).
Definition check_x s p d x :=
  let y:=defect s p d x in
  (test y (1#200000) && test (narrow y 200) (1#10000000000000000))%bool.

Lemma ngeo : N (geom q) 16.
Proof.
  intro i. induction i as [|i IH];[cbn [norm];lra|].
  assert (T:tail (geom q) ≡ scale q (geom q)) by (intro j;reflexivity).
  cbn [norm]. rewrite T,norm_scale. change (1+1*((141#151)*norm 1 i (geom q))<=16). lra.
Qed.
Lemma sum_norm p i : Qabs (mul p (geom 1) i) <= norm 1 (S i) p.
Proof.
  assert (E:forall j,geom 1 j==1) by (induction j; cbn [geom]; [reflexivity|lra]).
  induction i in p|-*; cbn [mul norm]; rewrite E.
  - rewrite Qmult_1_r; lra.
  - rewrite Qmult_1_r. eapply Qle_trans; [apply Qabs_triangle|].
    specialize (IHi (tail p)). cbn [norm] in IHi. lra.
Qed.

Local Open Scope fps_scope.
Lemma cancel : amt rate*geom q ≡ one.
Proof.
  unfold rate. rewrite diff_eq,prod_eq,lag_eq,!enc_eq,(comm (c _) L),delay_mul.
  apply geometric.
Qed.
Lemma product_error b k d s p r :
  check_d b k d=true -> (0<sz s<=20)%Q ->
  N (amt p) 20 -> N (r-amt p) Shoot27.tol ->
  N (c (sz s)*(r*dx (D0 (base b) k)-amt p*amt d)) (1#10000000000000000).
Proof.
  intros T U P R. pose proof (test_sound _ _ T) as Y. rewrite diff_eq in Y.
  destruct (d_approx b k) as [D Z].
  assert (E:N (dx (D0 (base b) k)-amt d) (2#1000000000000000000000)).
  { assert (F:dx (D0 (base b) k)-amt d ≡
        dx (D0 (base b) k)-amt (da b k)+(amt (da b k)-amt d)) by ring.
    rewrite F. eapply weaken;[apply (n_sum _ _ _ _ Z Y)|lra]. }
  assert (F:r*dx (D0 (base b) k)-amt p*amt d ≡
      (r-amt p)*dx (D0 (base b) k)+amt p*(dx (D0 (base b) k)-amt d)) by ring.
  rewrite F,const_mul. eapply weaken.
  - apply (n_scale 20 (n_sum _ _ _ _ (n_prod R D) (n_prod P E))).
    apply Qabs_Qle_condition. lra.
  - unfold Shoot27.tol. lra.
Qed.

Lemma recover b k d s p r x :
  factors (base b) k (sz s) r-geom 1*amt x ≡
  (geom q*(c (sz s)*(r*dx (D0 (base b) k)-amt p*amt d)+amt (defect s p d x)))*geom 1.
Proof.
  unfold defect,factors. rewrite diff_eq,!prod_eq,enc_eq. unfold sz.
  transitivity (c (s#10000)*((geom 1*geom q)*(r*dx (D0 (base b) k)))-
    (amt rate*geom q)*geom 1*amt x).
  - rewrite cancel. fold q. remember (s#10000) as t. ring.
  - remember (s#10000) as t. ring.
Qed.

Local Close Scope fps_scope.
Lemma norm_le n m p : (n<=m)%nat -> norm 1 n p <= norm 1 m p.
Proof.
  intro E. induction E;[apply Qle_refl|eapply Qle_trans;[exact IHE|apply norm_mono;lra]].
Qed.

Lemma damp_bound b k d s p r x :
  check_d b k d=true -> 0<sz s<=20 ->
  N (amt p) 20 -> N (sub r (amt p)) Shoot27.tol ->
  check_x s p d x=true ->
  forall j, Qabs (factors (base b) k (sz s) r j-mul (geom 1) (amt x) j) <=
   if Nat.ltb j 200 then 1#100000000000000 else 1#10000.
Proof.
  intros T U P R C0 j. unfold check_x in C0. apply Bool.andb_true_iff in C0 as [Y Z].
  pose proof (test_sound _ _ Y) as G. pose proof (test_short Z) as M.
  pose proof (product_error b k d s p r T U P R) as X.
  change (Qabs (sub (factors (base b) k (sz s) r) (mul (geom 1) (amt x)) j) <= if Nat.ltb j 200 then 1#100000000000000 else 1#10000).
  rewrite (recover b k d s p r x j).
  eapply Qle_trans;[apply sum_norm|].
  assert (V:norm 1 (S j) (amt (defect s p d x))<=
      if Nat.ltb j 200 then 1#10000000000000000 else 1#200000).
  { destruct (Nat.ltb_spec j 200) as [J|J]; [|apply G].
    eapply Qle_trans; [|exact M]. apply norm_le. lia. }
  pose proof (H27.product (S j) _ _ _ _ (ngeo (S j))
    (Qle_trans _ _ _ (norm_add 1 ltac:(lra) _ _ _) (Qplus_le_compat _ _ _ _ (X (S j)) V))) as W.
  destruct (Nat.ltb j 200); lra.
Qed.
End HDamp27.

Module HBlock27.
Import QArith ZArith Qabs Lqa Lia List.
Import Series27 Wave27 D27 HNorm27 Lift27 IntPoly27 HPack27 HMasks27 HShape27 HDamp27
  HPeak27 HCheck27 ListNotations.
Local Open Scope Z_scope.
Fixpoint diffs z (l:vec) :=
  match l with []=>[] | x::t => (x-z)::diffs x t end.
Fixpoint hold z (l:vec) (i:nat) :=
  match l with
  | []=>z
  | x::t => match i with O=>x | S j=>hold x t j end
  end.
Definition dl (l:vec) := mk 100000000000000000000 (diffs 0 l).
Record tile := box { ss:Z; dd:vec; aa:vec; gg:vec; xx:vec; mm:vec }.
Definition body t := mk 1000000000000000000000000 (dd t).
Definition fit b k t :=
  (check_d b k (body t) &&
    check_x (ss t) HDamp27.mz (body t) (dl (aa t)) &&
    check_x (ss t) HDamp27.gz (body t) (dl (gg t)))%bool.
Local Close Scope Z_scope.
Local Open Scope Q_scope.
Local Notation zq := inject_Z.
Definition read20 (z:Z) := zq z*(1#100000000000000000000).
Lemma raw_integral z x i :
  mul (geom 1) (raw (diffs z x)) i==zq (hold z x i)-zq z.
Proof.
  induction i as [|i IH] in x,z|-*; destruct x as [|h x].
  - change (1*0==zq z-zq z). ring.
  - change (1*zq (h-z)==zq h-zq z). rewrite HArc27.inject_Z_minus. ring.
  - cbn [diffs hold]. rewrite (raw_empty (S i)) || idtac.
    rewrite (comm _ _ (S i)), (mul_respects _ _ raw_empty _ _ (reflexivity _) (S i)).
    assert (E:mul zero (geom 1) ≡ zero) by ring. rewrite (E _). cbn [zero constant]. ring.
  - rewrite (split_r _ _ i).
    assert (T:tail (raw (diffs z (h::x))) ≡ raw (diffs h x)) by (intro j;reflexivity).
    rewrite (mul_respects _ _ (reflexivity _) _ _ T i), IH.
    assert (V:forall n, geom 1 n==1) by (induction n; cbn [geom]; [reflexivity|lra]).
    rewrite V. change (1*zq (h-z)+(zq (hold h x i)-zq h)==zq (hold h x i)-zq z).
    rewrite HArc27.inject_Z_minus. ring.
Qed.
Lemma integral x i : mul (geom 1) (amt (dl x)) i==read20 (hold 0 x i).
Proof.
  unfold amt,dl,read,read20. cbn [nums den]. rewrite (comm _ _ i),(scaled i).
  unfold scale. rewrite (comm _ _ i),raw_integral. change (zq 0) with 0. ring.
Qed.
End HBlock27.

Module HWindow27.
Import QArith ZArith Qabs Lqa Lia List.
Import Series27 Wave27 D27 HNorm27 Lift27 IntPoly27 HPack27 HMasks27 HShape27 HDamp27
  HPeak27 HCheck27 HBlock27 ListNotations.
Local Open Scope Q_scope.
Definition point x j := read20 (hold 0 x j).
Definition small t j :=
  let a0:=point (aa t) j in
  (Qle_bool (1#100) a0 && Qle_bool a0 59 &&
    Qle_bool (Qabs (inject_Z (item (xx t) j)-1000000000000*a0)) (3#4) &&
    (if Nat.ltb j 100 then true else
       Qle_bool (91#100) a0 && Qle_bool a0 (109#100) &&
         Qle_bool (point (gg t) j) (-(27#10000))))%bool.
Fixpoint charge l n :=
  match n with O=>0%Z | S i=>(charge l i+hold 0 l i+10000000000000000)%Z end.
Definition witness t :=
  (Nat.leb (length (aa t)) 200 && Nat.leb (length (gg t)) 200 &&
    Qle_bool (read20 (charge (aa t) 100)) 250 && check 200 (small t))%bool.
Lemma flat z l i j : (length l<=S j)%nat -> (j<=i)%nat ->
  hold z l i=hold z l j.
Proof.
  induction l as [|a l IH] in z,i,j|-*; intros L0 I0;[reflexivity|].
  cbn [length] in L0. destruct j as [|j].
  - destruct l; [destruct i;reflexivity|cbn [length] in L0;lia].
  - destruct i; [lia|]. apply IH;lia.
Qed.
Lemma cutoff {x j} : (length x<=200)%nat -> point x j=point x (Nat.min j 199).
Proof.
  intro L0. unfold point. destruct (Nat.le_gt_cases j 199).
  - rewrite Nat.min_l by lia;reflexivity.
  - rewrite Nat.min_r by lia. f_equal. apply flat;lia.
Qed.

Lemma small_ok t j : small t j=true ->
   1#100<=point (aa t) j<=59 /\
   Qabs (inject_Z (item (xx t) j)-1000000000000*point (aa t) j) <= 3#4 /\
   ((100<=j)%nat -> 91#100<=point (aa t) j<=109#100 /\
                     point (gg t) j<= -(27#10000)).
Proof.
  unfold small. repeat rewrite Bool.andb_true_iff. repeat rewrite Qle_bool_iff.
  intros [[[B C] D] E]. split; [auto|]. split; [auto|].
  intro J. destruct (Nat.ltb_spec j 100); [lia|].
  repeat rewrite Bool.andb_true_iff in E. repeat rewrite Qle_bool_iff in E.
  exact E.
Qed.
Definition err j := if Nat.ltb j 200 then 1#100000000000000 else 1#10000.
Definition estimated A x := forall i, Qabs (A i-point x i)<=err i.
Lemma compare_est A x i : estimated A x ->
   -(1#10000)<= A i - point x i<=1#10000.
Proof.
  intro K. specialize (K i). apply Qabs_Qle_condition in K.
  unfold err in K. destruct (Nat.ltb i 200);lra.
Qed.
Lemma charge_bound A x : estimated A x -> (forall i,0<=A i) ->
    forall i, norm 1 i A<=read20 (charge x i).
Proof.
  intros K U i. induction i as [|i IH]; [apply Qle_refl || vm_compute;discriminate|].
  rewrite HResidual27.norm_last,Qabs_pos by apply U.
  pose proof (compare_est A x i K). unfold point,read20 in *.
  cbn [charge]. rewrite !inject_Z_plus.
  change (inject_Z 10000000000000000) with 10000000000000000. lra.
Qed.
Lemma good_witness {t A S0 h lam v} :
   witness t=true -> estimated A (aa t) -> estimated S0 (gg t) ->
   (forall i, Qabs (lam*A i - mul v A i - S0 i)<=(1#10000)*h) ->
   shape h lam v S0 A (xx t).
Proof.
  unfold witness. repeat rewrite Bool.andb_true_iff. intros [[[L M] K] E] U V W.
  apply Nat.leb_le in L,M. apply Qle_bool_iff in K.
  assert (F: forall i, (i<200)%nat -> small t i=true) by (apply check_ok;assumption).
  assert (G:forall i,0<=A i<=60).
  { intro i. pose proof (proj1 (small_ok t _ (F (Nat.min i 199) ltac:(lia)))) as Z.
    rewrite <-(cutoff L) in Z. pose proof (compare_est A _ i U); lra. }
  assert (T:forall i, (100<=i)%nat -> 9#10<=A i<=11#10 /\ S0 i<= -(1#400)).
  { intros i I0. destruct (proj2 (proj2 (small_ok t _ (F (Nat.min i 199) ltac:(lia))))
       ltac:(lia)) as [Y Z]. rewrite <-(cutoff L) in Y. rewrite <-(cutoff M) in Z.
    pose proof (compare_est A _ i U). pose proof (compare_est S0 _ i V). split; lra. }
  constructor; try assumption.
  - intros j J. pose proof (proj1 (proj2 (small_ok t _ (F j J)))) as R.
    specialize (U j). apply Qabs_Qle_condition in R,U. unfold err in U.
    destruct (Nat.ltb_spec j 200);[|lia]. unfold near. apply Qabs_Qle_condition.
    unfold item in R. lra.
  - eapply Qle_trans;[|exact K]. apply charge_bound; [exact U|intro; apply G].
  - intros j J. apply (T j J).
  - intros j J. apply (T j J).
Qed.
Lemma m_error u : N u Shoot27.tol -> N (sub (add Range27.m u) (amt HDamp27.mz)) Shoot27.tol.
Proof.
  intros K. change (N (sub (add Range27.m u) Range27.m) Shoot27.tol).
  assert (T:sub (add Range27.m u) Range27.m ≡ u) by ring.
  rewrite T. exact K.
Qed.
Lemma g_error : N (sub Range27.g (amt HDamp27.gz)) Shoot27.tol.
Proof.
  change (N (sub Range27.g Range27.g) Shoot27.tol).
  assert (T:sub Range27.g Range27.g ≡ zero) by ring.
  rewrite T. eapply weaken; [exact n_zero|unfold Shoot27.tol;lra].
Qed.
Lemma window_shape {b k t h lam v u} :
  fit b k t=true -> witness t=true -> 0<sz (ss t)<=20 -> N u Shoot27.tol ->
  let A:=factors (base b) k (sz (ss t)) (add Range27.m u) in
  let S0:=factors (base b) k (sz (ss t)) Range27.g in
  (forall i, Qabs (lam*A i - mul v A i - S0 i)<=(1#10000)*h) ->
  shape h lam v S0 A (xx t).
Proof.
  unfold fit. repeat rewrite Bool.andb_true_iff.
  intros [[D Y] Z] W S U. cbv zeta. intro R.
  apply (good_witness W);[| |exact R].
  - intro i. pose proof (damp_bound b k _ _ _ _ _ D S m20 (m_error u U) Y i) as K.
    rewrite integral in K. exact K.
  - intro i. pose proof (damp_bound b k _ _ _ _ _ D S g20 g_error Z i) as K.
    rewrite integral in K. exact K.
Qed.
End HWindow27.

Module HTiles27.
(* Candidate generation only: HWire27 independently checks every
   integer residual and dual inequality, without trusting the rounding. *)
Import ZArith List.
Import IntPoly27 HPack27 HBlock27 ListNotations.
Local Open Scope Z_scope.

Definition round a d := (a+d/2)/d.

(* D0 to 24 places.  Drop trailing zeros before the longer products. *)
Fixpoint compact (l:vec) : vec :=
  match l with
  | [] => []
  | a::t =>
      let r := compact t in
      match r with [] => if Z.eqb a 0 then [] else [a] | _ => a::r end
  end.
Definition approx_d b k :=
  let f := HMasks27.da b k in
  compact (map (fun z => round (1000000000000000000000000*z) (Zpos (den f)))
    (firstn 150 (nums f))).

(* Recover 20-place coefficients by summing first differences.  If u is
   the input product, the differences solve 151 d_j = 141 d_(j-1) + 151 u_j. *)
Fixpoint integrate (s d delta x:Z) (l:vec) : vec :=
  match l with
  | [] => []
  | a::t =>
      let y := round (141*d*delta+151*s*a) (151*d) in
      (x+y)::integrate s d y (x+y) t
  end.
Definition solve s dd p :=
  let a := prod dd (firstn 200 (nums p)) in
  integrate s (100000000*Zpos (den p)) 0 0 (firstn 200 (a++repeat 0 200)).

(* The row margin as a function of m_j is piecewise linear.  Each
   earlier term t contributes D*t + min(0,(m_j-m_l)*t). *)
Definition D := 100000000000.
Fixpoint lines (late:bool) (vs ws xs ms:vec) : list (Z*Z) :=
  match vs,ws,xs,ms with
  | v::u,w::t,x::r,m::s => (m,HArc27.raw late m v w x)::lines late u t r s
  | _,_,_,_ => []
  end.
Fixpoint active (z a b:Z) (l:list (Z*Z)) :=
  match l with
  | [] => a/b
  | (m,t)::r =>
      if Z.ltb ((z-m)*t) 0 then active z (a+(D-m)*t) (b-t) r
      else active z (a+D*t) b r
  end.
Definition center (k:nat) : Z :=
  match k with
  | 0%nat | 1%nat | 7%nat => 695
  | 3%nat => 496
  | _ => 596
  end.
Fixpoint lifts k (xs:vec) (n:nat) : vec :=
  match n with
  | O => []
  | S j =>
      let ms := lifts k xs j in
      let late := Cases27.late k in
      let terms := lines late (tl Pick27.vs) (tl WNear27.ws) (rev (firstn j xs)) ms in
      let x := (if late then 1 else -1)*nth j xs 0*D in
      let a := (center k-100*Z.of_nat j)*100000000000000*x
                      -150000000000000000000000000000000000000 in
      let b := Pick27.la*x in
      let cap := if late then (Z.of_nat j+1800)*10000000 else 1000000000 in
      let step z := Z.max 0 (Z.min cap (active z a b terms)) in
      step (step 30000000000)::ms
  end.

Definition generate b k s :=
  let dd := approx_d b k in
  let aa := solve s dd HDamp27.mz in
  let gg := solve s dd HDamp27.gz in
  let xx := map (fun a => round a 100000000) aa in
  box s dd aa gg xx (rev (lifts k xx 100)).

(* Positive normalizations in units of 1/10000.  Evaluate each table
   once; only the separate decision procedures certify these choices. *)
Definition t00 := Eval vm_compute in generate false 0%nat 18956.
Definition t01 := Eval vm_compute in generate false 1%nat 34465.
Definition t02 := Eval vm_compute in generate false 2%nat 19954.
Definition t03 := Eval vm_compute in generate false 3%nat 36279.
Definition t04 := Eval vm_compute in generate false 4%nat 31387.
Definition t05 := Eval vm_compute in generate false 5%nat 18956.
Definition t06 := Eval vm_compute in generate false 6%nat 79511.
Definition t07 := Eval vm_compute in generate false 7%nat 17578.
Definition t10 := Eval vm_compute in generate true 0%nat 17263.
Definition t11 := Eval vm_compute in generate true 1%nat 31387.
Definition t12 := Eval vm_compute in generate true 2%nat 18172.
Definition t13 := Eval vm_compute in generate true 3%nat 33039.
Definition t14 := Eval vm_compute in generate true 4%nat 28584.
Definition t15 := Eval vm_compute in generate true 5%nat 17263.
Definition t16 := Eval vm_compute in generate true 6%nat 72409.
Definition t17 := Eval vm_compute in generate true 7%nat 16008.

Local Close Scope Z_scope.
Definition pick (b:bool) (k:nat) :=
  match k with
  | 0 => if b then t10 else t00
  | 1 => if b then t11 else t01
  | 2 => if b then t12 else t02
  | 3 => if b then t13 else t03
  | 4 => if b then t14 else t04
  | 5 => if b then t15 else t05
  | 6 => if b then t16 else t06
  | _ => if b then t17 else t07
  end.
End HTiles27.

Module HWire27.
Import ZArith List Lia.
Import HTiles27 HBlock27.
Definition cent (k:nat) : Z :=
  match k with
  | 0 | 1 | 7 => 695%Z
  | 3 => 496%Z
  | _ => 596%Z
  end.
Definition wire b k :=
  let t:=pick b k in
  (fit b k t && HCheck27.cert (Cases27.late k) (cent k)
    Pick27.la Pick27.vs WNear27.ws (xx t) (mm t))%bool.
Lemma wire00 : wire false 0=true.
Proof. vm_compute. reflexivity. Qed.
Lemma wire01 : wire false 1=true.
Proof. vm_compute. reflexivity. Qed.
Lemma wire02 : wire false 2=true.
Proof. vm_compute. reflexivity. Qed.
Lemma wire03 : wire false 3=true.
Proof. vm_compute. reflexivity. Qed.
Lemma wire04 : wire false 4=true.
Proof. vm_compute. reflexivity. Qed.
Lemma wire05 : wire false 5=true.
Proof. vm_compute. reflexivity. Qed.
Lemma wire06 : wire false 6=true.
Proof. vm_compute. reflexivity. Qed.
Lemma wire07 : wire false 7=true.
Proof. vm_compute. reflexivity. Qed.
Lemma wire10 : wire true 0=true.
Proof. vm_compute. reflexivity. Qed.
Lemma wire11 : wire true 1=true.
Proof. vm_compute. reflexivity. Qed.
Lemma wire12 : wire true 2=true.
Proof. vm_compute. reflexivity. Qed.
Lemma wire13 : wire true 3=true.
Proof. vm_compute. reflexivity. Qed.
Lemma wire14 : wire true 4=true.
Proof. vm_compute. reflexivity. Qed.
Lemma wire15 : wire true 5=true.
Proof. vm_compute. reflexivity. Qed.
Lemma wire16 : wire true 6=true.
Proof. vm_compute. reflexivity. Qed.
Lemma wire17 : wire true 7=true.
Proof. vm_compute. reflexivity. Qed.
Lemma all b k : k<8 -> wire b k=true.
Proof.
  intros J. destruct k as [|[|[|[|[|[|[|[|k]]]]]]]]; destruct b; try lia.
  - exact wire10.
  - exact wire00.
  - exact wire11.
  - exact wire01.
  - exact wire12.
  - exact wire02.
  - exact wire13.
  - exact wire03.
  - exact wire14.
  - exact wire04.
  - exact wire15.
  - exact wire05.
  - exact wire16.
  - exact wire06.
  - exact wire17.
  - exact wire07.

Qed.
End HWire27.

Module HHigh27.
Import QArith ZArith Lqa Lia.
Import Series27 Lift27 HPeak27 Cases27 HShape27 HRational27 HMasks27 HDamp27 HBlock27
  HWindow27 HTiles27.
Local Open Scope Q_scope.

Lemma entries b k : (k<8)%nat ->
  witness (pick b k)=true /\ 0<sz (ss (pick b k))<=20.
Proof.
  intro J. destruct k as [|[|[|[|[|[|[|[|k]]]]]]]]; try lia; destruct b.
  all: split; [vm_compute;reflexivity|split;vm_compute;first [reflexivity|discriminate]].
Qed.

Lemma chosen h lam u b k :
  N u Shoot27.tol -> kernel h lam V W Pick27.la Pick27.vs WNear27.ws ->
  Peak27.all_err h lam u -> (k<8)%nat ->
  exists sigma, 0<sigma /\ answer (late k) h lam ((695#100)-offset k) V W
    (factors (base b) k sigma Range27.g).
Proof.
  intros U K E J. destruct (entries b k J) as [X S].
  pose proof (HWire27.all b k J) as G. unfold HWire27.wire in G.
  apply Bool.andb_true_iff in G as [F P].
  exists (sz (ss (pick b k))). split;[apply S|].
  assert (T:base b=one \/ base b=a) by (destruct b; unfold base;auto).
  pose proof (window_shape F X S U (E _ k _ T S)) as A.
  eapply HCheck27.sound;[exact K|exact A|exact P| |].
  - destruct k as [|[|[|[|[|[|[|[|k]]]]]]]]; cbn [offset];lra.
  - destruct k as [|[|[|[|[|[|[|[|k]]]]]]]];try lia;reflexivity.
Qed.

Theorem high h : 0<h<=1#10000000 ->
  exists lam, forall b k, (b=one \/ b=a) -> (k<8)%nat ->
    exists sigma, 0<sigma /\ answer (late k) h lam ((695#100)-offset k) V W
      (factors b k sigma Range27.g).
Proof.
  intros H0. destruct (Peak27.solve WNear27.ws WNear27.w_close WBound27.w_item
    WBound27.w_sum h H0) as (lam & u & U & K & E).
  exists lam. intros b k [-> | ->] J.
  - exact (chosen h lam u false k U K E J).
  - exact (chosen h lam u true k U K E J).
Qed.
End HHigh27.

Module Response27.
Import QArith Lqa ZArith Lia.
Import Series27 Transfer27 Cone27 Wave27 D27.

(* Differential comparison in the original variable L. Neither a nor its
   powers have to be positive; only the product with the chosen R does. *)
Local Open Scope Q_scope.
Local Open Scope fps_scope.
Local Notation c := constant.

Definition v := dilate (3#2) Angular27.v.

Lemma log_a : theta a ≡ v*a.
Proof.
  pose proof (dilate_mor (3#2) _ _ Angular27.logF) as K.
  assert (F0:dilate (3#2) Angular27.F ≡ c (4#3)*a).
  { unfold Angular27.F,Angular27.normed. rewrite dilate_mul,dilate_c.
    assert (E:dilate (3#2) (dilate (2#3) a) ≡ a).
    { intro n. unfold dilate. rewrite Qmult_assoc.
      assert (T:(geom (3#2) n*geom (2#3) n==1)%Q).
      { induction n; cbn [geom]; [reflexivity|nra]. }
      rewrite T. ring. }
    now rewrite E. }
  rewrite <-th_dilate,dilate_mul,F0,theta_d,d_scale in K.
  rewrite theta_d. unfold v.
  transitivity (c (3#4)*(L*(c (4#3)*deriv a))); [ring|rewrite K; ring].
Qed.

Lemma log_power u : theta (power u) ≡ c (qn u)*v*power u.
Proof.
  induction u; cbn [power].
  - rewrite th_one,qn0. ring.
  - rewrite th_product,IHu,log_a,qnS,plus_c. ring.
Qed.

End Response27.

Module Scale27.
Import QArith Lqa ZArith Lia.
Import Series27 Transfer27 Cone27 Wave27 Wave2_27 D27 HRational27 Cases27.
Local Open Scope Q_scope.
Local Open Scope fps_scope.
Local Notation c := constant.
Local Notation nx := (dilate (100#151)).

Lemma combine p : dilate (150#151) (Angular27.normed p) ≡ nx p.
Proof.
  intro j. unfold Angular27.normed,dilate. rewrite Qmult_assoc.
  assert (E:(geom (150#151) j*geom (2#3) j==geom (100#151) j)%Q).
  { induction j; cbn [geom]; [reflexivity|nra]. }
  now rewrite E.
Qed.

Lemma W_packet : theta (nx packet) ≡ W * nx packet.
Proof.
  pose proof Pulse27.start as T.
  set (R:=Angular27.normed packet) in *.
  assert (E:theta (one-L) ≡ -L) by (rewrite theta_d,d_sub,d_one,d_L; ring).
  rewrite th_product,E in T.
  assert (I:(one-L)*geom 1 ≡ one).
  { change ((one-delay (c 1))*geom 1 ≡ one). apply geometric. }
  assert (U:theta R ≡ (Pulse27.w+L*geom 1)*R).
  { transitivity (geom 1*(-L*R+(one-L)*theta R+L*R)).
    - transitivity ((one-L)*geom 1*theta R); [rewrite I|];ring.
    - rewrite T. transitivity (Pulse27.w*((one-L)*geom 1)*R+L*geom 1*R);
      [|rewrite I];ring. }
  rewrite <- combine,th_dilate. fold R. rewrite U,dilate_mul. reflexivity.
Qed.

Definition basis u R := nx (power u*R).

Lemma log_basis u R w : theta (nx R) ≡ w*nx R ->
  theta (basis u R) ≡ (c (qn u)*Cases27.V + w)*basis u R.
Proof.
  assert (N:nx Response27.v ≡ Cases27.V).
  { intro i. unfold Response27.v,Cases27.V,dilate. rewrite Qmult_assoc.
    assert (E:(geom (100#151) i*geom (3#2) i==geom (150#151) i)%Q).
    { induction i; cbn [geom]; [reflexivity|nra]. }
    now rewrite E. }
  intro logR. unfold basis. rewrite dilate_mul,th_product,logR,th_dilate,
    Response27.log_power,!dilate_mul,dilate_c,N. ring.
Qed.

Definition oper h lam d w A :=
  c (lam+h*d)*A - Cases27.V*A - c h*(w*A) - c h*theta A.

Lemma oper_at h lam d w A j :
  (oper h lam d w A) j ==
  ((lam+h*(d-qn j))*A j-mul Cases27.V A j-h*mul w A j)%Q.
Proof.
  unfold oper,sub,add,opp. rewrite !(const_mul _ _ j).
  unfold scale,theta. ring.
Qed.

Section Compare.
Variables (u:nat) (R w:ser) (h:Q).
Hypothesis logR : theta (nx R) ≡ w*nx R.
Hypothesis positive : pos (power u*R).
Hypothesis invu : (h*qn u==1)%Q.
Hypothesis Hpos : (0<h)%Q.

Lemma apply_oper lam d A j :
  (basis u R*oper h lam d w A)%fps j ==
  (h*((qn u*lam+d-qn j)*(basis u R*A)%fps j))%Q.
Proof.
  assert (K:basis u R*oper h lam d w A ≡
            c (lam+h*d)*(basis u R*A) - c h*theta (basis u R*A)).
  { unfold oper. rewrite th_product,log_basis by exact logR.
    assert (T:c h*c (qn u) ≡ one) by (rewrite <-times_c,invu;reflexivity).
    transitivity (basis u R*(c (lam+h*d)*A - (c h*c (qn u))*Cases27.V*A
          - c h*(w*A) - c h*theta A)); [rewrite T|];ring. }
  rewrite (K _). unfold sub,add,opp. rewrite !(const_mul _ _ j).
  unfold scale,theta.
  transitivity (((h*qn u)*lam+h*(d-qn j))*(basis u R*A)%fps j)%Q;
    [rewrite invu|];ring.
Qed.

Lemma test_response side lam d D S0 sigma :
  answer side h lam d Cases27.V w S0 -> (0<sigma)%Q ->
  nx R * S0 ≡ c sigma * nx D ->
  forall j, (sg side*(qn u*lam+d-qn j)<=0)%Q ->
           (sg side*(power u*D)%fps j<=0)%Q.
Proof.
  intros [A [A0 B]] K T j U.
  assert (M:pos (c (sg side)*(oper h lam d w A - S0))).
  { intro i. rewrite (const_mul _ _ i). unfold scale,sub,add,opp.
    rewrite oper_at. exact (B i). }
  assert (P:pos (basis u R)).
  { intro i. apply Qmult_le_0_compat;[|apply positive].
    apply Qlt_le_weak,geom_strict;lra. }
  pose proof (mul_pos _ _ P M j) as J.
  assert (E:basis u R*(c (sg side)*(oper h lam d w A-S0)) ≡
    c (sg side)*(basis u R*oper h lam d w A - c sigma*nx (power u*D))).
  { assert (E0:basis u R*S0 ≡ c sigma*nx (power u*D)).
    { unfold basis. rewrite !dilate_mul.
      transitivity (nx (power u)*(nx R*S0));[ring|rewrite T;ring]. }
    rewrite <-E0. ring. }
  rewrite (E j), (const_mul _ _ j) in J. unfold scale,sub,add,opp in J.
  rewrite apply_oper,(const_mul _ _ j) in J.
  unfold scale,dilate in J.
  pose proof (mul_pos _ _ P A0 j) as B0.
  pose proof (geom_strict (100#151) j ltac:(lra)) as F.
  clear -Hpos K F U J B0.
  assert (V0:(sg side*(qn u*lam+d-qn j)* (basis u R*A)%fps j<=0)%Q) by nra.
  assert (V1:(h*(sg side*(qn u*lam+d-qn j)* (basis u R*A)%fps j)<=0)%Q) by nra.
  assert (V2:((sigma*geom (100#151) j)*(sg side*(power u*D)%fps j)<=0)%Q) by lra.
  pose proof (Qmult_lt_0_compat _ _ K F) as K0.
  remember (sg side*(power u*D)%fps j)%Q as y in V2|-*.
  remember (sigma*geom (100#151) j)%Q as x in K0,V2. nra.
Qed.
End Compare.
End Scale27.

Module Early27.
(* The early fee is covered using the certified polynomial approximation
   of t. All identities are in formal series, with no analytic tail test. *)
Import Lia QArith Qabs Lqa List.
Import Series27 Transfer27 Low27 Cone27 Wave27 HNorm27 HCert27 HAlg27 H27
  ListNotations.
Local Open Scope Q_scope.
Local Notation c := constant.

Lemma floor_poly l : forallb (Qle_bool (-73#50)) l = true ->
   forall i, (-73#50) <= poly l i.
Proof.
  rewrite forallb_forall. intros T i. unfold poly.
  destruct (lt_dec i (length l)) as [A|A].
  - apply Qle_bool_iff, T, nth_In. exact A.
  - rewrite nth_overflow by lia. lra.
Qed.

Local Open Scope fps_scope.
Definition unit : ser := fun _ => 1%Q.
Lemma cancel_unit : U*unit ≡ one.
Proof.
  transitivity (unit-delay unit); [rewrite <-delay_mul; unfold U; ring|].
  intros [|i]; reflexivity.
Qed.

Definition kernel B V := c (3#2)*unit + poly B + poly V*t.

Lemma kernel_pos B V :
  (pnorm 1 V<=40)%Q ->
  forallb (Qle_bool (-73#50)) (psum B (pprod V p)) = true ->
  pos (kernel B V).
Proof.
  intros N T i.
  assert (A : kernel B V ≡ c (3#2)*unit +
    poly (psum B (pprod V p)) + poly V*err).
  { unfold kernel,err. rewrite psum_ok,pprod_ok. ring. }
  assert (Bnd : (norm 1 (S i) (poly V) <= 40)%Q).
  { eapply Qle_trans; [apply poly_bound; lra|exact N]. }
  pose proof (Qle_trans _ _ _ (norm_single i _) (product _ _ _ _ _ Bnd (err_norm (S i)))) as R.
  apply Qabs_Qle_condition in R.
  pose proof (floor_poly _ T i).
  rewrite (A i). unfold add. rewrite (const_mul _ _ i).
  unfold scale,unit. lra.
Qed.

Definition inv := c (4#3) - c (2#3)*L + c (2#3)*L*H.

Lemma inv_a : inv*a ≡ one.
Proof.
  unfold inv. transitivity (c (4#3) * (a - L*(c (1#2)*(a*(one-H))))).
  - ring.
  - rewrite Arec at 1. ring.
Qed.

Lemma inv_H : inv*H ≡ L*(c (3#2)*inv-one).
Proof.
  assert (HH : H ≡ L * (c (3#2)-a)) by (rewrite delay_mul; reflexivity).
  transitivity (L*(c (3#2)*inv-inv*a)); [rewrite HH; ring|rewrite inv_a; ring].
Qed.

Definition W l := c (tau l)*inv+c 2*L*(c (3#2)*inv-one)+
   (c (5*l)-H*c l-C*c (1-2*l)).
Definition R l := c (tau l)*inv+L*(c (5*l-2)-H*c l+C*c (2*l))+
   c 2*L*(inv-L*(c (3#2)*inv-one)).

Lemma payW l : inv*EW l ≡ W l.
Proof.
  unfold EW,W. transitivity (c (tau l)*inv+c 2*(inv*H)+
    inv*a*(c (5*l)-H*c l-C*c (1-2*l))).
  - ring.
  - rewrite inv_a,inv_H. ring.
Qed.

Lemma payR l : inv*ER l ≡ R l.
Proof.
  unfold ER,V,R. transitivity (c (tau l)*inv+
    L*(inv*a)*(c (5*l-2)-H*c l+C*c (2*l))+c 2*L*(inv-inv*H)).
  - ring.
  - rewrite inv_a,inv_H. ring.
Qed.

Definition Covered b E :=
  exists (k:Q) X, (k<=11)%Q /\ pos X /\
    E ≡ diff b*a*(X-c k*(one-H)).

Lemma cover_W E k B V : (k<=11)%Q ->
  (pnorm 1 V<=40)%Q ->
  forallb (Qle_bool (-73#50)) (psum B (pprod V p)) = true ->
  inv*E ≡ c (3#2)+U*(poly B+poly V*t-c k*(one-H)) ->
  Covered one E.
Proof.
  intros K N T e. exists k, (kernel B V).
  split; [exact K|]. split; [now apply kernel_pos|].
  transitivity (a*(inv*E)).
  - transitivity (inv*a*E); [rewrite inv_a|]; ring.
  - rewrite e. unfold kernel.
    transitivity (a*(c (3#2)*(U*unit)+U*(poly B+poly V*t-c k*(one-H)))).
    + rewrite cancel_unit. ring.
    + unfold U,diff. ring.
Qed.

Lemma expand_C : C ≡ one-L+L*H.
Proof. unfold C,L at 1. rewrite delay_mul. reflexivity. Qed.

Lemma expand_H : H ≡ L*(c (3#2)-a).
Proof. rewrite delay_mul. reflexivity. Qed.

(* Multipliers of (1-H) are chosen so the approximating polynomials
   clear the common 1/25 margin, even in degree four of EW 1 + ER 1. *)
Local Ltac verify_fee k B V :=
  apply (cover_W _ k B V);
  [ vm_compute; discriminate | vm_compute; discriminate
  | vm_compute; reflexivity | ];
  rewrite comm,dist_r,(comm (EW _)),payW;
  try rewrite (comm (ER _)),payR;
  unfold W,R,inv,tau; rewrite !pcons,pnil,<- !delay_mul;
  rewrite expand_C, expand_H, unpole; unfold U; liftq; ring.

Lemma cover_wait E : Wait E -> Covered one E.
Proof.
  destruct 1 as [e []|e []].
  - verify_fee 0 [(-7#6);7#6;(-1#1)] [0;0;1#3;(-7#3);2].
  - verify_fee 4 [25#6;1#2;(-8#3);1] [0;4;(-25#3);1;16#3;(-2#1)].
  - verify_fee 9 [11#6;4#3;(-11#3);1] [0;9;(-41#3);(-2#3);22#3;(-2#1)].
  - verify_fee 1 [(-1#2);3#2;(-1#1)] [0;2;(-1#1);(-3#1);2].
  - verify_fee 4 [23#6;4#3;(-8#3);1] [0;5;(-23#3);(-2#3);16#3;(-2#1)].
  - verify_fee (39#4) [9#4;43#24;(-11#3);1]
      [0;43#4;(-29#2);(-19#12);22#3;(-2#1)].
Qed.

(* The merging denominator factors after multiplying by the conjugate.
   The geometric factor and the remaining factor are both positive. *)
Definition residue := c (1#4)*unit - c (1#2)*(t-L*t).
Definition numerator := one + L*(L*residue).

Lemma residue_pos : pos residue.
Proof.
  assert (F : residue ≡ scale (1#4) unit - scale (1#2) (t-delay t)).
  { unfold residue. rewrite delay_mul,!const_mul. reflexivity. }
  intro i. rewrite (F i).
  unfold sub,add,opp,scale,unit. pose proof (t_all i).
  destruct i as [|i]; cbn [delay]; [lra|pose proof (t_all i); lra].
Qed.

Lemma conjugate : diff a*numerator ≡ one-delay (c (3#4)).
Proof.
  apply cancel_U.
  assert (A : U*numerator ≡ U+c (3#4)*L*L-c (1#2)*L*L*a).
  { unfold numerator,residue. rewrite unpole.
    transitivity (U + L*L*(c (1#4)*(U*unit)-c (1#2)*(U*U*t))).
    - unfold U. ring.
    - rewrite cancel_unit. ring. }
  transitivity (diff a * (U*numerator)); [ring|].
  rewrite A, <-delay_mul.
  transitivity (U*(one-L*c (3#4))-L*(D*a-(c (3#4)+c (1#2)*L*L*a*a))).
  - unfold U,diff,D. ring.
  - rewrite quadratic. ring.
Qed.

Lemma cover_merge : Covered a EM.
Proof.
  exists 0, (c (5#2)*numerator*geom (3#4)).
  split; [lra|]. split.
  - apply mul_pos.
    + apply mul_pos; [apply const_pos; lra|].
      unfold numerator,one. apply plus_pos; [apply const_pos; lra|].
      apply mul_pos; [apply lag_pos|]. apply mul_pos; [apply lag_pos|apply residue_pos].
    + intro i. induction i; cbn [geom]; lra.
  - unfold EM. transitivity (c (5#2)*a*((diff a*numerator)*geom (3#4))).
    + rewrite conjugate,geometric. ring.
    + ring.
Qed.

Lemma cover {b E} : Delete b E -> Covered b E.
Proof. destruct 1; [now apply cover_wait|apply cover_merge]. Qed.

Theorem early (P b E : ser) (i:nat) : Low27.Delete b E ->
  (let G:=P*diff b in let A:=G*a in
   forall j, (j<=i)%nat -> (0<=A j /\ 0<=(A*H)%fps j /\ 0<=(A*(one-H))%fps j)%Q) ->
  GlueSigns27.Early P (P*diff b) E i.
Proof.
  intros D Sgn. split; [exact Sgn|].
  set (G:=P*diff b). set (A:=G*a).
  destruct (cover D) as [k [X [K [T F]]]].
  assert (Eq : P*E ≡ X*A-c k*(A*(one-H))).
  { unfold A,G. rewrite F. ring. }
  assert (AX : (0<=(X*A)%fps i)%Q).
  { apply pos_limited; [exact T|intros j J; exact (proj1 (Sgn j J))]. }
  pose proof (proj2 (proj2 (Sgn i (le_n i)))) as W0.
  assert (K1:(k<=74)%Q) by lra.
  pose proof (Qmult_le_compat_r _ _ _ K1 W0) as KW.
  assert (pay : ((P*E)%fps i == (X*A)%fps i-k*(A*(one-H))%fps i)%Q).
  { rewrite (Eq i). unfold sub,add,opp. rewrite (const_mul _ _ i). reflexivity. }
  change (0<=(P*E)%fps i+74*(A*(one-H))%fps i)%Q.
  change (k*(A*(one-H))%fps i<=74*(A*(one-H))%fps i)%Q in KW.
  lra.
Qed.

End Early27.

Module Late27.
(* Late branch, fibdec_realshift.md §5.  The sign-change location does not
   have to be integral: it suffices that every negative entry propagates. *)
Import QArith Qabs Lqa Lia.
Import Series27 Wave27 HAlg27 H27.
Local Open Scope Q_scope.

Definition debt (x:Q) := if Qle_bool 0 x then 0 else -x.

Lemma debt_cases x : (0<=x /\ debt x == 0) \/ (x<=0 /\ debt x == -x).
Proof.
  unfold debt. destruct (Qle_bool 0 x) eqn:E.
  - left. apply Qle_bool_iff in E. split; [exact E|reflexivity].
  - right. assert (~ 0<=x) by (intro T; apply Qle_bool_iff in T; congruence).
    split; [lra|reflexivity].
Qed.

(* At index j, both sums only include terms strictly before j. *)
Fixpoint mass (G:ser) (j:nat) : Q :=
  match j with O => 0 | S n => mass G n + debt (G n) end.
Fixpoint moment (G:ser) (j:nat) : Q :=
  match j with O => 0 | S n => moment G n + mass G (S n) end.

Lemma moments (G:ser) (grow:forall n, 0<=G n \/ G (S n)<=(23#20)*G n) j :
  mass G j <= (20#3)*debt (G j) /\ moment G j <= 52*debt (G j).
Proof.
  induction j as [|n IH].
  - cbn [mass moment]. destruct (debt_cases (G O)); split; lra.
  - change (mass G n + debt (G n) <= (20#3)*debt (G (S n)) /\
            moment G n + (mass G n + debt (G n)) <= 52*debt (G (S n))).
    assert ((23#20)*debt (G n) <= debt (G (S n))).
    { destruct (debt_cases (G n)), (debt_cases (G (S n))), (grow n); lra. }
    assert (0 <= debt (G n)) by (destruct (debt_cases (G n)); lra).
    split; lra.
Qed.

Lemma geom_step (G:ser) n :
  mul (geom 1) G (S n) == G (S n) + mul (geom 1) G n.
Proof.
  assert (A : same (tail (geom 1)) (geom 1)).
  { intro k. change (1*geom 1 k == geom 1 k). ring. }
  change (1*G (S n) + mul (tail (geom 1)) G n == G (S n)+mul (geom 1) G n).
  rewrite (mul_respects _ _ A _ _ (reflexivity G) n). ring.
Qed.

Lemma fee (x y p q b:Q) : p<=y<=q+b ->
  p*x - (q-p)*debt x - b*debt x <= x*y.
Proof. intro Y. destruct (debt_cases x); nra. Qed.

(* A lower bound on an affine-envelope convolution.  The lower envelope
   needs only the signed sum; the upper one costs mass and moment. *)
Lemma envelope (G:ser) (p b:Q) n (F:ser) (q:Q) :
  (forall k, p<=F k<=q+b*qnat (S k)) ->
  p*mul (geom 1) G n - (q-p)*mass G (S n) - b*moment G (S n)
    <= mul G F n.
Proof.
  revert F q. induction n as [|n IH]; intros F q B.
  - pose proof (B O) as Y. change (p<=F O<=q+b*1) in Y.
    pose proof (fee (G O) (F O) p q b ltac:(lra)).
    change (p*(1*G O) - (q-p)*(0+debt (G O)) - b*(0+(0+debt (G O))) <= G O*F O).
    lra.
  - pose proof (B O) as Y. change (p<=F O<=q+b*1) in Y.
    pose proof (fee (G (S n)) (F O) p q b ltac:(lra)).
    specialize (IH (tail F) (q+b)).
    assert (B' : forall k, p<=tail F k<=q+b+b*qnat (S k)).
    { intro k. unfold tail. specialize (B (S k)). rewrite qnat_step in B. lra. }
    specialize (IH B'). rewrite geom_step, (split_r G F n).
    change (p*(G (S n)+mul (geom 1) G n) -
             (q-p)*(mass G (S n)+debt (G (S n))) -
             b*(moment G (S n)+(mass G (S n)+debt (G (S n)))) <=
             G (S n)*F O + mul G (tail F) n).
    lra.
Qed.

Lemma mul_opp (G F:ser) n : mul G (opp F) n == -mul G F n.
Proof.
  revert G. induction n; intro G; cbn [mul].
  - unfold opp. ring.
  - rewrite (IHn (tail G)). unfold opp. ring.
Qed.

Lemma H_box k : -(3#4)<=tail H k<=(3#4).
Proof. apply Qabs_Qle_condition. apply H_bound. Qed.

Theorem late_bounds (i:nat) (G:ser)
    (neg:forall j,(S i<=j)%nat -> G j<=0)
    (grow:forall n, 0<=G n \/ G (S n)<=(23#20)*G n)
    (bal:forall j,(S i<=j)%nat -> G j+(1#25)*mul (delay (geom 1)) G j<=0) :
  forall j,(S i<=j)%nat ->
    1000*G j<=mul G J j /\
    29*G j<=mul G H j<= -29*G j /\
    (forall D:ser, (forall l,0<=D (S l)<=4) -> -(9#2)<=D O<=4 ->
      (171*G j<=mul G D (pred j) /\
       (0<=D O -> 27*G j<=mul G D (pred j)))).
Proof.
  intros [|n] N; [lia|].
  specialize (neg _ N). specialize (bal _ N).
  change (G (S n)+(1#25)*(0*G (S n)+mul (geom 1) G n)<=0) in bal.
  pose proof (moments G grow (S n)) as T.
  assert (E : debt (G (S n)) == -G (S n)) by (destruct (debt_cases (G (S n))); lra).
  rewrite E in T.
  split.
  - rewrite (split_r G J n), J0.
    pose proof (envelope G 0 4 n (tail J) 24 (fun k => J_bound (S k))).
    lra.
  - split.
    + rewrite (split_r G H n).
      assert (H0 : H O == 0) by reflexivity. rewrite H0.
      assert (B : forall k, -(3#4)<=tail H k<=(3#4)+0*qnat (S k)).
      { intro k. pose proof (H_box k). lra. }
      assert (C : forall k, -(3#4)<=opp (tail H) k<=(3#4)+0*qnat (S k)).
      { intro k. unfold opp. pose proof (H_box k). lra. }
      pose proof (envelope G (-(3#4)) 0 n (tail H) (3#4) B) as Lb.
      pose proof (envelope G (-(3#4)) 0 n (opp (tail H)) (3#4) C) as Ub.
      rewrite mul_opp in Ub. split; lra.
    + intros D P D0. cbn [pred]. split.
      * assert (B : forall k, -(9#2)<=D k<=4+0*qnat (S k)).
        { intros [|k]; [lra|specialize (P k); lra]. }
        pose proof (envelope G (-(9#2)) 0 n D 4 B). lra.
      * intro Z. assert (B : forall k, 0<=D k<=4+0*qnat (S k)).
        { intros [|k]; [lra|specialize (P k); lra]. }
        pose proof (envelope G 0 0 n D 4 B). lra.
Qed.

End Late27.

Module Fee27.
(* Quotient bounds for the seven offsets. All identities and estimates are
   on formal series, using the already certified t=(a-1)/(1-L)^2. *)
Import Lia QArith Lqa Qabs.
Import Series27 Transfer27 Low27 HAlg27 H27.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Open Scope fps_scope.

Definition ones : ser := fun _ => 1.
Lemma unit : U*ones ≡ one.
Proof.
  transitivity (ones - delay ones); [rewrite <-delay_mul; unfold U; ring|].
  intros [|i]; reflexivity.
Qed.

Definition rstep x := one + delay (a*x).
Definition R := fixed rstep.

Lemma R_eq : R ≡ one + L*(a*R).
Proof.
  assert (G : guarded rstep).
  { intros n p q P [|i] K; [reflexivity|].
    unfold rstep,add. cbn [delay]. f_equal.
    apply (mul_prefix n); [intros j _; reflexivity|exact P|lia]. }
  rewrite delay_mul. intro i. unfold R at 1. rewrite (unfold_fixed _ G). reflexivity.
Qed.

Lemma inverse : diff a * R ≡ one.
Proof.
  unfold diff. transitivity (R - L*(a*R)); [ring|rewrite R_eq at 1; ring].
Qed.

Lemma rational :
  U*(one-c (3#4)*L) ≡ (U+c (3#4)*L*L-c (1#2)*L*L*a)*diff a.
Proof.
  transitivity ((U+c (3#4)*L*L-c (1#2)*L*L*a)*diff a +
    L*(D*a-(c (3#4)+c (1#2)*L*L*a*a))).
  - unfold D,diff,U. ring.
  - rewrite quadratic. ring.
Qed.

Lemma recurrence : R ≡ c (3#4)*(L*R)+one+
   L*(L*(c (1#4)*ones - c (1#2)*(t-L*t))).
Proof.
  assert (F : (one-c (3#4)*L)*R ≡ one+
    L*(L*(c (1#4)*ones - c (1#2)*(t-L*t)))).
  { apply cancel_U. rewrite assoc, rational, <-assoc, inverse, unpole.
    transitivity (U + L*L*(c (1#4)*(U*ones) - c (1#2)*(U*U*t))).
    - rewrite unit. ring.
    - unfold U. ring. }
  transitivity (c (3#4)*(L*R) + (one-c (3#4)*L)*R); [ring|rewrite F; ring].
Qed.

Local Close Scope fps_scope.

Lemma R_bound i : 0<=R i<=8#5.
Proof.
  induction i as [|i IH]; [change (0<=1<=8#5); lra|].
  pose proof recurrence as F. rewrite !delay_mul,!const_mul in F.
  rewrite (F (S i)). unfold sub,add,opp,scale,ones,one. cbn [delay constant].
  destruct i as [|i]; [cbn [delay]; lra|].
  cbn [delay]. pose proof (t_all i).
  destruct i as [|i]; [cbn [delay]; lra|].
  cbn [delay]. pose proof (t_all i). lra.
Qed.

Local Open Scope fps_scope.

Definition DM := c (5#2)*(a*R).
Lemma merge : EM ≡ diff a*DM.
Proof.
  unfold EM,DM. transitivity (c (5#2)*a*(diff a*R)); [rewrite inverse|]; ring.
Qed.
Lemma merge_ok i : (0<=DM i<=4)%Q.
Proof.
  pose proof (R_bound (S i)) as P.
  pose proof R_eq as F. rewrite delay_mul in F. rewrite (F (S i)) in P.
  unfold DM. rewrite (const_mul _ _ i). unfold scale.
  unfold add,one in P. cbn [constant delay] in P. lra.
Qed.

Lemma drop_L x y : L*x ≡ L*y -> x ≡ y.
Proof. rewrite !delay_mul. intros F i. exact (F (S i)). Qed.

Lemma linH : H ≡ L*(c (3#2)-a).
Proof. rewrite delay_mul. reflexivity. Qed.

Lemma cross : L*a*H ≡ L*a-c 2*(a-c (3#4)).
Proof. rewrite Arec at 3. ring. Qed.

Lemma shift_t : t ≡ c (-1#4) + L*tail t.
Proof. rewrite delay_mul. intros [|i]; [reflexivity|].
  unfold add,tail. cbn [constant delay]. ring.
Qed.

Definition DW l := c (3#2)*ones-one +
    (t - c 3*(L*t) + c 2*(L*(L*t))) + c 2*(c l*(tail t-L*t)).

Definition DR l := one + L - c 5*c l +
    c 2*(c l*t) - c 2*(L*t) + c 4*(L*(L*t)) -
    c 2*(c l*(L*(L*t))) -
    c 2*(L*(L*(L*t))).

Lemma wait_eq l : EW l ≡ diff one*DW l.
Proof.
  apply drop_L. unfold EW,tau.
  rewrite !minus_c,!times_c.
  transitivity (L*(one-c (11#2)*c l+c 2*H) + L*a*c 5*c l -
    (L*a*H)*c l-(L*a*C)*(one-c 2*c l)).
  - ring.
  - rewrite cross,<-Hrec,linH,unpole.
    unfold DW,diff.
    transitivity (c (3#2)*L*(U*ones)-L*U+
      L*U*(t-c 3*(L*t)+c 2*(L*(L*t))) +
      c 2*c l*U*(t+c (1#4)-L*L*t)).
    + rewrite unit. unfold U. ring.
    + assert (F : t+c (1#4) ≡ L*tail t) by (rewrite shift_t at 1; ring).
      rewrite F. unfold U. ring.
Qed.

Lemma prepay_eq l : ER l ≡ diff one*DR l.
Proof.
  unfold ER,tau,V. rewrite !minus_c,!times_c.
  transitivity (one-c (11#2)*c l + L*a*(c 5*c l-c 2) -
    (L*a*H)*c l + (L*a*C)*c 2*c l + c 2*L*(one-H)).
  - ring.
  - rewrite cross,<-Hrec,linH,unpole. unfold DR,diff,U. ring.
Qed.

Local Close Scope fps_scope.

(* Keep the small positive endpoint in the original polynomial bound:
   the rounded uniform bound H27.t_tail would be too coarse here. *)
Lemma residual i : -(126#1000)<=t (S i)<=11#1000.
Proof.
  pose proof (Qle_trans _ _ _ (HNorm27.norm_single (S i) err)
    (err_norm (S (S i)))) as P.
  apply Qabs_Qle_condition in P. unfold err,sub,add,opp in P.
  pose proof (HCert27.ptail i). lra.
Qed.

Lemma w_at l i : DW l (S (S (S i))) ==
  (3#2)+t (S (S (S i))) - 3*t (S (S i)) + 2*t (S i)
  +2*l*(t (S (S (S (S i))))-t (S (S i))).
Proof.
  assert (F : DW l ≡ (c (3#2)*ones-one +
    (t - c 3*delay t + c 2*delay (delay t)) +
    c 2*(c l*(tail t-delay t)))%fps).
  { unfold DW. rewrite !delay_mul. reflexivity. }
  rewrite !(const_mul l),!const_mul in F. rewrite (F _). unfold sub,add,opp,scale,ones,one,tail.
  cbn [constant delay]. ring.
Qed.

Lemma r_at l i : DR l (S (S (S i))) ==
  2*l*t (S (S (S i))) - 2*t (S (S i)) + (4-2*l)*t (S i) - 2*t i.
Proof.
  assert (F : DR l ≡ (one + L - c 5*c l +
    c 2*(c l*t) - c 2*delay t + c 4*delay (delay t) -
    c 2*(c l*delay (delay t)) - c 2*delay (delay (delay t)))%fps).
  { unfold DR. rewrite !delay_mul. reflexivity. }
  rewrite !(const_mul l),!const_mul in F. rewrite (F _).
  unfold sub,add,opp,scale,L,one. cbn [constant delay]. ring.
Qed.

Definition bounds (p : ser) :=
  (forall j, 0<=p (S j)<=4) /\ (-(9#2)<=p O<=4).

Ltac estimate i :=
  pose proof (t_all i);
  pose proof (residual i);
  pose proof (residual (S i));
  pose proof (residual (S (S i)));
  pose proof (residual (S (S (S i)))).

Lemma wait_0 l : l=0 \/ l=1 -> bounds (DW l).
Proof.
  intros [-> | ->].
  all: split; [intros [|[|i]]|].
  all: try (rewrite w_at; estimate i; lra).
  all: split; vm_compute; discriminate.
Qed.

Lemma wait_r l m : l=0 \/ l=1 -> m=0 \/ m=1 -> bounds (add (DW l) (DR m)).
Proof.
  intros [-> | ->] [-> | ->].
  all: split; [intros [|[|i]]|].
  all: try (unfold add; rewrite w_at,r_at; estimate i; lra).
  all: split; vm_compute; discriminate.
Qed.

Local Open Scope fps_scope.

Lemma wait_bundle l e : l=0%Q \/ l=1%Q -> Prepay e ->
  exists D, EW l+e ≡ diff one*D /\ bounds D.
Proof.
  intros B [].
  - exists (DW l). split; [rewrite wait_eq; ring|now apply wait_0].
  - exists (DW l+DR 0). split; [rewrite wait_eq,prepay_eq; ring|].
    apply wait_r; auto.
  - exists (DW l+DR 1). split; [rewrite wait_eq,prepay_eq; ring|].
    apply wait_r; auto.
Qed.

Theorem fee {b E} : Low27.Delete b E ->
  exists D:ser, E ≡ Transfer27.diff b * D /\
    (forall j, (0<=D (S j)<=4)%Q) /\ (-(9#2)<=D O<=4)%Q /\
    (GlueSigns27.regular E -> (0<=D O)%Q).
Proof.
  intro K.
  assert (F : exists D, E ≡ diff b*D /\ bounds D).
  { destruct K as [e W|].
    - destruct W; apply wait_bundle; auto.
    - exists DM. split; [apply merge|]. split; [intros; apply merge_ok|].
      pose proof (merge_ok O). lra. }
  destruct F as (D0 & A & B & P). exists D0.
  split; [exact A|]. split; [exact B|]. split; [exact P|].
  intros N.
  assert (S0:(0<=E O)%Q).
  { destruct N as [-> | [-> | ->]]; vm_compute; discriminate. }
  specialize (A O). change (E O == (1 + -(b O*0))*D0 O)%Q in A. lra.
Qed.

End Fee27.

Module Apply27.
Import QArith Lqa ZArith Lia.
Import Series27 Transfer27 Cone27 Wave27 Wave2_27 D27 HRational27 Cases27.
Import Low27 Scale27 GlueLedger27 GlueSigns27 GlueScan27 GlueTable27.
Local Open Scope Q_scope.

Definition passed G t (k:nat) := forall j,
  sg (late k)*(t-offset k-qn j)<=0 -> sg (late k)*mul G (mask k) j<=0.
Definition tests G t := forall k, (k<8)%nat -> passed G t k.

Definition cert u b h l d k :=
  exists R w S0 sigma, pos (mul (power u) R) /\
  theta (dilate (100#151) R) ≡ mul w (dilate (100#151) R) /\
  answer (late k) h l (d-offset k) Cases27.V w S0 /\ 0 < sigma /\
  (dilate (100#151) R*S0 ≡ constant sigma*dilate (100#151) (test*D0 b k))%fps.

Lemma tested u b h l d k : h*qn u==1 -> 0<h -> cert u b h l d k ->
  passed (mul (mul test (power u)) (diff b)) (qn u*l+d) k.
Proof.
  intros I K (R & w & S0 & sigma & P & E & B & F & M) j J0.
  assert (Y: ((test*power u)*diff b*mask k ≡ power u*(test*D0 b k))%fps)
    by (unfold D0;ring).
  rewrite (Y j). eapply test_response; eauto. lra.
Qed.

Lemma qmono i j : (i<=j)%nat -> qn i <= qn j.
Proof. intro K. unfold qn. rewrite <- Zle_Qle. lia. Qed.

Lemma Hshift P : (P*H ≡ delay (P*h0))%fps.
Proof.
  change (mul P (delay h0)≡delay (mul P h0)).
  rewrite <- !delay_mul. ring.
Qed.

Ltac specialize_test T k X :=
  pose proof (T k%nat ltac:(lia)) as X;
  unfold passed in X; cbn [sg late offset mask] in X.

Lemma early_at (G:ser) t i :
  tests G t -> qn i<=t-(99#100) ->
  (let A0:=G*a in forall j, (j<=i)%nat ->
    (0<=A0 j /\ 0<=(A0*H)%fps j /\ 0<=(A0*(one-H))%fps j)%Q)%fps.
Proof.
  intros T K.
  specialize_test T 2%nat A2. specialize_test T 3%nat A3. specialize_test T 4%nat A4.
  intros A0 j I. pose proof (qmono _ _ I).
  specialize (A2 j ltac:(lra)). specialize (A4 j ltac:(lra)).
  unfold A0. rewrite (assoc G a (one-H)%fps j) in A4.
  split;[lra|]. split; [|lra].
  rewrite (Hshift _ j). destruct j as [|j]; [change (0<=0);lra|].
  rewrite qnS in *. specialize (A3 j ltac:(lra)).
  rewrite (assoc G a h0 j) in A3. change (0<=mul (mul G a) h0 j). lra.
Qed.

Lemma nonpos (G:ser) t :
  tests G t -> forall j, t<=qn j -> G j<=0 /\ mul G H (S j)<=0.
Proof.
  intros T j K. specialize_test T 0%nat A0. specialize_test T 1%nat A1.
  specialize (A0 j ltac:(lra)). specialize (A1 j ltac:(lra)).
  assert (E:(G*one≡G)%fps) by ring. rewrite (E j) in A0.
  rewrite (Hshift _ (S j)). change (G j<=0 /\ mul G h0 j<=0). split;lra.
Qed.

Lemma growth (G:ser) t :
  tests G t -> forall n, 0<=G n \/ G (S n)<=(23#20)*G n.
Proof.
  intros T n. destruct (Qlt_le_dec (t-(99#100)) (qn n)) as [Z|Z].
  - right. specialize_test T 6%nat A6.
    specialize (A6 (S n) ltac:(rewrite qnS; lra)).
    assert (E:(G*(one-constant (23#20)*L) ≡ G-constant (23#20)*(L*G))%fps) by ring.
    rewrite (E _) in A6. unfold sub,add,opp in A6.
    rewrite (const_mul _ _ _) in A6. unfold scale in A6. rewrite (delay_mul _ _) in A6.
    cbn [delay] in A6. lra.
  - left. specialize_test T 5%nat A5.
    specialize (A5 n ltac:(lra)). assert (E:(G*one≡G)%fps) by ring.
    rewrite (E _) in A5. lra.
Qed.

Lemma balance (G:ser) t :
  tests G t -> forall j, t<=qn j -> G j+(1#25)*mul (delay (geom 1)) G j<=0.
Proof.
  intros T j K. specialize_test T 7%nat A7. specialize (A7 j ltac:(lra)).
  assert (E:(G*(one+constant (1#25)*L*geom 1) ≡ G+constant (1#25)*(delay (geom 1)*G))%fps).
  { rewrite <-delay_mul. ring. }
  rewrite (E _) in A7. unfold add in A7.
  rewrite (const_mul _ _ _) in A7. unfold scale in A7. lra.
Qed.

Lemma late_at {P b E i t} :
  Delete b E -> tests (mul P (diff b)) t -> t<=qn (S i) ->
  Late P (mul P (diff b)) E i.
Proof.
  set (G:=mul P (diff b)). intros D T K.
  assert (N: forall j, (S i<=j)%nat -> G j<=0 /\ mul G H (S j)<=0).
  { intros j J. apply (nonpos _ _ T). eapply Qle_trans;[exact K|now apply qmono]. }
  pose proof (Late27.late_bounds i G (fun j X=>proj1 (N j X))
    (growth _ _ T) (fun j X=>balance _ _ T j (Qle_trans _ _ _ K (qmono _ _ X)))) as B.
  exists 1000,(fun _:nat=>0). split;[lra|]. split;[reflexivity|]. split.
  - intros j J. unfold reserve_at. destruct (N j J), (N (S j) ltac:(lia)).
    repeat split;lra.
  - split;[intros j J;apply (proj1 (B j J))|].
    destruct (N _ (le_n _)) as [Z _].
    destruct (B _ (le_n _)) as [_ [M F]].
    destruct (Fee27.fee D) as (A0 & A1 & A2 & A3 & A4).
    destruct (F A0 A2 A3) as [X Y]. cbn [pred] in X,Y.
    assert (EQ: mul P E i==mul G A0 i).
    { assert (U:(P*E ≡ G*A0)%fps) by (unfold G;rewrite A1;ring). apply U. }
    split;[exact Z|]. split;[lra|]. split.
    + unfold margin,toll_at. split;lra.
    + intro R. specialize (Y (A4 R)). unfold margin,toll_at. split;lra.
Qed.

Theorem split_at {P b E} t :
  Delete b E -> tests (mul P (diff b)) t -> full P b E.
Proof.
  intros D T i. destruct (Qlt_le_dec (t-(99#100)) (qn i)).
  - right. apply (late_at D T). rewrite qnS. lra.
  - left. apply Early27.early; [exact D|]. eapply early_at;eassumption.
Qed.

End Apply27.
