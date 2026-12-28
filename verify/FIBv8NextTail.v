(* #32. Root certificates and large-order deletions. *)
From Coq Require Lia ZArith QArith Lqa List Qabs Uint63 Bool Arith.
From BusyCoq Require Individual62.
From BusyCoq Require Import FIBv8NextScan FIBv8Scan FIBv8Root FIBv8Large FIBv8Middle FIBv8NextMesh FIBv8Small.

Module RootBegin32.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Star27 Machine32 Init32 Clock32 Marks32 ListNotations.
Import Series27 Transfer27 Birth27 Low27 Cone27 Window27 Trace32.
Local Notation q := inject_Z.
Local Notation row := Star27.C.
Local Notation cst := constant.
Local Open Scope Q_scope.

Import Series32.
Local Open Scope Z_scope.

Import Laws32.
Local Open Scope Q_scope.
Definition Startup m (U:ser) :=
  forall (y:Z) (r:ser), legal y -> (2000<=y)%Z ->
    r O == q y-12 -> q y/2-24 <= r 1%nat ->
    Pass (r-cst 60-cst 100000*U)%fps -> known m y r.
End RootBegin32.

Module RootPlan32.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Star27 Machine32 Init32 Clock32 Marks32 ListNotations.
Import Series27 Transfer27 Birth27 Low27 Cone27 Window27 Trace32.
Local Notation q := inject_Z.
Local Notation row := Star27.C.
Local Notation cst := constant.
Local Open Scope Q_scope.

Import Series32.
Local Open Scope Z_scope.

Import Laws32.
Local Open Scope Q_scope.

Import Live32 Plan32 RootBegin32.
Import HRoot27 HSigns27 HPlan27.
Definition launch s :=
  ((cst 100000*U+s-J-cst 60-cst (9#4)*L*U)*(one-L))%fps.

Section RootPlan.
Variable sig : Signs.
Hypothesis early : forall s, tips s -> Pass (launch s).
Hypothesis shift : Pass (cst 18*Db-a*LK)%fps.

Lemma cover : Pass U /\ 1 <= U O.
Proof. split; [apply unlag, pw; auto|coefficient (U O); lra]. Qed.

Lemma mid1 y c e :
  mid (cst y) (cst c) (cst e) 1%nat == (3#2)*y+(9#4)*c.
Proof.
  unfold mid,add. cbn [mul constant tail].
  coefficient (K O). coefficient (K 1%nat).
  coefficient (U O). coefficient (U 1%nat). coefficient (L O).
  coefficient (L 1%nat). ring.
Qed.

Lemma tip1 w : tips w -> w O <= 1 /\ 0 <= w 1%nat.
Proof. intros [|l []]; split; vm_compute; discriminate. Qed.

Lemma begin m (A:Startup m U) r y v t : Past r -> send r y v t ->
  Streams.tl r=bare -> legal y -> (2000<=y)%Z -> known m y (F r-J)%fps.
Proof.
  intros P E B I Y0.
  assert (Z0 : F r O == q y).
  { transitivity (q (2*y)*(1#2)); [|rewrite inject_Z_mult; unfold inject_Z; ring].
    apply (HPlan27.deliver _ _ (Streams.tl r)).
    destruct E; cbn [drive Streams.tl].
    - replace (2*(6*n))%Z with (12*n)%Z by lia. constructor; auto.
    - replace (2*(6*n+4-4*l))%Z with (12*n+8-8*l)%Z by lia. constructor; auto. }
  apply A; auto.
  - unfold sub, add, opp. rewrite Z0. coefficient (J O). ring.
  - destruct r as [[d g c] [[e h p] s]].
    destruct (root_data Clock32.correct _ _ _ _ _ _ _ P) as (M & C0 & _).
    cbn [F] in Z0 |- *. unfold add at 1 in Z0. rewrite mid0 in Z0.
    set (w:=select (2*d+g-c) (Sweep.dim (row e h p >> s))) in *.
    assert (D : tips w) by apply selection.
    unfold sub,add,opp. rewrite mid1.
    coefficient (J 1%nat). destruct (tip1 _ D). rewrite <- Z0.
    unfold Qdiv. change (/2) with (1#2). lra.
  - destruct r as [[d g c] [[e h p] s]].
    destruct (root_data Clock32.correct _ _ _ _ _ _ _ P) as (M & C0 & _).
    cbn [F]. set (w:=select (2*d+g-c) (Sweep.dim (row e h p >> s))).
    assert (D : tips w) by apply selection.
    eapply pass_eq with (p:=(U*cst (Y (2*d+g-c)-200000)+
      (cst 100000*U+w-J-cst 60-cst (9#4)*L*U)+
      U*(L*cst ((9#4)*(q c+1)))+K*cst (q e))%fps).
    + unfold mid. cbn [Sweep.dim]. liftq. ring.
    + apply pass_add; [apply pass_add; [apply pass_add|]|].
      * apply pass_mul; [apply (proj1 cover)|apply const_pos; lra].
      * apply unlag, early; auto.
      * apply pass_mul; [apply (proj1 cover)|apply mul_pos; [apply lag_pos|apply const_pos; lra]].
      * apply pass_mul; [apply pk; auto|apply const_pos; lra].
Qed.

Theorem realize m : Startup m U -> plan m F LK.
Proof.
  intro startup. constructor.
  - now apply begin.
  - intros; eapply HPlan27.deliver; eauto.
  - now apply pLK.
  - reflexivity.
  - intros; apply (paid _ _ _ _ _ _ sig); auto.
  - intros; apply (hold_ok Clock32.correct); auto.
  - intros r t k b P H K B G.
    destruct (fuse_ok Clock32.correct ltac:(change (0<=18); lra) shift r t k b sig P H K B G)
      as (X & D & E & R & _).
    exists X. auto.
Qed.

End RootPlan.
End RootPlan32.

Module RootSigns32.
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
Import Series32 RootBegin32 RootPlan32.
Local Open Scope fps_scope.

(* The two differences from #27 are the blank-tail bill J and the
   coefficient 18 instead of 108 in the accumulated shift budget. *)
Definition Ninitial t :=
  (((cst 100000-cst (9#4)*L)*up + t-cst 60*den0)*(one-L)*(one-L)
    -den0*Jnumer)*(one-L).

Lemma init_eq s t : den0*s ≡ t ->
  fac 1*fac 1*(den0*launch s) ≡ Ninitial t.
Proof.
  intro E. unfold Ninitial,launch. rewrite <- E, <- J_num, <- dU, factor.
  change (cst 1) with one. ring.
Qed.

Lemma check_shift : pos (tuned (cst 18*Db-a*LK)).
Proof. HMain27.basic (cst 18*sb-a*L*kp). Qed.

Ltac start_case t :=
  eapply sound;
    [eapply valid_same; [eapply numerator; eapply (init_eq _ t); first [apply dpre|ring]
      |apply valid_mult; [apply valid_main|unfold Ninitial,Jnumer,prescaled,lshift; evaluate]]
    |vm_compute; reflexivity].
Lemma check_launch s : tips s -> pos (tuned (launch s)).
Proof.
  intros [|l []].
  - start_case zero.
  - start_case (prescaled zero).
  - start_case (prescaled one).
Qed.
Local Close Scope fps_scope.

Theorem enhanced : Enhanced.
Proof.
  intro u. destruct (le_dec u 300).
  - apply HLow27.enhanced_low; assumption.
  - apply Launch27.enhanced_high; lia.
Qed.

Theorem cover : Pass U /\ 1 <= U O.
Proof. apply RootPlan32.cover, HRealize27.signs, enhanced. Qed.

Theorem realize m : Startup m U -> Plan32.plan m HPlan27.F LK.
Proof.
  apply RootPlan32.realize.
  - apply HRealize27.signs, enhanced.
  - intros s T0. apply regular_pass; [apply enhanced|now apply check_launch].
  - apply regular_pass; [apply enhanced|exact check_shift].
Qed.
End RootSigns32.

Module Join32.
Import Individual62.
Import Laws32 Rates32 Ledger32 HRoot27.
Theorem enough d :
  tariff d U -> charges d -> safety -> ~halts Machine32.machine32 c0.
Proof.
  intros A0 B S0. destruct RootSigns32.cover as [P R].
  eapply Assembly32.by_plan; [exact (complete A0 B P R)| |exact WallClose32.wall|exact S0].
  apply RootSigns32.realize. intros x r. exact (reserve A0).
Qed.
End Join32.

Module Export HighLedger32.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Star27 Machine32 Init32 Clock32 Marks32 ListNotations.
Import Series27 Transfer27 Birth27 Low27 Cone27 Window27 Trace32.
Local Notation q := inject_Z.
Local Notation row := Star27.C.
Local Notation cst := constant.
Local Open Scope Q_scope.
Import Series32.
Local Open Scope Z_scope.
Import Laws32.
Import Levels32.
Import Rates32.
Import Ledger32.
Local Open Scope Q_scope.

Module RootLateEarly32.
Import Wave27 HNorm27 HCert27 HAlg27 H27 Early27.
Local Notation c := constant.
Local Open Scope fps_scope.
Definition prefix_ok G (i:nat) :=
  let A:=G*a in forall j, (j<=i)%nat ->
    (0<=A j /\ 0<=(A*H)%fps j /\ 0<=(A*(one-H))%fps j)%Q.

Lemma early u b E i : Delete b E ->
  prefix_ok (test*power u*diff b) i -> favorable u i b E.
Proof.
  intros D F T (X & D0 & W0 & X0 & D1 & W1 & W2 & A0).
  destruct (cover D) as (k & Y & K & R0 & B).
  assert (W3:pos (W0-c k)).
  { intros [|j]; unfold sub,add,opp; cbn [constant]; [lra|].
    specialize (W1 (S j)). lra. }
  set (A:=test*power u*diff b*a).
  assert (R:Rates32.pr u (diff b*a*T+E) ≡ (X+Y)*A+D0*(A*H)+(W0-c k)*(A*(one-H))).
  { unfold Rates32.pr,A. rewrite A0,B. ring. }
  rewrite (R i). unfold add at 1. apply qplus.
  - apply qplus.
    + apply pos_limited; [apply plus_pos;auto|intros j N; exact (proj1 (F _ N))].
    + apply pos_limited; [auto|intros j N; exact (proj1 (proj2 (F _ N)))].
  - apply pos_limited; [auto|intros j N; exact (proj2 (proj2 (F _ N)))].
Qed.
End RootLateEarly32.

Module RootLateBill32.
Import Wave27 HAlg27 H27 Late27 Series32.
Local Open Scope fps_scope.

Lemma J_formula :
  J ≡ affine - cst 5*Early27.unit - cst (9#2)
       - cst 3*delay t - cst 3*delay (delay t).
Proof.
  apply cancel_U, cancel_U. rewrite <- !delay_mul.
  rewrite (assoc U U),(assoc U U).
  change U with (one-L). rewrite Series32.J_num.
  unfold Series32.Jnumer. rewrite unpole.
  transitivity (U*U*affine - cst 5*U*(U*Early27.unit)
    -U*U*(cst (9#2)+cst 3*(L*t)+cst 3*(L*(L*t)))).
  - rewrite affine_eq, Early27.cancel_unit. unfold U. ring.
  - unfold U. ring.
Qed.

Local Close Scope fps_scope.
Lemma variable_bound j :
  0 <= tail J j - 3*tail H j <= 21+3*qnat (S j).
Proof.
  unfold tail. rewrite (J_formula (S j)). unfold sub,add,opp.
  rewrite !(const_mul _ _ _). unfold affine,scale,Early27.unit.
  cbn [constant delay].
  pose proof (t_all j).
  pose proof (H_box j) as P. unfold tail in P.
  pose proof (qnon (Z.of_nat (S j)) ltac:(lia)) as Y.
  change (0<=qnat (S j)) in Y.
  destruct j as [|j]; cbn [delay]; [split;lra|pose proof (t_all j); split;lra].
Qed.

Lemma jbill (G:ser) n :
  (forall i, 0<=G i \/ G (S i)<=(23#20)*G i) ->
  G n<=0 ->
  12*G (S n)+3*mul G H (S n)+340*G n<=mul G J (S n).
Proof.
  intros R D.
  assert (E : debt (G n) == -G n) by (destruct (debt_cases (G n)); lra).
  pose proof (moments G R n) as M. rewrite E in M.
  pose proof (envelope G 0 3 n (tail J-cst 3*tail H)%fps 21) as F.
  assert (U:forall j,0<=(tail J-cst 3*tail H)%fps j<=21+3*qnat (S j)).
  { intro j. unfold sub,add,opp. rewrite (const_mul 3 _ j).
    unfold scale. exact (variable_bound j). }
  specialize (F U).
  assert (V : (G*(tail J-cst 3*tail H) ≡ G*tail J-cst 3*(G*tail H))%fps) by ring.
  rewrite (V n) in F. unfold sub,add,opp in F.
  rewrite (const_mul _ _ n) in F. unfold scale in F.
  cbn [moment mass] in F. rewrite E in F.
  rewrite (split_r G H n),(split_r G J n).
  coefficient (H O). coefficient (J O). lra.
Qed.
End RootLateBill32.

Module RootLateHistory32.
Export GlueLedger27.RowBill.

Lemma last_bounds {h r a0} : Book h r a0 -> 0<=last_v h<=2.
Proof.
  destruct 1 as [|h r t x v i a0 b K B Z0 [->| ->] U]; cbn [last_v]; unfold inject_Z; split; lra.
Qed.

Record late (G P E : ser) (m:nat) : Prop := {
  neg : forall j, (m<=j)%nat -> G j<=0;
  hneg : forall j, (m<=j)%nat -> mul G H (S j)<=0;
  grows : forall j, (m<=j)%nat -> G (S j)<=G j;
  jbill : forall j, (m<=j)%nat ->
    12*G (S j)+3*mul G H (S j)+340*G j<=mul G J (S j);
  small : 29*G m<=mul G H m;
  fees : (mul G H m<= -(35#8)*G m /\ 171*G m<=mul P E (pred m)) \/
         (mul G H m<= -(142#25)*G m /\ 27*G m<=mul P E (pred m))
}.

Section Bound.
Variables G P E : ser.
Variable m : nat.
Variable A : late G P E m.

Lemma mono j : (m<=j)%nat -> G j <= G m.
Proof.
  induction 1; [apply Qle_refl|].
  eapply Qle_trans; [eapply grows; eauto|assumption].
Qed.

Definition keep (h:list event) := match h with [] | [_] => 0 | _ => 1000 end.
Lemma charge {h r a0} : Book h r a0 -> h<>[] ->
  forall i, (m<=i)%nat ->
  let j := (i+length h)%nat in
  ledger h G i <= q (first h)*G j + 3*mul G H j + keep h*G (pred j).
Proof.
  induction 1 as [|h r t x v b c d B IH X Z V W R]; [contradiction|].
  intros _ i M j. unfold j. rewrite reading. cbn [length]. rewrite Nat.add_succ_r.
  destruct (last_bounds B) as (L0 & L1).
  destruct h as [|[y w u] h].
  - destruct (blank_book B) as (-> & _).
    rewrite no_ledger. cbn [length]. rewrite Nat.add_0_r.
    change (dim bare) with 3%Z. change (last_v []) with 0.
    change (first [Call x v bare]) with x. unfold keep. change (q 3) with 3. lra.
  - specialize (IH ltac:(discriminate) (S i) ltac:(lia)).
    assert (K0: G (S i)<=0) by (eapply neg; eauto; lia).
    assert (K1: mul G H (S i)<=0) by (eapply hneg; eauto).
    pose proof (qle 3 (dim r) (saved_dim B)).
    assert (K2 : mul G H (S i)*(q (dim r)-last_v (Call y w u::h))<=0)
      by (change (q 3) with 3 in *; nra).
    rewrite first_next. cbn [length Nat.eqb] in IH |- *.
    destruct h.
    + assert (N : (1586<=x)%Z) by
        (eapply pair_book; eapply page; eassumption).
      pose proof (qle 1586 x N). change (q 1586) with 1586 in *.
      cbn [length pred keep] in IH |- *. rewrite Nat.add_succ_r,Nat.add_0_r in IH |- *.
      assert (K3 : G (S i)*(q x+last_v [Call y w u])<=1000*G (S i)) by nra.
      lra.
    + pose proof (qnon x ltac:(lia)).
      assert (K3 : G (S i)*(q x+last_v (Call y w u::e::h))<=0) by nra.
      change (keep (Call y w u::e::h)) with 1000 in IH.
      change (keep (Call x v r::Call y w u::e::h)) with 1000.
      cbn [Nat.add pred] in IH |- *. lra.
Qed.

Lemma last_paid {h k gain z r a0} :
  Book h r a0 -> h<>[] -> (0<=k)%Z -> (18*k<=gain)%Z -> (24<=z)%Z ->
  second h gain z ->
  let j:=(m+length h)%nat in
  keep h*G (pred j)+(q gain+(3#4)*q z+last_v h)*G m+
    (2*q k-last_v h)*mul G H m <= (340*G (pred j)+mul P E (pred m)).
Proof.
  intros B N K D Z W j.
  pose proof (neg _ _ _ _ A _ (le_n m)) as L0.
  pose proof (small _ _ _ _ A) as L1.
  destruct (last_bounds B) as (L2 & L3).
  pose proof (qnon _ K) as U0. pose proof (qle _ _ D) as U1.
  rewrite inject_Z_mult in U1. change (q 18) with 18 in U1.
  pose proof (qnon z ltac:(lia)).
  pose proof (fees _ _ _ _ A) as F.
  assert (M1 : -last_v h*mul G H m<= -58*G m) by nra.
  destruct h as [|[x v u] h]; [contradiction|].
  destruct h.
  - change (keep [Call x v u]) with 0.
    replace (pred j) with m by (unfold j; cbn [length]; lia).
    cbn [second label wait_tag fictitious] in W.
    pose proof (qle _ _ (proj1 W)) as V.
    rewrite !inject_Z_plus, !inject_Z_mult, ?inject_Z_plus in V.
    change (q 3) with 3 in V. change (q 4) with 4 in V.
    change (q 0) with 0 in V. change (q 4000) with 4000 in V.
    assert (R : 1000<=q gain+(3#4)*q z) by lra.
    destruct F as [[I J]|[I J]]; destruct (Qlt_le_dec (mul G H m) 0) as [W0|W0].
    + nra.
    + assert (S0 : 511<=q gain+(3#4)*q z-(35#4)*q k) by lra. nra.
    + nra.
    + assert (S0 : 367<=q gain+(3#4)*q z-(284#25)*q k) by lra. nra.
  - change (keep (Call x v u::e::h)) with 1000.
    pose proof (mono (pred j) ltac:(unfold j;cbn [length];lia)).
    destruct F as [[I J]|[I J]]; nra.
Qed.

Lemma account h k gain z r a0 q0 :
  Book h r a0 -> h<>[] -> (0<=k)%Z -> (18*k<=gain)%Z -> (24<=z)%Z ->
  second h gain z -> 54<=q (first h)-q0 ->
  let j:=(m+length h)%nat in
  (G*(bill h+lag (length h)*stub (q gain+(3#4)*q z) (q k)-J))%fps j <=
    mul P E (pred m)+q0*G j.
Proof.
  intros B N K D Z W X j.
  pose proof (charge B N m (le_n _)) as F.
  pose proof (last_paid B N K D Z W) as L0.
  cbv zeta in F,L0. fold j in F,L0.
  pose proof (neg _ _ _ _ A j ltac:(unfold j;lia)) as U0.
  assert (U1 : q (first h)*G j <= q0*G j+12*G j) by nra.
  pose proof (jbill _ _ _ _ A (pred j)
    ltac:(unfold j;destruct h; [contradiction|cbn [length];lia])) as M.
  replace (S (pred j)) with j in M by
    (unfold j;destruct h; [contradiction|cbn [length];lia]).
  assert (R: forall X k,
    (G*(bill h+lag (length h)*stub X k-J))%fps j ==
    ledger h G m+(X+last_v h)*G m+(2*k-last_v h)*(G*H)%fps m-(G*J)%fps j).
  { intros qx qk. exact (tail_cost J h G m qx qk). }
  rewrite R. lra.
Qed.

End Bound.
End RootLateHistory32.
End HighLedger32.

Module RootLateMask32.
Import QArith Qabs Lqa Lia List.
Import Series27 Transfer27 Cone27 Wave27 HNorm27 HCert27 HAlg27 H27.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Open Scope fps_scope.

Definition B := one+c (1#25)*L*geom 1.
Definition X := one-c (23#20)*L.
Definition M := c (142#25)*B+c (1307#2500)*L*X-H.
Definition W := c (35#8)*B-c (23#10)*L*(one-c (24#25)*L)*t-H.

(* Adjacent a^u tests are not needed: the ratio between the two
   deletion axes removes a factor 1-L exactly. *)
Lemma cross :
  diff one*W ≡ c (23#10)*diff a*B+c (83#40)*diff one*B-diff one*H.
Proof.
  assert (G : U*B ≡ one-c (24#25)*L).
  { unfold B,U. transitivity (one-L+c (1#25)*L*((one-delay (c 1))*geom 1)).
    - rewrite <-delay_mul. change (c 1) with one. ring.
    - rewrite geometric. ring. }
  unfold W,diff. rewrite unpole, <-G. unfold U. ring.
Qed.

Local Close Scope fps_scope.
Lemma Bnext n : B (S n) == 1#25.
Proof.
  assert (F : B ≡ (one + c (1#25)*delay (geom 1))%fps)
    by (unfold B; rewrite <-delay_mul; ring).
  rewrite (F _). unfold add. rewrite (const_mul _ _ _). unfold scale.
  change (0+(1#25)*geom 1 n==1#25).
  assert (E:geom 1 n == 1) by (induction n; cbn [geom]; [reflexivity|rewrite IHn;ring]).
  rewrite E. ring.
Qed.

Lemma Ht n : H (S (S (S n))) == -t (S (S n))+2*t (S n)-t n.
Proof.
  assert (F : H ≡ (L*(c (3#2)-(one+t-delay t-delay t+delay (delay t))))%fps).
  { change H with (delay (c (3#2)-a)%fps).
    rewrite <-!delay_mul,unpole. unfold U. ring. }
  rewrite (F _),(delay_mul _ _). unfold sub,opp,add.
  cbn [delay constant one]. ring.
Qed.

Definition good (p:ser) n :=
  let h := -p (S (S n))+2*p (S n)-p n in
  h<=22#100 /\ h+(23#10)*(p (S (S n))-(24#25)*p (S n))<=17#100.

Lemma good_p n : good (poly p) n.
Proof.
  destruct (lt_dec n 40).
  - do 40 (destruct n; [split;vm_compute;discriminate|]). lia.
  - unfold good,poly. rewrite !nth_overflow by (change (length p) with 40%nat; lia).
    split; lra.
Qed.

Lemma close n : -(1#1000)<=t n-poly p n<=1#1000.
Proof.
  apply Qabs_Qle_condition.
  exact (Qle_trans _ _ _ (norm_single n err) (err_norm (S n))).
Qed.

Lemma M_ok n : 0<=M (S (S n)).
Proof.
  destruct n as [|n]; [vm_compute;discriminate|].
  assert (F:M ≡ (c (142#25)*B+c (1307#2500)*delay X-H)%fps)
    by (unfold M;rewrite <-delay_mul;ring).
  rewrite (F _). unfold sub,add,opp. rewrite !(const_mul _ _ _). unfold scale.
  cbn [delay]. rewrite Bnext,Ht.
  assert (V:X (S (S n))==0).
  { unfold X,sub,add,opp. rewrite (const_mul _ _ _). reflexivity. }
  rewrite V. destruct (good_p n) as [P _].
  pose proof (close n). pose proof (close (S n)). pose proof (close (S (S n))). lra.
Qed.
Lemma W_ok n : 0<=W (S (S n)).
Proof.
  destruct n as [|n]; [vm_compute;discriminate|].
  assert (F:W ≡ (c (35#8)*B-c (23#10)*delay (t-c (24#25)*delay t)-H)%fps)
    by (unfold W;rewrite <-!delay_mul;ring).
  rewrite (F _). unfold sub,add,opp. rewrite !(const_mul _ _ _). unfold scale.
  cbn [delay]. rewrite Bnext,Ht. rewrite (const_mul _ _ _). unfold scale. cbn [delay]. destruct (good_p n) as [_ P].
  pose proof (close n). pose proof (close (S n)). pose proof (close (S (S n))). lra.
Qed.
End RootLateMask32.

Module RootLateShift32.
Import QArith Lqa Lia.
Import Series27 Transfer27 Cone27 Wave27 D27 H27 Apply27 RootLateMask32.
Local Open Scope Q_scope.
Local Notation c := constant.

Lemma balance0 {G t i} : tests G t -> t<=qn i -> mul G B i <= 0.
Proof.
  intros T Y. specialize_test T 7%nat U. specialize (U i ltac:(lra)). unfold B. lra.
Qed.
Lemma mask_low (A G:ser) t i :
  tests G t -> qn i < t -> A 1%nat==0 ->
  (forall n, 0<=A (S (S n))) ->
  A O*G (S i)<=mul G A (S i).
Proof.
  intros T N E P. rewrite (split_r G A i).
  assert (F : 0<=mul G (tail A) i).
  { destruct i as [|i].
    - change (0<=G O*A 1%nat). rewrite E. lra.
    - rewrite (split_r G (tail A) i). unfold tail at 1. rewrite E.
      assert (R:0<=mul G (tail (tail A)) i).
      { rewrite (comm _ _ _). apply pos_limited; [exact P|].
        intros j J. specialize_test T 5%nat T0.
        pose proof (qmono _ _ J). rewrite qnS in N.
        specialize (T0 j ltac:(lra)).
        assert (Q:(G*one ≡ G)%fps) by ring. rewrite (Q _) in T0. lra. }
      lra. }
  lra.
Qed.

Lemma wait_shift (P:ser) t i :
  let G := mul P (diff one) in
  tests G t -> tests (mul P (diff a)) t ->
  t<=qn (S i) -> mul G H (S i)<= -(35#8)*G (S i).
Proof.
  intros G T U N. destruct (Qlt_le_dec (qn i) t) as [K|K].
  - pose proof (mask_low W _ _ _ T K ltac:(reflexivity) W_ok) as R.
    assert (E : (G*W ≡ c (23#10)*((P*diff a)*B)+
      c (83#40)*(G*B)-G*H)%fps).
    { unfold G. rewrite <-assoc,cross. ring. }
    rewrite (E _) in R. unfold sub,add,opp in R.
    rewrite !(const_mul _ _ _) in R. unfold scale in R.
    assert (C0 : W O==35#8) by reflexivity. rewrite C0 in R.
    pose proof (balance0 T N). pose proof (balance0 U N). lra.
  - destruct (nonpos _ _ T i K). destruct (nonpos _ _ T _ N). lra.
Qed.

Lemma merge_shift (G:ser) t i :
  tests G t -> t<=qn (S i) -> t-(99#100)<qn i ->
  mul G H (S i)<= -(142#25)*G (S i).
Proof.
  intros T N Y. destruct (Qlt_le_dec (qn i) t) as [K|K].
  - pose proof (mask_low M _ _ _ T K ltac:(reflexivity) M_ok) as R.
    assert (E : (G*M ≡ c (142#25)*(G*B)+
      c (1307#2500)*delay (G*X)-G*H)%fps).
    { unfold M. rewrite <-delay_mul. ring. }
    rewrite (E _) in R. unfold sub,add,opp in R.
    rewrite !(const_mul _ _ _) in R. unfold scale in R. cbn [delay] in R.
    assert (C0 : M O==142#25) by reflexivity. rewrite C0 in R.
    pose proof (balance0 T N).
    specialize_test T 6%nat U. specialize (U i ltac:(lra)). unfold X in R. lra.
  - destruct (nonpos _ _ T i K). destruct (nonpos _ _ T _ N). lra.
Qed.
End RootLateShift32.

Module RootLate32.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Star27 Machine32 Init32 Clock32 Marks32 ListNotations.
Import Series27 Transfer27 Birth27 Low27 Cone27 Window27 Trace32.
Local Notation q := inject_Z.
Local Notation row := Star27.C.
Local Notation cst := constant.
Local Open Scope Q_scope.

Import Series32.
Local Open Scope Z_scope.

Import Laws32.
Import Levels32.
Import Rates32.
Import Ledger32.
Local Open Scope Q_scope.

Import Wave27 D27 Apply27 RootLateEarly32 RootLateHistory32.
Definition signs := forall u, (5000<=u)%nat ->
  exists t, forall b, b=one \/ b=a -> tests (test*power u*diff b)%fps t.

Lemma past P b E i t : Delete b E ->
  let G:=mul P (diff b) in
  tests G t -> tests (mul P (diff a)) t -> t-(99#100)<qn i -> t<=qn (S i) ->
  late G P E (S i).
Proof.
  intros D G T R I K.
  assert (N: forall j, (S i<=j)%nat -> G j<=0 /\ mul G H (S j)<=0).
  { intros j J. apply (nonpos _ _ T). eapply Qle_trans; [exact K|now apply qmono]. }
  pose proof (Late27.late_bounds i G (fun j X=>proj1 (N j X))
    (growth _ _ T) (fun j X=>balance _ _ T j (Qle_trans _ _ _ K (qmono _ _ X)))
    _ (le_n _)) as [_ [M F]].
  constructor.
  - intros j J. now apply N.
  - intros j J. now apply N.
  - intros j J. destruct (N _ J), (growth _ _ T j); try lra.
    destruct (N (S j) ltac:(lia)); lra.
  - intros j J. apply RootLateBill32.jbill; [now apply (growth _ _ T)|now apply N].
  - lra.
  - destruct (Fee27.fee D) as (A0 & A1 & A2 & A3 & A4).
    destruct (F A0 A2 A3) as [X Y].
    assert (U:(P*E ≡ G*A0)%fps) by (unfold G;rewrite A1;ring).
    rewrite (U _). destruct D as [e E0|].
    + left. split; [apply (RootLateShift32.wait_shift P t); auto|exact X].
    + right. split; [apply (RootLateShift32.merge_shift _ t); auto|].
      apply Y, A4. left. reflexivity.
Qed.

Theorem prepare : signs ->
  forall h r a0 k gain z E wait u j q0,
  Book h r a0 -> h<>[] -> (0<=k)%Z -> (18*k<=gain)%Z -> (24<=z)%Z ->
  second h gain z -> Delete (axis wait) E -> (5000<=u)%nat ->
  39<=q0<=60 -> 54<=q (first h)-q0 ->
  favorable u j (axis wait) E \/
  0<=pr u E j + pr u (mul (diff (axis wait)) (constant q0)) (S (j+length h))
    -pr u (adjust h k gain ((3#4)*q z) (axis wait)) (S (j+length h)).
Proof.
  intros Z h r a0 k gain z E wait u j q0 B N K D X W A U0 Y Y0.
  destruct (Z _ U0) as (t & L).
  pose proof (L (axis wait) ltac:(destruct wait; auto)) as T.
  pose proof (L a (or_intror eq_refl)) as R.
  destruct (Qlt_le_dec (t-(99#100)) (qn j)) as [M|M].
  - right. set (P:=(test*power u)%fps). set (G:=mul P (diff (axis wait))).
    pose proof (past P _ _ j _ A T R M ltac:(rewrite qnS;lra)) as C0.
    pose proof (account G P E (S j) C0 _ _ _ _ _ _ _ B N K D X W Y0) as L0.
    cbv zeta in L0.
    assert (R0 : pr u (adjust h k gain ((3#4)*q z) (axis wait)) ≡
      (G*(bill h+lag (length h)*stub (q gain+(3#4)*q z) (q k)-J))%fps)
      by (unfold pr,adjust,G,P;ring).
    assert (R1 : pr u (mul (diff (axis wait)) (constant q0)) ≡ (constant q0*G)%fps)
      by (unfold pr,G,P; ring).
    assert (R2 : pr u E ≡ (P*E)%fps) by (unfold pr,P;ring).
    rewrite (R0 _),(R1 _),(R2 _),(const_mul q0 _ _). unfold scale.
    cbn [pred Nat.add] in L0. lra.
  - left. apply early; [exact A|]. exact (early_at _ _ _ T M).
Qed.
End RootLate32.

Module RootLateHigh32.
Import QArith Lqa Lia ZArith.
Import Series27 Transfer27 Cone27 D27 Cases27 Wave2_27 Range27 MidDefs27 MidInt27.
Local Open Scope Q_scope.

Theorem signs : RootLate32.signs.
Proof. intros u N. apply MidBridge27.signs. lia. Qed.
Definition high := RootLate32.prepare signs.
End RootLateHigh32.

(* #32. Uniform tails and the first ten projection orders. *)

Module BandGraphDefs32.
Import QArith ZArith Lia Lqa List.
Import Series27 Transfer27 Marks32 Laws32 ListNotations.
Local Open Scope Z_scope.

(* sink=0 means no first M in this bucket; otherwise sink is a lower
   bound on x for that branch. Links store (child id, mode). *)
Record vertex := Node { lo:Z; fee:Z; sink:Z; links:list (nat*nat) }.
Definition null := Node 0 0 0 [].
Record graph := Graph { vs:list vertex; adm:Z->Prop; idx:Z->nat }.
Definition atx (g:graph) x := nth (idx g x) (vs g) null.
Definition allows (m:nat) E :=
  match m with
  | O => E=zero
  | 1%nat => E=ER 0
  | 2%nat => E=ER 1
  | _ => E=zero \/ E=ER 0 \/ E=ER 1
  end.
Record good (g:graph) (p:Z->Q) : Prop := {
  legal_in x : adm g x -> legal x;
  fresh x : 2000<=x -> legal x -> adm g x;
  reach x z y E : z=x+4 -> adm g x -> hop z y E -> legal y -> adm g y;
  bounded x : adm g x -> (idx g x < length (vs g))%nat;
  extent x : adm g x -> 94<=lo (atx g x)<=x;
  is_big x : adm g x -> (2000<=lo (atx g x) <-> 2000<=x);
  pricing x : adm g x ->
    p x == (inject_Z (fee (atx g x))*(1#16))%Q;
  range x : adm g x -> 0<=fee (atx g x)<=960;
  regular x : adm g x -> 2000<=x -> fee (atx g x)=960;
  launch x y E : adm g x -> hop (x+4) y E -> legal y ->
    exists m, In (idx g y,m) (links (atx g x)) /\ allows m E;
  merge x n : adm g x -> 8*n+2=x+4 -> 0<sink (atx g x)<=x
}.
End BandGraphDefs32.

Module BandSlice32.
Import Individual62.
Import QArith ZArith Lia Lqa List.
Import Series27 Transfer27 Low27 Cone27 Clock32 Marks32 Trace32 Series32 Laws32
  Levels32 Rates32 Ledger32 Mix32 BandGraphDefs32 ListNotations.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation c := constant.

Record cell := Cell {
  ask : place -> Q -> Prop;
  send : Z -> Q -> Prop
}.
Definition need (C:cell) i v := forall w, ask C i w -> w<=v.
Definition pass (C:cell) x v := forall w, send C x w -> w<=v.
Definition claim (C:cell) (wait:bool) x :=
  if wait then pass C x else need C (crossing x).
Definition named p u j i := required p (fun _ _=>True) i u j.
Definition tail p u j := Cell (named p u j) (fun x=>named p u j (recorded x)).
Definition available (p:price) x r :=
  forall j, (2<=j)%nat -> p x*Cone27.test j<=pr O r j.

Record point g p U u j C : Prop := {
  cal x v : adm g x -> u=O -> (2<=j)%nat ->
    pass C x v -> p x*Cone27.test j<=v;
  revive x r : adm g x -> low x r -> available p x r ->
    pass C x (pr u r j) -> need C (recorded x) (pr u r j);
  loose x v : adm g x -> need C (recorded x) v -> pass C x v;
  cap x : adm g x -> (2000<=x)%Z ->
    pass C x (pr u (c 60+c 100000*U)%fps j);
  edge x : S u=5000%nat -> adm g x ->
    need C (crossing x) (pr u (a*tagfee p x)%fps j);
  fire i x z y E v :
    (i=cold -> z=(x+4)%Z /\ adm g x) ->
    hop z y E -> enter i cold y -> adm g y ->
    need C (beginning i x) v -> pass C y (v+pr u E j)
}.

Definition across g D C := forall x v, adm g x ->
  need C (recorded x) v -> need D (crossing x) v.

Record down g u j D C : Prop := {
  omit i x n v :
    (i=cold -> (8*n+2=x+4)%Z /\ legal x /\ adm g x) ->
    (i<>cold -> (3200<=3*(8*n+2))%Z) ->
    need C (beginning i x) v ->
    need D bare_stage (v+pr u (bare_cost (8*n+2)) (S j));
  fee h r a0 k gain z E wait m :
    j=(m+length h)%nat -> Book h r a0 -> h<>[] ->
    (0<=k)%Z -> (18*k<=gain)%Z -> (24<=z)%Z ->
    second h gain z -> Delete (axis wait) E -> adm g (first h) ->
    favorable u m (axis wait) E \/
    (forall v, need C (recorded (first h)) v ->
      claim D wait (first h)
        (v-pr u (adjust h k gain ((3#4)*q z) (axis wait)) (S j)+pr u E m))
}.
End BandSlice32.

Module MeshPowerDefs32.
(* Fixed-point interface shared by the finite checks for machine #32.
   The executable representation uses a bias of 2^40; [decode] occurs
   only in the mathematical specification. *)
Import QArith Qabs ZArith List Uint63.
Import Series27 Cone27 Wave27.
Local Open Scope Q_scope.
Record row := Row { ff:nat; fp:list Z; qp:list Z }.
Definition mass u j := geom (19#20) u * geom (151#100) j.
Definition normal u (p:ser) j := 4294967296 * p j / mass u j.
Record valid (n u:nat) (r:row) : Prop := {
  cut_len : (ff r<=n)%nat;
  cut_ok : forall j, (j<ff r)%nat -> 0<=power u j;
  fp_ok : forall j, (j<n)%nat ->
    Qabs (inject_Z (nth j (fp r) 0%Z)-normal u (power u) j)<=10;
  qp_ok : forall j, (j<n)%nat ->
    Qabs (inject_Z (nth j (qp r) 0%Z)-normal u (mul Cone27.test (power u)) j)<=10
}.
Definition unbias x := (Uint63.to_Z x - 1099511627776)%Z.
Record wordrow := WordRow { wf:nat; wp:list int; wq:list int }.
Definition decode r := Row (wf r) (map unbias (wp r)) (map unbias (wq r)).
End MeshPowerDefs32.

Module Contract32.
(* A short inverse of 1-t V at three centres.  All the estimates are
   finite-prefix norms uniform in the prefix length. *)
Import QArith Qabs ZArith Lqa Lia List.
Import Series27 Wave27 D27 HNorm27 ListNotations IntPoly27.
Local Open Scope Q_scope.
Local Notation w := (11#10).
Local Notation big := (6#5).
Local Notation v := Cases27.V.
Local Notation v0 := Range27.v0.
Local Notation c := constant.
Lemma sub_norm z n p q : 0<=z ->
  norm z n (sub p q)<=norm z n p+norm z n q.
Proof.
  intro Z. assert (E:sub p q≡add p (scale (-1) q)) by (rewrite <-const_mul;ring).
  rewrite E. eapply Qle_trans; [apply norm_add;exact Z|].
  rewrite norm_scale. change (Qabs (-1)) with 1. lra.
Qed.

Lemma wider x y n p : 0<=x<=y -> norm x n p<=norm y n p.
Proof.
  intros X. induction n in p|-*; [apply Qle_refl|].
  cbn [norm]. specialize (IHn (tail p)). pose proof (norm_pos x (proj1 X) n (tail p)). nra.
Qed.
Lemma mix z n p : norm w n p <=
  geom w z * norm 1 n p + geom (11#12) z * norm big n p.
Proof.
  induction n as [|n IH] in z,p|-*; [cbn [norm];lra|].
  pose proof (Qabs_nonneg (p O)) as A.
  destruct z as [|z].
  - pose proof (wider w big (S n) p ltac:(lra)).
    pose proof (norm_pos 1 ltac:(lra) (S n) p). cbn [geom]. lra.
  - specialize (IH z (tail p)).
    assert (G:1<=geom w (S z)).
    { clear IH. induction z; [cbn [geom];lra|].
      change (1<=w*geom w (S z)). lra. }
    pose proof (Qmult_le_compat_r _ _ _ G A).
    pose proof (Qmult_le_0_compat _ _ (Qlt_le_weak _ _ (geom_strict (11#12) (S z) ltac:(lra))) A).
    cbn [norm geom] in *. lra.
Qed.
Lemma close n : norm w n (sub v v0)<=1#100000.
Proof.
  eapply Qle_trans; [apply (mix 200)|].
  assert (N:norm big n (sub v v0)<=110).
  { eapply Qle_trans;[apply sub_norm;lra|].
    pose proof (Gauge27.v_large n). pose proof (Slope27.v0_big n). lra. }
  eapply Qle_trans; [apply Qplus_le_compat;apply mul_le_l;
     [apply Qlt_le_weak,geom_strict;lra|apply Gauge27.v_err|
      apply Qlt_le_weak,geom_strict;lra|exact N]|vm_compute;discriminate].
Qed.

Local Open Scope Z_scope.
Definition p0 : vec := [10000000;3311258;-1096443;-726121;420766;99519;-191129;-8729;52210;-18724;-18164;7569;2123;-4254;-294;1089;-414;-380].
Definition p1 : vec := [10000000;9933775;3289329;-2178364;-2344266;-417979;454755;209504;-127363;-153080;-37853;25304;17224;-4102;-8304;-2239;1786;1479].
Definition p2 : vec := [10000000;14900662;12334985;5309762;-473361;-3078864;-3260519;-2301374;-1153940;-300307;153716;297101;266238;172657;82150;20585;-10505;-19831].
Local Close Scope Z_scope.
Definition witness p := read (1#10000000) p.
Definition rawPV p := read (1#1000000000000000000000000000000000000000) (prod p Aim27.vz).
Lemma pv_eq p : rawPV p ≡ mul (witness p) v0.
Proof.
  unfold rawPV,witness,Range27.v0,read. rewrite <- !const_mul,raw_prod.
  ring.
Qed.

Definition remnant p (m:Z) :=
  read (1#2000000000000000000000000000000000000000)
    (plus (amps 200000000000000000000000000000000
       (subtr [10000000%Z] p)) (amps m (prod p Aim27.vz))).
Lemma rem_eq p m : remnant p m ≡
  (one-witness p+c (inject_Z m*(1#2))*rawPV p)%fps.
Proof.
  assert (E:raw [10000000%Z]≡c 10000000) by apply psingle.
  unfold remnant,witness,rawPV,read. rewrite <- !const_mul,raw_plus,!raw_scale,
    <- !const_mul,raw_diff,E.
  rewrite (Transfer27.times_c (inject_Z m) (1#2)). ring.
Qed.
Lemma theta_eq p : read (1#10000000) (zd O p) ≡ theta (witness p).
Proof. unfold witness,read. rewrite <- !const_mul,raw_theta,th_product,
  (theta_d (c _)),d_c. ring. Qed.
Definition cert p (m:Z) b := forall n,
  norm w n (witness p)<=10 /\
  norm w n (theta (witness p))<=30 /\
  norm w n (rawPV p)<=b /\
  norm w n (remnant p m)<=3#100.
Local Ltac verify :=
  intro n;rewrite <- theta_eq; repeat split; (apply bound;[lra|vm_compute;discriminate]).
Lemma cert0 : cert p0 2 (9#10).
Proof. verify. Qed.
Lemma cert1 : cert p1 6 (9#10).
Proof. verify. Qed.
Lemma cert2 : cert p2 9 (9#5).
Proof. verify. Qed.

Definition residual t h P := (one-P+c t*(P*v)+c h*theta P)%fps.
Lemma check p m b t h n :
  cert p m b -> 0<=t<=5 -> 0<=h<=1#1000 ->
  Qabs (t-inject_Z m*(1#2))*b<=9#10 ->
  norm w n (residual t h (witness p))<=99#100.
Proof.
  intros C T H0 A. destruct (C n) as (B & D & E & F).
  set (r:=inject_Z m*(1#2)) in *.
  assert (Y:c (t-r)≡(c t-c r)%fps)
    by (intros [|i]; [reflexivity|change (0==0-0);ring]).
  assert (X:residual t h (witness p)≡
     (remnant p m + c (t-r)*rawPV p
      + c t*(witness p*(v-v0))+c h*theta (witness p))%fps).
  { unfold residual. rewrite rem_eq,Y,pv_eq. unfold r. ring. }
  assert (G:norm w n (mul (witness p) (sub v v0))<=1#10000).
  { eapply Qle_trans; [apply norm_mul;lra|].
    eapply Qle_trans with (y:=10*(1#100000)).
    - apply Qmult_le_compat_nonneg;split;try (apply norm_pos;lra);auto using close.
    - lra. }
  pose proof (mul_le_l _ _ _ (Qabs_nonneg (t-r)) E) as K.
  change (Qabs (t-r)*norm w n (rawPV p)<=Qabs (t-r)*b) in K.
  rewrite X.
  eapply Qle_trans; [apply norm_add;lra|]. rewrite (const_mul h _),norm_scale.
  rewrite (Qabs_pos h) by lra.
  apply Qle_trans with (y:=(95#100)+h*norm w n (theta (witness p))); [|nra].
  apply Qplus_le_compat; [|apply Qle_refl].
  eapply Qle_trans; [apply norm_add;lra|]. rewrite (const_mul t _),norm_scale.
  rewrite (Qabs_pos t) by lra.
  apply Qle_trans with (y:=(93#100)+t*norm w n (mul (witness p) (sub v v0))); [|nra].
  apply Qplus_le_compat; [|apply Qle_refl].
  eapply Qle_trans; [apply norm_add;lra|]. rewrite const_mul,norm_scale. lra.
Qed.

Theorem choose {t h} : 0<=t<=5 -> 0<=h<=1#1000 ->
  exists P, forall n, norm w n (residual t h P)<=99#100.
Proof.
  intros T H0. destruct (Qlt_le_dec t 2).
  - exists (witness p0). intro n. eapply check; [apply cert0|auto|auto|].
    change (inject_Z 2) with 2. assert (Qabs (t-2*(1#2))<=1) by (apply Qabs_Qle_condition;lra). lra.
  - destruct (Qlt_le_dec t 4).
    + exists (witness p1). intro n. eapply check; [apply cert1|auto|auto|].
      change (inject_Z 6) with 6. assert (Qabs (t-6*(1#2))<=1) by (apply Qabs_Qle_condition;lra). lra.
    + exists (witness p2). intro n. eapply check; [apply cert2|auto|auto|].
      change (inject_Z 9) with 9. assert (Qabs (t-9*(1#2))<=1#2) by (apply Qabs_Qle_condition;lra). lra.
Qed.
End Contract32.

Module MeshBeyond32.
(* Continue the finite rows by a contraction in the 1.1-weighted
   sup norm, then integrate the first differences of each projection. *)
Import QArith Qabs ZArith Lqa Lia.
Import Series27 Transfer27 Cone27 Wave27 D27 HNorm27 Scale27 MidDefs27
  Series32 Rates32 MeshDefs32 Contract32 MeshPowerDefs32.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Notation v := Cases27.V.
Local Notation w := (11#10).

Lemma conv p d B j : (forall i, (i<=j)%nat -> Qabs (d i)*geom w i<=B) ->
  Qabs (mul p d j)*geom w j<=norm w (S j) p*B.
Proof.
  intro K. induction j as [|j IH] in p,K|-*.
  - specialize (K O ltac:(lia)). cbn [mul geom norm] in *. rewrite Qabs_Qmult.
    pose proof (mul_le_l _ _ _ (Qabs_nonneg (p O)) K). lra.
  - specialize (IH (tail p) ltac:(intros;apply K;lia)).
    pose proof (mul_le_l _ _ _ (Qabs_nonneg (p O)) (K (S j) ltac:(lia))) as A.
    change (Qabs (p O*d (S j) + mul (tail p) d j)*geom w (S j)<=
      (Qabs (p O)+w*norm w (S j) (tail p))*B).
    eapply Qle_trans; [apply Qmult_le_compat_r;[apply Qabs_triangle|
      apply Qlt_le_weak,geom_strict;lra]|].
    rewrite Qabs_Qmult. cbn [geom] in A|-*. lra.
Qed.

Lemma identity {u h P j} : h*qn j==1 ->
  mul (residual (h*qn u) h P) (dx (power u)) j == dx (power u) j.
Proof.
  intro H0.
  assert (D:theta (dx (power u)) ≡ (c (qn u)*v*dx (power u))%fps).
  { assert (B : theta (dx one)≡(zero*dx one)%fps) by
      (unfold dx;rewrite dilate_one,th_one;ring).
    pose proof (log_basis u one zero B) as G.
    assert (C:(power u*one)%fps≡power u) by ring.
    unfold basis in G. rewrite C in G.
    transitivity ((c (qn u)*v+zero)*dx (power u))%fps; [exact G|ring]. }
  assert (R: (residual (h*qn u) h P*dx (power u))%fps ≡
      (dx (power u)-P*dx (power u)+c h*theta (P*dx (power u)))%fps).
  { unfold residual. rewrite times_c,th_product,D. ring. }
  rewrite (R j). unfold sub,add,opp. rewrite (const_mul _ _ j). unfold scale,theta.
  rewrite Qmult_assoc,H0. ring.
Qed.

Lemma extend u B : (u<=5000)%nat -> 0<=B ->
  (forall i,(i<1001)%nat -> Qabs (dx (power u) i)*geom w i<=B) ->
  forall j, Qabs (dx (power u) j)*geom w j<=B.
Proof.
  intros U B0 A j. induction j as [j IH] using lt_wf_ind.
  destruct (lt_dec j 1001) as [K|K];[apply A;exact K|].
  assert (G:1000<=qn j).
  { change (inject_Z 1000<=qn j). unfold qn. rewrite <- Zle_Qle. lia. }
  assert (F:qn u<=5000).
  { change (qn u<=inject_Z 5000). unfold qn. rewrite <- Zle_Qle. lia. }
  set (h:=/qn j).
  assert (I:h*qn j==1) by (unfold h;field;lra).
  assert (L:0<=h<=1#1000).
  { assert (0<h) by (unfold h;apply Qinv_lt_0_compat;lra). nra. }
  assert (M:0<=h*qn u<=5) by (pose proof (qn_nneg u);nra).
  destruct (Contract32.choose M L) as [P R].
  set (x:=Qabs (dx (power u) j)*geom w j).
  destruct (Qlt_le_dec B x) as [Y|Y]; [|exact Y].
  assert (W:forall i, (i<=j)%nat -> Qabs (dx (power u) i)*geom w i<=x).
  { intros i N. destruct (Nat.eq_dec i j);[subst i;apply Qle_refl|].
    eapply Qle_trans; [apply IH;lia|lra]. }
  pose proof (conv (residual (h*qn u) h P) _ _ _ W) as C.
  rewrite (identity I) in C. fold x in C. specialize (R (S j)). nra.
Qed.

Local Notation pole := GlueNorm27.pole.
Lemma filtered n :
  norm w n (dx (pole*Cone27.test)%fps)<=3.
Proof.
  assert (D:forall p i, norm w i (dx p) == norm (110#151) i p).
  { intros p i. induction i as [|i IH] in p|-*; [reflexivity|].
    assert (E:tail (dx p)≡scale (100#151) (dx (tail p))) by
      (intro l;unfold dx,dilate,scale,tail;cbn [geom];ring).
    assert (B:dx p O==p O) by (unfold dx,dilate;cbn [geom];ring).
    cbn [norm]. rewrite B,E,norm_scale,IH. change (Qabs (100#151)) with (100#151). ring. }
  rewrite D,GlueNorm27.finite_filter.
  eapply Qle_trans; [apply poly_bound;lra|vm_compute;discriminate].
Qed.

Lemma filter_mask n k :
  norm w n (dx (pole*Cone27.test*mask J k)%fps)<=15000.
Proof.
  unfold dx. rewrite dilate_mul. fold dx.
  eapply Qle_trans; [apply norm_mul;lra|].
  eapply Qle_trans with (y:=3*5000);[|lra].
  apply Qmult_le_compat_nonneg;split;try (apply norm_pos;lra).
  - exact (filtered n).
  - eapply Qle_trans; [apply (wider w (6#5));lra|].
    eapply Qle_trans; [apply MeshTailNorm32.dilated|].
    exact (proj2 (MeshTailNorm32.masks J k MeshSourceAlgebra32.J_eq) n).
Qed.

Lemma diff_bound u B k : 0<=B ->
  (forall j, Qabs (dx (power u) j)*geom w j<=B) ->
  forall j, (dx (pr u (mask J k)) (S j) - dx (pr u (mask J k)) j)*
          geom w (S j)<=15000*B.
Proof.
  intros B0 H0 j.
  assert (E: (dx (pole*Cone27.test*mask J k)*dx (power u))%fps ≡
      dx (pole*pr u (mask J k))%fps).
  { unfold dx,pr. rewrite <-dilate_mul. apply dilate_mor. ring. }
  set (p:=pr u (mask J k)) in *.
  assert (D:dx (pole*p)%fps (S j)==dx p (S j)-dx p j).
  { unfold dx,dilate. rewrite GlueNorm27.unpole. cbn [geom]. ring. }
  pose proof (conv (dx (pole*Cone27.test*mask J k)%fps) (dx (power u)) B (S j)
     ltac:(intros;apply H0)) as A.
  rewrite (E (S j)),D in A.
  eapply Qle_trans;[|apply (Qmult_le_compat_r _ _ B (filter_mask (S (S j)) k) B0)].
  eapply Qle_trans;[|exact A]. apply Qmult_le_compat_r.
  - apply Qabs_Qle_condition. apply Qle_refl.
  - apply Qlt_le_weak,geom_strict;lra.
Qed.

Lemma inverse i : geom (100#151) i*geom (151#100) i == 1.
Proof. induction i;cbn [geom];[reflexivity|lra]. Qed.
Definition allowance u := (1#50000000)*geom w 1000*geom (19#20) u.
Lemma pow_seed u i :
  Qabs (power u i)*geom w i <= (1#50000000)*geom w 1000*mass u i ->
  Qabs (dx (power u) i)*geom w i<=allowance u.
Proof.
  intro A. unfold mass in A.
  pose proof (Qlt_le_weak _ _ (geom_strict (100#151) i ltac:(lra))) as G.
  pose proof (mul_le_l _ _ _ G A) as H0. unfold dx,dilate,allowance.
  rewrite Qabs_Qmult,(Qabs_pos _ G). rewrite <- Qmult_assoc.
  eapply Qle_trans;[exact H0|].
    set (B:=(1#50000000)*geom w 1000).
    apply Qle_lteq. right.
    transitivity ((B*geom (19#20) u)*(geom (100#151) i*geom (151#100) i)).
    + ring.
    + rewrite inverse. ring.
Qed.

Lemma scaled u j p x : p j<=x*mass u j -> dx p j<=x*geom (19#20) u.
Proof.
  intro A. unfold mass in A. unfold dx,dilate.
  eapply Qle_trans;[apply mul_le_l;[apply Qlt_le_weak,geom_strict;lra|exact A]|].
  apply Qle_lteq. right.
  transitivity ((x*geom (19#20) u)*(geom (100#151) j*geom (151#100) j)).
  - ring.
  - rewrite inverse. ring.
Qed.

Lemma stay (p:ser) m B : 0<=B ->
  p m*geom w m<= -(150000*B) ->
  (forall j, (p (S j)-p j)*geom w (S j)<=15000*B) ->
  forall j, (m<=j)%nat -> p j<=0.
Proof.
  intros B0 P K j J0.
  assert (C:p j*geom w j<= -(150000*B)).
  { induction J0 as [|j J0 IH];[exact P|].
    specialize (K j). cbn [geom] in K|-*. lra. }
  pose proof (geom_strict w j ltac:(lra)). nra.
Qed.

Theorem tail u : (u<=5000)%nat ->
  (forall i, (i<1001)%nat ->
     Qabs (power u i)*geom w i <= (1#50000000)*geom w 1000*mass u i) ->
  forall k,
    pr u (mask J k) 1000%nat <= -(3#1000)*mass u 1000 ->
    forall j, (1000<=j)%nat -> pr u (mask J k) j<=0.
Proof.
  intros U A k K j J0.
  assert (P:0<=allowance u).
  { unfold allowance. apply Qmult_le_0_compat.
    - apply Qmult_le_0_compat; [lra|apply Qlt_le_weak,geom_strict;lra].
    - apply Qlt_le_weak,geom_strict;lra. }
  assert (F:dx (pr u (mask J k)) 1000%nat * geom w 1000<= -(150000*allowance u)).
  { eapply Qle_trans;[apply Qmult_le_compat_r;[apply (scaled u _ _ _ K)|
      apply Qlt_le_weak,geom_strict;lra]|].
    unfold allowance. apply Qle_lteq. right. ring. }
  pose proof (extend u _ U P (fun i N=>pow_seed u i (A i N))) as C.
  pose proof (stay _ _ _ P F (diff_bound u _ k P C) j J0) as R.
  unfold dx,dilate in R. pose proof (geom_strict (100#151) j ltac:(lra)). nra.
Qed.
End MeshBeyond32.

Module TailCell32.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Star27 Machine32 Init32 Clock32 Marks32 ListNotations.
Import Series27 Transfer27 Birth27 Low27 Cone27 Window27 Trace32.
Local Notation q := inject_Z.
Local Notation cst := constant.
Local Open Scope Q_scope.

Import Series32.
Local Open Scope Z_scope.

Import Laws32.
Import Levels32.
Import Rates32 Ledger32.
Local Open Scope Q_scope.

Import Mix32 PriceStep32 BandGraphDefs32 BandSlice32.
Local Notation p := MeshMasks32.qx.
Definition fee_ok u j :=
  forall h r a0 k gain z E wait m,
    j=(m+length h)%nat -> Book h r a0 -> h<>[] ->
    (0<=k)%Z -> (18*k<=gain)%Z -> (24<=z)%Z ->
    second h gain z -> Delete (axis wait) E ->
    39<=p (first h)<=60 -> 54<=q (first h)-p (first h) ->
    favorable u m (axis wait) E \/
    0<=pr u E m+pr u (diff (axis wait)*tagfee p (first h))%fps (S j)
      -pr u (adjust h k gain ((3#4)*q z) (axis wait)) (S j).
Definition marker : region := fun _ _=>True.

Lemma row {g U u j} :
  good g p -> Pass U -> MeshMasks32.base u (S j) ->
  point g p U u j (BandSlice32.tail p u j).
Proof.
  intros F P B. constructor.
  - intros x v X N _ D. subst u.
    specialize (D (pr O (tagfee p x) j) eq_refl).
    assert (A:pr O (tagfee p x) ≡ (cst (p x)*Cone27.test)%fps) by
      (unfold pr,tagfee; cbn [power];ring).
    rewrite (A j), (const_mul _ _ j) in D. exact D.
  - intros x r X _ _ D. exact D.
  - intros x v X D. exact D.

  - intros x X Y w W. change (w=pr u (tagfee p x) j) in W. subst w. exact (fresh_cost _ _ _ _ P Y).
  - intros x _ X w W. change (w=pr u (a*tagfee p x)%fps j) in W. subst w. lra.
  - intros i x z y E v C0 Y R _ G w W.
    change (w=pr u (tagfee p y) j) in W. subst w.
    refine (moved (Reg:=marker) B (le_n _) _ _ Y R G).
    + exists O. split; [constructor|lia].
    + intro I0. destruct (C0 I0). split; [assumption|eapply legal_in;eassumption].
Qed.

Lemma move {g u j} : good g p -> MeshMasks32.base u (S j) -> fee_ok u j ->
  down g u j (BandSlice32.tail p u j) (BandSlice32.tail p u (S j)).
Proof.
  intros Good K Sign. constructor.
  - intros i x n v C0 V G.
    refine (dropped (Reg:=marker) K (le_n _) _ V G).
    intro I0. specialize (C0 I0); tauto.
  - intros h r a0 k gain z E wait m I0 L1 N D0 D Z A F Y.
    destruct (Sign _ _ _ _ _ _ _ _ _ I0 L1 N D0 D Z A F
       (MeshMasks32.range _) (MeshMasks32.low_cost _ (legal_in _ _ Good _ Y))) as [V0|V0].
    + now left.
    + right. intros v V. pose proof (settle (Reg:=marker) V0 (v:=v) V) as R0.
      destruct wait; exact R0.
Qed.
End TailCell32.

Module BandDue32.
(* Common low-band nonempty-delete interface. The index i below is the
   source degree S(j+length h), not the relative degree j. *)
Import QArith ZArith List.
Import Series27 Transfer27 Low27 Wave27 Clock32 Trace32 Series32 Laws32 Rates32 Ledger32.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Definition unit u i := geom (19#20) u * geom (151#100) i / 4294967296.
Record line := cost { slope:Z; base0:Z; base1:Z }.
Definition charge := option line.
Definition at_x (l:line) (x:Z) :=
  (slope l*x + if Z.ltb x 2000 then base0 l else base1 l)%Z.
Definition bound u i (v:charge) x a :=
  match v with
  | None => False
  | Some l => (slope l<=0)%Z /\ a <= unit u i * q (at_x l x)
  end.
Definition valid u i wait v := forall h r a0 k gain z E j,
  i=S (j+length h) -> Book h r a0 -> h<>nil ->
  (0<=k)%Z -> (18*k<=gain)%Z -> (24<=z)%Z -> second h gain z ->
  Delete (axis wait) E ->
  favorable u j (axis wait) E \/
  bound u i v (first h)
    (pr u (adjust h k gain ((3#4)*q z) (axis wait)) i - pr u E j).
End BandDue32.

Module BandLateDefs32.
(* Real-valued Bellman bound for nonempty deletes. Amounts are upper
   bounds on costs, i.e. the negatives of C and D in fib32glue_late. *)
Import QArith ZArith List.
Import Series27 Transfer27 Low27 Wave27 Clock32 Trace32 Series32 Laws32 Rates32 Ledger32.
Local Open Scope Q_scope.
Definition G u w := pr u (diff (axis w)).
Definition T u w := pr u (diff (axis w)*H)%fps.
Definition JG u w := pr u (diff (axis w)*J)%fps.
Definition safe u w n :=
  forall j E, (j<n)%nat -> Delete (axis w) E -> favorable u j (axis w) E.
Definition endok u w j D :=
  G u w (S j)<=0 /\ G u w (S j)+8*T u w (S j)<=0 /\
  forall E, Delete (axis w) E ->
   -pr u E j<=D /\ -pr u E j-2*T u w (S j)<=D.
Definition stepok u w n := G u w n<=0 /\ T u w n<=0.
Inductive reach (u:nat) (w:bool) : nat -> option Q -> Prop :=
| clear n : safe u w n -> reach u w n None
| push n old D C :
    reach u w n old -> endok u w n D ->
    D+18*G u w (S n)<=C ->
    (forall c, old=Some c -> stepok u w (S n) /\ c+18*G u w (S n)<=C) ->
    reach u w (S n) (Some C).
Definition suff u w n old D b t t' :=
  let g := G u w (S n) in
  let v := 3*T u w (S (S n))-JG u w (S (S n)) in
  v+t'*g+D<=b /\ forall c, old=Some c -> v+t*g+c<=b.
Definition sound := forall u w n old D l,
  reach u w n old -> endok u w n D ->
  (forall c, old=Some c -> stepok u w (S n)) ->
  stepok u w (S (S n)) ->
  let r := BandDue32.unit u (S (S n)) in
  (BandDue32.slope l<=0)%Z ->
  G u w (S (S n))<=r*inject_Z (BandDue32.slope l) ->
  suff u w n old D (r*inject_Z (BandDue32.base0 l)) 1570 1548 ->
  suff u w n old D (r*inject_Z (BandDue32.base1 l)) 1000 986 ->
  BandDue32.valid u (S (S n)) w (Some l).
End BandLateDefs32.

Module BandLateTail32.
(* Uniform late-band estimates, in unscaled rational coefficients. *)
Import QArith ZArith Lqa Lia.
Import Series27 Transfer27 Low27 Wave27 Rates32 Ledger32 BandLateDefs32.
Local Open Scope Q_scope.

Definition quiet u w i :=
  let r := BandDue32.unit u i in
  -120000000*r<=G u w i<=-65000000*r /\
  -45000000*r<=T u w i<=-20000000*r /\
  -7000000000*r<=JG u w i /\
  (forall E, Delete (axis w) E -> -8000000000*r<=pr u E i).
Definition seed u w i :=
  exists c, reach u w i (Some c) /\ c<=10000000000*BandDue32.unit u i.

End BandLateTail32.

Module BandLate32.
Import Lia ZArith QArith Lqa List.
Import Series27 Transfer27 Low27 Wave27 Window27 Machine32 Clock32 Marks32
  Trace32 Series32 Laws32 Rates32 Ledger32 ListNotations.
Import BandLateDefs32.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.

Import RootLateHistory32.
Local Open Scope fps_scope.
Lemma times_H u w : T u w ≡ G u w*H.
Proof. unfold T,G,pr. ring. Qed.
Lemma ledger_total u w h k gain y j :
  pr u (adjust h k gain y (axis w)) (S (j+length h)) ==
  (ledger h (G u w) (S j) + G u w (S j)*(q gain+y+last_v h)
    + T u w (S j)*(2*q k-last_v h) - JG u w (S (j+length h)))%Q.
Proof.
  assert (F:pr u (adjust h k gain y (axis w)) ≡
    G u w*(bill h+lag (length h)*stub (q gain+y) (q k)-J)).
  { unfold adjust,G,pr. ring. }
  assert (B:JG u w ≡ G u w*J) by (unfold JG,G,pr; ring).
  rewrite (F _), (B _), (times_H _ _ _).
  rewrite (tail_cost J h (G u w) (S j)). cbn [Nat.add]. ring.
Qed.
Local Close Scope fps_scope.

Fixpoint acc u w j m : Q :=
  match m with
  | O => 0
  | S k => 18*G u w (S j) + acc u w (S j) k
  end.

Lemma acc_r u w j m :
  acc u w j (S m) == acc u w j m + 18*G u w (S (j+m)).
Proof.
  induction m in j|-*.
  - cbn [acc]. rewrite Nat.add_0_r. ring.
  - change (18*G u w (S j)+acc u w (S j) (S m) ==
      18*G u w (S j)+acc u w (S j) m+18*G u w (S (j+S m))).
    rewrite IHm, Nat.add_succ_r. cbn [Nat.add]. ring.
Qed.

Lemma reaches {u w n old} : reach u w n old ->
  forall j m E, n=(j+S m)%nat -> Delete (axis w) E ->
    favorable u j (axis w) E \/
    exists c D, old=Some c /\ endok u w j D /\ D+acc u w j (S m)<=c /\
      (forall i, (S j<i<=n)%nat -> stepok u w i).
Proof.
  induction 1 as [n H0|n old D C R IH F A B]; intros j m E L0 Y.
  - left. apply H0; [lia|exact Y].
  - destruct m as [|m].
    + assert (j=n) by lia. subst j. right. exists C,D.
      split; [reflexivity|]. split; [exact F|]. split; [cbn [acc]; lra|intros; lia].
    + assert (I:n=(j+S m)%nat) by lia.
      destruct (IH j m E I Y) as [U|(c & D0 & W & F0 & X & P)]; [now left|].
      destruct (B c W) as [K M]. right. exists C,D0.
      split; [reflexivity|]. split; [exact F0|]. split.
      * rewrite acc_r, <-I. lra.
      * intros i J0. destruct (Nat.eq_dec i (S n)) as [->|N]; [exact K|apply P; lia].
Qed.

(* x is the final input including gain, but not v.  The last displayed
   hypothesis is the portion left to pay for a possible positive HG. *)
Lemma pay_end {g t k x v p d b} :
  g<=0 -> g+8*t<=0 -> 0<=v<=2 -> p<=d -> p-2*t<=d ->
  0<=k -> b+(1#4)*k<=x ->
  g*(x+v)+t*(2*k-v)+p <= b*g+d.
Proof.
  intros A B [V0 V1] P R K X.
  assert (Y:(g+8*t)*k<=0) by nra.
  assert (Z:g*(x-b-(1#4)*k)<=0) by nra.
  assert (L:g*v<=0) by nra.
  destruct (Qlt_le_dec 0 t).
  - assert (0<=t*v) by nra. lra.
  - assert (t*(2-v)<=0) by nra. lra.
Qed.

Definition small x := (Z.ltb x 2000).
Definition price x := if small x then 1570 else 1000.
Definition disc x := if small x then 1548 else 986.

Lemma single_disc {x v t k gain z} :
  (0<=k)%Z -> (18*k<=gain)%Z -> (24<=z)%Z ->
  second [Call x v t] gain z ->
  disc x + (1#4)*q k <= q gain+(3#4)*q z.
Proof.
  intros K A B. unfold second. cbn [label wait_tag fictitious].
  rewrite Z.add_0_l. intros [X Y].
  assert (L:18*q k<=q gain).
  { pose proof (qle _ _ A) as F. rewrite inject_Z_mult in F. exact F. }
  assert (M:24<=q z) by exact (qle 24 _ B).
  unfold disc,small. destruct (Z.ltb x 2000) eqn:E.
  - apply Z.ltb_lt in E. pose proof (qle _ _ (Y E)) as N.
    rewrite inject_Z_plus,!inject_Z_mult in N.
    change (6280<=3*q z+4*q gain) in N. lra.
  - pose proof (qle _ _ X) as N. rewrite inject_Z_plus,!inject_Z_mult in N.
    change (4000<=3*q z+4*q gain) in N. lra.
Qed.

Lemma first_read u w x v t r a j :
  Book [Call x v t] r a ->
  ledger [Call x v t] (G u w) j == G u w (S j)*q x+3*T u w (S j).
Proof.
  intro B. inversion B; subst.
  match goal with A:Book [] _ _|-_ =>
    destruct (blank_book A) as [-> _] end.
  rewrite reading, <- (times_H _ _ _),no_ledger. cbn [last_v]. change (q (dim bare)) with 3. ring.
Qed.

Lemma add_page {g t x v b d} :
  g<=0 -> t<=0 -> b<=x -> 0<=v<=2 -> 3<=d ->
  g*(x+v)+t*(d-v)<=b*g.
Proof. intros. nra. Qed.

Lemma pages {u w m j n h r a} :
  Book h r a -> length h=S (S m) -> n=(j+S m)%nat ->
  (forall i, (S j<i<=S n)%nat -> stepok u w i) ->
  ledger h (G u w) (S j) <=
    G u w (S (S n))*q (first h)+3*T u w (S (S n))
    + price (first h)*G u w (S n) + acc u w (S j) m.
Proof.
  induction m in h,r,a,j|-*; intros B F I P.
  - assert (U:n=S j) by lia. clear I. subst n.
    destruct h as [|[x v t] [|[y v' t'] [|c h]]]; cbn [length] in F; try discriminate.
    pose proof (qle _ _ (pair_book _ _ _ _ _ _ _ _ B)) as X.
    inversion B; subst.
    match goal with A:Book [_] _ _|-_ =>
      pose proof (first_read u w _ _ _ _ _ (S (S j)) A) as Y;
      pose proof (last_bounds A) as V0;
      pose proof (qle 3 _ (saved_dim A)) as D0 end.
    destruct (P (S (S j)) ltac:(lia)) as [R S0].
    change (1586<=q x) in X. change (3<=q (dim t)) in D0.
    assert (N:price y<=q x) by (unfold price; destruct (small y); lra).
    pose proof (add_page R S0 N V0 D0).
    rewrite reading, <- (times_H _ _ _),Y. change (first [Call x v t;Call y v' t']) with y. cbn [acc]. lra.
  - destruct h as [|[x v t] h]; cbn [length] in F; [discriminate|].
    assert (U:first (Call x v t::h)=first h).
    { rewrite first_next. destruct h; cbn [length] in *; [discriminate|reflexivity]. }
    inversion B; subst.
    match goal with A:Book h _ _, X:(18<=x)%Z|-_ =>
      pose proof (IHm (S j) _ _ _ A ltac:(lia) ltac:(lia)
        ltac:(intros; apply P; lia)) as Y;
      pose proof (last_bounds A) as V0;
      pose proof (qle 3 _ (saved_dim A)) as D0;
      pose proof (qle 18 _ X) as N end.
    destruct (P (S (S j)) ltac:(lia)) as [R S0].
    change (18<=q x) in N. change (3<=q (dim t)) in D0.
    pose proof (add_page R S0 N V0 D0).
    rewrite reading, <- (times_H _ _ _),U. cbn [acc]. lra.
Qed.

Lemma fee {u w j D k gain z E v b} :
  endok u w j D -> Delete (axis w) E -> 0<=v<=2 -> (0<=k)%Z ->
  b+(1#4)*q k <= q gain+(3#4)*q z ->
  G u w (S j)*(q gain+(3#4)*q z+v)+T u w (S j)*(2*q k-v) - pr u E j
    <= b*G u w (S j)+D.
Proof.
  intros [A [B M]] F V0 K X. destruct (M E F) as [P R].
  exact (pay_end A B V0 P R (qnon k K) X).
Qed.

Lemma normal_disc {k gain z} :
  (0<=k)%Z -> (18*k<=gain)%Z -> (24<=z)%Z ->
  18+(1#4)*q k <= q gain+(3#4)*q z.
Proof.
  intros K A B. pose proof (qnon k K).
  pose proof (qle _ _ A) as F. rewrite inject_Z_mult in F.
  change (18*q k<=q gain) in F.
  assert (24<=q z) by exact (qle 24 _ B). lra.
Qed.

Lemma input {h r a} : Book h r a -> h<>[] -> 0<=q (first h).
Proof.
  intros B. induction B as [|h r t x v i a b K IH X]; [contradiction|].
  intros _. rewrite first_next. destruct h.
  - cbn. apply qnon. lia.
  - apply IH. discriminate.
Qed.

Theorem soundQ : forall u w n old D (rr B0 B1:Q),
  reach u w n old -> endok u w n D ->
  (forall c, old=Some c -> stepok u w (S n)) ->
  stepok u w (S (S n)) ->
  G u w (S (S n)) <= rr ->
  suff u w n old D B0 1570 1548 ->
  suff u w n old D B1 1000 986 ->
  forall h r a0 k gain z E j,
  S (S n)=S (j+length h) -> Book h r a0 -> h<>[] ->
  (0<=k)%Z -> (18*k<=gain)%Z -> (24<=z)%Z -> second h gain z ->
  Delete (axis w) E ->
  favorable u j (axis w) E \/
  pr u (adjust h k gain ((3#4)*q z) (axis w)) (S (S n)) - pr u E j <=
  rr*q (first h)+(if Z.ltb (first h) 2000 then B0 else B1).
Proof.
  intros u w n old D rr B0 B1 R F S0 _ M U V h r a0 k gain z E j I B N K A Z0 X Y.
  pose proof (Qmult_le_compat_r _ _ _ M (input B N)) as L0.
  assert (P:suff u w n old D (if Z.ltb (first h) 2000 then B0 else B1)
      (price (first h)) (disc (first h))).
  { unfold price,disc,small. destruct (Z.ltb (first h) 2000); assumption. }
  clear U V. unfold suff in P. cbv zeta in P.
  pose proof (last_bounds B) as V0.
  pose proof (ledger_total u w h k gain ((3#4)*q z) j) as L1. rewrite <- I in L1.
  destruct (length h) as [|[|m]] eqn:W; [destruct h; [contradiction|discriminate]| |].
  - right. assert (n=j) by lia. subst n.
    destruct h as [|[x v t] [|e h]]; try discriminate.
    pose proof (fee F Y V0 K (single_disc K A Z0 X)) as L2.
    pose proof (first_read u w x v t r a0 (S j) B) as L3.
    change (first [Call x v t]) with x in *. destruct P as [U _]. lra.
  - assert (W0:n=(j+S m)%nat) by lia.
    destruct (reaches R j m E W0 Y) as [U|(c & D0 & O0 & F0 & C0 & P0)].
    + now left.
    + right. pose proof (fee F0 Y V0 K (normal_disc K A Z0)) as L2.
      assert (P1:forall i, (S j<i<=S n)%nat -> stepok u w i).
      { intros i H0. destruct (Nat.eq_dec i (S n)) as [->|]; [exact (S0 _ O0)|apply P0; lia]. }
      pose proof (pages B W W0 P1) as L3.
      pose proof (proj2 P c O0) as Q0. cbn [acc] in C0. lra.
Qed.

Theorem sound : BandLateDefs32.sound.
Proof.
  intros u w n old D l R F S0 S1 r L0 M U V h t a0 k gain z E j I B N K A Z0 X Y.
  destruct (soundQ _ _ _ _ _ _ _ _ R F S0 S1 M U V h t a0 k gain z E j I B N K A Z0 X Y)
    as [P|P]; [now left|].
  right. split; [exact L0|].
  unfold BandDue32.at_x. rewrite inject_Z_plus, inject_Z_mult.
  unfold r in P. destruct (Z.ltb (first h) 2000); lra.
Qed.

End BandLate32.

Module BandLateTailProof32.
(* The same cost envelope suffices at every quiet degree.  The two
   branches of the deletion charge use the same constant line. *)
Import QArith ZArith Lqa Lia List.
Import Series27 Transfer27 Low27 Wave27 Clock32 Trace32 Laws32 Rates32 Ledger32
  BandLateDefs32 BandLateTail32.
Local Open Scope Q_scope.
Local Notation r := BandDue32.unit.

Lemma grow u i : r u (S i) == (151#100)*r u i.
Proof. unfold BandDue32.unit, Qdiv. cbn [geom]. ring. Qed.

Local Opaque BandDue32.unit G T JG.
Definition cap u i := 10000000000*r u i.
Lemma cap_le {u i} : 0<=r u i -> cap u i<=cap u (S i).
Proof. unfold cap. rewrite grow. lra. Qed.

Lemma quiet_signs {u w i} : quiet u w i -> 0<=r u i /\ stepok u w i.
Proof. intros [[A B] [[C D] _]]. unfold stepok. repeat split; lra. Qed.

Lemma last {u w i} : quiet u w i -> quiet u w (S i) ->
  endok u w i (cap u i).
Proof.
  intros A B. destruct (quiet_signs B) as [_ [G0 T0]].
  split; [exact G0|]. split; [lra|].
  intros E D. destruct (quiet_signs A) as [R _].
  destruct A as [_ [_ [_ F]]]. specialize (F E D).
  destruct B as [_ [[L _] _]]. rewrite grow in L.
  unfold cap. split; lra.
Qed.

Lemma next u w i : seed u w i -> quiet u w i -> quiet u w (S i) ->
  seed u w (S i).
Proof.
  intros (c & P & K) A B. change (c<=cap u i) in K.
  pose proof (cap_le (proj1 (quiet_signs A))) as M.
  pose proof (proj2 (quiet_signs B)) as S0. pose proof (proj1 S0).
  exists (cap u (S i)). split; [|apply Qle_refl].
  eapply push; [exact P|exact (last A B)|lra|].
  intros v V. injection V as <-. split; [exact S0|lra].
Qed.

Lemma run u w a n : seed u w a -> (a<=n)%nat ->
  (forall i, (a<=i<=n)%nat -> quiet u w i) -> seed u w n.
Proof.
  intros A R. induction R; [auto|].
  intro B. apply next; [apply IHR; intros; apply B|apply B|apply B]; lia.
Qed.

Lemma room {u w i} : quiet u w i -> quiet u w (S i) -> quiet u w (S (S i)) ->
  3*T u w (S (S i))-JG u w (S (S i))+986*G u w (S i)+cap u i
  <=60*G u w (S (S i)).
Proof.
  intros A [[_ B] _] [[C _] [[_ D] [E _]]].
  pose proof (proj1 (quiet_signs A)) as R.
  pose proof (grow u i). pose proof (grow u (S i)).
  unfold cap. lra.
Qed.

Lemma bills u w i c : c<=cap u i ->
  quiet u w i -> quiet u w (S i) -> quiet u w (S (S i)) ->
  let b:=60*G u w (S (S i)) in
  suff u w i (Some c) (cap u i) b 1570 1548 /\
  suff u w i (Some c) (cap u i) b 1000 986.
Proof.
  intros K A B C. pose proof (room A B C).
  pose proof (proj1 (proj2 (quiet_signs B))).
  unfold suff. cbv zeta. repeat split; try lra.
  all: intros v V; injection V as <-; lra.
Qed.

Definition paid u w i := forall h t a0 k gain z E j,
  i=S (j+length h) -> Book h t a0 -> h<>nil ->
  (0<=k)%Z -> (18*k<=gain)%Z -> (24<=z)%Z -> second h gain z ->
  Delete (axis w) E ->
  favorable u j (axis w) E \/
  pr u (adjust h k gain ((3#4)*inject_Z z) (axis w)) i-pr u E j <= 60*G u w i.

Lemma pay u w i : seed u w i -> quiet u w i ->
  quiet u w (S i) -> quiet u w (S (S i)) -> paid u w (S (S i)).
Proof.
  intros (c & P & K) A B C h t a0 k gain z E j I F N Z0 D Z1 R Y.
  destruct (bills u w i c K A B C) as [B0 B1].
  pose proof (proj2 (quiet_signs B)) as S0.
  pose proof (proj2 (quiet_signs C)) as S1.
  destruct (BandLate32.soundQ _ _ _ _ _ 0 _ _ P (last A B)
    (fun _ _ => S0) S1 (proj1 S1) B0 B1 h t a0 k gain z E j I F N Z0 D Z1 R Y)
    as [H0|H0]; [now left|].
  right. destruct (Z.ltb (first h) 2000) in H0; lra.
Qed.

End BandLateTailProof32.

Module Export Fees32.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Star27 Machine32 Init32 Clock32 Marks32 ListNotations.
Import Series27 Transfer27 Birth27 Low27 Cone27 Window27 Trace32.
Local Notation q := inject_Z.
Local Notation row := Star27.C.
Local Notation cst := constant.
Local Open Scope Q_scope.
Import Series32.
Local Open Scope Z_scope.
Import Laws32.
Import Levels32.
Import Rates32 Ledger32.
Local Open Scope Q_scope.

Module FeeCell32.
Import Mix32 TailCell32.
Lemma price_mul u x w j :
  pr u (diff (axis w)*tagfee MeshMasks32.qx x)%fps j ==
    MeshMasks32.qx x*pr u (diff (axis w)) j.
Proof.
  unfold tagfee. rewrite <- (MeshMasks32.px _ _ _ _).
  apply pr_eq. ring.
Qed.
Lemma by_paid u j :
  (forall w, BandLateDefs32.G u w (S j)<=0) ->
  (forall w, BandLateTailProof32.paid u w (S j)) ->
  fee_ok u j.
Proof.
  intros V B h r a0 k gain z E w m L0 D N X Y Z W F [_ R] _.
  destruct (B w _ _ _ _ _ _ _ _ (f_equal S L0) D N X Y Z W F) as [P|P]; [now left|].
  right. rewrite price_mul. specialize (V w). unfold BandLateDefs32.G in *. nra.
Qed.
End FeeCell32.

Module Small32.
Definition front (u:nat) (wait:bool) : nat :=
  match u with O | 1%nat => 2 | 2%nat => if wait then 2 else 3
  | 3%nat | 4%nat | 5%nat | 6%nat | 7%nat => 3 | _ => 4 end.
Definition coeff u wait := (Cone27.test*power u*diff (axis wait))%fps.
Record checks (u:nat) (wait:bool) (r:ser) : Prop := {
  ready E j : Delete (axis wait) E ->
    (S j<front u wait)%nat -> favorable u j (axis wait) E;
  neg t : (front u wait<=t<=32)%nat ->
    let G := coeff u wait in G t<=0 /\ 8*mul G H t<= -G t /\ 0<=r t;
  fund t : (front u wait<=t<32)%nat ->
    let G := coeff u wait in
    r t<=r (S t) /\ G (S t)+8*r (S t)<=0 /\ mul G H (S t)+2*r t<=r (S t);
  compare t i : (front u wait<=t<=i)%nat -> (i<=32)%nat ->
    let G := coeff u wait in 7*G i<=G t;

  end_fee t E : (front u wait<=S t<=32)%nat -> Delete (axis wait) E ->
    let G := coeff u wait in
    26*G (S t)<=pr u E t /\ 26*G (S t)-2*mul G H (S t)<=pr u E t;
  jac t : (front u wait<=t<32)%nat ->
    let G := coeff u wait in
    -96*G (S t)+3*mul G H (S t)+804*G t<=mul G J (S t)
}.
End Small32.

Module SmallFee32.
Import Small32 RootLateHistory32 BandDue32.
Lemma absorb_step {v d x b g h m y r s} :
  0<=r<=s -> g+8*s<=0 -> h+2*r<=s ->
  0<=v<=2 -> 2<=d<=m+8 -> b<=13 ->
  0<=y -> 24+2*x<=8*(x-y) -> 18<=x ->
  g*(x+v)+h*(d-v)+r*(m+2*x+d+b)<=s*m+y*g.
Proof.
  intros [A B] C D F X V T K W.
  assert (N:(h+r)*(d-v)<=(s-r)*(m+8)).
  { eapply Qle_trans with (y:=(s-r)*(d-v)).
    - apply Qmult_le_compat_r; lra.
    - rewrite (Qmult_comm _ (d-v)), (Qmult_comm _ (m+8)).
      apply Qmult_le_compat_r; lra. }
  assert (E:g*(x+v-y)<= -s*(2*x+15)).
  { eapply Qle_trans with (y:=(-8*s)*(x+v-y)).
    - apply Qmult_le_compat_r; lra.
    - nra. }
  nra.
Qed.

Definition hold (h:list event) :=
  match h with [] | [_] => 0 | _ => 986 end.
Section Low.
Variables u : nat.
Variable wait : bool.
Variable r : ser.
Let G := coeff u wait.
Variable n : nat.
Hypothesis pay_step : forall t, (front u wait<=t<n)%nat ->
  0<=r t /\ r t<=r (S t) /\ G (S t)+8*r (S t)<=0 /\ mul G H (S t)+2*r t<=r (S t).

Lemma carried {h s a0} : Book h s a0 -> h<>[] ->
  forall i, (front u wait<=i)%nat -> (i+length h<=n)%nat ->
  let j := (i+length h)%nat in
  exists m c, Bound c m s /\ (-1<=c)%Z /\ (0<=m)%Z /\
    ledger h G i+r i*q m<=64*G j+3*mul G H j+hold h*G (pred j).
Proof.
  induction 1 as [|h s t x v b a0 c L0 IH X E V K D]; [contradiction|].
  intros _ i M I0 j. unfold j. cbn [length] in I0 |- *.
  rewrite Nat.add_succ_r in I0 |- *.
  destruct (pay_step i ltac:(lia)) as (R3 & R0 & R1 & R2).
  pose proof (plain_run _ _ _ _ _ _ D) as U0.
  destruct h as [|[y w t0] h].
  - destruct (blank_book L0) as [Z _]. subst s.
    destruct (run_mass _ _ _ _ U0 X V _ _ 0 blank_mass ltac:(change (0<=3)%Z;lia))
      as (k & C & F).
    change (dim bare) with 3%Z in *. exists (0+2*x+3+v+k)%Z,0%Z.
    split; [exact F|]. split; [lia|]. split; [lia|].

    rewrite reading,no_ledger. cbn [length hold last_v]. rewrite Nat.add_0_r.
    change (dim bare) with 3%Z.
    assert (P:94<=q x).
    { apply (qle 94 x). pose proof (head_book L0) as B.
      change (b=cold) in B. subst b. exact (proj1 K). }
    assert (Y:q (0+2*x+3+v+k)<=2*q x+16).
    { eapply Qle_trans with (y:=q (2*x+16)).
      - apply qle; lia.
      - rewrite inject_Z_plus, inject_Z_mult. change (q 2) with 2. change (q 16) with 16. lra. }
    change (q 3) with 3. nra.
  - specialize (IH ltac:(discriminate) (S i) ltac:(lia) I0).
    destruct IH as (m & b0 & Q0 & B0 & M0 & IH).
    assert (SD:(2<=dim s<=m+8)%Z).
    { destruct s as [[d g c0] t1]. apply tail_mass in Q0. cbn [dim]. lia. }
    destruct (run_mass _ _ _ _ U0 X V _ _ 0 Q0 ltac:(lia)) as (k & C & F).
    exists (m+2*x+dim s+v+k)%Z,0%Z.
    split; [exact F|]. split; [lia|]. split; [lia|].

    pose proof (qle (v+k) 13 ltac:(lia)) as T. change (q 13) with 13 in T.
    pose proof (qle 18 x X) as XX. change (q 18) with 18 in XX.
    assert (A:2<=q (dim s)<=q m+8).
    { split; [apply (qle 2);lia|]. pose proof (qle _ _ (proj2 SD)) as Z.
      rewrite inject_Z_plus in Z. exact Z. }
    set (d:=match h with []=>986 | _=>0 end).
    assert (LB:0<=d /\ 24+2*q x<=8*(q x-d)).
    { unfold d. destruct h; [|split;lra].
      assert (B:(1586<=x)%Z) by (eapply pair_book; eapply page; eassumption).
      pose proof (qle 1586 x B). change (q 1586) with 1586 in *. split; lra. }
    pose proof (absorb_step (conj R3 R0) R1 R2
      (last_bounds L0) A T (proj1 LB) (proj2 LB) XX) as Z.
    rewrite reading. replace (m+2*x+dim s+v+k)%Z with (m+2*x+dim s+(v+k))%Z by lia.
    rewrite !inject_Z_plus, inject_Z_mult. rewrite inject_Z_plus in Z.
    change (q 2) with 2. cbn [hold length Nat.add pred] in IH |- *.
    destruct h.
    + cbn [hold length Nat.add pred] in IH |- *. rewrite ?Nat.add_succ_r, ?Nat.add_0_r in IH |- *.
      unfold d in Z. lra.
    + cbn [hold length Nat.add pred] in IH |- *. unfold d in Z. lra.
Qed.
End Low.

Lemma terminal1 x k v g h e b y :
  g<=0 -> 8*h<= -g -> 182*y<=e -> 182*y-2*h<=e ->
  0<=v<=2 -> 0<=k -> 18*k<=x ->
   ((b==0 /\ 1000<=x /\ y==g) \/ b==986) ->
  b*y+(x+v)*g+(2*k-v)*h<=e+804*y.
Proof.
  intros G A B D V K X T.
  assert (Q0: v*g-v*h<=e-182*y).
  { destruct (Qlt_le_dec h 0); nra. }
  assert (Q1: x*g+2*k*h<= (x-k/4)*g).
  { unfold Qdiv. change (/4) with (1#4). nra. }
  assert (Q2:0<=x-k/4) by (unfold Qdiv;change (/4) with (1#4);lra).
  destruct T as [[F [J L0]]|F].
  - assert (Q3:986<=x-k/4) by (unfold Qdiv;change (/4) with (1#4);lra). nra.
  - nra.
Qed.

Definition code u i wait z :=
  if Nat.leb i (front u wait) then None else Some (cost 0 (160*z) (160*z)).
End SmallFee32.

Module SmallFull32.
Import Small32 SmallFee32 RootLateHistory32 BandDue32 BandLateTail32.
Local Notation paid := BandLateTailProof32.paid.

Section Small.
Variables u : nat.
Variable wait : bool.
Variable r : ser.
Variable Ck : checks u wait r.
Let G := coeff u wait.
Let a0 := unit u.
Lemma phase : (front u wait<=4)%nat.
Proof.
  unfold front. destruct u as [|[|[|[|[|[|[|[|v]]]]]]]]; destruct wait; lia.
Qed.

Definition basic i :=
  -120000000*a0 i<=G i<=-65000000*a0 i /\
  -45000000*a0 i<=mul G H i<=-20000000*a0 i /\
  -7000000000*a0 i<=mul G J i /\
  (forall E, Delete (axis wait) E -> -8000000000*a0 i<=pr u E i).
Lemma basic_ok i : quiet u wait i -> basic i.
Proof.
  unfold quiet,basic,BandLateDefs32.G,BandLateDefs32.T,BandLateDefs32.JG.
  assert (A:pr u (diff (axis wait)) ≡ G) by (unfold pr,G,coeff;ring).
  assert (B:pr u (diff (axis wait)*H)%fps ≡ mul G H) by (unfold pr,G,coeff;ring).
  assert (D:pr u (diff (axis wait)*J)%fps ≡ mul G J) by (unfold pr,G,coeff;ring).
  cbv zeta. rewrite (A i), (B i), (D i). tauto.
Qed.
Lemma nonneg i : basic i -> 0<=a0 i.
Proof. intros [[A B] _];lra. Qed.

Lemma incr i : a0 (S i)==(151#100)*a0 i.
Proof. exact (BandLateTailProof32.grow _ _). Qed.
Lemma mono i j : basic i -> (i<=j)%nat -> a0 i<=a0 j.
Proof.
  intros K N. pose proof (nonneg i K).
  induction N; [lra|]. rewrite incr. lra.
Qed.
Variable n : nat.
Hypothesis R : (32<n)%nat -> forall i, (31<=i<=n)%nat -> basic i.
Definition saved (i:nat) := r (Nat.min i (if Nat.leb n 32 then n else 31)).

Lemma extend i : (front u wait<=i<n)%nat ->
  0<=saved i /\ saved i<=saved (S i) /\ G (S i)+8*saved (S i)<=0 /\
  mul G H (S i)+2*saved i<=saved (S i).
Proof.
  intros V. unfold saved.
  set (b:=if Nat.leb n 32 then n else 31%nat).
  assert (b<=32)%nat by (unfold b;destruct (Nat.leb_spec n 32);lia).
  destruct (lt_dec i b) as [L0|L0].
  - rewrite !Nat.min_l by lia.
    split; [exact (proj2 (proj2 (Small32.neg _ _ _ Ck i ltac:(lia))))|].
    exact (fund _ _ _ Ck i ltac:(lia)).
  - assert (32<n /\ b=31)%nat as [U0 Eb].
    { unfold b in *. destruct (Nat.leb_spec n 32); lia. }
    specialize (R U0). rewrite Eb in L0 |- *. rewrite !Nat.min_r by lia. pose proof phase.
    destruct (Small32.neg _ _ _ Ck 31%nat ltac:(lia)) as (_&_&P).
    destruct (fund _ _ _ Ck 30%nat ltac:(lia)) as (_&P0&_).
    destruct (fund _ _ _ Ck 31%nat ltac:(lia)) as (U&P1&_).
    fold G in P0,P1.
    destruct (R 31%nat ltac:(lia)) as [[D _] _].

    destruct (R (S i) ltac:(lia)) as [[_ B] [[_ T] _]].
    pose proof (incr i) as Y.
    split; [exact P|]. split; [lra|]. split.
    + destruct (Nat.eq_dec i 31) as [->|I0]; [lra|].
      pose proof (mono 32%nat i (R 32%nat ltac:(lia)) ltac:(lia)).
      pose proof (incr 31%nat). lra.
    + pose proof (mono 31%nat i (R 31%nat ltac:(lia)) ltac:(lia)). lra.
Qed.

Lemma budget {i t E} : S i=n ->
  (front u wait<=S t<=i)%nat -> Delete (axis wait) E ->
  let g:=G (S t) in let h:=mul G H (S t) in
  g<=0 /\ 8*h<= -g /\ 182*G i<=pr u E t /\ 182*G i-2*h<=pr u E t.
Proof.
  intros I0 L0 A g h. unfold g,h. pose proof phase.
  destruct (le_dec i 32) as [Ci|Ci].
  { destruct (Small32.neg _ _ _ Ck (S t) ltac:(lia)) as (P & Q0 & _).
    destruct (end_fee _ _ _ Ck t E ltac:(lia) A) as (U & D).
    pose proof (Small32.compare _ _ _ Ck _ _ L0 Ci) as B.
    cbv zeta in B. unfold G. repeat split;lra. }
  specialize (R ltac:(lia)).
  destruct (le_dec (S t) 31) as [Y|Y].
  - destruct (Small32.neg _ _ _ Ck (S t) ltac:(lia)) as (P & Q0 & _).
    destruct (end_fee _ _ _ Ck t E ltac:(lia) A) as (U & D). fold G in P,Q0,U,D.
    assert (F:7*G i<=G (S t)).
    { pose proof (Small32.compare _ _ _ Ck (S t) 31%nat ltac:(lia) ltac:(lia)) as B.
        cbv zeta in B. fold G in B.
        destruct (R 31%nat ltac:(lia)) as [[K _] _].
        destruct (R i ltac:(lia)) as [[_ X] _].
        pose proof (incr 31%nat). pose proof (incr 32%nat).
        pose proof (mono 33%nat i (R 33%nat ltac:(lia)) ltac:(lia)). lra. }
    repeat split; lra.

  - destruct (R (S t) ltac:(lia)) as [[U V] [[D B] _]].
    destruct (R i ltac:(lia)) as [[_ W] _].
    destruct (R t ltac:(lia)) as [_ [_ [_ K]]]. specialize (K E A).
    pose proof (mono t i (R t ltac:(lia)) ltac:(lia)).
    pose proof (mono (S t) i (R (S t) ltac:(lia)) ltac:(lia)).
    pose proof (nonneg _ (R (S t) ltac:(lia))). repeat split;lra.
Qed.

Lemma jacobian i : S i=n -> (front u wait<=i)%nat ->
  -96*G (S i)+3*mul G H (S i)+804*G i<=mul G J (S i).
Proof.
  intros K Fr. destruct (le_dec n 32).
  { exact (jac _ _ _ Ck i ltac:(lia)). }
  specialize (R ltac:(lia)). destruct (R (S i) ltac:(lia)) as [[A B] [[D F] [K0 _]]].
  destruct (R i ltac:(lia)) as [[_ W] _]. pose proof (incr i). lra.
Qed.
End Small.

(* Both regimes use the same payment. The reserve is frozen at 31
   only if the row extends beyond the verified prefix. *)
Lemma paid_prefix u wait r h s a0 k gain z E t :
  checks u wait r ->
  ((32<S (t+length h))%nat -> forall i, (31<=i<=S (t+length h))%nat -> quiet u wait i) ->
  Book h s a0 -> h<>[] -> (0<=k)%Z -> (18*k<=gain)%Z -> (24<=z)%Z ->
  second h gain z -> Delete (axis wait) E ->
  favorable u t (axis wait) E \/
  ((front u wait<S (t+length h))%nat /\
   pr u (diff (axis wait)) (S (t+length h))<=0 /\
   pr u (adjust h k gain ((3#4)*q z) (axis wait)) (S (t+length h))-pr u E t
      <=160*pr u (diff (axis wait)) (S (t+length h))).
Proof.
  intros Ck I0 B N K D Z W A.
  destruct (lt_dec (S t) (front u wait)) as [J0|M].
  - left. exact (ready _ _ _ Ck _ _ A J0).
  - right. assert (0<length h)%nat as J0 by (destruct h; [contradiction|cbn;lia]).
    split; [lia|]. set (i:=(t+length h)%nat) in *.
    assert (P0:(32<S i)%nat -> forall j, (31<=j<=S i)%nat -> basic u wait j).
    { intros T j U. apply basic_ok. exact (I0 T j U). }
    pose proof (extend _ _ _ Ck _ P0) as Pay.
    destruct (carried _ _ _ _ Pay B N (S t) ltac:(lia) (le_n (S i)))
      as (m & c & _ & _ & M0 & H0).
    destruct (budget _ _ _ Ck _ P0 (i:=i) (t:=t) (E:=E) eq_refl ltac:(unfold i;lia) A)
      as (G0 & G1 & A0 & A1).
    pose proof (jacobian _ _ _ Ck _ P0 i eq_refl ltac:(unfold i;lia)) as G3.
    pose proof (Pay (S t) ltac:(unfold i;lia)) as [R0 _].
    destruct (Pay i ltac:(unfold i;lia)) as (Y0&Y1&Y2&_).
    set (G:=coeff u wait) in *.
    pose proof (qle _ _ D) as V. rewrite inject_Z_mult in V. change (q 18) with 18 in V.
    pose proof (qnon z ltac:(lia)) as Pz.
    set (x:=(q gain+(3#4)*q z)%Q).
    assert (T0:hold h==0 /\ 1000<=x /\ G i==G (S t) \/ hold h==986).
    { destruct h as [|[a b c0] h]; [contradiction|]. destruct h as [|e h].
      - left. cbn [second label wait_tag fictitious] in W.
        pose proof (qle _ _ (proj1 W)) as Y.
        rewrite !inject_Z_plus, !inject_Z_mult, ?inject_Z_plus in Y.
        change (q 3) with 3 in Y. change (q 4) with 4 in Y.
        change (q 0) with 0 in Y. change (q 4000) with 4000 in Y.
        replace i with (S t) by (unfold i;cbn [length];lia).
        split; [reflexivity|]. split; [unfold x;lra|reflexivity].
      - right. reflexivity. }
    pose proof (terminal1 x _ _ _ _ _ _ _ G0 G1 A0 A1 (last_bounds B) (qnon _ K)
      ltac:(unfold x;lra) T0) as L0.

    assert (A2:pr u (adjust h k gain ((3#4)*q z) (axis wait)) ≡
      (G*(bill h+lag (length h)*stub x (q k)-J))%fps)
       by (unfold pr,adjust,G,coeff,x; ring).
    assert (A3:pr u (diff (axis wait)) ≡ G) by (unfold pr,G,coeff;ring).
    rewrite (A2 (S i)), (A3 (S i)). split; [lra|].
    pose proof (tail_cost J h G (S t) x (q k)) as Final0. cbv zeta in Final0.
    change (S t+length h)%nat with (S i) in Final0. rewrite Final0.
    change (S t+length h)%nat with (S i) in H0 |- *. cbn [pred] in H0.
    pose proof (qnon _ M0) as PosM. cbv zeta in G3. nra.
Qed.

Theorem payment {u wait r i z} : checks u wait r ->
  (i<=32)%nat -> pr u (diff (axis wait)) i<=unit u i*q z ->
  valid u i wait (code u i wait z).
Proof.
  intros Ck I0 A h s a0 k gain y E t L0 B N K D Z W F.
  destruct (paid_prefix u wait r h s a0 k gain y E t Ck ltac:(intro;exfalso;lia) B N K D Z W F)
    as [T|[J0 [_ R]]]; [now left|right].
  rewrite <- L0 in J0,R. unfold code. rewrite (proj2 (Nat.leb_gt _ _) J0).
  cbn [bound]. split; [cbn [slope];lia|].
  replace (at_x (cost 0 (160*z) (160*z)) (first h)) with (160*z)%Z by
    (unfold at_x; cbn [slope base0 base1]; destruct (first h <? 2000)%Z;lia).
  rewrite inject_Z_mult. change (q 160) with 160. lra.
Qed.

Theorem tail {u wait r} n : checks u wait r ->
  (forall i, (31<=i<=n)%nat -> quiet u wait i) ->
  paid u wait n.
Proof.
  intros Ck P h s a0 k gain z E t J B N K D Z W A. subst n.
  destruct (paid_prefix _ _ _ _ _ _ _ _ _ _ _ Ck (fun _=>P) B N K D Z W A)
    as [U|[_ [L0 R]]];[now left|right].
  unfold BandLateDefs32.G. lra.
Qed.
End SmallFull32.
End Fees32.

Module SmallCode32.
(* Exact short prefixes for #32, in the integer representation of #27.
   All comparisons below will be in units of 100^32, irrespective of t. *)
Import QArith ZArith List Lia Lqa.
Import ListNotations Series27 Transfer27 Cone27 Wave27 HCode27 HPrefix27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Definition cap := 33%nat.
Definition code := exacts cap.
Definition trim x := mk (den x) (firstn cap (data x)) 0.
Definition dot x y := trim (mult x y).
Lemma trunc p x : code p x -> code p (trim x).
Proof.
  intros X i N. cbn [trim data den]. rewrite get_first by assumption. auto.
Qed.
Lemma dot_ok p r x y : code p x -> code r y -> code (mul p r) (dot x y).
Proof. intros A B. apply trunc,sees_mult; auto. unfold cap,size;lia. Qed.
Lemma same_ok p r x : p ≡ r -> code r x -> code p x.
Proof. intros E A i I. rewrite (E i). auto. Qed.
Lemma minus_ok p r x y : code p x -> code r y -> code (sub p r) (minus x y).
Proof. intros A B. apply sees_add; [exact A|now apply sees_neg]. Qed.
Lemma c_ok y : code (constant y) (enc y).
Proof. apply exacts_cut; [unfold cap,size;lia|apply valid_enc]. Qed.
Lemma ell_ok : code L ell.
Proof. apply exacts_cut; [unfold cap,size;lia|apply valid_ell]. Qed.
Definition ac := trim ap.
Lemma ac_ok : code a ac.
Proof. apply trunc,exact_a;unfold cap,size;lia. Qed.

Fixpoint powz (x:Z) j : Z :=
  match j with O=>1%Z | S i=>(x*powz x i)%Z end.
Definition geoc (x:Z) := mk 1 (map (powz x) (seq O cap)) 0.
Lemma geo_ok x r : q x==100*r -> code (geom r) (geoc x).
Proof.
  intros E i I. cbn [geoc data den]. unfold get.
  rewrite (nth_indep _ _ (powz x O)) by (rewrite length_map,length_seq;auto).
  rewrite map_nth,seq_nth by assumption. change (ds 1) with 1.
  rewrite Nat.add_0_l. clear I. induction i; cbn [powz geom]; [reflexivity|].
  rewrite inject_Z_mult,IHi,E. ring.
Qed.
Definition qc := dot HTune27.testp (geoc 151).
Lemma qc_ok : code Cone27.test qc.
Proof.
  eapply same_ok with (r:=mul HTune27.testN (geom (151#100))).
  - unfold HTune27.testN,HTail27.fac.
    transitivity (Cone27.test*((one-delay (constant (151#100)))*geom (151#100)))%fps.
    + rewrite geometric. ring.
    + ring.
  - apply dot_ok; [apply exacts_cut; [unfold cap,size;lia|apply HTune27.valid_test]|].
    apply geo_ok. reflexivity.
Qed.
Definition hc := dot ell (minus (enc (3#2)) ac).
Definition cc := plus (minus (enc 1) ell) (dot ell hc).
Lemma hc_ok : code H hc.
Proof.
  eapply same_ok; [apply MeshSourceAlgebra32.linear|].
  apply dot_ok; [apply ell_ok|apply minus_ok;[apply c_ok|apply ac_ok]].
Qed.
Lemma cc_ok : code C cc.
Proof.
  eapply same_ok with (r:=(one-L+L*H)%fps).
  - rewrite delay_mul. reflexivity.
  - apply sees_add; [apply minus_ok; [apply c_ok|apply ell_ok]|].
    apply dot_ok; [apply ell_ok|apply hc_ok].
Qed.
Ltac fill := repeat first [apply ac_ok | apply ell_ok | apply cc_ok | apply hc_ok
    | apply c_ok | apply dot_ok | apply minus_ok | apply sees_add].
Definition jc := dot (dot (geoc 100) (geoc 100))
  (minus (enc 12) (dot (dot (plus (enc (3#2)) (dot (enc 3) ac)) ell)
    (plus (enc 1) ell))).
Lemma jc_ok : code Series32.J jc.
Proof.
  eapply same_ok; [apply MeshSourceAlgebra32.J_full|].
  unfold jc. apply dot_ok; [apply dot_ok; apply geo_ok;reflexivity|fill].
Qed.
Fixpoint projected u :=
  match u with O=>qc | S i=>dot (projected i) ac end.
Lemma projected_ok u : code (mul Cone27.test (power u)) (projected u).
Proof.
  induction u as [|u I]; cbn [projected power].
  - eapply same_ok; [|apply qc_ok]. ring.
  - eapply same_ok; [|apply dot_ok; [exact I|apply ac_ok]]. ring.
Qed.

Definition weight := geom 100 32.
Lemma weight_pos : 0<weight.
Proof. apply geom_pos. Qed.
Definition atc x i := q (get (data x) i * powz 100 (32-i)) / ds (den x).
Lemma powz_scale n i : geom 100 i * q (powz 100 n)==geom 100 (n+i).
Proof.
  induction n; cbn [Nat.add geom powz].
  - change (q 1) with 1. ring.
  - rewrite inject_Z_mult,<-IHn. change (q 100) with 100. ring.
Qed.
Lemma atc_ok p x : code p x -> forall i, (i<=32)%nat ->
  atc x i==weight*p i.
Proof.
  intros A i I. unfold atc. rewrite inject_Z_mult,(A i ltac:(unfold cap;lia)).
  assert (W:weight == geom 100 i * q (powz 100 (32-i))).
  { rewrite powz_scale. replace (32-i+i)%nat with 32%nat by lia. reflexivity. }
  rewrite W. field. pose proof (ds_pos (den x)). lra.
Qed.
End SmallCode32.

Module SmallInputs32.
(* The seven possible deletion charges: one merge and the two waiting
   choices with zero or one of two payments.  Products are shared. *)
Import QArith ZArith List Lia Lqa.
Import ListNotations Series27 Transfer27 Low27 Cone27 HCode27
  Rates32 Ledger32 Small32 SmallCode32.
Local Open Scope Q_scope.
Definition bcode (w:bool) := if w then enc 1 else ac.
Definition raw p w := dot p (minus (enc 1) (dot (bcode w) ell)).
Lemma raw_ok u w : code (coeff u w) (raw (projected u) w).
Proof.
  unfold raw,coeff,Transfer27.diff. apply dot_ok; [apply projected_ok|].
  apply minus_ok; [apply c_ok|]. apply dot_ok; [destruct w;[apply c_ok|apply ac_ok]|apply ell_ok].
Qed.
Definition wx l :=
  plus (plus (enc (tau l)) (dot (enc 2) hc))
    (dot ac (minus (minus (enc (5*l)) (dot hc (enc l))) (dot cc (enc (1-2*l))))).
Definition rx l :=
  plus (plus (enc (tau l)) (dot (dot ell ac)
    (plus (minus (enc (5*l-2)) (dot hc (enc l))) (dot cc (enc (2*l))))))
    (dot (enc 2) (dot ell (minus (enc 1) hc))).
Definition mx := dot (enc (5#2)) ac.
Lemma wx_ok l : code (EW l) (wx l).
Proof.
  unfold wx,EW. apply sees_add.
  - apply sees_add; [apply c_ok|apply dot_ok; [apply c_ok|apply hc_ok]].
  - apply dot_ok; [apply ac_ok|]. apply minus_ok.
    + apply minus_ok; [apply c_ok|apply dot_ok; [apply hc_ok|apply c_ok]].
    + apply dot_ok; [apply cc_ok|apply c_ok].
Qed.
Lemma rx_ok l : code (ER l) (rx l).
Proof.
  unfold rx,ER,V. apply sees_add.
  - apply sees_add; [apply c_ok|]. apply dot_ok.
    + apply dot_ok; [apply ell_ok|apply ac_ok].
    + apply sees_add.
      * apply minus_ok; [apply c_ok|apply dot_ok; [apply hc_ok|apply c_ok]].
      * apply dot_ok; [apply cc_ok|apply c_ok].
  - apply dot_ok; [apply c_ok|]. apply dot_ok; [apply ell_ok|].
    apply minus_ok; [apply c_ok|apply hc_ok].
Qed.
Lemma mx_ok : code EM mx.
Proof. unfold mx,EM. apply dot_ok; [apply c_ok|apply ac_ok]. Qed.
Definition fees p (w:bool) :=
  if w then
    let a0:=dot p (wx 0) in let a1:=dot p (wx 1) in
    let b0:=dot p (rx 0) in let b1:=dot p (rx 1) in
    [a0; plus a0 b0; plus a0 b1; a1; plus a1 b0; plus a1 b1]
  else [dot p mx].
Lemma distinct : one<>a.
Proof. intro T. apply (f_equal (fun p=>p O)) in T. vm_compute in T. discriminate. Qed.
Lemma pr0 u E x : code E x -> code (pr u E) (dot (projected u) x).
Proof.
  intro A. eapply same_ok; [|apply dot_ok; [apply projected_ok|apply A]].
  unfold pr. ring.
Qed.
Lemma pr2 u E F x y : code E x -> code F y ->
  code (pr u (add E F)) (plus (dot (projected u) x) (dot (projected u) y)).
Proof.
  intros A B. eapply same_ok; [apply pr_plus|]. apply sees_add;now apply pr0.
Qed.
Lemma pr1 u E x : code E x -> code (pr u (add E zero)) (dot (projected u) x).
Proof. intro A. eapply same_ok; [|apply pr0,A]. unfold pr. ring. Qed.
Lemma fees_ok u w E : Delete (axis w) E ->
  exists x, In x (fees (projected u) w) /\ code (pr u E) x.
Proof.
  intro D. pose proof distinct as N. destruct w; cbn [axis] in D; inversion D; subst;
    try congruence.
  - match goal with U:Wait _ |- _ => destruct U as [e []|e []] end;
      eexists;split.
    + apply in_eq.
    + apply pr1,wx_ok.
    + apply in_cons,in_eq.
    + apply pr2; [apply wx_ok|apply rx_ok].
    + do 2 apply in_cons. apply in_eq.
    + apply pr2; [apply wx_ok|apply rx_ok].
    + do 3 apply in_cons. apply in_eq.
    + apply pr1,wx_ok.
    + do 4 apply in_cons. apply in_eq.
    + apply pr2; [apply wx_ok|apply rx_ok].
    + do 5 apply in_cons. apply in_eq.
    + apply pr2; [apply wx_ok|apply rx_ok].
  - eexists;split; [apply in_eq|apply pr0,mx_ok].
Qed.
End SmallInputs32.

Module SmallTable32.
Import QArith ZArith List Lia Lqa.
Import ListNotations Series27 Transfer27 Low27 Cone27 HCode27
  Rates32 Ledger32 Small32 SmallCode32 SmallInputs32.
Local Open Scope Q_scope.
Definition range lo hi (f:nat->bool) := forallb f (seq lo (hi-lo)).
Lemma range_ok {lo hi f} : range lo hi f=true ->
  forall i, (lo<=i<hi)%nat -> f i=true.
Proof.
  unfold range. rewrite forallb_forall. intros V i R. apply V,in_seq. lia.
Qed.
(* Sentinel 33 means no reserve. A single jump in the reserve is enough
   to absorb the possible isolated positive coefficient of H*G. *)
Definition jump u (w:bool) :=
  nth u (if w then [3;4;33;5]%nat else [4;33;5;33;33;6;33;33;7;7]%nat) 33%nat.
Definition reserve k (x:ser) i := if Nat.leb k i then x k else 0.
Definition ok_early (A B:ser) i := (Qle_bool 0 (B i) && Qle_bool (B i) (A i))%bool.
Definition ok_neg (G X R:ser) i :=
  (Qle_bool (G i) 0 && Qle_bool (8*X i) (-G i) && Qle_bool 0 (R i))%bool.
Definition ok_fund (G X R:ser) i :=
  (Qle_bool (R i) (R (S i)) && Qle_bool (G (S i)+8*R (S i)) 0 &&
    Qle_bool (X (S i)+2*R i) (R (S i)))%bool.
Definition ok_cmp (G:ser) i := range i 33 (fun j=>Qle_bool (7*G j) (G i)).
Definition ok_jac (G X Y:ser) i :=
  Qle_bool (-96*G (S i)+3*X (S i)+804*G i) (Y (S i)).
Definition ok_fee (G X E:ser) i :=
  (Qle_bool (26*G (S i)) (E i) &&
    Qle_bool (26*G (S i)-2*X (S i)) (E i))%bool.
Definition examine u w G X Y A B (F:list ser) :=
  let n:=front u w in let R:=reserve (jump u w) X in
  (range 0 (Nat.pred n) (ok_early A B) &&
   range n 33 (ok_neg G X R) &&
   range n 32 (ok_fund G X R) &&
   range n 33 (ok_cmp G) &&
   forallb (fun E=>range (Nat.pred n) 32 (ok_fee G X E)) F &&
   range n 32 (ok_jac G X Y))%bool.
Definition series x : ser :=
  let l:=map (atc x) (seq O cap) in fun i=>nth i l 0.
Definition checked u w :=
  let p:=projected u in let G:=raw p w in let A:=dot G ac in
  examine u w (series G) (series (dot G hc)) (series (dot G jc))
    (series A) (series (dot A hc)) (map series (fees p w)).
Definition shows (p x:ser) := forall i, (i<=32)%nat -> x i==weight*p i.
Lemma series_ok p x : code p x -> shows p (series x).
Proof.
  intros A i I. unfold series.
  rewrite (nth_indep _ _ (atc x O)) by (rewrite length_map,length_seq;unfold cap;lia).
  rewrite map_nth,seq_nth by (unfold cap;lia).
  apply atc_ok; assumption.
Qed.
Lemma jump_ok k p x :
  shows p x -> shows (reserve k p) (reserve k x).
Proof.
  intros A i I. unfold reserve. destruct (Nat.leb k i) eqn:L;
  [apply A;apply Nat.leb_le in L;lia|ring].
Qed.
Lemma front_bounds u w : (2<=front u w<=4)%nat.
Proof. destruct w; do 8 (destruct u as [|u]; [cbn [front];lia|]); cbn [front];lia. Qed.
End SmallTable32.

Module SmallProof32.
Import QArith ZArith List Lia Lqa.
Import ListNotations Series27 Transfer27 Low27 Cone27 HCode27 Rates32 Ledger32
  Small32 SmallCode32 SmallInputs32 SmallTable32 RootLateEarly32.
Local Open Scope Q_scope.
Local Opaque weight.
Lemma cancel a b : weight*a<=weight*b -> a<=b.
Proof. intro P. apply Qmult_le_l with (z:=weight); [apply weight_pos|exact P]. Qed.
Lemma early_check A X Z i : (i<=32)%nat ->
  shows A X -> shows (mul A H) Z -> ok_early X Z i=true ->
  0<=A i /\ 0<=mul A H i /\ 0<=mul A (sub one H) i.
Proof.
  intros I U V. unfold ok_early. rewrite Bool.andb_true_iff,!Qle_bool_iff,(U i I),(V i I).
  assert (D:mul A (sub one H)≡sub A (mul A H)) by ring.
  rewrite (D i). unfold sub,add,opp. intros. repeat split;apply cancel;lra.
Qed.
Lemma neg_check {G X R p h r i} : (i<=32)%nat ->
  shows p G -> shows h X -> shows r R -> ok_neg G X R i=true ->
  p i<=0 /\ 8*h i<= -p i /\ 0<=r i.
Proof.
  intros I U V W. unfold ok_neg.
  rewrite !Bool.andb_true_iff,!Qle_bool_iff,(U i I),(V i I),(W i I).
  intros. repeat split;apply cancel;lra.
Qed.
Lemma fund_check {G X R p h r i} : (i<32)%nat ->
  shows p G -> shows h X -> shows r R -> ok_fund G X R i=true ->
  r i<=r (S i) /\ p (S i)+8*r (S i)<=0 /\ h (S i)+2*r i<=r (S i).
Proof.
  intros I U V W. unfold ok_fund.
  rewrite !Bool.andb_true_iff,!Qle_bool_iff,(U (S i) I),(V (S i) I),
    (W (S i) I),(W i ltac:(lia)). intros. repeat split;apply cancel;lra.
Qed.
Lemma cmp_check {G p} i j : (i<=j<=32)%nat ->
  shows p G -> ok_cmp G i=true -> 7*p j<=p i.
Proof.
  intros I U T. unfold ok_cmp in T.
  pose proof (range_ok T j ltac:(lia)) as D.
  rewrite Qle_bool_iff,(U j ltac:(lia)),(U i ltac:(lia)) in D.
  apply cancel. lra.
Qed.
Lemma jac_check {G X Y p h y i} : (i<32)%nat ->
  shows p G -> shows h X -> shows y Y -> ok_jac G X Y i=true ->
  -96*p (S i)+3*h (S i)+804*p i<=y (S i).
Proof.
  intros I U V W. unfold ok_jac.
  rewrite Qle_bool_iff,(U (S i) I),(V (S i) I),(W (S i) I),(U i ltac:(lia)).
  intros. apply cancel;lra.
Qed.
Lemma fee_check {G X E p h e i} : (i<32)%nat ->
  shows p G -> shows h X -> shows e E -> ok_fee G X E i=true ->
  26*p (S i)<=e i /\ 26*p (S i)-2*h (S i)<=e i.
Proof.
  intros I U V W. unfold ok_fee.
  rewrite Bool.andb_true_iff,!Qle_bool_iff,(U (S i) I),(V (S i) I),(W i ltac:(lia)).
  intros. split;apply cancel;lra.
Qed.
Definition bank u w := reserve (jump u w) (mul (coeff u w) H).
Lemma examine_ok u w G X Y A B F :
  shows (coeff u w) G ->
  shows (mul (coeff u w) H) X ->
  shows (mul (coeff u w) Series32.J) Y ->
  shows (mul (coeff u w) a) A ->
  shows (mul (mul (coeff u w) a) H) B ->
  (forall E, Delete (axis w) E -> exists D, In D F /\ shows (pr u E) D) ->
  examine u w G X Y A B F=true ->
  checks u w (bank u w).
Proof.
  intros P U V M N Fees T. unfold examine in T. cbv zeta in T.
  rewrite !Bool.andb_true_iff in T.
  destruct T as [[[[[Early Neg] Fund] Cmp] Charge] Jac].
  pose proof (jump_ok (jump u w) _ _ U) as R.
  pose proof (front_bounds u w) as K.
  constructor.
  - intros E j D L. apply early; [exact D|].
    intros i I. eapply early_check; [lia|exact M|exact N|].
    exact (range_ok Early i ltac:(lia)).
  - intros t L. exact (neg_check (proj2 L) P U R
      (range_ok Neg t ltac:(lia))).
  - intros t L. exact (fund_check (proj2 L) P U R
      (range_ok Fund t L)).
  - intros t i L I. exact (cmp_check t i ltac:(lia) P
      (range_ok Cmp t ltac:(lia))).
  - intros t E L D. destruct (Fees _ D) as [z [I Z0]].
    rewrite forallb_forall in Charge. specialize (Charge z I).
    exact (fee_check (proj2 L) P U Z0
      (range_ok Charge t ltac:(lia))).
  - intros t L. exact (jac_check (proj2 L) P U V
      (range_ok Jac t L)).
Qed.
Lemma checked_ok u w : checked u w=true -> checks u w (bank u w).
Proof.
  pose proof (raw_ok u w) as G.
  unfold checked. cbv zeta. apply examine_ok.
  - exact (series_ok _ _ G).
  - exact (series_ok _ _ (dot_ok _ _ _ _ G hc_ok)).
  - exact (series_ok _ _ (dot_ok _ _ _ _ G jc_ok)).
  - exact (series_ok _ _ (dot_ok _ _ _ _ G ac_ok)).
  - exact (series_ok _ _ (dot_ok _ _ _ _ (dot_ok _ _ _ _ G ac_ok) hc_ok)).
  - intros E D. destruct (fees_ok u w E D) as [x [I C0]].
    exists (series x). split; [apply in_map;assumption|apply series_ok;assumption].
Qed.
End SmallProof32.

Module SmallCheck32.
(* Check the ten low launch indices, in both deletion modes. *)
Lemma rows :
  SmallTable32.range 0 10
    (fun u=> (SmallTable32.checked u true && SmallTable32.checked u false)%bool)=true.
Proof. Helper.native_check_eq. Qed.

Import Lia Bool Arith.
Import SmallTable32 SmallProof32.
Lemma checks u wait : (u<10)%nat -> exists r, Small32.checks u wait r.
Proof.
  intro U. exists (bank u wait). apply checked_ok.
  assert (T:(checked u true && checked u false)%bool=true).
  { exact (range_ok rows u ltac:(lia)). }
  apply andb_true_iff in T. destruct wait; tauto.
Qed.
End SmallCheck32.

Module SmallDue32.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Star27 Machine32 Init32 Clock32 Marks32 ListNotations.
Import Series27 Transfer27 Birth27 Low27 Cone27 Window27 Trace32.
Local Notation q := inject_Z.
Local Notation row := Star27.C.
Local Notation cst := constant.
Local Open Scope Q_scope.

Import Series32.
Local Open Scope Z_scope.

Import Laws32.
Import Levels32.
Import Rates32 Ledger32.
Local Open Scope Q_scope.

Import BandDue32 BandLateTail32.
Theorem valid u i wait z : (u<10)%nat -> (i<=32)%nat ->
  pr u (diff (axis wait)) i<=unit u i*q z ->
  BandDue32.valid u i wait (SmallFee32.code u i wait z).
Proof.
  intros U M G. destruct (SmallCheck32.checks _ wait U) as [r R].
  exact (SmallFull32.payment R M G).
Qed.
Theorem tail u w i : (u<10)%nat ->
  (forall j, (31<=j<=i)%nat -> quiet u w j) ->
  BandLateTailProof32.paid u w i.
Proof.
  intro U. destruct (SmallCheck32.checks _ w U) as [r R].
  exact (SmallFull32.tail i R).
Qed.
Theorem sign u w i : (u<10)%nat -> (5<=i<=32)%nat -> BandLateDefs32.G u w i<=0.
Proof.
  intros U K. destruct (SmallCheck32.checks _ w U) as [r R].
  pose proof (SmallFull32.phase u w r R) as M.
  assert (E:BandLateDefs32.G u w ≡ Small32.coeff u w)
    by (unfold BandLateDefs32.G,pr,Small32.coeff;ring).
  rewrite (E i). exact (proj1 (Small32.neg u w r R i ltac:(lia))).
Qed.
End SmallDue32.

Module TailReady32.
Import Individual62.
Import Lia ZArith QArith Lqa List.
Import Star27 Machine32 Init32 Clock32 Marks32 ListNotations.
Import Series27 Transfer27 Birth27 Low27 Cone27 Window27 Trace32.
Local Notation q := inject_Z.
Local Notation row := Star27.C.
Local Notation cst := constant.
Local Open Scope Q_scope.

Import Series32.
Local Open Scope Z_scope.

Import Laws32.
Import Levels32.
Import Rates32 Ledger32.
Local Open Scope Q_scope.

Import Qabs.
Import Mix32 BandGraphDefs32 BandSlice32 MeshPowerDefs32 BandLateTail32 BandLateTailProof32.
Local Notation p := MeshMasks32.qx.
Definition normalized u :=
  forall i, (i<1001)%nat ->
     Qabs (power u i)*Wave27.geom (11#10) i <=
       (1#50000000)*Wave27.geom (11#10) 1000*mass u i.
Definition far u := forall w i, (1000<i)%nat -> quiet u w i.
Definition mask u f := forall i k, (f+24<=i<=1000)%nat -> (k<6)%nat ->
  pr u (MeshDefs32.mask J k) i <= if Nat.eqb i 1000 then -(3#1000)*mass u i else 0.
Definition small u := forall w i, (31<=i<=1000)%nat -> quiet u w i.
Definition regular u f := forall w, seed u w (f+23)%nat /\
  (forall i, (f+23<=i<=1000)%nat -> quiet u w i).

Record inputs u f : Prop := {
  order : (u<5000)%nat;
  width : (f+24<=1000)%nat;
  close : normalized u;
  away : far u;
  six : mask u f;
  low : (u<10)%nat -> small u;
  next : (10<=u)%nat -> regular u f
}.

Lemma base {u f} : inputs u f -> MeshMasks32.base u (S (f+24)).
Proof.
  intros [H0 K X Y B L0 N]. split; [lia|].
  intros k j W D. destruct (lt_dec j 1000) as [D0|D0].
  - specialize (B j k ltac:(lia) W). rewrite (proj2 (Nat.eqb_neq j 1000) ltac:(lia)) in B.
    exact B.
  - eapply MeshBeyond32.tail; [lia|exact X|exact (B 1000%nat k ltac:(lia) W)|lia].
Qed.

Lemma extending {u f w j} : inputs u f -> (f+24<=j)%nat ->
  BandLateDefs32.G u w (S j)<=0 /\ paid u w (S j).
Proof.
  intros V K. destruct (lt_dec u 10) as [Y|Y].
  - assert (S0:forall i, (31<=i)%nat -> quiet u w i).
    { intros i J0. destruct (le_dec i 1000) as [D|D].
      - apply (low _ _ V Y);lia.
      - apply (away _ _ V);lia. }
    split.
    + destruct (le_dec (S j) 32) as [D|D].
      * exact (SmallDue32.sign u w (S j) Y ltac:(lia)).
      * exact (proj1 (proj2 (quiet_signs (S0 (S j) ltac:(lia))))).
    + apply SmallDue32.tail; [exact Y|]. intros i D. apply S0. lia.
  - destruct (next _ _ V ltac:(lia) w) as [D F].
    assert (S0:forall i, (f+23<=i)%nat -> quiet u w i).
    { intros i J0. destruct (le_dec i 1000); [apply F;lia|apply (away _ _ V);lia]. }
    split.
    + exact (proj1 (proj2 (quiet_signs (S0 (S j) ltac:(lia))))).
    + destruct j as [|j]; [lia|]. apply pay; try (apply S0;lia).
      eapply run; [exact D|lia|]. intros i M. apply S0. lia.
Qed.

Theorem fulfill {g U u f} : good g p -> Pass U -> inputs u f ->
  forall j, (f+24<=j)%nat ->
    point g p U u j (BandSlice32.tail p u j) /\
    down g u j (BandSlice32.tail p u j) (BandSlice32.tail p u (S j)).
Proof.
  intros R P V j K.
  assert (B:MeshMasks32.base u (S j)).
  { destruct (base V) as [G F]. split; [lia|].
    intros k i W D. apply F;lia. }
  split; [exact (TailCell32.row R P B)|].
  apply (TailCell32.move R B).
  apply FeeCell32.by_paid.
  - intro w. exact (proj1 (extending V K)).
  - intro w. exact (proj2 (extending V K)).
Qed.
End TailReady32.

(* #32. Three consecutive fixed-point rows. *)

Module MeshPowerDen32.
(* Carry a common denominator through a row.  A constant surplus of four
   units in the lower bound absorbs all subsequent truncations:
   4 * (19/15) - 1 >= 4. *)
Import QArith Qabs Lqa Lia ZArith List Uint63.
Import ListNotations Wave27 GlueWord27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Definition realD u j := 112589990684262400 * geom (19#15) u * geom 151 j.
Definition denstep d := fst (divide_nat 15 (scale_nat 19 0 d)).
Fixpoint baseD u :=
  match u with O => [112589990684262400%uint63] | S i=>denstep (baseD i) end.
Definition nextD d := scale_nat 151 0 d.
Definition encloses (T:Q) d :=
  0<T /\ T*(1099511627775#1099511627776)+4 <= q (value d) <= T.
Lemma step_ok d :
  (19#15)*q (value d)-1 <= q (value (denstep d)) <= (19#15)*q (value d).
Proof.
  unfold denstep.
  pose proof (divide_ok 15 (scale_nat 19 0 d) ltac:(change (0<15)%Z; lia)) as W.
  destruct (divide_nat 15 (scale_nat 19 0 d)) as [e a]. cbn [fst].
  rewrite scale_ok, to_Z_0 in W.
  change ((19*value d+0=15*value e+to_Z a)%Z /\ (to_Z a<15)%Z) in W.
  pose proof (to_Z_bounded a).
  assert (A:(19*value d-15<=15*value e<=19*value d)%Z) by lia.
  destruct A as [A B]. rewrite Zle_Qle in A,B.
  unfold Z.sub in A. rewrite inject_Z_plus,inject_Z_opp,!inject_Z_mult in A.
  rewrite !inject_Z_mult in B.
  change (q 19) with 19 in *. change (q 15) with 15 in *. lra.
Qed.
Lemma baseD_ok u : encloses (realD u O) (baseD u).
Proof.
  unfold encloses,realD. induction u as [|u IH]; cbn [geom baseD] in *.
  - change (q (value [112589990684262400%uint63])) with 112589990684262400. lra.
  - pose proof (step_ok (baseD u)). lra.
Qed.
Lemma nextD_ok u j d :
  encloses (realD u j) d -> encloses (realD u (S j)) (nextD d).
Proof.
  unfold encloses,nextD. rewrite scale_ok,to_Z_0,Z.add_0_r,inject_Z_mult.
  change (q (to_Z 151%uint63)) with 151.
  assert (R:realD u (S j)==151*realD u j).
  { unfold realD. cbn [geom]. ring. }
  rewrite R. lra.
Qed.
End MeshPowerDen32.

Module MeshPowerWord32.
(* Untrusted single-digit quotient estimate, checked against *all* limbs.
   The common denominator is 25*2^52*(19/15)^u*151^j, so the two input
   streams need just a word multiplication and a free shift by 63. *)
Import QArith Qabs Lqa Lia ZArith List Uint63.
Import ListNotations GlueWord27 GluePack27 MeshPowerDefs32 MeshPowerDen32.
Local Open Scope Z_scope.
Local Notation val := Uint63.to_Z.
Definition bias := 1099511627776%uint63.
Definition boost k (a:big) : big :=
  let b:=times k a in (0%uint63::fst b,0%uint63::snd b).
Lemma boost_ok k a : read (boost k a)=wB*val k*read a.
Proof.
  rewrite <- Z.mul_assoc, <- times_spec. unfold boost, read.
  cbn [fst snd value]. ring.
Qed.
Definition high d1 d0 n2 n1 n0 :=
  let s:=Uint63.head0 d1 in
  fst (Uint63.diveucl_21 (Uint63.addmuldiv s n2 n1)
        (Uint63.addmuldiv s n1 n0) (Uint63.addmuldiv s d1 d0)).
Fixpoint estimate (d e:digits) :=
  match d with
  | []=>0%uint63
  | [x]=>high x 0 (hd 0%uint63 (tl e)) (hd 0%uint63 e) 0
  | [x;y]=>high y x (hd 0%uint63 (tl (tl e))) (hd 0%uint63 (tl e)) (hd 0%uint63 e)
  | _::ds=>estimate ds (tl e)
  end.
Definition check d e k :=
  (Uint63.leb 2 k && Uint63.leb k 2199023255552 &&
   ge_nat e (scale_nat (Uint63.sub k 2) 0 d) false &&
   ge_nat (scale_nat (Uint63.add k 2) 0 d) e false)%bool.
Definition round d (a:big) :=
  let l:=plus_nat (fst a) (scale_nat bias 0 d) false in
  let r:=snd a in
  if ge_nat l r false then
    let e:=gap l r false in let k:=estimate d e in
    if check d e k then Some k else None
  else None.
Lemma check_ok d e k : check d e k=true ->
  2<=val k<=2199023255552 /\
  (val k-2)*value d<=value e<=(val k+2)*value d.
Proof.
  unfold check. rewrite !Bool.andb_true_iff,!ge_ok,!scale_ok,to_Z_0.
  destruct (lebP 2 k) as [X|X]; destruct (lebP k 2199023255552) as [Y|Y]; try easy.
  change (2<=val k) in X. change (val k<=2199023255552) in Y.
  rewrite sub_spec,add_spec. change (val 2%uint63) with 2.
  rewrite !Z.mod_small by (unfold wB,size;lia). cbn [bitZ]. intros. split; [lia|].
  destruct H as [[[? ?] ?] ?]. lia.
Qed.
Lemma round_ok {d a k} : round d a=Some k ->
  -1099511627776<=unbias k<=1099511627776 /\
  (unbias k - 2)*value d<=read a<=(unbias k+2)*value d.
Proof.
  unfold round. set (L:=plus_nat _ _ _). destruct (ge_nat L (snd a) false) eqn:T; [|discriminate].
  remember (estimate d (gap L (snd a) false)) as m.
  destruct (check _ _ _) eqn:C; [|discriminate].
  inversion 1; subst k. apply ge_ok in T. apply check_ok in C.
  rewrite gap_ok in C by assumption.
  destruct C as [B W]. cbn [bitZ] in W. unfold L in W.
  rewrite plus_ok,scale_ok,to_Z_0 in W. cbn [bitZ] in W.
  change (val bias) with 1099511627776 in W. unfold unbias,read. split; [lia|nia].
Qed.
Local Close Scope Z_scope.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Lemma closeness (T D K N:Q) :
  0<T -> T*(1099511627775#1099511627776)+4<=D<=T ->
  -1099511627776<=K<=1099511627776 ->
  (K-2)*D<=N<=(K+2)*D ->
  Qabs (K-N/T)<=10.
Proof.
  intros A B [C E] G.
  pose proof (Qmult_le_compat_r _ _ (T-D) C ltac:(lra)).
  pose proof (Qmult_le_compat_r _ _ (T-D) E ltac:(lra)).
  assert (K-10<=N/T<=K+10).
  { split; [apply Qle_shift_div_l| apply Qle_shift_div_r]; lra. }
  apply Qabs_Qle_condition. lra.
Qed.
Lemma close_round {d T a k} :
  encloses T d -> round d a=Some k ->
  Qabs (q (unbias k)-q (read a)/T)<=10.
Proof.
  intros [P E] W. destruct (round_ok W) as [A B].
  apply (closeness T (q (value d))); auto.
  - destruct A as [X Y]. rewrite Zle_Qle in X,Y. split; assumption.
  - destruct B as [X Y]. rewrite Zle_Qle in X,Y.
    unfold Z.sub in X. rewrite inject_Z_mult,inject_Z_plus,inject_Z_opp in X.
    rewrite inject_Z_mult,inject_Z_plus in Y. split; assumption.
Qed.
End MeshPowerWord32.

Module MeshPowerModel32.
(* Exact inputs from #27.  The two scale identities below separate the
   normalization from the sign test, which is always performed exactly. *)
Import QArith Qabs Lqa Lia ZArith List Uint63.
Import ListNotations Series27 Cone27 Wave27 GlueWord27 GlueArray27
  MeshPowerDefs32 MeshPowerDen32 MeshPowerWord32.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Definition A u j := magnitude j * GlueNorm27.geom (4#3) u.
Lemma A_pos u j : 0<A u j.
Proof.
  unfold A. apply Qmult_lt_0_compat; [apply unit_mag|].
  induction u; cbn [GlueNorm27.geom]; lra.
Qed.
Lemma mass_pos u j : 0<mass u j.
Proof.
  unfold mass. apply Qmult_lt_0_compat.
  - induction u; cbn [geom]; lra.
  - induction j; cbn [geom]; lra.
Qed.
Lemma realD_eq u j : realD u j == 112589990684262400 * A u j * mass u j.
Proof.
  assert (H:geom (19#15) u == GlueNorm27.geom (4#3) u * geom (19#20) u).
  { induction u; cbn [geom GlueNorm27.geom]; [reflexivity|]. rewrite IHu. ring. }
  assert (G:geom 151 j == magnitude j * geom (151#100) j).
  { induction j; cbn [geom magnitude]; [reflexivity|]. rewrite IHj. ring. }
  unfold realD,A,mass. rewrite H,G. ring.
Qed.
Definition scaled_f := MeshPowerWord32.boost 52428800.
Definition scaled_q := MeshPowerWord32.boost 2097152.
Definition aligned u j (F Q0:big) :=
  num F==A u j*power u j /\ num Q0==25*A u j*mul test (power u) j.
Lemma nonnegative {u j F Q0} :
  aligned u j F Q0 -> sign F=true -> 0<=power u j.
Proof.
  intros [H _] G. apply sign_num in G. rewrite H in G.
  apply Qmult_le_l with (z:=A u j); [apply A_pos|]. lra.
Qed.
Lemma normalized {u j F Q0} :
  aligned u j F Q0 ->
  num (scaled_f F)/realD u j == normal u (power u) j /\
  num (scaled_q Q0)/realD u j == normal u (mul test (power u)) j.
Proof.
  intros [H G]. unfold scaled_f,scaled_q,normal,num in *.
  rewrite !boost_ok,!inject_Z_mult,H,G,realD_eq.
  change (q wB) with 9223372036854775808.
  change (q (to_Z 52428800%uint63)) with 52428800.
  change (q (to_Z 2097152%uint63)) with 2097152.
  pose proof (A_pos u j). pose proof (mass_pos u j). split; field; lra.
Qed.
End MeshPowerModel32.

Module MeshPowerRow32.
Import QArith Qabs Lqa Lia ZArith List Uint63.
Import ListNotations Series27 Cone27 GlueWord27 GlueArray27
  MeshPowerDefs32 MeshPowerDen32 MeshPowerWord32 MeshPowerModel32.
Local Open Scope Q_scope.
Definition push (a:big) f h r :=
  WordRow (if sign a then S (wf r) else O) (f::wp r) (h::wq r).
Fixpoint pack (n:nat) (d:GlueWord27.digits) (F H:arr) : option wordrow :=
  match n with
  | O=>Some (WordRow O [] [])
  | S m=>
      let a:=hd i0 F in
      match round d (scaled_f a),round d (scaled_q (hd i0 H)) with
      | Some f,Some h=>
          option_map (push a f h) (pack m (nextD d) (tl F) (tl H))
      | _,_=>None
      end
  end.
Definition close (l:list int) i x :=
  Qabs (inject_Z (nth i (map unbias l) 0%Z)-x)<=10.
Record covered n u j r : Prop := {
  exact_len : length (wp r) = n /\ length (wq r) = n;
  cut : (wf r<=n)%nat;
  prefix : forall i, (i<wf r)%nat -> 0<=power u (j+i)%nat;
  fbound : forall i,(i<n)%nat -> close (wp r) i (normal u (power u) (j+i)%nat);
  qbound : forall i,(i<n)%nat -> close (wq r) i (normal u (mul test (power u)) (j+i)%nat)
}.
Lemma get0 F : get F O=hd i0 F.
Proof. destruct F; reflexivity. Qed.
Lemma getS F i : get F (S i)=get (tl F) i.
Proof. destruct F; [destruct i|]; reflexivity. Qed.
Lemma pack_ok {n d F H r u j} :
  encloses (realD u j) d ->
  (forall i,(i<n)%nat -> aligned u (j+i)%nat (get F i) (get H i)) ->
  pack n d F H=Some r -> covered n u j r.
Proof.
  induction n as [|n IH] in d,F,H,r,j|-*; intros E X W.
  - inversion W; subst r. constructor; cbn; auto; intros; lia.
  - cbn [pack] in W.
    destruct (round d (scaled_f (hd i0 F))) as [f|] eqn:R,
             (round d (scaled_q (hd i0 H))) as [h|] eqn:S0; try discriminate.
    destruct (pack n (nextD d) (tl F) (tl H)) as [s|] eqn:P; [|discriminate].
    inversion W; subst r.
    assert (Y:aligned u j (hd i0 F) (hd i0 H)).
    { specialize (X O ltac:(lia)). rewrite Nat.add_0_r,!get0 in X. exact X. }
    destruct (normalized Y) as [U V].
    assert (T:covered n u (S j) s).
    { eapply IH; [apply nextD_ok; exact E| |exact P].
      intros i L. specialize (X (S i) ltac:(lia)).
      rewrite Nat.add_succ_r,!getS in X. exact X. }
    destruct T as [[P1 P2] C D G B].
    constructor; cbn [push wp wq wf length].
    + auto.
    + destruct (sign (hd i0 F)); lia.
    + intros [|i] K; destruct (sign (hd i0 F)) eqn:L; try lia.
      * rewrite Nat.add_0_r. exact (nonnegative Y L).
      * rewrite Nat.add_succ_r. apply D. lia.
    + intros [|i] K.
      * unfold close. rewrite Nat.add_0_r,<-U. exact (close_round E R).
      * rewrite Nat.add_succ_r. exact (G i ltac:(lia)).
    + intros [|i] K.
      * unfold close. rewrite Nat.add_0_r,<-V. exact (close_round E S0).
      * rewrite Nat.add_succ_r. exact (B i ltac:(lia)).
Qed.
End MeshPowerRow32.

Module MeshPowerWindow32.
(* A backward scan bounds the absolute coefficients in the far-tail
   estimate. The scale starts at 40 and grows by at most 11/10 each slot. *)
Import QArith Qabs Lqa Lia ZArith List Uint63.
Import ListNotations Series27 Cone27 Wave27 MeshPowerDefs32 MeshPowerWord32.
Local Open Scope Z_scope.
Local Notation val := Uint63.to_Z.
Definition bump (x:int) :=
  if Uint63.leb bias x then x else (x*11/10)%uint63.
Definition in_window x k :=
  (Uint63.leb bias (Uint63.add k x) && Uint63.leb k (Uint63.add bias x))%bool.
Fixpoint back l : option int :=
  match l with
  | []=>Some 40%uint63
  | k::t=> match back t with
    | None => None
    | Some x => if in_window x k then Some (bump x) else None
    end
  end.
Lemma bump_ok x : 10*val (bump x)<=11*val x.
Proof.
  unfold bump. pose proof (to_Z_bounded x) as H. destruct (lebP bias x) as [L|L]; [lia|].
  change (val bias) with 1099511627776 in L.
  rewrite div_spec,mul_spec. change (val 10%uint63) with 10. change (val 11%uint63) with 11.
  rewrite Z.mod_small by (unfold wB,size;lia).
  pose proof (Z.div_mod (val x*11) 10 ltac:(lia)).
  pose proof (Z.mod_pos_bound (val x*11) 10 ltac:(lia)). lia.
Qed.
Lemma fits x y : val (Uint63.add x y)<=val x+val y.
Proof.
  rewrite add_spec. apply Z.mod_le; pose proof (to_Z_bounded x);
    pose proof (to_Z_bounded y); unfold wB,size in *;lia.
Qed.
Lemma window_ok {x k} : in_window x k=true -> -val x<=unbias k<=val x.
Proof.
  unfold in_window,unbias. rewrite Bool.andb_true_iff,!leb_spec.
  pose proof (fits k x). pose proof (fits bias x).
  change (val bias) with 1099511627776 in *. lia.
Qed.
Local Close Scope Z_scope.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Definition weight := geom (11#10).
Lemma weight_step i : weight (S i)==(11#10)*weight i.
Proof. reflexivity. Qed.
Lemma weight_ge i : 1<=weight i.
Proof. induction i; [apply Qle_refl|rewrite weight_step; lra]. Qed.
Lemma weight_mono i j : (i<=j)%nat -> weight i<=weight j.
Proof.
  induction 1; [apply Qle_refl|]. rewrite weight_step. pose proof (weight_ge m). lra.
Qed.
Lemma scaled x : q (val (bump x)) <= (11#10)*q (val x).
Proof.
  pose proof (bump_ok x) as H. rewrite Zle_Qle,!inject_Z_mult in H.
  change (q 10) with 10 in H. change (q 11) with 11 in H. lra.
Qed.
Lemma back_ok {l y} : back l=Some y ->
  q (val y)<=40*weight (length l) /\
  forall i, (i<length l)%nat ->
    Qabs (q (nth i (map unbias l) 0%Z))*weight i<=40*weight (length l).
Proof.
  induction l as [|k l IH] in y|-*; cbn [back length].
  - inversion 1; subst y. split; [apply Qle_refl|intros;lia].
  - destruct (back l) as [x|] eqn:B; [|discriminate].
    destruct (in_window x k) eqn:T; [|discriminate].
    inversion 1; subst y. destruct (IH _ eq_refl) as [D V]. split.
    + rewrite weight_step. pose proof (scaled x). lra.
    + intros [|i] K.
      * cbn [map nth]. change (weight O) with 1.
        destruct (window_ok T) as [L R].
        rewrite Zle_Qle,inject_Z_opp in L. rewrite Zle_Qle in R.
        assert (Qabs (q (unbias k))<=q (val x)) by (apply Qabs_Qle_condition;auto).
        rewrite weight_step. pose proof (weight_ge (length l)). lra.
      * cbn [map nth]. rewrite !weight_step. specialize (V i ltac:(lia)). lra.
Qed.
Lemma from_window {N n u r y} :
  (n<=S N)%nat -> valid n u (decode r) -> length (wp r)=n ->
  back (wp r)=Some y -> forall i, (i<n)%nat ->
  Qabs (normal u (power u) i)*weight i<=55*weight N.
Proof.
  intros H V L B i I. pose proof (fp_ok _ _ _ V i I) as C.
  cbn [decode fp] in C.
  pose proof (proj2 (back_ok B) i ltac:(lia)) as E. rewrite L in E.
  pose proof (weight_mono n (S N) H) as U. rewrite weight_step in U.
  pose proof (weight_mono i n ltac:(lia)) as W.
  pose proof (weight_ge i).
  set (x:=q (nth i (map unbias (wp r)) 0%Z)) in *.
  set (z:=normal u (power u) i) in *.
  assert (R:Qabs z<=Qabs x+10).
  { apply Qabs_Qle_condition. apply Qabs_Qle_condition in C.
    pose proof (Qle_refl (Qabs x)) as T. apply Qabs_Qle_condition in T. lra. }
  pose proof (Qmult_le_compat_r _ _ (weight i) R ltac:(lra)). lra.
Qed.
End MeshPowerWindow32.

Module MeshPower32.
(* One finite row for machine #32: exact bootstrap, two checked
   fixed-point divisions per coefficient, and the far-tail guard. *)
Import QArith Qabs Lqa Lia ZArith List Uint63.
Import ListNotations Series27 Cone27 Wave27 GlueWord27 GlueArray27
  MeshPowerDefs32 MeshPowerDen32 MeshPowerModel32 MeshPowerRow32 MeshPowerWindow32.
Local Open Scope Q_scope.
Definition fix_zero u r :=
  match u with O=>WordRow O (wp r) (wq r) | S _=>r end.
Record certified n u r : Prop := {
  valid_row : valid n u (decode r);
  row_lengths : length (wp r)=n /\ length (wq r)=n;
  guarded : exists y, back (wp r)=Some y
}.
Lemma certified_tail N n u r :
  certified n u r -> (n<=S N)%nat -> forall i, (i<n)%nat ->
  Qabs (power u i)*geom (11#10) i <= (1#50000000)*geom (11#10) N * mass u i.
Proof.
  intros [V [L _] [y Y]] H i I.
  pose proof (from_window H V L Y _ I) as B.
  pose proof (mass_pos u i) as M.
  assert (E:Qabs (normal u (power u) i)*mass u i==4294967296*Qabs (power u i)).
  { assert (K:normal u (power u) i*mass u i==4294967296*power u i)
      by (unfold normal; field; lra).
    apply (Qabs_wd _ _) in K.
    rewrite !Qabs_Qmult, (Qabs_pos (mass u i)) in K by lra.
    rewrite (Qabs_pos 4294967296) in K by lra. exact K. }
  pose proof (Qmult_le_compat_r _ _ (mass u i) B ltac:(lra)) as T.
  rewrite (Qmult_comm (Qabs _) (weight i)), <- Qmult_assoc,E in T.
  pose proof (weight_ge N) as G.
  assert (0<=weight N*mass u i) by (apply Qmult_le_0_compat; lra).
  unfold weight in *. lra.
Qed.
End MeshPower32.
