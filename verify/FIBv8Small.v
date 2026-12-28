(* Integer verification of orders 0 through 4799. *)
From Coq Require Lia List QArith Lqa ZArith Uint63 Qabs PeanoNat.
From BusyCoq Require Helper.
From BusyCoq Require Import FIBv8Scan FIBv8Root.

Module GlueChunk27.
Import Lia List QArith Lqa ZArith.
Import Uint63.
Import ListNotations Series27 Transfer27 Low27 Cone27 GlueWord27 GlueArray27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.
Import GlueVec27 GlueSigns27 GlueLedger27 GlueNorm27 GlueTail27.
Local Open Scope Q_scope.

Import GlueScan27.
Import GlueFilter27 GlueScale27.
Import Qabs.
Import HNorm27 GlueTable27 GlueGen27.
(* The first n coefficients of F^k, with the 100^j scaling. *)
Fixpoint powers k n A B : option arr :=
  match k with
  | O=>Some A
  | S j=>match climb (n+2*j) A B with
    | None=>None
    | Some Q0=>powers j n B Q0
    end
  end.
Definition table k n :=
  let m:=(n+2*k)%nat in
  match initial m with None=>None | Some A=>powers k n (unit m) A end.
Definition FP k := (cst (geom (4#3) k)*power k)%fps.
Lemma FP0 : same (FP O) one.
Proof. change (same (one*one)%fps one). ring. Qed.
Lemma FP1 : same (FP 1) GlueSeed27.F.
Proof. unfold FP,GlueSeed27.F. cbn [geom power]. liftq. ring. Qed.
Lemma FP_next k : same (FP (S k)) (boost (FP k)).
Proof. unfold FP,boost. cbn [power geom]. liftq. ring. Qed.
Lemma powers_ok k n A B D0 u :
  vector (n+2*k) A (FP u) -> vector (n+2*k) B (FP (S u)) ->
  powers k n A B=Some D0 -> vector n D0 (FP (k+u)).
Proof.
  induction k as [|j IH] in A,B,u|-*; intros X Y T.
  - inversion T; subst. replace (n+2*0)%nat with n in X by lia. exact X.
  - cbn [powers] in T. destruct (climb _ _ _) as [C0|] eqn:D; [|discriminate].
    replace (S j+u)%nat with (j+S u)%nat by lia.
    apply (IH B C0); [eapply model_le; [exact Y|lia]| |auto].
    assert (U:vector (n+2*S j) B (boost (FP u))) by
      (eapply model_eq; [apply FP_next|exact Y]).
    eapply model_eq with (p:=boost (boost (FP u))); [|eapply climb_ok; [| |exact D]].
    + rewrite FP_next. unfold boost. rewrite FP_next. reflexivity.
    + eapply model_le; [exact X|lia].
    + eapply model_le; [exact U|lia].
Qed.
Lemma table_ok k n A : (n+2*k<4096)%nat -> table k n=Some A -> vector n A (FP k).
Proof.
  intros N. unfold table. destruct (initial _) as [B|] eqn:T; [|discriminate].
  intro W. replace k with (k+O)%nat by lia.
  eapply powers_ok; [| |exact W].
  - eapply model_eq; [symmetry; apply FP0|apply unit_ok].
  - eapply model_eq; [symmetry; apply FP1|].
    eapply model_le; [exact (initial_ok _ _ N T)|lia].
Qed.

Fixpoint weighted n A : Z :=
  match n with O=>0 | S j=>(120*weighted j A+Z.abs (read (get A j)))%Z end.
Lemma geom_pos x i : 0<x -> 0<geom x i.
Proof.
  intro X. induction i; cbn [geom]; [lra|apply Qmult_lt_0_compat; auto].
Qed.
Lemma ending x p i :
  norm x (S i) p==norm x i p+geom x i*Qabs (p i).
Proof.
  induction i in p|-*; [cbn [geom norm]; ring|].
  change (Qabs (p O)+x*norm x (S i) (tail p)==
    Qabs (p O)+x*norm x i (tail p)+geom x i*x*Qabs (p (S i))).
  rewrite IHi. unfold tail. ring.
Qed.
Lemma weight i : geom 120 i*geom w i==magnitude i.
Proof.
  induction i; [reflexivity|]. cbn [geom magnitude].
  rewrite <- IHi at 1. unfold w. ring.
Qed.
Lemma abs_q x : q (Z.abs x)==Qabs (q x).
Proof. destruct x; reflexivity. Qed.
Lemma evaluate {n k A} : vector n A (FP k) ->
  120*q (weighted n A)==geom 120 n*geom (4#3) k*norm w n (power k).
Proof.
  induction n as [|n IH]; intro G.
  - change (120*0==1*geom (4#3) k*0). ring.
  - specialize (IH (model_le _ _ n _ _ G ltac:(lia))).
    cbn [weighted]. rewrite inject_Z_plus,inject_Z_mult,abs_q. change (q 120) with 120.
    change (q (read (get A n))) with (atn A n).
    specialize (G n ltac:(lia)). unfold FP in G. rewrite (const_mul _ _ n) in G. unfold scale in G.
    rewrite G,!Qabs_Qmult.
    rewrite (Qabs_pos (geom (4#3) k)) by (apply Qlt_le_weak,geom_pos; lra).
    rewrite (Qabs_pos (magnitude n)) by (pose proof (unit_mag n); lra).
    rewrite (Qabs_pos 1) by lra. rewrite ending. change (geom 120 (S n)) with (geom 120 n*120).
    rewrite <-(weight n). lra.
Qed.

Definition bytes := match table 32 112 with Some A=>weighted 112 A | None=>(-1)%Z end.
Lemma mass_bytes :
  (0<=bytes)%Z /\ 120*q bytes<=geom 120 112*geom (4#3) 32*(99#100).
Proof. vm_compute. split; discriminate. Qed.

Lemma exact32 : norm w 112 (power 32)<=99#100.
Proof.
  destruct mass_bytes as [T X]. unfold bytes in T,X.
  destruct (table 32 112) as [A|] eqn:E; [|lia].
  pose proof (evaluate (table_ok 32 112 A ltac:(lia) E)) as D0.
  rewrite D0 in X. eapply undo; [|exact X].
  apply Qmult_lt_0_compat; apply geom_pos; lra.
Qed.

Lemma rest n k p :
  norm w (n+k) p<=norm w n p+geom w n*norm 1 (n+k) p.
Proof.
  induction n as [|n IH] in p|-*.
  - change (norm w k p<=0+1*norm 1 k p).
    pose proof (norm_weight w k p ltac:(unfold w; split; lra)). lra.
  - specialize (IH (tail p)).
    change (Qabs (p O)+w*norm w (n+k) (tail p)<=
      Qabs (p O)+w*norm w n (tail p)+geom w n*w*(Qabs (p O)+1*norm 1 (n+k) (tail p))).
    pose proof (Qmult_le_0_compat _ _ (Qlt_le_weak _ _ (geom_pos w n ltac:(unfold w; lra)))
      (Qabs_nonneg (p O))). unfold w in *. lra.
Qed.
Lemma mass1 u n : norm 1 n (power u)<=geom (3#2) u.
Proof.
  induction u as [|u IH].
  - change (norm 1 n (cst 1)<=1). rewrite <- psingle. eapply Qle_trans; [apply poly_bound; lra|vm_compute; discriminate].
  - cbn [power geom]. eapply Qle_trans; [apply norm_mul; lra|].
    apply Qmult_le_compat_nonneg; split; [apply norm_pos; lra|exact IH|apply norm_pos; lra|apply H27.a_norm].
Qed.

Theorem power32 : bounded (power 32) 1.
Proof.
  split; [lra|]. intro n.
  assert (K:norm w n (power 32)<=norm w (112+n) (power 32)).
  { generalize 112%nat. intro m. induction m; [apply Qle_refl|].
    eapply Qle_trans; [exact IHm|apply norm_mono; exact w_pos]. }
  eapply Qle_trans; [exact K|]. eapply Qle_trans; [apply rest|].
  eapply Qle_trans.
  - apply Qplus_le_compat; [exact exact32|]. apply mul_le_l;
      [apply Qlt_le_weak,geom_pos; unfold w; lra|apply mass1].
  - vm_compute; discriminate.
Qed.

End GlueChunk27.

Module GlueFast27.
Import Lia List QArith Lqa ZArith.
Import Uint63.
Import ListNotations Series27 Transfer27 Low27 Cone27 GlueWord27 GlueArray27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.
Import GlueVec27 GlueSigns27 GlueLedger27 GlueNorm27 GlueTail27.
Local Open Scope Q_scope.

Import GlueScan27.
Import GlueFilter27 GlueScale27.
Import Qabs.
Import HNorm27 GlueTable27 GlueGen27.
Import GlueChunk27.
Lemma power_add u v : same (power (u+v)) (power u*power v)%fps.
Proof.
  induction v as [|v IH]; [rewrite Nat.add_0_r; cbn [power]; ring|].
  rewrite Nat.add_succ_r. cbn [power]. rewrite IH. ring.
Qed.
Lemma geom_inc x : 1<=x -> forall u v, (u<=v)%nat -> geom x u<=geom x v.
Proof.
  intros X u v T. induction T; [apply Qle_refl|].
  cbn [geom]. pose proof (geom_pos x m ltac:(lra)). nra.
Qed.
Lemma power_unif u : bounded (power u) 300.
Proof.
  induction u using lt_wf_ind. destruct (lt_dec u 32) as [K|K].
  - eapply weaken; [apply power_size|]. eapply Qle_trans;
      [apply (geom_inc (6#5) ltac:(lra) u 31 ltac:(lia))|vm_compute; discriminate].
  - replace u with (u-32+32)%nat by lia. eapply lift; [symmetry; apply power_add|].
    eapply weaken; [apply b_mul; [apply (H0 (u-32)%nat ltac:(lia))|exact power32]|lra].
Qed.

Definition part u := Nat.div u 4.
Definition width u := (80+part u)%nat.
Definition bias u := 112500*geom (19#6) (part u).
Lemma part_next u : part (4+u)=S (part u).
Proof.
  unfold part. replace (4+u)%nat with (u+1*4)%nat by lia. rewrite Nat.div_add by lia. lia.
Qed.
Lemma partial u : geom (4#3) u<=3*geom (19#6) (part u).
Proof.
  induction u using lt_wf_ind. destruct (lt_dec u 4) as [K|K].
  - destruct u as [|[|[|[|u]]]]; [vm_compute; discriminate..|lia].
  - specialize (H0 (u-4)%nat ltac:(lia)). replace u with (4+(u-4))%nat by lia.
    rewrite part_next. cbn [Nat.add geom]. pose proof (geom_pos (19#6) (part (u-4)) ltac:(lra)). lra.
Qed.
Lemma small u : bounded (pole*rowP u)%fps (bias u).
Proof.
  eapply lift with (p:=(cst (base_size u)*(pole*test)*power u)%fps).
  - unfold rowP. ring.
  - eapply weaken; [apply b_mul; [apply b_mul; [apply (b_const _ (base_size u));
      pose proof (base_positive u); split; lra|exact filter_size]|apply power_unif]|].
    unfold base_size,bias. pose proof (partial u). lra.
Qed.
Fixpoint badge k :=
  match k with O=>times 900%uint63 (threshold0 80) | S j=>times 380%uint63 (badge j) end.
Lemma badge_ok u :
  GlueArray27.num (badge (part u))==16*magnitude (width u)*bias u*growth (width u).
Proof.
  unfold width,bias. generalize (part u). intro k. induction k as [|k IH].
  - rewrite Nat.add_0_r. change (GlueArray27.num (times 900%uint63 (threshold0 80))==16*magnitude 80*(112500*1)*growth 80).
    machine. rewrite threshold0_ok. ring.
  - rewrite Nat.add_succ_r. change (badge (S k)) with (times 380%uint63 (badge k)).
    machine. rewrite IH. change (growth (S (80+k))) with (growth (80+k)*(6#5)).
    change (magnitude (S (80+k))) with (100*magnitude (80+k)).
    change (geom (19#6) (S k)) with (geom (19#6) k*(19#6)). ring.
Qed.

End GlueFast27.

Module GlueRad27.
Import Lia ZArith List QArith Lqa.
Import Uint63.
Import ListNotations Series27 Cone27 GlueWord27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.
Import D27 GlueArray27.
Import GlueSeed27 GlueChunk27.
Local Open Scope fps_scope.
Definition alpha := one-cst (3#4)*L*L.
Definition delta (u:Q) P := theta P+cst u*P.

Lemma DF : same (HAlg27.D*F) (one+cst (3#8)*L*L*F*F).
Proof.
  unfold F. transitivity (cst (4#3)*(HAlg27.D*a)); [ring|rewrite HAlg27.quadratic;ring].
Qed.
Lemma rad_D : same (rad*(theta F+F)) (alpha*F).
Proof.
  pose proof (deriv_mor _ _ DF) as T. unfold HAlg27.D in T.
  repeat first [rewrite d_sum in T|rewrite d_sub in T|rewrite d_product in T|
    rewrite d_L in T|rewrite d_c in T|rewrite d_one in T].
  rewrite theta_d. transitivity
   (rad*(L*deriv F+F)-L*(deriv HAlg27.D*F+HAlg27.D*deriv F-
     deriv (one+cst (3#8)*L*L*F*F))).
  - unfold HAlg27.D. repeat first [rewrite d_sum|rewrite d_sub|rewrite d_product|
      rewrite d_L|rewrite d_c|rewrite d_one]. rewrite T. ring.
  - unfold rad,alpha,HAlg27.D.
    repeat first [rewrite d_sum|rewrite d_sub|rewrite d_product|rewrite d_L|rewrite d_c|rewrite d_one].
    unfold F. ring.
Qed.

Lemma nextF u : same (FP (S u)) (F*FP u).
Proof. rewrite FP_next. reflexivity. Qed.
Lemma radial u :
  same (rad*delta (qn u) (FP u)) (cst (qn u)*alpha*FP u).
Proof.
  induction u as [|u IH].
  - unfold delta. rewrite FP0,th_one,qn0. ring.
  - unfold delta in *. rewrite nextF,th_product,qnS,Transfer27.plus_c.
    transitivity ((rad*(theta F+F))*FP u+F*(rad*(theta (FP u)+cst (qn u)*FP u))).
    + ring.
    + rewrite IH,rad_D. ring.
Qed.

Definition X := alpha*disc.
Definition Y := cst (1#2)*alpha*theta disc-disc*theta alpha.
Definition Z := alpha*alpha*alpha.

Lemma equation u :
  let p:=FP u in let k:=qn u in let v:=delta k p in
  same (X*delta k v+Y*v) (Z*(cst k*(cst k*p))).
Proof.
  intros p k v. pose proof (radial u) as R. fold p k v in R.
  pose proof (theta_mor _ _ R) as T. rewrite !th_product in T.
  assert (K:same (theta (cst k)) zero) by (rewrite theta_d,d_c;ring). rewrite K in T.
  unfold X,Y,Z. rewrite <-disc_eq,th_product.
  transitivity (alpha*rad*(theta rad*v+rad*theta v+cst k*(rad*v))-
                theta alpha*rad*(rad*v)).
  - unfold delta. ring.
  - rewrite T,R. fold v. transitivity (cst k*alpha*alpha*(rad*v)).
    + unfold v,delta. ring.
    + rewrite R. ring.
Qed.

End GlueRad27.

Module GlueOde27.
Import Lia ZArith List QArith Lqa.
Import Uint63.
Import ListNotations Series27 Cone27 GlueWord27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.
Import D27 GlueArray27.
Import GlueSeed27 GlueChunk27.
Import GlueRad27.
Local Open Scope fps_scope.
Definition rhs P Q0 R :=
  cst 100*P+cst 50*Q0+
  L*(cst 5000*P-cst 17500*Q0-cst 22500*R+
    L*(cst 2250000*Q0+
      L*(cst 168750000*R-cst 37500000*P-cst 131250000*Q0+
        L*(cst 2812500000*Q0-cst 5625000000*P+
          L*(cst 421875000000*(P-R)))))).
Lemma linear P Q0 R :
  same (dilate 100 X*P+dilate 100 Y*Q0-dilate 100 Z*R)
    (P-R-L*rhs P Q0 R).
Proof.
  unfold X,Y,Z,alpha,disc,HAlg27.D,rhs. rewrite !theta_d.
  repeat first [rewrite d_sum|rewrite d_sub|rewrite d_product|rewrite d_L|rewrite d_one|rewrite d_c].
  repeat first [rewrite dilate_sum|rewrite dilate_sub|rewrite dilate_mul|rewrite dilate_one|
    rewrite dilate_c|rewrite dilate_L].
  assert (W:same (dilate 100 zero) zero) by apply dilate_c. rewrite W. ring.
Qed.

Definition genP u := dilate 100 (FP u).
Definition B u := delta (qn u) (genP u).
Definition C u := delta (qn u) (B u).
Definition R u := cst (qn u)*(cst (qn u)*genP u).

Lemma diff_eq u : same (C u-R u) (L*rhs (C u) (B u) (R u)).
Proof.
  pose proof (dilate_mor 100 _ _ (equation u)) as G0. cbv zeta in G0.
  assert (U:forall k P, same (dilate 100 (delta k P)) (delta k (dilate 100 P))).
  { intros. unfold delta. rewrite dilate_sum,dilate_mul,dilate_c,th_dilate. reflexivity. }
  rewrite dilate_sum,!dilate_mul,!dilate_c in G0.
  rewrite U in G0. unfold delta at 1 in G0. rewrite !U in G0.
  change (same (dilate 100 X*C u+dilate 100 Y*B u) (dilate 100 Z*R u)) in G0.
  transitivity (L*rhs (C u) (B u) (R u)+
    (dilate 100 X*C u+dilate 100 Y*B u-dilate 100 Z*R u)).
  - rewrite linear. ring.
  - rewrite G0. ring.
Qed.

Local Close Scope fps_scope.
Fixpoint shifted i (p:ser) : ser := match i with O=>p | S n=>delay (shifted n p) end.
Lemma ode u j :
  let c:=C u in let b:=B u in let r:=R u in
  c (S j)-r (S j)==
   100*c j+50*b j+
   (5000*shifted 1 c j-17500*shifted 1 b j-22500*shifted 1 r j+
   (2250000*shifted 2 b j+
   (168750000*shifted 3 r j-37500000*shifted 3 c j-131250000*shifted 3 b j+
   (2812500000*shifted 4 b j-5625000000*shifted 4 c j+
   (421875000000*(shifted 5 c j-shifted 5 r j)))))).
Proof.
  intros c b r. pose proof (diff_eq u) as K. fold c b r in K.
  unfold rhs in K. rewrite !delay_mul,!const_mul in K. specialize (K (S j)).
  unfold sub,add,opp,scale in K. cbn [shifted].
  destruct j as [|[|[|[|[|j]]]]]; cbn [delay] in *; lra.
Qed.

End GlueOde27.

Module GlueRestart27.
Import Lia ZArith List QArith Lqa.
Import Uint63.
Import ListNotations Series27 Cone27 GlueWord27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.
Import D27 GlueArray27.
Import GlueSeed27 GlueChunk27.
Import GlueRad27.
Import GlueOde27.
Record triple := Triple { b1:big; c1:big; r1:big }.
Definition nothing := Triple i0 i0 i0.
Definition cast n := Uint63.of_Z (Z.of_nat n).
Definition sq u := Uint63.of_Z (Z.of_nat u*Z.of_nat u).
Definition step u n v :=
  let w:=times (cast (u+n)) v in
  Triple w (times (cast (u+n)) w) (times (sq u) v).
Definition divstep u n := Uint63.of_Z (Z.of_nat n*(Z.of_nat n+2*Z.of_nat u)).

Definition bits u n :=
  let p:=genP u in
  (B u n==(qn u+qn n)*p n /\
   C u n==(qn u+qn n)*((qn u+qn n)*p n) /\
   R u n==qn u*(qn u*p n)).
Definition safe u n := (Z.of_nat u+Z.of_nat n<1000000)%Z.
Lemma cast_ok n : (Z.of_nat n<10000000000000)%Z -> q (Uint63.to_Z (cast n))==qn n.
Proof.
  intro K. unfold cast,qn. rewrite of_Z_spec,Z.mod_small; [reflexivity|unfold wB,size;lia].
Qed.
Lemma sq_ok {u n} : safe u n -> q (Uint63.to_Z (sq u))==qn u*qn u.
Proof.
  unfold safe,sq. intro K. unfold qn. rewrite of_Z_spec,Z.mod_small; [rewrite inject_Z_mult; reflexivity|unfold wB,size;nia].
Qed.
Lemma steps_ok {u n} : safe u n -> q (Uint63.to_Z (cast (u+n)))==qn u+qn n.
Proof.
  unfold safe. intro K. rewrite cast_ok by (rewrite Nat2Z.inj_add; lia). apply qnadd.
Qed.
Lemma div_ok {u n} : safe u n ->
  q (Uint63.to_Z (divstep u n))==qn n*(qn n+2*qn u).
Proof.
  unfold safe,divstep,qn. intro K. rewrite of_Z_spec,Z.mod_small; [|unfold wB,size;nia].
  rewrite inject_Z_mult,inject_Z_plus,inject_Z_mult. reflexivity.
Qed.
Lemma bits_ok u n : bits u n.
Proof.
  unfold bits. cbv zeta. assert (U:forall P, delta (qn u) P n==(qn u+qn n)*P n).
  { intro P. unfold delta,add,theta. rewrite (const_mul _ _ n). unfold scale. ring. }
  unfold C,B,R. rewrite !U. split; [reflexivity|]. split; [reflexivity|].
  rewrite (const_mul _ _ n). unfold scale. rewrite (const_mul _ _ n). reflexivity.
Qed.
Definition stock u j l :=
  forall i, num (b1 (nth i l nothing))==shifted i (B u) j /\
    num (c1 (nth i l nothing))==shifted i (C u) j /\
    num (r1 (nth i l nothing))==shifted i (R u) j.
Lemma step_ok {u n v} : safe u n -> num v==genP u n ->
  num (b1 (step u n v))==B u n /\ num (c1 (step u n v))==C u n /\ num (r1 (step u n v))==R u n.
Proof.
  intros K X. cbn [step b1 c1 r1]. rewrite !times_num,(sq_ok K),(steps_ok K),X.
  destruct (bits_ok u n) as [E [F G0]]. rewrite E,F,G0. repeat split; ring.
Qed.
Lemma stock_add {u j v l} : safe u (S j) -> num v==genP u (S j) ->
  stock u j l -> stock u (S j) (step u (S j) v::l).
Proof.
  intros K X T [|i].
  - exact (step_ok K X).
  - exact (T i).
Qed.
Lemma head_ok u : num (natword 1%uint63)==genP u O.
Proof.
  unfold genP,dilate. induction u as [|u IH].
  - rewrite (FP0 O). reflexivity.
  - rewrite (FP_next _ O). unfold boost.
    change ((cst (4#3)*a*FP u)%fps O) with ((4#3)*(3#4)*FP u O).
    lra.
Qed.
Definition start u := [step u O (natword 1%uint63)].
Lemma stock_start u : safe u O -> stock u O (start u).
Proof.
  intros K [|[|i]]; [exact (step_ok K (head_ok u))| |]; repeat split; reflexivity.
Qed.

Local Open Scope uint63_scope.
Definition linear l :=
  let c i:=c1 (nth i l nothing) in
  let b i:=b1 (nth i l nothing) in
  let r i:=r1 (nth i l nothing) in
  plus (plus (times 100 (c 0%nat)) (times 50 (b 0%nat)))
   (plus (minus (minus (times 5000 (c 1%nat)) (times 17500 (b 1%nat))) (times 22500 (r 1%nat)))
    (plus (times 2250000 (b 2%nat))
     (plus (minus (minus (times 168750000 (r 3%nat)) (times 37500000 (c 3%nat))) (times 131250000 (b 3%nat)))
      (plus (minus (times 2812500000 (b 4%nat)) (times 5625000000 (c 4%nat)))
       (times 421875000000 (minus (c 5%nat)(r 5%nat))))))).
Local Close Scope uint63_scope.
Lemma linear_ok {u j l} : stock u j l -> num (linear l)==C u (S j)-R u (S j).
Proof.
  intro T. unfold linear. machine.
  repeat match goal with
  | |- context [num (b1 (nth ?i l nothing))] => rewrite (proj1 (T i))
  | |- context [num (c1 (nth ?i l nothing))] => rewrite (proj1 (proj2 (T i)))
  | |- context [num (r1 (nth ?i l nothing))] => rewrite (proj2 (proj2 (T i)))
  end.
  symmetry. exact (ode u j).
Qed.

Lemma divval {u j l v} : safe u (S j) -> stock u j l ->
  quotient (divstep u (S j)) (linear l) = Some v -> num v==genP u (S j).
Proof.
  intros K T E. pose proof (qn_pos j). pose proof (qn_nneg u).
  assert (P:0<qn (S j)*(qn(S j)+2*qn u)) by nra.
  assert (X:(0<Uint63.to_Z (divstep u (S j)))%Z).
  { rewrite Zlt_Qlt,(div_ok K). exact P. }
  pose proof (quotient_num _ _ _ X E) as G0. rewrite (div_ok K),(linear_ok T) in G0.
  destruct (bits_ok u (S j)) as [_ [A0 B0]]. rewrite A0,B0 in G0.
  apply (Qmult_inj_l _ _ (qn (S j)*(qn(S j)+2*qn u))); [lra|]. rewrite G0. ring.
Qed.

Fixpoint restart n u j l : option arr :=
  match n with
  | O => Some []
  | S k => match quotient (divstep u (S j)) (linear l) with
    | None=>None
    | Some v=>option_map (cons v) (restart k u (S j) (step u (S j) v::l))
    end
  end.

Lemma restart_ok n u j l A :
  safe u (n+j) -> stock u j l -> restart n u j l=Some A ->
  forall i, (i<n)%nat -> atn A i==genP u (S (i+j)).
Proof.
  induction n as [|k IH] in j,l,A|-*; [intros; lia|].
  intros K T. cbn [restart].
  destruct (quotient _ _) as [v|] eqn:D; [|discriminate].
  destruct (restart _ _ _ _) as [B0|] eqn:W; [|discriminate].
  inversion 1; subst A. assert (K':safe u (S j)) by (unfold safe in *;lia).
  pose proof (divval K' T D) as X.
  intros [|i] N; [exact X|]. replace (S i+j)%nat with (i+S j)%nat by lia.
  exact (IH (S j) _ _ ltac:(unfold safe in *; lia) (stock_add K' X T) W i ltac:(lia)).
Qed.
Definition initial n u := option_map (cons (natword 1%uint63)) (restart n u O (start u)).
Lemma initial_ok {n u A} :
  safe u n -> initial n u=Some A -> model 1 (S n) A (FP u).
Proof.
  intros K. unfold initial. destruct (restart _ _ _ _) as [B0|] eqn:W; [|discriminate].
  inversion 1; subst A. intros i N.
  assert (X:atn (natword 1%uint63::B0) i==genP u i).
  { destruct i; [apply head_ok|].
    pose proof (restart_ok n u O _ _ ltac:(unfold safe in *;try lia)
      (stock_start u ltac:(unfold safe in *;lia)) W i ltac:(lia)) as E.
    rewrite Nat.add_0_r in E. exact E. }
  rewrite X. unfold genP,dilate.
  assert (Y:Wave27.geom 100 i==magnitude i) by
    (clear X N; induction i; [reflexivity|cbn [Wave27.geom magnitude]; rewrite IHi; ring]).
  rewrite Y. ring.
Qed.

End GlueRestart27.

Module GlueBurst27.
Import Lia List QArith Lqa ZArith.
Import Uint63.
Import ListNotations Series27 Transfer27 Low27 Cone27 GlueWord27 GlueArray27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.
Import GlueVec27 GlueSigns27 GlueLedger27 GlueNorm27 GlueTail27.
Local Open Scope Q_scope.

Import GlueScan27.
Import GlueFilter27 GlueScale27.
Import Qabs.
Import HNorm27 GlueTable27 GlueGen27.
Import GlueChunk27.
Import GlueFast27 GlueRestart27.
Lemma width_le u : (width (S u)<=S (width u))%nat.
Proof.
  unfold width,part. pose proof (Nat.div_mod u 4 ltac:(lia)).
  pose proof (Nat.mod_upper_bound u 4 ltac:(lia)).
  pose proof (Nat.div_mod (S u) 4 ltac:(lia)). lia.
Qed.
Definition seedpair n u :=
  match initial n u,initial n (S u) with
  | Some A,Some B => Some (apply_filter n A,apply_filter n B)
  | _,_=>None end.
Lemma seed_ok n u A :
  safe u n -> initial n u=Some A -> vector n (apply_filter n A) (rowP u).
Proof.
  intros N T. pose proof (apply_ok n _ _ (model_le _ _ n _ _ (initial_ok N T) ltac:(lia))) as X.
  eapply model_eq with (p:=(cst 25*(test*FP u))%fps).
  - unfold rowP,base_size,FP. liftq. ring.
  - intros i K. rewrite (X _ K),(const_mul _ _ i). unfold scale. ring.
Qed.

Definition sizeOf u count := S (S (width u+3*count)).
End GlueBurst27.

Module GlueIv27.
Import Lia ZArith List Uint63.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation val := Uint63.to_Z.
(* A fixed 46-bit mantissa. Intervals are scaled by 512^e.  An exponent
   reaching cap denotes the whole line; all comparisons then return false. *)
Local Open Scope bool_scope.
Local Open Scope uint63_scope.
Definition mid := 4611686018427387904.
Definition cap := 1152921504606846976.
Definition bot := 4611615649683210240.
Definition top := 4611756387171565568.
Record box := Box { expo:int; lo:int; hi:int }.
Definition empty := Box 0 mid mid.
Definition grow e k := if e <? cap then Uint63.min cap (e+k) else cap.
Definition expmax x y := Uint63.max (expo x) (expo y).
Definition drop k x := (x >> k)+(mid-(mid >> k)).
Definition shrink l := drop 9 l.
Definition tighten e l h :=
  if (bot <=? l) && (h <=? top) then Box e l h
  else Box (grow e 1) (shrink l) (shrink h+1).
Definition down n x :=
  if n <? 6 then
    drop (9*n) x
  else mid-1.
Definition up n x := if n <? 6 then down n x + 1 else mid+1.
Definition adjust e x :=
  if expo x =? e then x
  else let n:=e-expo x in Box e (down n (lo x)) (up n (hi x)).
Definition joint {A:Type} (f:int->box->box->A) x y :=
  let e:=expmax x y in f e (adjust e x) (adjust e y).
Definition addi := joint (fun e x y=>tighten e (lo x+lo y-mid) (hi x+hi y-mid)).
Definition subi := joint (fun e x y=>tighten e (lo x-hi y+mid) (hi x-lo y+mid)).
Definition mini := joint (fun e x y=>Box e (Uint63.min (lo x) (lo y)) (Uint63.min (hi x) (hi y))).
Definition maxi := joint (fun e x y=>Box e (Uint63.max (lo x) (lo y)) (Uint63.max (hi x) (hi y))).
Definition muli k x :=
  tighten (expo x) ((lo x-mid)*k+mid) ((hi x-mid)*k+mid).
Definition cmp x y :=
  joint (fun e u v => (e <? cap) && (hi u <=? lo v)) x y.
Definition check x := (expo x <? cap) && (mid <=? lo x).

Local Close Scope uint63_scope.
Definition T := 70368744177664.
Definition M := 4611686018427387904.
Definition limit := 1152921504606846976.
Definition factor e := 512^val e.
Definition signed k := val k-M.
Definition valid e l h z :=
  val e<limit ->
    -T<=signed l /\ signed h<=T /\ signed l*factor e<=z<=signed h*factor e.
Definition holds b z := valid (expo b) (lo b) (hi b) z.
Lemma mid_ok : val mid=M. Proof. reflexivity. Qed.
Lemma cap_ok : val cap=limit. Proof. reflexivity. Qed.
Lemma bot_ok : val bot=M-T. Proof. reflexivity. Qed.
Lemma top_ok : val top=M+T. Proof. reflexivity. Qed.
Lemma factor_pos e : 0<factor e.
Proof. unfold factor. apply Z.pow_pos_nonneg; [lia|apply to_Z_bounded]. Qed.

Lemma grow_ok e k : val e<=limit -> val k<=7 -> val (grow e k)<limit ->
  val (grow e k)=val e+val k.
Proof.
  intros K L. unfold grow. destruct (ltbP e cap); [|rewrite cap_ok;lia]. rewrite Uint63.min_spec,cap_ok,add_spec,Z.mod_small.
  - lia.
  - pose proof (to_Z_bounded e). pose proof (to_Z_bounded k). unfold limit,wB,size in *. lia.
Qed.
Lemma grow_live e k : val k<=7 -> val (grow e k)<limit -> val e<limit.
Proof.
  unfold grow. destruct (ltbP e cap); rewrite cap_ok in *; lia.
Qed.

Lemma factor_grow {e k} : val k<=7 -> val (grow e k)<limit ->
  factor (grow e k)=factor e*512^val k.
Proof.
  intros K X. pose proof (grow_live _ _ K X). unfold factor.
  rewrite grow_ok by lia. rewrite Z.pow_add_r; [reflexivity|apply to_Z_bounded|apply to_Z_bounded].
Qed.

Lemma slide k x : 1<=val k<=45 ->
  signed (drop k x)*(2^val k)<=signed x<(signed (drop k x)+1)*(2^val k).
Proof.
  intro K. unfold signed,drop. rewrite add_spec,sub_spec,!lsr_spec,mid_ok.
  set (b:=2^val k).
  assert (B:2<=b) by (change (2^1<=b); unfold b; apply Z.pow_le_mono_r; lia).
  assert (D:M/b*b=M).
  { assert (H:M=b*2^(62-val k)).
    { unfold b. rewrite <- Z.pow_add_r by lia. replace (val k+(62-val k)) with 62 by lia. reflexivity. }
    rewrite H. rewrite (Z.mul_comm b),Z.div_mul by lia. ring. }
  assert (F:0<=M/b<=M) by (unfold M in *; nia).
  pose proof (to_Z_bounded x). unfold wB,size in *.
  assert (G:0<=val x/b<M) by (split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; unfold M in *; lia).
  rewrite (Z.mod_small (M-M/b)) by (unfold M in *;lia).
  rewrite Z.mod_small by (unfold M in *;lia).
  pose proof (Z.div_mod (val x) b ltac:(lia)).
  pose proof (Z.mod_pos_bound (val x) b ltac:(lia)). nia.
Qed.
Lemma incr_l x : signed x<=T -> signed (x+1)%uint63=signed x+1.
Proof.
  unfold signed. rewrite add_spec,to_Z_1. pose proof (to_Z_bounded x).
  intro K. rewrite Z.mod_small; unfold T,M,wB,size in *;lia.
Qed.
Lemma shrink_ok x : signed (shrink x)*512<=signed x<(signed (shrink x)+1)*512.
Proof. exact (slide 9%uint63 x ltac:(vm_compute;split;discriminate)). Qed.

Lemma tighten_ok e l h z :
  (val e<limit -> -256*T<=signed l /\ signed h<=256*T /\
    signed l*factor e<=z<=signed h*factor e) ->
  holds (tighten e l h) z.
Proof.
  intro V. unfold tighten.
  destruct ((bot <=? l)%uint63 && (h <=? top)%uint63) eqn:U; unfold holds; cbn [expo lo hi].
  - rewrite Bool.andb_true_iff,!Uint63.leb_spec,bot_ok,top_ok in U.
    intro K. destruct (V K) as [_ [_ W]]. unfold signed in *. lia.
  - intro K. destruct (V (grow_live e 1%uint63 ltac:(rewrite to_Z_1;lia) K)) as [X [Y Z0]].
    pose proof (shrink_ok l) as F. pose proof (shrink_ok h) as G.
    rewrite incr_l by (unfold T in *;lia).
    rewrite (factor_grow ltac:(rewrite to_Z_1;lia) K).
    rewrite to_Z_1,Z.pow_1_r. pose proof (factor_pos e). unfold T in *. repeat split; nia.
Qed.

Lemma small_shift n x :
  1<=val n<=5 ->
  signed (down n x)*512^val n<=signed x<(signed (down n x)+1)*512^val n.
Proof.
  intros K. unfold down. rewrite (proj2 (Uint63.ltb_spec n 6%uint63) ltac:(change (val n<6);lia)).
  assert (U:val (9*n)%uint63=9*val n).
  { rewrite mul_spec,Z.mod_small; [reflexivity|change (0<=9*val n<2^63);lia]. }
  assert (Y:512^val n=2^val (9*n)%uint63).
  { rewrite U,Z.pow_mul_r by lia. reflexivity. }
  rewrite Y. apply slide. lia.
Qed.

Lemma down_pair n x y :
  1<=val n -> -T<=signed x -> signed y<=T ->
  let b:=512^val n in
  -T<=signed (down n x) /\ signed (up n y)<=T /\
  signed (down n x)*b<=signed x /\ signed y<=signed (up n y)*b.
Proof.
  intros N X Y b. unfold up.
  destruct (ltbP n 6) as [K|K]; change (val 6%uint63) with 6 in K.
  - pose proof (small_shift n x ltac:(lia)) as A.
    pose proof (small_shift n y ltac:(lia)) as B.
    assert (C:512<=b) by (change (512^1<=b); unfold b; apply Z.pow_le_mono_r;lia).
    fold b in A,B. unfold T in *. rewrite incr_l by (unfold T;nia). repeat split; nia.
  - unfold down. assert (V:(n <? 6)%uint63=false) by (apply Bool.not_true_iff_false;rewrite Uint63.ltb_spec;change (~val n<6);lia).
    rewrite V.
    change (-T<= -1 /\ 1<=T /\ -1*b<=signed x /\ signed y<=1*b).
    assert (T<=b) by (eapply Z.le_trans with (m:=512^6);
      [unfold T; lia|unfold b; apply Z.pow_le_mono_r;lia]).
    unfold T in *. lia.
Qed.

Definition contains e b z :=
  -T<=signed (lo b) /\ signed (hi b)<=T /\
  signed (lo b)*factor e<=z<=signed (hi b)*factor e.

Lemma adjust_ok e x z : val (expo x)<=val e -> val e<limit ->
  holds x z -> contains e (adjust e x) z.
Proof.
  intros N K H. destruct (H ltac:(lia)) as [X [Y A]]. unfold adjust.
  destruct (eqbP (expo x) e) as [W|W]; [unfold contains,factor; rewrite <- W;auto|].
  set (n:=(e-expo x)%uint63).
  assert (Q:val n=val e-val (expo x)).
  { unfold n. rewrite sub_spec,Z.mod_small; [reflexivity|].
    pose proof (to_Z_bounded e). pose proof (to_Z_bounded (expo x)). lia. }
  pose proof (down_pair n _ _ ltac:(lia) X Y) as [R [S0 [U V]]].
  assert (P:factor e=512^val n*factor (expo x)).
  { unfold factor. rewrite <- Z.pow_add_r by apply to_Z_bounded. f_equal; lia. }
  unfold contains. cbn [lo hi]. rewrite P. pose proof (factor_pos (expo x)). repeat split; nia.
Qed.

End GlueIv27.

Module GlueIvOps27.
Import Lia ZArith List Uint63.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation val := Uint63.to_Z.

Import GlueIv27.
Lemma lift0 : holds empty 0.
Proof.
  intros K. change (-T<=0 /\ 0<=T /\ 0*1<=0<=0*1). unfold T; lia.
Qed.
Lemma endpoints {e b z} : contains e b z ->
  -T<=signed (lo b)<=T /\ -T<=signed (hi b)<=T.
Proof. intros [X [Y U]]. pose proof (factor_pos e). nia. Qed.
Lemma lift_pair {x y z w} :
  holds x z -> holds y w ->
  let e:=expmax x y in val e<limit ->
  contains e (adjust e x) z /\ contains e (adjust e y) w.
Proof.
  intros K H e P. split; apply adjust_ok; auto; unfold e,expmax; rewrite Uint63.max_spec;lia.
Qed.

Lemma splus x y : -T<=signed x<=T -> -T<=signed y<=T ->
  signed (x+y-mid)%uint63=signed x+signed y.
Proof.
  unfold signed. intros X Y. rewrite sub_spec,add_spec,mid_ok.
  rewrite Zminus_mod_idemp_l,Z.mod_small; unfold M,T,wB,size in *;lia.
Qed.
Lemma sminus x y : -T<=signed x<=T -> -T<=signed y<=T ->
  signed (x-y+mid)%uint63=signed x-signed y.
Proof.
  unfold signed. intros X Y. rewrite add_spec,sub_spec,mid_ok.
  rewrite Zplus_mod_idemp_l,Z.mod_small; unfold M,T,wB,size in *;lia.
Qed.
Lemma stimes x k : -T<=signed x<=T -> val k<=256 ->
  signed ((x-mid)*k+mid)%uint63=signed x*val k.
Proof.
  unfold signed. intros X K. rewrite add_spec,mul_spec,sub_spec,mid_ok.
  pose proof (to_Z_bounded k).
  rewrite Zmult_mod_idemp_l,Zplus_mod_idemp_l,Z.mod_small; unfold M,T,wB,size in *;nia.
Qed.

Ltac spread X Y :=
  intros X Y; unfold joint; first [apply tighten_ok | idtac];
  let K:=fresh in let P:=fresh in let Q:=fresh in
  intro K; destruct (lift_pair X Y K) as [P Q];
  destruct (endpoints P) as [A B];
  destruct (endpoints Q) as [C D];
  unfold contains in P,Q; cbn [expo lo hi].
Lemma lift_add x y z w :
  holds x z -> holds y w -> holds (addi x y) (z+w).
Proof. unfold addi. spread X Y. rewrite !splus by assumption. unfold T in *;nia. Qed.
Lemma lift_sub x y z w :
  holds x z -> holds y w -> holds (subi x y) (z-w).
Proof. unfold subi. spread X Y. rewrite !sminus by assumption. unfold T in *;nia. Qed.
Lemma lift_mul k x z :
  val k<=256 -> holds x z -> holds (muli k x) (val k*z).
Proof.
  intros H X. unfold muli. apply tighten_ok. intro K.
  assert (P:contains (expo x) x z) by exact (X K).
  destruct (endpoints P) as [A B]. unfold contains in P.
  rewrite !stimes by assumption. pose proof (to_Z_bounded k). unfold T in *. nia.
Qed.

Lemma lift_min x y z w :
  holds x z -> holds y w -> holds (mini x y) (Z.min z w).
Proof.
  unfold mini. spread X Y. pose proof (factor_pos (expmax x y)).
  unfold signed in *. rewrite !Uint63.min_spec.
  destruct (Z.min_spec z w) as [[? ->]|[? ->]], (Z.min_spec (val (lo (adjust (expmax x y) x)))
    (val (lo (adjust (expmax x y) y)))) as [[? ->]|[? ->]], (Z.min_spec (val (hi (adjust (expmax x y) x)))
    (val (hi (adjust (expmax x y) y)))) as [[? ->]|[? ->]]; nia.
Qed.
Lemma lift_max x y z w :
  holds x z -> holds y w -> holds (maxi x y) (Z.max z w).
Proof.
  unfold maxi. spread X Y. pose proof (factor_pos (expmax x y)).
  unfold signed in *. rewrite !Uint63.max_spec.
  destruct (Z.max_spec z w) as [[? ->]|[? ->]], (Z.max_spec (val (lo (adjust (expmax x y) x)))
    (val (lo (adjust (expmax x y) y)))) as [[? ->]|[? ->]], (Z.max_spec (val (hi (adjust (expmax x y) x)))
    (val (hi (adjust (expmax x y) y)))) as [[? ->]|[? ->]]; nia.
Qed.
Lemma cmp_ok {x y z w} :
  holds x z -> holds y w -> cmp x y=true -> z<=w.
Proof.
  intros X Y. unfold cmp,joint. rewrite Bool.andb_true_iff,Uint63.ltb_spec,cap_ok,Uint63.leb_spec.
  intros [K H]. destruct (lift_pair X Y K) as [P Q].
  pose proof (factor_pos (expmax x y)). unfold contains,signed in *. nia.
Qed.
Lemma check_ok {x z} : holds x z -> check x=true -> 0<=z.
Proof.
  intros X. unfold check. rewrite Bool.andb_true_iff,Uint63.ltb_spec,cap_ok,Uint63.leb_spec,mid_ok.
  intros [K H]. specialize (X K). pose proof (factor_pos (expo x)). unfold signed in *. nia.
Qed.

End GlueIvOps27.

Module GluePack27.
Import Lia ZArith List Uint63.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation val := Uint63.to_Z.

Import GlueIv27.
Import GlueIvOps27 GlueWord27.
Local Open Scope uint63_scope.
Definition packone d :=
  if d <? 70368744177664 then Box 0 (mid+d) (mid+d)
  else let w:=mid+(d >> 18) in Box 2 w (w+1).
Definition packed e w := let f:=mid+w in Box e f (f+1).
Definition packtwo x d :=
  if x <? 1024 then packed 3 (x*68719476736 + (d >> 27))
  else if x <? 524288 then packed 4 (x*134217728 + (d >> 36))
  else if x <? 268435456 then packed 5 (x*262144 + (d >> 45))
  else if x <? 137438953472 then packed 6 (x*512 + (d >> 54))
  else packed 7 x.
Local Close Scope uint63_scope.

Lemma packone_ok d :
  holds (packone d) (val d) /\
  (val (expo (packone d))=0 -> signed (lo (packone d))=val d /\ val d<T).
Proof.
  unfold packone. pose proof (to_Z_bounded d). destruct (ltbP d 70368744177664) as [K|K];
    change (val 70368744177664%uint63) with 70368744177664 in K; unfold holds,valid; cbn [lo hi expo].
  - change (factor 0) with 1. unfold signed. rewrite add_spec,mid_ok.
    rewrite Z.mod_small; unfold M,T,wB,size in *;lia.
  - change (factor 2) with 262144. change (val 2%uint63) with 2. unfold signed.
    rewrite !add_spec,lsr_spec,mid_ok,to_Z_1.
    change (2^val 18%uint63) with 262144. pose proof (Z.div_mod (val d) 262144 ltac:(lia)).
    pose proof (Z.mod_pos_bound (val d) 262144 ltac:(lia)).
    rewrite Zplus_mod_idemp_l,!Z.mod_small; unfold M,T,wB,size in *;nia.
Qed.

Lemma packed_ok e x z :
  val x<T -> val x*factor e<=z<=(val x+1)*factor e ->
  holds (packed e x) z.
Proof.
  intros X N K. cbn [packed lo hi expo]. unfold signed. rewrite !add_spec,mid_ok,to_Z_1.
  pose proof (to_Z_bounded x).
  rewrite Zplus_mod_idemp_l,!Z.mod_small; unfold M,T,wB,size in *;nia.
Qed.

Lemma packtwo_ok x d :
  val x<T -> holds (packtwo x d) (wB*val x+val d) /\ 0<val (expo (packtwo x d)).
Proof.
  intro K. pose proof (to_Z_bounded x). pose proof (to_Z_bounded d). unfold packtwo.
  destruct (ltbP x 1024) as [L3|L3]; change (val 1024%uint63) with 1024 in L3.
  { split; [apply packed_ok|reflexivity].
    all: rewrite add_spec,mul_spec,lsr_spec,Zplus_mod_idemp_l;
      change (val 68719476736%uint63) with 68719476736; change (2^val 27%uint63) with 134217728;
      try change (factor 3) with 134217728;
      pose proof (Z.div_mod (val d) 134217728 ltac:(lia));
      pose proof (Z.mod_pos_bound (val d) 134217728 ltac:(lia));
      rewrite Z.mod_small; unfold T,wB,size in *;lia. }
  destruct (ltbP x 524288) as [L4|L4]; change (val 524288%uint63) with 524288 in L4.
  { split; [apply packed_ok|reflexivity].
    all: rewrite add_spec,mul_spec,lsr_spec,Zplus_mod_idemp_l;
      change (val 134217728%uint63) with 134217728; change (2^val 36%uint63) with 68719476736;
      try change (factor 4) with 68719476736;
      pose proof (Z.div_mod (val d) 68719476736 ltac:(lia));
      pose proof (Z.mod_pos_bound (val d) 68719476736 ltac:(lia));
      rewrite Z.mod_small; unfold T,wB,size in *;lia. }
  destruct (ltbP x 268435456) as [L5|L5]; change (val 268435456%uint63) with 268435456 in L5.
  { split; [apply packed_ok|reflexivity].
    all: rewrite add_spec,mul_spec,lsr_spec,Zplus_mod_idemp_l;
      change (val 262144%uint63) with 262144; change (2^val 45%uint63) with 35184372088832;
      try change (factor 5) with 35184372088832;
      pose proof (Z.div_mod (val d) 35184372088832 ltac:(lia));
      pose proof (Z.mod_pos_bound (val d) 35184372088832 ltac:(lia));
      rewrite Z.mod_small; unfold T,wB,size in *;lia. }
  destruct (ltbP x 137438953472) as [L6|L6]; change (val 137438953472%uint63) with 137438953472 in L6.
  { split; [apply packed_ok|reflexivity].
    all: rewrite add_spec,mul_spec,lsr_spec,Zplus_mod_idemp_l;
      change (val 512%uint63) with 512; change (2^val 54%uint63) with 18014398509481984;
      try change (factor 6) with 18014398509481984;
      pose proof (Z.div_mod (val d) 18014398509481984 ltac:(lia));
      pose proof (Z.mod_pos_bound (val d) 18014398509481984 ltac:(lia));
      rewrite Z.mod_small; unfold T,wB,size in *;lia. }
  split; [apply packed_ok; [exact K|]|reflexivity].
  change (factor 7) with wB. unfold wB,size in *;lia.
Qed.

End GluePack27.

Module GlueEncode27.
Import Lia ZArith List Uint63.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation val := Uint63.to_Z.

Import GlueIv27.
Import GlueIvOps27 GlueWord27.
Import GluePack27.
Local Open Scope uint63_scope.
Definition advance b :=
  tighten (grow (expo b) 7) (lo b) (hi b+1).
Definition prepend d b :=
  if expo b =? 0 then
    let t:=lo b-mid in if t =? 0 then packone d else packtwo t d
  else advance b.
Fixpoint compress (l:digits) :=
  match l with []=>empty | x::xs=>prepend x (compress xs) end.
Definition encode z :=
  if sign z then compress (gap (fst z) (snd z) false)
  else subi empty (compress (gap (snd z) (fst z) false)).
Local Close Scope uint63_scope.
Definition codes b z := holds b z /\ (val (expo b)=0 -> signed (lo b)=z /\ z<T).
Lemma grow_pos e k : 1<=val k<=7 -> 0<val (grow e k).
Proof.
  intro K. destruct (Z_lt_ge_dec (val (grow e k)) limit) as [N|N].
  - pose proof (grow_live e k ltac:(lia) N). rewrite (grow_ok e k ltac:(lia) ltac:(lia) N).
    pose proof (to_Z_bounded e). lia.
  - unfold limit in *;lia.
Qed.
Lemma step_pos l h e : 0<val e -> 0<val (expo (tighten e l h)).
Proof.
  unfold tighten. destruct (andb _ _); cbn [expo]; auto.
  intro K. apply grow_pos. rewrite to_Z_1;lia.
Qed.
Lemma advance_ok d b z : holds b z -> codes (advance b) (val d+wB*z).
Proof.
  intro X. split.
  - apply tighten_ok. intro K.
    assert (Y:val 7%uint63<=7) by (change (7<=7); lia).
    specialize (X (grow_live _ _ Y K)).
    rewrite incr_l by tauto.
    rewrite (factor_grow Y K). change (512^val 7%uint63) with wB.
    pose proof (to_Z_bounded d). pose proof (factor_pos (expo b)).
    unfold wB,size,T in *. nia.
  - intro N. assert (0<val (expo (advance b))) by (apply step_pos,grow_pos;
      change (1<=7<=7);lia). lia.
Qed.
Lemma prepend_ok d b z : 0<=z -> codes b z -> codes (prepend d b) (val d+wB*z).
Proof.
  intros N [X Y]. unfold prepend. destruct (eqbP (expo b) 0) as [K|K]; [|apply advance_ok;auto].
  rewrite to_Z_0 in K. destruct (Y K) as [U V0].
  assert (D:val (lo b-mid)%uint63=z).
  { rewrite sub_spec,mid_ok. unfold signed in U. rewrite Z.mod_small; [exact U|].
    unfold T,wB,size in *. lia. }
  destruct (eqbP (lo b-mid)%uint63 0) as [F|F].
  - rewrite D,to_Z_0 in F. rewrite F,Z.mul_0_r,Z.add_0_r. apply packone_ok.
  - destruct (packtwo_ok (lo b-mid)%uint63 d ltac:(lia)) as [W E].
    rewrite D,Z.add_comm in W. split; [exact W|lia].
Qed.
Lemma compress_ok l : codes (compress l) (value l).
Proof.
  induction l as [|x xs IH].
  - split; [apply lift0|]. intro K. change (0=0 /\ 0<T). unfold T; lia.
  - cbn [value compress]. apply prepend_ok; [apply value_nonneg|exact IH].
Qed.

Lemma encode_ok z : holds (encode z) (read z).
Proof.
  unfold encode. destruct (sign z) eqn:S.
  - rewrite sign_spec in S. unfold read in S|-*.
    replace (value (fst z)-value (snd z)) with (value (fst z)-value (snd z)-bitZ false)
      by (cbn [bitZ];lia).
    rewrite <- gap_ok by (cbn [bitZ];lia).
    apply compress_ok.
  - assert (~0<=read z) by (rewrite <-sign_spec;congruence). unfold read in H|-*.
    replace (value (fst z)-value (snd z)) with (0-(value (snd z)-value (fst z)-bitZ false))
      by (cbn [bitZ];lia).
    rewrite <- gap_ok by (cbn [bitZ];lia). apply lift_sub; [apply lift0|apply compress_ok].
Qed.
End GlueEncode27.

Module Export SweepProof27.
Import Lia List QArith Lqa ZArith.
Import Uint63.
Import ListNotations Series27 Transfer27 Low27 Cone27 GlueWord27 GlueArray27.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation cst := constant.
Import GlueVec27 GlueSigns27 GlueLedger27 GlueNorm27 GlueTail27.
Local Open Scope Q_scope.
Import GlueScan27.
Import GlueFilter27 GlueScale27.
Import Qabs.
Import HNorm27 GlueTable27 GlueGen27.
Import GlueChunk27.
Import GlueFast27 GlueRestart27.
Import GlueIv27 GlueIvOps27 GlueEncode27.

Module Interval27.
(* The exact value is a specification, not needed to compute the boolean test.
   Thunks ensure that even under native call-by-value we only evaluate intervals. *)
Record big := Number {
  bounds:box; exact:Datatypes.unit -> Z;
  proof:Datatypes.unit -> holds bounds (exact tt)
}.
Definition i0 := Number empty (fun _=>0%Z) (fun _=>lift0).
Definition lift z := Number (encode z) (fun _=>read z) (fun _=>encode_ok z).
Definition num x := q (exact x tt).
Definition arr := list big.
Definition get (a:arr) i := nth i a i0.
Definition atn a i := num (get a i).
Definition le x y := cmp (bounds x) (bounds y).
Definition sign x := check (bounds x).
Definition pair op f (ok: forall x y z w, holds x z -> holds y w -> holds (op x y) (f z w)) a b :=
  Number (op (bounds a) (bounds b)) (fun _=>f (exact a tt) (exact b tt))
    (fun _=>ok _ _ _ _ (proof a tt) (proof b tt)).
Definition plus := pair addi Z.add lift_add.
Definition minus := pair subi Z.sub lift_sub.
Definition larger := pair maxi Z.max lift_max.
Definition smaller := pair mini Z.min lift_min.
Definition scale_iv k b :=
  if (k <=? 256)%uint63 then muli k b else Box cap mid mid.
Lemma scale_ok k x :
  holds (scale_iv k (bounds x)) (Uint63.to_Z k * exact x tt)%Z.
Proof.
  unfold scale_iv. destruct (k <=? 256)%uint63 eqn:E.
  - apply lift_mul; [now apply Uint63.leb_spec in E|apply (proof x tt)].
  - intro K. cbn [expo] in K. rewrite cap_ok in K; lia.
Qed.
Definition times k x := Number (scale_iv k (bounds x))
  (fun _=>(Uint63.to_Z k * exact x tt)%Z) (fun _=>scale_ok k x).
Lemma le_num x y : le x y=true -> num x<=num y.
Proof. unfold num. rewrite <-Zle_Qle. exact (cmp_ok (proof x tt) (proof y tt)). Qed.
Lemma sign_num x : sign x=true -> 0<=num x.
Proof.
  change (sign x=true -> q 0%Z<=num x). unfold num.
  rewrite <-Zle_Qle. exact (check_ok (proof x tt)).
Qed.
Lemma max_num x y : num x<=num (larger x y) /\ num y<=num (larger x y).
Proof. unfold num. rewrite <-!Zle_Qle. split; [apply Z.le_max_l|apply Z.le_max_r]. Qed.
Lemma plus_num x y : num (plus x y)==num x+num y.
Proof. unfold plus,pair,num. cbn [exact]. now rewrite inject_Z_plus. Qed.
Lemma minus_num x y : num (minus x y)==num x-num y.
Proof. unfold num,minus,pair. cbn [exact]. unfold Z.sub. now rewrite inject_Z_plus,inject_Z_opp. Qed.
Lemma times_num k y : num (times k y)==q (Uint63.to_Z k)*num y.
Proof. unfold times,num. cbn [exact]. now rewrite inject_Z_mult. Qed.
Lemma zero_num : num i0==0.
Proof. reflexivity. Qed.
Ltac machine :=
  repeat first [rewrite plus_num|rewrite minus_num|rewrite times_num|
      rewrite zero_num];
  repeat match goal with
  | |- context [q (Uint63.to_Z ?k)] =>
    let v:=eval vm_compute in (q (Uint63.to_Z k)) in
    change (q (Uint63.to_Z k)) with v
  end.

Definition model (s:Q) n a (p:ser) :=
  forall i, (i<n)%nat -> atn a i==s*magnitude i*p i.
Lemma model_eq s n A p q0 : p ≡ q0 -> model s n A p -> model s n A q0.
Proof. intros F W i N. rewrite <-(F i). auto. Qed.
End Interval27.

Import Interval27.
Module FastVec27.
Definition vector n A p := model 1 n A p.
Definition byword k (A:arr) := map (times k) A.
Definition later (A:arr) := i0::byword 100%uint63 A.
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

Local Open Scope fps_scope.
Lemma scaled n A p k : vector n A p ->
  vector n (byword k A) (cst (q (Uint63.to_Z k))*p).
Proof.
  intros K i I0. unfold byword.
  rewrite map_at by (rewrite times_num,zero_num; ring).
  specialize (K i I0). unfold atn in K. rewrite times_num,K,(const_mul _ _ i). unfold scale. ring.
Qed.
Lemma shifted n A p : vector n A p -> vector n (later A) (L*p).
Proof.
  intros K [|i] I0.
  - change (num i0 == 1*1*(L*p)%fps O)%Q. rewrite (delay_mul _ O). reflexivity.
  - change (atn (byword 100%uint63 A) i==1*magnitude (S i)*(L*p)%fps (S i))%Q.
    rewrite (scaled _ _ _ _ K i ltac:(lia)), (delay_mul _ (S i)),(const_mul _ _ i).
    change (q (Uint63.to_Z 100%uint63)) with 100%Q. cbn [delay magnitude]. unfold scale. ring.
Qed.
Lemma sum n A B p s : vector n A p -> vector n B s -> vector n (both plus A B) (p+s).
Proof.
  intros K T i I0. rewrite both_at by (rewrite plus_num,zero_num; ring).
  specialize (K i I0). specialize (T i I0). unfold atn in K,T.
  rewrite plus_num,K,T. unfold add. ring.
Qed.
Lemma difference n A B p s : vector n A p -> vector n B s -> vector n (both minus A B) (p-s).
Proof.
  intros K T i I0. rewrite both_at by (rewrite minus_num,zero_num; ring).
  specialize (K i I0). specialize (T i I0). unfold atn in K,T.
  rewrite minus_num,K,T. unfold sub,add,opp. ring.
Qed.

(* Multiply by 1/(1-L)^2; at index i the input row is multiplied by 100^i. *)
Fixpoint accumulate n (A:arr) (v:big) : arr :=
  match n with
  | O=>[]
  | S m=>let w:=plus (get A O) (times 100%uint63 v) in w::accumulate m (tl A) w
  end.
Definition recover n A := accumulate n (accumulate n A i0) i0.
Lemma acc_step n A v i : (S i<n)%nat ->
  atn (accumulate n A v) (S i) == (atn A (S i) + 100*atn (accumulate n A v) i)%Q.
Proof.
  induction i in n,A,v|-*; destruct n as [|[|n]]; intro K; try lia.
  - unfold atn,get. cbn [accumulate nth]. unfold get. destruct A; cbn [nth tl]; machine; ring.
  - specialize (IHi (S n) (tl A) (plus (get A O) (times 100%uint63 v)) ltac:(lia)).
    destruct A; exact IHi.
Qed.
Lemma acc_ok n A p :
  vector n A ((one-L)*p) -> vector n (accumulate n A i0) p.
Proof.
  intros K i I0. assert (W:(one-L)*p ≡ p-delay p) by (rewrite <-delay_mul; ring).
  induction i as [|i IH].
  - destruct n; [lia|]. specialize (K O I0). rewrite (W O) in K. unfold sub,add,opp in K.
    cbn [magnitude delay] in *. change (num (plus (get A O) (times 100%uint63 i0))==1*1*p O)%Q.
    unfold atn in K. machine. lra.
  - rewrite acc_step by lia. rewrite IH by lia. specialize (K (S i) I0).
    rewrite K,(W (S i)). unfold sub,add,opp. cbn [delay magnitude]. ring.
Qed.
Lemma recover_ok n A p :
  vector n A ((one-L)*(one-L)*p) -> vector n (recover n A) p.
Proof.
  intros W. apply acc_ok,acc_ok. eapply model_eq; [symmetry; apply assoc|exact W].
Qed.

Ltac vectors :=
  repeat first [apply sum|apply difference|apply scaled|apply shifted|assumption].
Ltac literals :=
  repeat match goal with
   | |- context [q (Uint63.to_Z ?k)] =>
      let v:=eval vm_compute in (q (Uint63.to_Z k)) in
      change (q (Uint63.to_Z k)) with v
   end.
End FastVec27.

Module GlueRows27.
Import FastVec27.

Declare Scope vec_scope.
Delimit Scope vec_scope with vec.
Infix "+" := (both plus) : vec_scope.
Infix "-" := (both minus) : vec_scope.
Infix "*" := byword : vec_scope.
Local Open Scope uint63_scope.
Local Open Scope vec_scope.
Definition base_b (mode:bool) := if mode then a else one.
Definition G4 (mode:bool) A B :=
  if mode then 4*A-3*later B else 4*(A-later A).
Definition H16 X Y := later (6*X-3*Y).
Definition La16 Y := 3*later Y.
Definition Lw16 X Y := 6*(Y-X).
Definition J16 n X Y :=
  recover n (96*X-42*later X-18*later (later X)+21*later (later Y)-39*later Y).

Local Open Scope fps_scope.

Lemma g_ok n m A B P : vector n A P -> vector n B (boost P) ->
  vector n (G4 m A B) (cst 4*(P*diff (base_b m))).
Proof.
  intros U V0. destruct m; cbn [G4 base_b]; eapply model_eq;
    [|vectors; eassumption| |vectors; eassumption]; literals; unfold boost,diff; ring.
Qed.
Lemma h_ok {n X Y G} :
  vector n X (cst 4*G) -> vector n Y (cst 4*boost G) ->
  vector n (H16 X Y) (cst 16*(G*H)).
Proof.
  intros U V0. unfold H16. eapply model_eq; [|vectors; eassumption].
  assert (W:same H (L*(cst (3#2)-a))) by (rewrite delay_mul; reflexivity).
  rewrite W. literals. unfold boost. ring.
Qed.
Lemma la_ok {n Y G} :
  vector n Y (cst 4*boost G) ->
  vector n (La16 Y) (cst 16*(L*(G*a))).
Proof. intro U. unfold La16. eapply model_eq; [|vectors; eassumption]. literals. unfold boost. ring. Qed.
Lemma lw_ok {n X Y G} :
  vector n X (cst 4*G) -> vector n Y (cst 4*boost G) ->
  vector n (Lw16 X Y) (cst 16*(L*(G*a*(one-H)))).
Proof.
  intros U V0. unfold Lw16. eapply model_eq; [|vectors; eassumption]. literals. unfold boost.
  transitivity (cst 32*G*(a-cst (3#4))); [ring|rewrite Arec at 1; ring].
Qed.

Lemma j_ok {n X Y G} :
  vector n X (cst 4*G) -> vector n Y (cst 4*boost G) ->
  vector n (J16 n X Y) (cst 16*(G*J)).
Proof.
  intros U V0. unfold J16. apply recover_ok. eapply model_eq; [|vectors; eassumption].
  transitivity (cst 16*G*(HAlg27.U*HAlg27.U*J)).
  - rewrite HAlg27.J_num. literals. unfold boost. ring.
  - unfold HAlg27.U. ring.
Qed.

End GlueRows27.

Module GlueFees27.
Import FastVec27.
Import GlueRows27.
Local Open Scope uint63_scope.
Local Open Scope vec_scope.
Definition HP4 A B := 6*later A-3*later B.
Definition W0 A B := let h:=HP4 A B in 16*later A+8*later h-4*h.
Definition W1 A B := let h:=HP4 A B in
  8*later h+48*later B+24*(B-A)+4*h-72*later A.
Definition R0 A B := let h:=HP4 A B in
  later (16*A+32*later A-8*later h-24*later B).
Definition R1 A B := let h:=HP4 A B in
  later (24*later B+24*(B-A)+8*h+32*later A-8*later h-72*A).
Definition fee_M B := 30*later B.

Local Open Scope fps_scope.
Ltac roweq := repeat first [eassumption|apply sum|apply difference|apply scaled|apply shifted].

Lemma hp_ok {n A B P} : vector n A P -> vector n B (boost P) ->
  vector n (HP4 A B) (cst 4*(P*H)).
Proof.
  intros U V0. unfold HP4. eapply model_eq; [|roweq].
  assert (W:same H (L*(cst (3#2)-a))) by (rewrite delay_mul; reflexivity).
  rewrite W. unfold boost. literals. ring.
Qed.

Lemma a_tail : same (L*a*H) (L*a-cst 2*(a-cst (3#4))).
Proof.
  transitivity (L*a-cst 2*((cst (3#4)+L*(cst (1#2)*(a*(one-H))))-cst (3#4)));
    [ring|rewrite <- Arec; reflexivity].
Qed.
Lemma W0_ok {n A B P} : vector n A P -> vector n B (boost P) ->
  vector n (W0 A B) (cst 16*(L*(P*EW 0))).
Proof.
  intros U V0. pose proof (hp_ok U V0). unfold W0.
  eapply model_eq; [|roweq]. literals. unfold EW,tau.
  transitivity (cst 16*(L*P+cst 2*L*P*H-P*H)); [ring|].
  rewrite Hrec at 2. liftq. ring.
Qed.
Lemma W1_ok {n A B P} : vector n A P -> vector n B (boost P) ->
  vector n (W1 A B) (cst 16*(L*(P*EW 1))).
Proof.
  intros U V0. pose proof (hp_ok U V0). unfold W1.
  eapply model_eq; [|roweq]. literals. unfold EW,tau,boost.
  transitivity (cst 16*(cst (-9#2)*L*P+cst 2*L*P*H+
    cst 5*L*P*a-P*(L*a*H)+P*(L*a*Series27.C))).
  - rewrite a_tail,<- Hrec. ring.
  - liftq. ring.
Qed.
Lemma R0_ok {n A B P} : vector n A P -> vector n B (boost P) ->
  vector n (R0 A B) (cst 16*(L*(P*ER 0))).
Proof.
  intros U V0. pose proof (hp_ok U V0). unfold R0.
  eapply model_eq; [|roweq]. literals. unfold ER,tau,boost,V. liftq. ring.
Qed.
Lemma R1_ok {n A B P} : vector n A P -> vector n B (boost P) ->
  vector n (R1 A B) (cst 16*(L*(P*ER 1))).
Proof.
  intros U V0. pose proof (hp_ok U V0). unfold R1.
  eapply model_eq; [|roweq]. literals. unfold ER,tau,boost,V.
  transitivity (cst 16*L*P*(cst (-9#2)+cst 3*L*a-L*a*H+
    cst 2*(L*a*Series27.C)+cst 2*L*(one-H))).
  - rewrite a_tail,<- Hrec. ring.
  - liftq. ring.
Qed.
Lemma fee_M_ok {n B P} : vector n B (boost P) ->
  vector n (fee_M B) (cst 16*(L*(P*EM))).
Proof.
  intros U. unfold fee_M. eapply model_eq; [|roweq].
  literals. unfold boost,EM. ring.
Qed.

End GlueFees27.

Module GluePoint27.
Import FastVec27 GlueRows27 GlueFees27 GlueSigns27 GlueLedger27 GlueNorm27 GlueTail27.
Local Open Scope Q_scope.
Definition fees (mode:bool) A B :=
  if mode then fee_M B else
    both plus (both smaller (W0 A B) (W1 A B))
       (both smaller [] (both smaller (R0 A B) (R1 A B))).
Lemma smaller0 : num (smaller i0 i0)==0.
Proof. reflexivity. Qed.
Lemma min_at A B i :
  atn (both smaller A B) i<=atn A i /\ atn (both smaller A B) i<=atn B i.
Proof.
  rewrite both_at by exact smaller0. unfold atn,num. rewrite <-!Zle_Qle.
  split; [apply Z.le_min_l|apply Z.le_min_r].
Qed.
Lemma feet {n A P E} :
  vector n A (cst 16*(L*(P*E)))%fps ->
  forall i, (S i<n)%nat -> atn A (S i)==16*magnitude (S i)*(P*E)%fps i.
Proof.
  intros U i N. rewrite (U _ N),(const_mul _ _ (S i)).
  unfold scale. rewrite (delay_mul _ (S i)). cbn [delay]. ring.
Qed.

Lemma fees_ok {mode n A B P E} :
  vector n A P -> vector n B (boost P) -> Delete (base_b mode) E ->
  forall i, (S i<n)%nat -> atn (fees mode A B) (S i)<=16*magnitude (S i)*(P*E)%fps i.
Proof.
  intros U F K i N. destruct mode.
  - change (Delete a E) in K. inversion K; subst.
    + exfalso. apply GlueCut27.different. assumption || symmetry; assumption.
    + cbn [fees]. rewrite (feet (fee_M_ok F) _ N). apply Qle_refl.
  - change (Delete one E) in K.
    assert (W:Wait E).
    { inversion K; subst; [assumption|exfalso; apply GlueCut27.different; congruence]. }
    cbn [fees]. rewrite both_at by (rewrite plus_num,zero_num; ring). rewrite plus_num.
    pose proof (min_at (W0 A B) (W1 A B) (S i)) as Wr.
    rewrite (feet (W0_ok U F) _ N),(feet (W1_ok U F) _ N) in Wr.
    pose proof (min_at (R0 A B) (R1 A B) (S i)) as Rr.
    pose proof (min_at [] (both smaller (R0 A B) (R1 A B)) (S i)) as P0.
    rewrite (feet (R0_ok U F) _ N),(feet (R1_ok U F) _ N) in Rr.
    assert (T:atn [] (S i)==0) by reflexivity. rewrite T in P0. unfold atn in P0,Wr,Rr.
    assert (Z0:(P*zero)%fps i==0).
    { assert (D0:same (P*zero)%fps zero) by ring. rewrite (D0 i). destruct i; reflexivity. }
    destruct W as [e []|e []]; rewrite (comm P _ i),(dist_r _ _ _ i); unfold add;
       rewrite !(comm _ P i); try rewrite Z0; lra.
Qed.

Record point := { g:big; h:big; j:big; la:big; lw:big; fee0:big }.
Record data := Rows { Yg:arr; Yh:arr; Yj:arr; Ya:arr; Yw:arr; Yf:arr }.
Definition lookup D i :=
  {|g:=get (Yg D) i;h:=get (Yh D) i;j:=get (Yj D) i;
    la:=get (Ya D) i;lw:=get (Yw D) i;fee0:=get (Yf D) i|}.
Definition advance D :=
  Rows (tl (Yg D)) (tl (Yh D)) (tl (Yj D)) (tl (Ya D)) (tl (Yw D)) (tl (Yf D)).
Lemma tail D i : lookup (advance D) i=lookup D (S i).
Proof.
  assert (L0:forall x, get (tl x) i=get x (S i)) by (intros [];destruct i;reflexivity).
  unfold lookup. cbn [advance Yg Yh Yj Ya Yw Yf]. now rewrite !L0.
Qed.
Definition points n b A B C :=
  let X:=G4 b A B in let Y:=G4 b B C in
  Rows X (H16 X Y) (J16 n X Y) (La16 Y) (Lw16 X Y) (fees b A B).

Definition represents P (G:ser) E i z :=
  let d:=magnitude (S i) in
  num (g z)==4*d*G (S i) /\
  num (h z)==16*d*(G*H)%fps (S i) /\
  num (j z)==16*d*(G*J)%fps (S i) /\
  num (la z)==16*d*(G*a)%fps i /\
  num (lw z)==16*d*(G*a*(one-H))%fps i /\
  num (fee0 z)<=16*d*(P*E)%fps i.

Lemma points_ok {n b A B C P E} :
  vector n A P -> vector n B (boost P) -> vector n C (boost (boost P)) ->
  Delete (base_b b) E ->
  forall i, (S i<n)%nat ->
  represents P (P*diff (base_b b))%fps E i (lookup (points n b A B C) (S i)).
Proof.
  intros U V0 W D0 i N. pose proof (g_ok _ b _ _ _ U V0) as X.
  assert (Y:vector n (G4 b B C) (cst 4*boost (P*diff (base_b b)))%fps).
  { eapply model_eq; [|exact (g_ok _ b _ _ _ V0 W)]. unfold boost. ring. }
  pose proof (h_ok X Y) as T. pose proof (j_ok X Y) as T0.
  pose proof (feet (la_ok Y) _ N) as T1.
  pose proof (feet (lw_ok X Y) _ N) as T2.
  pose proof (fees_ok U V0 D0 i N) as T3.
  unfold represents,points. cbn [lookup Yg Yh Yj Ya Yw Yf g h j la lw fee0]. repeat split; [| | |exact T1|exact T2|exact T3];
    fold atn; first [rewrite (X _ N)|rewrite (T _ N)|rewrite (T0 _ N)];
    rewrite (const_mul _ _ (S i)); unfold scale; ring.
Qed.

End GluePoint27.

Module GlueBool27.
Import FastVec27 GlueRows27 GlueFees27 GlueSigns27 GlueLedger27 GlueNorm27 GlueTail27.
Local Open Scope Q_scope.

Import GluePoint27.
Local Open Scope uint63_scope.
Definition first_case z := (sign (lw z) && le (lw z) (la z) &&
  sign (plus (fee0 z) (times 74 (lw z))))%bool.
Definition check_mid z :=
  (le (times 32 (times 210 (g z))) (j z) && le (g z) i0 &&
   le (plus (times 2 (times 216 (g z))) (times 2 (h z))) i0 &&
   le (times 9 (times 100 (g z))) (times 2 (fee0 z)) &&
   le (minus (times 4 (times 229 (g z))) (times 4 (h z))) (times 2 (fee0 z)))%bool.
Definition inc z r :=
  let t:=times 100 r in
  let u:=plus (h z) (times 2 t) in larger t u.
Definition verify z r := le (plus (times 4 (g z)) (times 8 r)) i0.
Definition endpoint z r t :=
  (le (plus (plus (times 4 (g z)) (times 8 r)) (times 12 t)) i0 &&
   le (plus (plus (h z) r) (times 20 t)) i0 &&
   le (plus (times 32 (times 210 (g z))) (times 120 (times 200 t))) (j z) &&
   le (plus (times 9 (times 100 (g z))) (times 40 (times 100 t))) (times 2 (fee0 z)) &&
   le (plus (minus (times 4 (times 229 (g z))) (times 4 (h z))) (times 40 (times 100 t))) (times 2 (fee0 z)))%bool.

Local Open Scope Q_scope.
Ltac numerals :=
  repeat match goal with
  | A:context [q (Uint63.to_Z ?k)] |- _ =>
    let v:=eval vm_compute in (q (Uint63.to_Z k)) in
    change (q (Uint63.to_Z k)) with v in A
  end.
Ltac unpack A :=
  rewrite !Bool.andb_true_iff in A;
  repeat match goal with
  | X:_ /\ _ |- _=>destruct X
  | X:le _ _=true |- _=>apply le_num in X
  | X:sign _=true |- _=>apply sign_num in X
  end;
  rewrite ?plus_num,?minus_num in *;
  repeat first [rewrite plus_num in *|rewrite minus_num in *|rewrite times_num in *|rewrite zero_num in *];
  numerals.
Lemma begin_ok {P G E i z} :
  represents P G E i z -> first_case z=true ->
  0<=(G*a)%fps i /\ 0<=(G*a*H)%fps i /\ 0<=(G*a*(one-H))%fps i /\
  0<=(P*E)%fps i+74*(G*a*(one-H))%fps i.
Proof.
  intros (_ & _ & _ & A0 & U & F) N. unfold first_case in N. unpack N.
  assert (D0:same (G*a*(one-H))%fps (G*a-G*a*H)%fps) by ring.
  rewrite (D0 i) in *. unfold sub,add,opp in *. pose proof (unit_mag (S i)) as K.
  repeat split; apply (undo _ _ _ K); lra.
Qed.

Lemma mid_ok P G E i z :
  represents P G E i z -> check_mid z=true ->
  local P G E 1680 i.
Proof.
  intros (G0 & H0 & J0 & _ & _ & F) N. unfold check_mid in N. unpack N.
  pose proof (unit_mag (S i)) as K.
  assert (D0:108*G (S i)+2*(G*H)%fps (S i)<=0) by (apply (undo _ _ _ K); lra).
  assert (U:margin G P E i 0) by (unfold margin,toll_at; split; apply (undo _ _ _ K); lra).
  split; [apply (undo _ _ _ K); lra|]. split; [apply (undo _ _ _ K); lra|].
  split; [auto|]. split; [|auto]. split;
   eapply margin_ok; [| |exact D0|exact U| | |exact D0|exact U]; try split; lra.
Qed.

Definition back i r := num r/(16*magnitude i).
Lemma back_num i r : num r == 16*magnitude i*back i r.
Proof.
  pose proof (unit_mag i) as K. unfold back. field; lra.
Qed.
Lemma back_zero i : back i i0==0.
Proof. unfold back. rewrite zero_num. field. pose proof (unit_mag i); lra. Qed.

Lemma increasing z r :
  num (times 100%uint63 r)<=num (inc z r) /\
  num (h z)+2*num (times 100%uint63 r)<=num (inc z r).
Proof.
  unfold inc. pose proof (max_num (times 100%uint63 r) (plus (h z) (times 2%uint63 (times 100%uint63 r)))) as [L0 H0].
  split; [apply L0|]. rewrite plus_num,(times_num 2%uint63) in H0. exact H0.
Qed.

Lemma inc_ok {P G E i z a0 r} :
  represents P G E i z -> inc z a0=r -> verify z r=true ->
  back i a0<=back (S i) r /\
  G (S i)+8*back (S i) r<=0 /\
  (G*H)%fps (S i)+2*back i a0<=back (S i) r.
Proof.
  intros (G0 & H0 & _) A0 K. unfold verify in K. apply le_num in K. rewrite plus_num,!times_num,zero_num in K.
  pose proof (increasing z a0) as U. rewrite A0,times_num in U. numerals.
  pose proof (back_num (S i) r). pose proof (back_num i a0).
  pose proof (unit_mag (S i)) as T.
  repeat split; apply (undo _ _ _ T);
    change (magnitude (S i)) with (100*magnitude i) in *; lra.
Qed.

Lemma end_ok {P G E i z r t B} :
  represents P G E i z -> endpoint z r t=true ->
  num t==16*magnitude (S i)*B*growth (S i) ->
  checkpoint P G E B 1680 (back (S i) r) (S i).
Proof.
  intros (G0 & H0 & J0 & _ & _ & F) N T.
  unfold endpoint in N. unpack N.
  pose proof (unit_mag (S i)) as X. pose proof (back_num (S i) r) as R.
  unfold checkpoint,strong,debt,fee,sub,add,opp.
  rewrite !(const_mul _ _ (S i)),(delay_mul _ (S i)). unfold scale. cbn [delay].
  repeat split; apply (undo _ _ _ X); lra.
Qed.

End GlueBool27.

Module Cursor27.
Import FastVec27 GlueRows27 GlueFees27 GlueSigns27 GlueLedger27 GlueNorm27 GlueTail27.
Local Open Scope Q_scope.

Import GluePoint27.
Import GlueBool27.
Definition marked P G E i (early:bool) a0 :=
  exists e r, (e<=i)%nat /\ (early=true -> e=i) /\
    prefix P G E e i 1680 r /\ r i=back i a0 /\ 0<=r i.

Lemma prior_done P G E i a0 :
  marked P G E i true a0 -> forall j, (j<i)%nat -> Early P G E j.
Proof. intros (e & r & _ & K & (U & _) & _). now rewrite <- (K eq_refl). Qed.
Lemma begin {P G E} : marked P G E O true i0.
Proof.
  exists O,(fun j=>back j i0). split; [lia|]. split; [auto|]. split.
  - split; [intros; lia|]. split; intros; lia.
  - split; [auto|rewrite back_zero; lra].
Qed.
Lemma to_early {P G E i z a0} :
  marked P G E i true a0 -> represents P G E i z -> first_case z=true ->
  marked P G E (S i) true i0.
Proof.
  intros K Y X. exists (S i),(fun j=>back j i0). split; [lia|]. split; [auto|]. split.
  - split; [|split; intros; lia]. intros j N.
    pose proof (begin_ok Y X) as (A0 & B & C0 & D0).
    destruct (Nat.eq_dec j i) as [->|J0].
    + split; [|exact D0]. intros k K0. destruct (Nat.eq_dec k i) as [->|I0]; [auto|].
      apply (proj1 (prior_done _ _ _ _ _ K k ltac:(lia)) k). lia.
    + eapply prior_done; [exact K|lia].
  - split; [auto|rewrite back_zero; lra].
Qed.
Lemma to_middle {P G E i z a0} :
  marked P G E i true a0 -> represents P G E i z -> check_mid z=true ->
  marked P G E (S i) false i0.
Proof.
  intros K Y X. exists i,(fun j=>back j i0). split; [lia|]. split; [discriminate|]. split.
  - split; [exact (prior_done _ _ _ _ _ K)|]. split; [|intros; lia].
    intros j N. replace j with i by lia. eapply mid_ok; eassumption.
  - split; [auto|rewrite back_zero; lra].
Qed.
Lemma to_later {P G E i z a0 b} :
  marked P G E i false a0 -> represents P G E i z -> check_mid z=true ->
  inc z a0=b -> verify z b=true -> marked P G E (S i) false b.
Proof.
  intros (e & r & N & _ & (F & U & D0) & I0 & C0) Y X A0 B.
  destruct (inc_ok Y A0 B) as [K T].
  exists e,(fun j=>if (j=?S i)%nat then back (S i) b else r j).
  split; [lia|]. split; [discriminate|]. split.
  - split; [auto|]. split.
    + intros j M. destruct (Nat.eq_dec j i) as [->|M0]; [eapply mid_ok; eassumption|apply U; lia].
    + intros j M. unfold reserve_at.
      rewrite (proj2 (Nat.eqb_neq j (S i)) ltac:(lia)).
      destruct (Nat.eq_dec j i) as [->|M0].
      * rewrite Nat.eqb_refl,I0. rewrite I0 in C0. auto.
      * rewrite (proj2 (Nat.eqb_neq (S j) (S i)) ltac:(lia)). apply D0; lia.
  - rewrite Nat.eqb_refl. split; [auto|rewrite I0 in C0; lra].
Qed.

End Cursor27.

Module GlueZip27.
Import GlueRows27 GlueFees27 GluePoint27 GlueBool27 Cursor27.
(* The front element is kept for the endpoint test; the next one
   is the first reserve not yet checked. *)
Fixpoint sweep n D t (early:bool) r :=
  match n with
  | O=>endpoint (lookup D O) r t
  | S m=>
    let p:=lookup D 1%nat in let more:=sweep m (advance D) t in
    if early && first_case p then more true i0
    else if check_mid p then
      if early then more false i0 else
      let s:=inc p r in if verify p s then more false s else false
    else false
  end.

Lemma run_end {P G E f} n t :
  (forall i, (i<n)%nat -> represents P G E i (lookup f (S i))) ->
  forall k i D early r, (i+k=n)%nat ->
  (forall j, lookup D j=lookup f (j+i)%nat) ->
  marked P G E i early r -> sweep k D t early r=true ->
  exists y e, marked P G E n e y /\ endpoint (lookup f n) y t=true.
Proof.
  intros R k. induction k as [|k IH]; intros i D e r K L M W.
  - replace i with n in * by lia. exists r,e. split; [auto|].
    cbn [sweep] in W. now rewrite (L O) in W.
  - assert (L1:forall j,lookup (advance D) j=lookup f (j+S i)%nat)
      by (intro j; rewrite tail,L; f_equal;lia).
    specialize (IH (S i) (advance D)). assert (T:(S i+k=n)%nat) by lia.
    assert (U:represents P G E i (lookup D 1%nat)) by (rewrite L; apply R; lia).
    cbn [sweep] in W. destruct e; cbn [andb] in W.
    + destruct (first_case _) eqn:A.
      * exact (IH true i0 T L1 (to_early M U A) W).
      * destruct (check_mid _) eqn:B0; [|discriminate].
        exact (IH false i0 T L1 (to_middle M U B0) W).
    + destruct (check_mid _) eqn:B0; [|discriminate].
      destruct (verify _ _) eqn:A; [|discriminate].
      exact (IH false _ T L1 (to_later M U B0 eq_refl A) W).
Qed.
Lemma run_ok {P b E f} n t B :
  Delete b E -> bounded (pole*P)%fps B ->
  num t==16*magnitude (S n)*B*growth (S n) ->
  (forall i, (i<S n)%nat -> represents P (P*diff b)%fps E i (lookup f (S i))) ->
  sweep (S n) f t true i0=true -> full P b E.
Proof.
  intros D0 A0 T R K.
  destruct (run_end (S n) _ R (S n) O f true i0 eq_refl
    (fun j=>f_equal _ (eq_sym (Nat.add_0_r j))) (begin) K)
    as (a0 & m & (e & r & _ & _ & L0 & Y & Z0) & B0).
  intro i. eapply (conclude _ _ _ _ _ _ 1680 _ A0 D0 ltac:(split; lra) Z0 L0).
  rewrite Y. exact (end_ok (R n ltac:(lia)) B0 T).
Qed.

Lemma encode_ok {n k A P} : (k<=n)%nat -> vector n A P ->
  FastVec27.vector k (firstn k (map lift A)) P.
Proof.
  intros K H0 i N. unfold atn,get.
  rewrite nth_firstn,(proj2 (Nat.ltb_lt _ _) N).
  rewrite <- (H0 i ltac:(lia)). clear H0.
  induction i in A,k,K,N|-*; destruct A; try reflexivity.
  apply (IHi k A); lia.
Qed.
Definition inspect b u t A B C :=
  let n:=S (width u) in
  sweep (width u) (points n b (firstn n A) (firstn n B) (firstn n C)) t true i0.
Definition testboth u A B C :=
  let t:=lift (badge (part u)) in
  (inspect false u t A B C && inspect true u t A B C)%bool.

Local Opaque sweep points.
Lemma inspect_ok n b u A B C E :
  (S (width u)<=n)%nat -> vector n A (rowP u) ->
  vector n B (boost (rowP u)) -> vector n C (boost (boost (rowP u))) ->
  Delete (base_b b) E ->
  inspect b u (lift (badge (part u))) (map lift A) (map lift B) (map lift C)=true ->
  full (test*power u)%fps (base_b b) E.
Proof.
  intros K U V0 W D0 T. apply row_unscale.
  pose proof (points_ok (encode_ok K U)
    (encode_ok K V0) (encode_ok K W) D0) as R.
  eapply (run_ok (79+part u)%nat (lift (badge (part u))) (bias u)); [exact D0|exact (small u)| | |exact T].
  - exact (badge_ok u).
  - intros. apply R. unfold width;lia.
Qed.
Lemma both_ok n u A B C :
  (S (width u)<=n)%nat -> vector n A (rowP u) ->
  vector n B (boost (rowP u)) -> vector n C (boost (boost (rowP u))) ->
  testboth u (map lift A) (map lift B) (map lift C)=true -> row_ok u.
Proof.
  unfold testboth. rewrite Bool.andb_true_iff. intros K U V0 W [W0 M0] b E R.
  destruct R.
  - exact (inspect_ok _ false _ _ _ _ _ K U V0 W (pause _ H0) W0).
  - exact (inspect_ok _ true _ _ _ _ _ K U V0 W absorb M0).
Qed.
Fixpoint check_rows u k count A B a0 b0 : bool :=
  match count with
  | O=>true
  | S m=>
     match climb k A B with
     | None=>false
     | Some C=>
       let c0:=map lift C in
       if testboth u a0 b0 c0 then check_rows (S u) (k-2)%nat m B C b0 c0 else false
     end
  end.
Definition block u count :=
  match GlueBurst27.seedpair (GlueBurst27.sizeOf u count) u with
  | None=>false
  | Some (A,B)=>check_rows u (width u+3*count) count A B (map lift A) (map lift B) end.

Theorem check_sound u k count A B :
  (width u + 3*count<=k)%nat ->
  vector (S (S k)) A (rowP u) -> vector (S (S k)) B (boost (rowP u)) ->
  check_rows u k count A B (map lift A) (map lift B)=true ->
  forall j, (u<=j<u+count)%nat -> row_ok j.
Proof.
  induction count as [|m IH] in u,k,A,B|-*; intros N U V0 K j R; [lia|].
  cbn [check_rows] in K. destruct (climb k A B) as [C|] eqn:D; [|discriminate].
  destruct (testboth u (map lift A) (map lift B) (map lift C)) eqn:E; [|discriminate].
  pose proof (climb_ok _ _ _ _ _ _ U V0 D) as T.
  destruct (Nat.eq_dec j u) as [->|J0].
  - eapply both_ok; [| | |exact T|exact E]; [lia|eapply model_le; [exact U|lia]|
      eapply model_le; [exact V0|lia]].
  - apply (IH (S u) (k-2)%nat B C); [pose proof (GlueBurst27.width_le u);lia| | |exact K|lia].
    + eapply GlueArray27.model_eq; [symmetry; apply row_next|]. eapply model_le; [exact V0|lia].
    + eapply GlueArray27.model_eq; [|eapply model_le; [exact T|lia]].
      unfold boost at 3. rewrite row_next. reflexivity.
Qed.
Theorem block_valid u count :
  safe (S u) (GlueBurst27.sizeOf u count) -> block u count=true ->
  forall j, (u<=j<u+count)%nat -> row_ok j.
Proof.
  intros N. unfold block,GlueBurst27.seedpair.
  destruct (initial _ u) as [A|] eqn:T; [|discriminate].
  destruct (initial _ (S u)) as [B|] eqn:W; [|discriminate].
  eapply check_sound; [lia| | ].
  - exact (GlueBurst27.seed_ok (GlueBurst27.sizeOf u count) u _ ltac:(unfold safe in *;lia) T).
  - eapply GlueArray27.model_eq; [apply row_next|exact (GlueBurst27.seed_ok _ _ _ N W)].
Qed.

Local Transparent width.
Local Open Scope nat_scope.
Fixpoint batch n u :=
  match n with
  | O=>true
  | S k=>if block u 50 then batch k (50+u) else false end.
Theorem verified n u : (Z.of_nat (u+n*50)<10000)%Z ->
  batch n u=true -> forall j, u<=j<u+n*50 -> row_ok j.
Proof.
  induction n as [|n IH] in u|-*; [intros;lia|].
  cbn [batch]. destruct (block u 50) eqn:A; [|discriminate]. intros K B j R.
  destruct (Nat.lt_ge_cases j (u+50)).
  - eapply block_valid; [|exact A|lia].
    assert (part u<=u) by (unfold part;apply Nat.Div0.div_le_upper_bound;lia).
    unfold safe,GlueBurst27.sizeOf,width. lia.
  - exact (IH (50+u) ltac:(lia) B j ltac:(lia)).
Qed.

End GlueZip27.
End SweepProof27.

Module GlueMedium27.
Import Lia GlueTable27 GlueZip27.
(* One computation over all 96 batches. *)
Theorem middle : forall u, u<4800 -> row_ok u.
Proof.
  intros u H. apply (verified 96 0); [vm_compute;reflexivity| |lia].
  Helper.native_check_eq.
Qed.
End GlueMedium27.
