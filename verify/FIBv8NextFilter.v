(* #32. Fee bounds computed from a sliding window. *)
From Coq Require QArith ZArith Lia Lqa List Qabs Uint63 Bool.
From BusyCoq Require Import FIBv8Scan FIBv8Root FIBv8NextScan FIBv8NextTail FIBv8NextEngine FIBv8NextMesh FIBv8Small FIBv8Middle FIBv8Large.

Module BandCapKernel32.
Import QArith ZArith Lia Lqa List.
Import Series27 Transfer27 Cone27 Wave27 HNorm27 HCode27 HPrefix27
  HRoot27 HTail27 HOrd27 HTune27 ListNotations.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation c := constant.
Definition R := mul test U.
Definition rho := geom (151#100).

Lemma nonneg : pos R.
Proof.
  eapply transfer; [|exact (proj1 RootSigns32.cover O)].
  change (test*(one*U) ≡ R)%fps. unfold R. ring.
Qed.

Definition nump := mult testp (minus (enc 1)
  (mult (mult (enc (1#2)) ell) (minus (enc 1)
    (mult ell (minus (enc (3#2)) ap))))).
Definition approx := undop 151 (wslot nump).

Lemma numerator : valid (den0*(fac (151#100)*R))%fps nump.
Proof.
  eapply valid_same with (r:=(testN*up)%fps).
  - rewrite <- dU. unfold R,testN. ring.
  - apply valid_mult; [exact valid_test|evaluate].
Qed.

Lemma exact : exacts size R approx.
Proof.
  eapply (geom_rec _ _ _ (wslot nump)).
  - eapply recur; [apply valid_z|exact (proj1 numerator)|vm_compute;reflexivity|reflexivity].
  - vm_compute. reflexivity.
Qed.

Lemma power_scale n : geom 100 n*rho n==geom 151 n.
Proof.
  induction n as [|n IH]; [reflexivity|].
  unfold rho in *. cbn [geom]. rewrite <- IH. ring.
Qed.

Definition test_at x i :=
  Qle_bool (ds (den x)*geom 151 i) (3*q (get (data x) i)) &&
  (Nat.ltb 24 i || Qle_bool (q (get (data x) i)) (ds (den x)*geom 151 i)).

Lemma checked : forallb (test_at approx) (seq 0 46)=true.
Proof. vm_compute. reflexivity. Qed.

Lemma from_checks x (X:exacts size R x) (M:forallb (test_at x) (seq 0 46)=true) i : (i<=45)%nat ->
  rho i<=3*R i /\ ((i<=24)%nat -> R i<=rho i).
Proof.
  intro J. rewrite forallb_forall in M.
  specialize (M i ltac:(apply in_seq;lia)).
  unfold test_at in M. apply Bool.andb_true_iff in M. destruct M as (K & D).
  apply Qle_bool_iff in K.
  pose proof (X i ltac:(unfold size;lia)) as E.
  assert (U0:0<ds (den x)*geom 100 i) by
    (apply Qmult_lt_0_compat;[apply ds_pos|apply geom_pos]).
  split.
  - rewrite E,<-power_scale in K.
    apply (proj1 (Qmult_le_l _ _ _ U0)). lra.
  - intro I. rewrite (proj2 (Nat.ltb_ge 24 i) I) in D.
    cbn [orb] in D. apply Qle_bool_iff in D. rewrite E,<-power_scale in D.
    apply (proj1 (Qmult_le_l _ _ _ U0)). lra.
Qed.
Lemma bounds i : (i<=45)%nat ->
  rho i<=3*R i /\ ((i<=24)%nat -> R i<=rho i).
Proof. apply (from_checks approx exact checked). Qed.
End BandCapKernel32.

Module BandCap32.
Import QArith Qabs ZArith Lia Lqa List Uint63.
Import Series27 Cone27 Wave27 HRoot27 Rates32 MeshPowerDefs32 BandCapKernel32.
Local Notation q := inject_Z.
Local Open Scope Q_scope.

Definition covers u j b := q b <= normal u (pr u U) j.

(* Omit the nonnegative prefix below f-21. At distance <=45 the
   normalized kernel is >=1/3. A negative contribution occurs only
   within the last 25 terms, where the kernel is <=1. *)
Definition price skip l :=
  match skip with
  | O => let y := (unbias (hd 1099511627776%uint63 l)-10)%Z in Z.min y (3*y)
  | S _ => 0%Z
  end.

Fixpoint scan n skip lo l (a:Z) :=
  match n with
  | O => true
  | S t =>
      let b:=(a+price skip l)%Z in
      (negb (Nat.eqb lo 0) || Z.leb 33000000 b) &&
      scan t (Nat.pred skip) (Nat.pred lo) (tl l) b
  end.
Definition check r :=
  scan (wf r+25) (wf r-21) (Nat.max 2 (wf r-8)) (wp r) 0%Z.
Fixpoint charge i skip l :=
  match i with
  | O => price skip l
  | S j => (price skip l+charge j (Nat.pred skip) (tl l))%Z
  end.
Lemma scan_ok {n skip lo l a} :
  scan n skip lo l a=true ->
  forall j, (lo<=j<n)%nat -> (33000000<=a+charge j skip l)%Z.
Proof.
  induction n in skip,lo,l,a|-*; intros N j J; [lia|].
  cbn [scan] in N. apply Bool.andb_true_iff in N. destruct N as [K M].
  destruct j as [|j].
  - replace lo with O in K by lia. apply Z.leb_le. exact K.
  - specialize (IHn _ _ _ _ M j ltac:(lia)). cbn [charge]. lia.
Qed.

Lemma mass_pos u j : 0<mass u j.
Proof.
  unfold mass. apply Qmult_lt_0_compat.
  - induction u; cbn [geom]; lra.
  - induction j; cbn [geom]; lra.
Qed.
Lemma rho_pos i : 0<rho i.
Proof. unfold rho. induction i; cbn [geom]; lra. Qed.
Lemma mass_split u o i : mass u (o+i) == mass u o*rho i.
Proof.
  unfold mass,rho. induction i.
  - rewrite Nat.add_0_r. cbn [geom]. ring.
  - rewrite Nat.add_succ_r. cbn [geom].
    transitivity ((151#100)*(geom (19#20) u*geom (151#100) (o+i)%nat)); [ring|].
    rewrite IHi. ring.
Qed.

Lemma price_ok {n u r o i skip l} :
  valid n u (decode r) ->
  (o+i<n /\ o+i<=wf r+24 /\ skip=wf r-21-o)%nat ->
  (forall j, nth j (map unbias l) 0%Z=nth (o+j) (fp (decode r)) 0%Z) ->
  q (price skip l)*mass u (o+i) <= 3*4294967296*power u o*R i.
Proof.
  intros V (N & Y & X) A.
  assert (P : (o<wf r)%nat -> 0<=power u o) by (apply (cut_ok _ _ _ V)).
  pose proof (nonneg i).
  destruct skip as [|skip].
  2: { specialize (P ltac:(lia)). change (q (price _ _)) with 0. nra. }
  assert (T : (i<=45)%nat) by lia.
  destruct (bounds i T) as [W D].
  pose proof (fp_ok _ _ _ V o ltac:(lia)) as G.
  apply Qabs_Qle_condition in G.
  specialize (A O). rewrite Nat.add_0_r in A.
  assert (B : unbias (hd 1099511627776%uint63 l)=nth o (fp (decode r)) 0%Z).
  { rewrite <- A. destruct l; reflexivity. }
  cbn [price]. rewrite B.
  set (y:=(nth o (fp (decode r)) 0-10)%Z).
  assert (M:q y*mass u o<=4294967296*power u o).
  { pose proof (mass_pos u o) as T0.
    assert (L:q y<=normal u (power u) o).
    { unfold y,Z.sub. rewrite inject_Z_plus, inject_Z_opp. change (q 10) with 10. lra. }
    unfold normal in L. eapply Qle_trans; [apply Qmult_le_compat_r; [exact L|lra]|].
    assert (E0:4294967296*power u o/mass u o*mass u o==4294967296*power u o) by (field;lra).
    rewrite E0. apply Qle_refl. }
  pose proof (mass_pos u o). pose proof (rho_pos i).
  pose proof (Z.le_min_l y (3*y)) as L0. pose proof (Z.le_min_r y (3*y)) as L1.
  rewrite Zle_Qle in L0,L1. rewrite inject_Z_mult in L1.
  change (q 3) with 3 in L1. rewrite mass_split.
  set (z0:=Z.min y (3*y)) in *.
  assert (L2:q z0*mass u o<=4294967296*power u o) by nra.
  destruct (Qlt_le_dec (power u o) 0) as [C0|C0].
  - assert (I:(i<=24)%nat).
    { destruct (lt_dec o (wf r)); [specialize (P ltac:(lia));lra|lia]. }
    specialize (D I).
    assert (L3:q z0*mass u o<=3*4294967296*power u o) by nra. nra.
  - nra.
Qed.

Lemma charge_ok {n u r} i : valid n u (decode r) ->
  forall o skip l (p:ser),
    (o+i<n /\ o+i<=wf r+24 /\ skip=wf r-21-o)%nat ->
    (forall j, nth j (map unbias l) 0%Z=nth (o+j) (fp (decode r)) 0%Z) ->
    (forall j, p j=power u (o+j)%nat) ->
    q (charge i skip l)*mass u (o+i) <= 3*4294967296*mul p R i.
Proof.
  intros V. induction i as [|i IH]; intros o skip l p N A B;
    pose proof (price_ok V N A) as K;
    specialize (B O) as X; rewrite Nat.add_0_r in X.
  - cbn [charge mul]. rewrite X. lra.
  - specialize (IH (S o) (Nat.pred skip) (tl l) (tail p) ltac:(lia)).
    assert (C:forall j, nth j (map unbias (tl l)) 0%Z=nth (S o+j) (fp (decode r)) 0%Z).
    { intro j. specialize (A (S j)). rewrite Nat.add_succ_r in A. destruct l; [destruct j|]; exact A. }
    assert (D:forall j, tail p j=power u (S o+j)%nat).
    { intro j. unfold tail. rewrite B,Nat.add_succ_r. reflexivity. }
    specialize (IH C D). replace (S o+i)%nat with (o+S i)%nat in IH by lia.
    cbn [charge mul]. rewrite inject_Z_plus, X. lra.
Qed.

Theorem cap {n u r} : valid n u (decode r) -> check r=true ->
  forall j, (2<=j /\ wf r<=j+8 /\ j<=wf r+24 /\ j<n)%nat ->
    covers u j 11000000.
Proof.
  intros V K j (A & B & C & D).
  unfold check in K. pose proof (scan_ok K j ltac:(lia)) as T.
  rewrite Z.add_0_l in T. rewrite Zle_Qle in T.
  pose proof (charge_ok j V O (wf r-21)%nat (wp r) (power u)
    ltac:(lia) ltac:(intros;reflexivity) ltac:(intros;reflexivity)) as Y.
  rewrite Nat.add_0_l in Y.
  assert (E:pr u U ≡ mul (power u) R) by (unfold pr,R;ring).
  change (q 33000000) with 33000000 in T.
  unfold covers,normal. rewrite (E j). change (q 11000000) with 11000000.
  pose proof (mass_pos u j). apply Qle_shift_div_l;[assumption|nra].
Qed.
End BandCap32.

Module BandSourceCore32.
Import QArith ZArith Lia List.
Import Series27 Cone27 MeshPowerDefs32 BandGraphDefs32 BandRows32.
Local Open Scope nat_scope.
Local Notation p := MeshMasks32.qx.
Local Notation U := HRoot27.U.

Definition stamp r :=
  (Nat.eqb (length (wp r)) 1001 && Nat.eqb (length (wq r)) 1001 &&
    match MeshPowerWindow32.back (wp r) with None=>false | Some _=>true end)%bool.
Lemma stamp_ok {u r} :
  valid 1001 u (decode r) -> stamp r=true -> MeshPower32.certified 1001 u r.
Proof.
  intros V S0. unfold stamp in S0.
  rewrite !Bool.andb_true_iff,!Nat.eqb_eq in S0.
  destruct S0 as [L S0]. constructor; [exact V|exact L|].
  destruct (MeshPowerWindow32.back _) as [x|] eqn:E; [now exists x|discriminate].
Qed.

Definition output u r (src:nat->BandBook32.input) :=
  (u=0 -> wf r=0) /\
  wf r+25<=1000 /\
  (forall i, i<wf r -> (0<=power u i)%Q) /\
  (forall U0 j, Nat.max 2 (wf r-8)<=j<=wf r+24 ->
      (11000000<=BandMoney32.ratio u j (Rates32.pr u U0 j))%Q ->
      BandQuote32.data U0 u j (src j)) /\
  TailReady32.mask u (wf r) /\
  (u<10 -> TailReady32.small u) /\
  (10<=u -> TailReady32.regular u (wf r)).

Lemma assemble {g u r src} :
  good g p -> Pass U -> u<5000 ->
  MeshPower32.certified 1001 u r ->
  BandCap32.check r=true -> output u r src ->
  TailReady32.far u -> BandWalk32.source_ok g p U u (wf r) src.
Proof.
  intros G P K C0 A [Z [B [F [D [M [S0 N]]]]]] R.
  assert (T:TailReady32.inputs u (wf r)).
  { constructor; try assumption; [lia|].
    exact (MeshPower32.certified_tail 1000 _ _ _ C0 ltac:(lia)). }
  constructor; [exact Z|exact F| | |].
  - intros j L. unfold bot,top in L. apply D; [exact L|].
    pose proof (MeshPower32.valid_row _ _ _ C0) as V.
    exact (BandCap32.cap V A j ltac:(lia)).
  - intros j L. exact (proj1 (TailReady32.fulfill G P T j L)).
  - intros j L. exact (proj2 (TailReady32.fulfill G P T j L)).
Qed.
End BandSourceCore32.

Module BandSourcePack32.
Import QArith ZArith Lia List.
Import Series27 Cone27 MeshPowerDefs32 BandGraphDefs32 BandRows32.
Import BandSourceCore32.
Local Open Scope nat_scope.
Local Notation p := MeshMasks32.qx.
Local Notation U := HRoot27.U.

Definition driver := nat->wordrow->wordrow->wordrow->option (nat->BandBook32.input).
Definition emitted (emit:driver) :=
  forall u r a b src, u<5000 ->
    valid 1001 u (decode r) ->
    valid 1001 (S u) (decode a) ->
    valid 1001 (S (S u)) (decode b) ->
    emit u r a b=Some src -> output u r src.

Definition extends (check:wordrow->bool) :=
  forall u r, u<=5000 -> valid 1001 u (decode r) -> check r=true ->
    TailReady32.normalized u -> TailReady32.far u.

Definition pack (emit:driver) (check:wordrow->bool) : driver :=
  fun u r a b =>
    if (stamp r && BandCap32.check r && check r)%bool
    then emit u r a b
    else None.

Definition certified (source:driver) := forall g u r a b src,
  good g p -> Pass U -> u<5000 ->
  valid 1001 u (decode r) ->
  valid 1001 (S u) (decode a) ->
  valid 1001 (S (S u)) (decode b) ->
  source u r a b=Some src -> BandWalk32.source_ok g p U u (wf r) src.

Theorem pack_ok emit check :
  emitted emit -> extends check -> certified (pack emit check).
Proof.
  intros M E g u r a b src G P K R V W H0.
  unfold pack in H0.
  destruct (stamp r && BandCap32.check r && check r)%bool eqn:T; [|discriminate].
  rewrite !Bool.andb_true_iff in T. destruct T as [[I C0] F].
  pose proof (stamp_ok R I) as S0.
  apply (assemble G P K S0 C0 (M _ _ _ _ _ K R V W H0)).
  apply (E u r ltac:(lia) R F).
  exact (MeshPower32.certified_tail 1000 _ _ _ S0 ltac:(lia)).
Qed.
End BandSourcePack32.

Module BandFilter32.
(* Biased-word linear filters. Intermediate sums may wrap, but the
   final unsigned numerator and the quotient are in range. *)
Import QArith ZArith Qabs Lia Lqa List Uint63.
Import MeshPowerDefs32.
Local Open Scope Z_scope.
Local Notation val := Uint63.to_Z.
Local Notation z := unbias.
Definition B := 1099511627776%uint63.
Definition small x := (-8589934592<=z x<=8589934592)%Z.
Definition wide x := (-274877906944<=z x<=274877906944)%Z.
Definition word x := inject_Z (z x).
Local Open Scope uint63_scope.
Definition check x := ((1090921693184 <=? x) && (x <=? 1108101562368))%bool.
Definition checkJ x := ((824633720832 <=? x) && (x <=? 1374389534720))%bool.
Definition P x := x-B.
Definition proj den t := (den*B+t)/den.
Definition g x y := proj 151 (151*P x-100*P y).
Definition h x b := proj 151 (151*P x-95*P b).
Definition wj x y b l c j := proj 22801 (273612*P x-22650*P y-43035*P b-15000*P l-28500*P c+15100*P j).
Definition mj x a y b c j := proj 228010 (1710075*P x+1299657*P a+226500*P y-502075*P b-807500*P c+151000*P j).
Definition er0 x y b l c := proj 22801 (22801*P x+30200*P y-28690*P b-30000*P l+19000*P c).
Definition er1 x a y l c := proj 228010 (0-1368060*P x+433219*P a+755000*P y-300000*P l+190000*P c).
Local Close Scope uint63_scope.
Lemma check_ok x : check x=true -> small x.
Proof.
  unfold check,small,z. rewrite Bool.andb_true_iff.
  intros [L U]. apply Uint63.leb_spec in L,U.
  change (1090921693184<=val x) in L.
  change (val x<=1108101562368) in U. lia.
Qed.
Lemma checkJ_ok x : checkJ x=true -> wide x.
Proof.
  unfold checkJ,wide,z. rewrite Bool.andb_true_iff.
  intros [L U]. apply Uint63.leb_spec in L,U.
  change (824633720832<=val x) in L.
  change (val x<=1374389534720) in U. lia.
Qed.
Lemma proj_ok d t N : 0<val d ->
  val (d*B+t)%uint63 = val d*1099511627776+N ->
  val d*z (proj d t)<=N<=val d*(z (proj d t)+1).
Proof.
  unfold z,proj. intros D E. rewrite Uint63.div_spec,E.
  pose proof (Z.div_mod (val d*1099511627776+N) (val d) ltac:(lia)).
  pose proof (Z.mod_pos_bound (val d*1099511627776+N) (val d) D). nia.
Qed.
Definition joint x m := val x=m mod wB.
Lemma add_joint x y m n : joint x m -> joint y n -> joint (x+y)%uint63 (m+n).
Proof. unfold joint. intros E F. rewrite add_spec,E,F. symmetry. apply Zplus_mod. Qed.
Lemma sub_joint x y m n : joint x m -> joint y n -> joint (x-y)%uint63 (m-n).
Proof. unfold joint. intros E F. rewrite sub_spec,E,F. symmetry. apply Zminus_mod. Qed.
Lemma mul_joint x y m n : joint x m -> joint y n -> joint (x*y)%uint63 (m*n).
Proof. unfold joint. intros E F. rewrite mul_spec,E,F. symmetry. apply Zmult_mod. Qed.
Lemma var_joint x : joint x (val x).
Proof. unfold joint. symmetry. apply Z.mod_small,to_Z_bounded. Qed.
Lemma joint_eq {x y n} : joint x n -> 0<=y<wB -> n=y -> val x=y.
Proof. unfold joint. intros E R ->. rewrite E. apply Z.mod_small. exact R. Qed.
Lemma P_joint x : joint (P x) (z x).
Proof. apply (sub_joint x B _ 1099511627776);apply var_joint. Qed.
Lemma division d t m : joint t m -> 0<val d ->
  0<=val d*1099511627776+m<wB ->
  val d*z (proj d t)<=m<=val d*(z (proj d t)+1).
Proof.
  intros T D L. apply proj_ok; [exact D|].
  apply (joint_eq (add_joint _ _ _ _ (mul_joint _ _ _ _ (var_joint d) (var_joint B)) T));
    [exact L|reflexivity].
Qed.
End BandFilter32.

Module BandFilterDefs32.
(* Small interface used by the finite mask test. *)
Import QArith Qabs ZArith Uint63.
Import Series27 Cone27 Transfer27 Rates32 MeshPowerDefs32.
Local Open Scope Q_scope.
Definition input u i x :=
  Qabs (inject_Z (unbias x)-normal u (mul test (power u)) i)<=10.
Definition fits x := (Uint63.to_Z x<=2199023255552)%Z.
Definition approx x u i p e := BandAux32.approx u i (unbias x) p e.
Record data u i x v m j e0 e1 : Prop := {
  px : input u i x;
  pv : input (S u) i v;
  gm : approx m u i (diff a) 32;
  jm : approx j u i BandAux32.M 600;
  e0_ok : approx e0 u i (ER 0) 128;
  e1_ok : approx e1 u i (ER 1) 180;
  guards : fits x /\ fits v /\ fits m /\ fits j /\ fits e0 /\ fits e1
}.
Definition past u i y er :=
  input u i y /\ approx er u i (ER 0) 128 /\ fits y /\ fits er.
End BandFilterDefs32.

Module BandFilterCore32.
(* A sample of the finite polynomial and rational filters. *)
Import QArith Qabs ZArith List Uint63.
Import Series27 Cone27 Transfer27 Rates32 MeshPowerDefs32 BandFilter32 BandFilterDefs32.
Local Open Scope Q_scope.
Record sample := Sample {
  xp:int; vp:int; zp:int;
  gw:int; gm:int; aw:int; am:int;
  jw:int; jm:int; e0:int; e1:int
}.
Definition init := Sample B B B B B B B B B B B.
Definition feed x v z p l c :=
  Sample x v z (g x (xp p)) (h x (vp p))
    (g v (vp p)) (h v (zp p))
    (wj x (xp p) (vp p) l c (jw p))
    (mj x v (xp p) (vp p) c (jm p))
    (er0 x (xp p) (vp p) l c)
    (er1 x v (xp p) l c).
Definition guard p :=
  (check (xp p) && check (vp p) && check (zp p) &&
   checkJ (jw p) && checkJ (jm p))%bool.
Definition cell p := BandAux32.Cell
  (unbias (gw p)) (unbias (gm p)) (unbias (jw p)) (unbias (jm p))
  (unbias (e0 p)) (unbias (e1 p)).
Record ready u i p : Prop := {
  sx : small (xp p); sv : small (vp p); sz : small (zp p);
  pjw : wide (jw p); pjm : wide (jm p);
  dx : input u i (xp p); dv : input (S u) i (vp p);
  dz : input (S (S u)) i (zp p);
  qcell : BandAux32.sound u i (cell p);
  daw : approx (aw p) (S u) i (diff one) 32;
  dam : approx (am p) (S u) i (diff a) 32
}.
End BandFilterCore32.

Module BandFeeDefs32.
(* Fixed-point rows and nonempty-delete charges.  Row i has scale
   unit u (S i); an old accumulator is still at scale unit u i. *)
Import QArith ZArith Bool.
Import Low27 Series32 Rates32 Ledger32 BandLateDefs32.
Local Open Scope Z_scope.
Record row := Row { g:Z; t:Z; b:Z; d:Z }.
Definition endtest r := (g r<=?0) && (g r+8*t r<=?0).
Definition steptest r := (g r<=?0) && (t r<=?0).
Definition back c := (100*c+150)/151.
Definition more p (old:option Z) h k :=
  match old with
  | None => k*g p+d p
  | Some c => Z.max (k*g p+d p) (h*g p+back c)
  end.
Definition next p old := more p old 18 18.
Definition base p r old h k := b r + back (more p old h k).
Definition fee p r old :=
  BandDue32.cost (g r) (base p r old 1570 1548) (base p r old 1000 986).

Local Open Scope Q_scope.
Local Notation q := inject_Z.
Definition good u w i r :=
  let R := BandDue32.unit u (S i) in
  G u w (S i)<=R*q (g r) /\ T u w (S i)<=R*q (t r) /\
  3*T u w (S i)-JG u w (S i)<=R*q (b r) /\
  (forall E, Delete (axis w) E ->
    -pr u E i<=R*q (d r) /\ -pr u E i-2*T u w (S i)<=R*q (d r)).
Definition prior u w i (old:option Z) :=
  reach u w i (option_map (fun c=>BandDue32.unit u i*q c) old).
End BandFeeDefs32.

Module BandPoly32.
Import QArith.
Import Series27 Transfer27 Series32 BandAux32 MeshSourceAlgebra32.
Local Open Scope Q_scope.
Local Open Scope fps_scope.
Local Notation c := constant.

Lemma la_h : L*a*H ≡ L*a-c 2*a+c (3#2).
Proof.
  transitivity (L*a-c 2*(a-c (3#4))).
  - rewrite Arec at 3. ring.
  - ring.
Qed.

Lemma a_c : a*C ≡ c (3#2)-a.
Proof.
  assert (K:C≡one-L+L*H) by (rewrite delay_mul; reflexivity).
  transitivity (a-L*a+L*a*H).
  - rewrite K. ring.
  - rewrite la_h. ring.
Qed.

Lemma wj : W ≡ L*W + c 12 - L*(c (3#2)+c 3*a) - L*(L*(c (3#2)+c 3*a)).
Proof.
  transitivity (L*W+(one-L)*(one-L)*J).
  - unfold W,diff. ring.
  - rewrite J_eq. ring.
Qed.

Lemma m_w : M ≡ W+c 6*a-c (9#2)+L*(c (11#2)*a-c (3#2)).
Proof.
  assert (K:(one-a)*J ≡ a*I).
  { transitivity (J-a*J); [ring|]. rewrite Jrec at 1. ring. }
  transitivity (W+L*((one-a)*J+EM)).
  - unfold M,W,diff. ring.
  - rewrite K. unfold I,EM. rewrite <-const_mul.
    transitivity (W+c (15#2)*L*a-c 3*(L*a*H)-L*(a*C)); [ring|].
    rewrite la_h,a_c. ring.
Qed.

Lemma mj : M ≡ L*M + c (15#2) + c 6*a + L*(c (3#2)-c (7#2)*a)
                        - L*(L*(c (17#2)*a)).
Proof. rewrite !m_w. rewrite wj at 1. ring. Qed.

Lemma er0 : ER 0 ≡ one+L*(c 2-c 2*a) - L*(L*(c 3-c 2*a)).
Proof. unfold ER,tau,V. liftq. rewrite linear. ring. Qed.

Lemma er1 : ER 1 ≡ c 2*a-c 6+L*c 5-L*(L*(c 3-c 2*a)).
Proof.
  transitivity (-c (9#2)+c 3*L*a-L*a*H+c 2*L*(a*C)+c 2*L*(one-H)).
  - unfold ER,tau,V. liftq. ring.
  - rewrite la_h,a_c,linear. ring.
Qed.

Lemma ew0 : EW 0 ≡ a-c (1#2)+L*(c 3-c 2*a).
Proof.
  transitivity (one+c 2*H-a*C).
  - unfold EW,tau. liftq. ring.
  - rewrite a_c,linear. ring.
Qed.

Lemma ew1 : L*EW 1 ≡ c 2*a-c (3#2)+L*(c 3*a-c 3)+L*(L*(c 3-c 2*a)).
Proof.
  transitivity (L*(-c (9#2)+c 2*H+c 5*a+a*C)-L*a*H).
  - unfold EW,tau. liftq. ring.
  - rewrite la_h,a_c,linear. ring.
Qed.

End BandPoly32.

Module BandScale32.
(* Normalised coefficient recurrences, before fixed-point rounding. *)
Import QArith Lqa.
Import Series27 Transfer27 Cone27 Wave27 Series32 Rates32 MeshPowerDefs32 BandAux32.
Local Open Scope Q_scope.
Local Notation s := (100#151).
Local Notation d := (19#20).
Definition X u : ser := normal u (mul test (power u)).
Definition N u p : ser := normal u (pr u p).

Lemma n_eq u p q (E:p≡q) i : N u p i == N u q i.
Proof. unfold N, normal. now rewrite (pr_eq _ _ _ E i). Qed.

Lemma n_plus u p q i : N u (add p q) i == N u p i + N u q i.
Proof. unfold N, normal, Qdiv. rewrite pr_add. ring. Qed.

Lemma n_minus u p q i : N u (sub p q) i == N u p i - N u q i.
Proof.
  assert (E:pr u (sub p q) ≡ sub (pr u p) (pr u q)) by (unfold pr; ring).
  unfold N, normal, Qdiv. rewrite (E i). unfold sub,add,opp. ring.
Qed.

Lemma n_scale u k p i : N u (mul (constant k) p) i == k*N u p i.
Proof.
  assert (E:pr u (mul (constant k) p) ≡ mul (constant k) (pr u p))
    by (unfold pr; ring).
  unfold N, normal, Qdiv. rewrite (E i),(const_mul _ _ i). unfold scale. ring.
Qed.

Lemma n_c u k i : N u (constant k) i == k*X u i.
Proof.
  assert (E:pr u (constant k) ≡ mul (constant k) (mul test (power u)))
    by (unfold pr; ring).
  unfold N, X, normal, Qdiv. rewrite (E i),(const_mul _ _ i). unfold scale. ring.
Qed.

Lemma positive u i : 0 < mass u i.
Proof. unfold mass. apply Qmult_lt_0_compat; apply D27.geom_strict; lra. Qed.

Lemma n_delay u p i : N u (mul L p) i == s*delay (N u p) i.
Proof.
  destruct i as [|i].
  - assert (E:pr u (mul L p) ≡ mul L (pr u p)) by (unfold pr; ring).
    unfold N, normal, Qdiv. rewrite (E O),(delay_mul _ O). cbn [delay]. ring.
  - pose proof (positive u i). cbn [delay]. unfold N, normal, mass in *.
    rewrite pr_l. cbn [geom]. field; try split; nra.
Qed.

Lemma n_a u i : N u a i == d*X (S u) i.
Proof.
  assert (E:pr u a ≡ mul test (power (S u))) by (unfold pr; cbn [power]; ring).
  pose proof (positive u i). unfold N, X, normal, mass in *.
  rewrite (E i). cbn [geom]. field; try split; nra.
Qed.

Local Ltac reduce_scale i :=
  destruct i as [|[|i]];
  repeat first [rewrite n_minus | rewrite n_plus | rewrite n_delay |
                rewrite n_scale | rewrite n_c | rewrite n_a | progress cbn [delay]];
  ring.

Lemma gw u i : N u (diff one) i == X u i-s*delay (X u) i.
Proof.
  transitivity (N u (one-L*one)%fps i); [apply n_eq; unfold diff; ring|].
  unfold one. reduce_scale i.
Qed.

Lemma gm u i : N u (diff a) i == X u i-s*d*delay (X (S u)) i.
Proof.
  transitivity (N u (one-L*a)%fps i); [apply n_eq; unfold diff; ring|].
  unfold one. reduce_scale i.
Qed.

Lemma wj u i : N u W i == s*delay (N u W) i + 12*X u i
  - s*((3#2)*delay (X u) i+3*d*delay (X (S u)) i)
  - s*s*((3#2)*delay (delay (X u)) i+3*d*delay (delay (X (S u))) i).
Proof. rewrite (n_eq _ _ _ BandPoly32.wj). reduce_scale i. Qed.

Lemma mj u i : N u M i == s*delay (N u M) i + (15#2)*X u i + 6*d*X (S u) i
  + s*((3#2)*delay (X u) i-(7#2)*d*delay (X (S u)) i)
  - s*s*((17#2)*d*delay (delay (X (S u))) i).
Proof. rewrite (n_eq _ _ _ BandPoly32.mj). reduce_scale i. Qed.

Lemma er0 u i : N u (ER 0) i == X u i
  + s*(2*delay (X u) i-2*d*delay (X (S u)) i)
  - s*s*(3*delay (delay (X u)) i-2*d*delay (delay (X (S u))) i).
Proof. rewrite (n_eq _ _ _ BandPoly32.er0). unfold one. reduce_scale i. Qed.

Lemma er1 u i : N u (ER 1) i == 2*d*X (S u) i-6*X u i + s*(5*delay (X u) i)
  - s*s*(3*delay (delay (X u)) i-2*d*delay (delay (X (S u))) i).
Proof. rewrite (n_eq _ _ _ BandPoly32.er1). reduce_scale i. Qed.

Lemma ew0 u i : N u (EW 0) i == d*X (S u) i-(1#2)*X u i
  + s*(3*delay (X u) i-2*d*delay (X (S u)) i).
Proof. rewrite (n_eq _ _ _ BandPoly32.ew0). reduce_scale i. Qed.

Lemma ew1 u i : N u (mul L (EW 1)) i == 2*d*X (S u) i-(3#2)*X u i
  + s*(3*d*delay (X (S u)) i-3*delay (X u) i)
  + s*s*(3*delay (delay (X u)) i-2*d*delay (delay (X (S u))) i).
Proof. rewrite (n_eq _ _ _ BandPoly32.ew1). reduce_scale i. Qed.

End BandScale32.

Module BandFilterBill32.
(* One late row. Inputs p and r correspond to i and i+1 respectively.
   All quantities below use the common unit for i+1. *)
Import QArith ZArith Qabs Lia Lqa List Uint63.
Import Wave27 Series27 Transfer27 Low27 Cone27 Series32 Rates32 Ledger32
  MeshPowerDefs32 BandLateDefs32 BandScale32 BandFilter32
  BandFilterDefs32 BandFilterCore32.
Local Open Scope Z_scope.
Local Notation z := unbias.
Local Notation q := inject_Z.
Local Notation R := BandDue32.unit.
Definition GZ (w:bool) p := z (if w then gw p else gm p).
Definition AZ (w:bool) p := z (if w then aw p else am p).
Definition T0 w p := (150*GZ w p-95*AZ w p)/151.
Definition ME p := 475*z (vp p)/302.
Definition WE p r :=
  let common:=1900*z (aw p)-3000*z (gw p) in
  let short:=2500*z (xp p)-950*z (vp p) in
  let long:=2869*z (vp r)-2265*z (xp r)+950*z (vp p) in
  let extra:=Z.min 0 (Z.min (z (e0 p)) (z (e1 p))) in
  (common+Z.min short long+1000*extra)/1510-320.
Definition charge w p r :=
  let t:=T0 w p in
  let j:=if w then z (jw r)-600 else z (jm r)-600-(ME p+20) in
  let e:=if w then WE p r else ME p-20 in
  BandFeeDefs32.Row (GZ w r+32) (t+56)
      (3*(t+56)-j) (-e+Z.max 0 (-2*(t-56))).
Local Open Scope Q_scope.
Local Notation s := (100#151).
Local Notation d := (19#20).
Lemma uq u i p : pr u p i == R u i * N u p i.
Proof.
  pose proof (positive u i). unfold R,N,normal,mass in *. field; try split; nra.
Qed.
Lemma uq_pos u i : 0<R u i.
Proof. unfold R,Qdiv. apply Qmult_lt_0_compat; [apply positive|vm_compute; reflexivity]. Qed.

Lemma p_div n m : (0<m)%Z ->
  q m*q (n/m)<=q n<=q m*(q (n/m)+1).
Proof.
  intro P0. assert (B0:(m*(n/m)<=n<=m*(n/m+1))%Z).
  { pose proof (Z.div_mod n m ltac:(lia)).
    pose proof (Z.mod_pos_bound n m P0). nia. }
  destruct B0 as [X0 Y]. rewrite Zle_Qle in X0,Y.
  rewrite inject_Z_mult in X0. rewrite inject_Z_mult,inject_Z_plus in Y.
  split; assumption.
Qed.
Lemma GG u i w p : ready u i p ->
  Qabs (q (GZ w p)-N u (diff (axis w)) i)<=32.
Proof.
  intro H0. destruct w; [exact (BandAux32.gw_ok _ _ _ (qcell _ _ _ H0))
    |exact (BandAux32.gm_ok _ _ _ (qcell _ _ _ H0))].
Qed.
Lemma AA u i w p : ready u i p ->
  Qabs (q (AZ w p)-N (S u) (diff (axis w)) i)<=32.
Proof. intro H0. destruct w; [exact (daw _ _ _ H0)|exact (dam _ _ _ H0)]. Qed.
Lemma N_mul_a u p i :
  N u (mul p a) i == d*N (S u) p i.
Proof.
  assert (E:pr u (mul p a) ≡ pr (S u) p) by (unfold pr; cbn [power]; ring).
  pose proof (positive u i). unfold N,normal,mass in *.
  rewrite (E i). cbn [geom]. field; try split; nra.
Qed.
Lemma T_eq u i w : N u (diff (axis w)*H)%fps (S i) ==
  s*((3#2)*N u (diff (axis w)) i-d*N (S u) (diff (axis w)) i).
Proof.
  set (A:=diff (axis w)).
  assert (E:(A*H ≡ L*(constant (3#2)*A-A*a))%fps).
  { assert (F:(H ≡ L*(constant (3#2)-a))%fps) by (rewrite delay_mul; reflexivity).
    rewrite F. ring. }
  rewrite (n_eq _ _ _ E),n_delay. cbn [delay]. rewrite n_minus,n_scale,N_mul_a.
  reflexivity.
Qed.
Ltac inj E := unfold Z.sub in E;
  repeat first [rewrite inject_Z_mult in E | rewrite inject_Z_plus in E | rewrite inject_Z_opp in E].
Ltac inz := unfold Z.sub;
  repeat first [rewrite inject_Z_mult | rewrite inject_Z_plus | rewrite inject_Z_opp].
Lemma TT u i w p : ready u i p ->
  Qabs (q (T0 w p)-N u (diff (axis w)*H)%fps (S i))<=56.
Proof.
  intro H0. pose proof (GG u i w p H0) as G0. pose proof (AA u i w p H0) as A0.
  apply Qabs_Qle_condition in G0,A0. apply Qabs_Qle_condition. rewrite T_eq.
  pose proof (p_div (150*GZ w p-95*AZ w p) 151 ltac:(lia)) as D0.
  fold (T0 w p) in D0. inj D0.
  change (q 151) with 151 in D0. change (q 150) with 150 in D0.
  change (q 95) with 95 in D0. lra.
Qed.
Lemma VX {u i p} : ready u i p -> Qabs (q (z (vp p))-X (S u) i)<=10.
Proof. intro H0; exact (dv _ _ _ H0). Qed.
Lemma XX {u i p} : ready u i p -> Qabs (q (z (xp p))-X u i)<=10.
Proof. intro H0; exact (dx _ _ _ H0). Qed.
Lemma MM {u i p} : ready u i p ->
  Qabs (q (ME p)-N u (mul L EM) (S i))<=20.
Proof.
  intro H0. pose proof (VX H0) as V0.
  apply Qabs_Qle_condition in V0. apply Qabs_Qle_condition.
  unfold EM. rewrite n_delay. cbn [delay]. rewrite n_scale,n_a.
  pose proof (p_div (475*z (vp p)) 302 ltac:(lia)) as D0.
  fold (ME p) in D0. inj D0.
  change (q 302) with 302 in D0. change (q 475) with 475 in D0. lra.
Qed.
Definition extra p := Z.min 0 (Z.min (z (e0 p)) (z (e1 p))).
Lemma prepay u i p E : ready u i p -> Prepay E ->
  q (extra p)-180<=N u E i.
Proof.
  intros H0 P0.
  assert (Extra:q (extra p)<=0 /\ q (extra p)<=q (z (e0 p)) /\ q (extra p)<=q (z (e1 p))).
  { unfold extra. split; [change 0 with (q 0);rewrite <-Zle_Qle; lia|].
    split; rewrite <-Zle_Qle; lia. }
  destruct (qcell _ _ _ H0) as [_ _ _ _ K0 K1].
  change (Qabs (q (z (e0 p))-N u (ER 0) i)<=128) in K0.
  change (Qabs (q (z (e1 p))-N u (ER 1) i)<=180) in K1.
  apply Qabs_Qle_condition in K0,K1.
  destruct P0; [change zero with (constant 0);rewrite n_c| |]; lra.
Qed.
Local Open Scope Z_scope.
Lemma WE_low p r (k:Z) :
  (k=2500*z (xp p)-950*z (vp p) \/
   k=2869*z (vp r)-2265*z (xp r)+950*z (vp p)) ->
  1510*(WE p r+320)<=1900*z (aw p)-3000*z (gw p)+k+1000*extra p.
Proof.
  unfold WE. fold (extra p).
  set (A:=1900*z (aw p)-3000*z (gw p)).
  set (B0:=2500*z (xp p)-950*z (vp p)).
  set (C0:=2869*z (vp r)-2265*z (xp r)+950*z (vp p)).
  set (D0:=A+Z.min B0 C0+1000*extra p).
  pose proof (Z.div_mod D0 1510 ltac:(lia)).
  pose proof (Z.mod_pos_bound D0 1510 ltac:(lia)).
  unfold D0 in *. lia.
Qed.
Local Close Scope Z_scope.
Lemma WE_short u i p r :
  ready u i p ->
  q (WE p r) <= N u (mul L (EW 0)) (S i)+s*(q (extra p)-180).
Proof.
  intro HP. pose proof (WE_low p r _ (or_introl eq_refl)) as L0.
  rewrite Zle_Qle in L0. inj L0.
  repeat match goal with
  | K: context[q (Z.pos ?k)] |- _ => change (q (Z.pos k)) with (Qmake (Z.pos k) 1) in K
  end.
  pose proof (VX HP) as V0. pose proof (XX HP) as X0.
  pose proof (AA _ _ true _ HP) as A0. pose proof (GG _ _ true _ HP) as G0.
  apply Qabs_Qle_condition in V0,X0,A0,G0.
  change (AZ true p) with (z (aw p)) in A0.
  change (GZ true p) with (z (gw p)) in G0. cbn [axis] in G0,A0. rewrite BandScale32.gw in G0,A0.
  rewrite n_delay. cbn [delay]. rewrite BandScale32.ew0.
  lra.
Qed.
Lemma WE_long u i p r :
  ready u i p -> ready u (S i) r ->
  q (WE p r) <= N u (mul L (EW 1)) (S i)+s*(q (extra p)-180).
Proof.
  intros HP HR. pose proof (WE_low p r _ (or_intror eq_refl)) as L0.
  rewrite Zle_Qle in L0. inj L0.
  repeat match goal with
  | K: context[q (Z.pos ?k)] |- _ => change (q (Z.pos k)) with (Qmake (Z.pos k) 1) in K
  end.
  pose proof (VX HP) as V0. pose proof (VX HR) as V1.
  pose proof (XX HR) as X1.
  pose proof (AA _ _ true _ HP) as A0. pose proof (GG _ _ true _ HP) as G0.
  apply Qabs_Qle_condition in V0,V1,X1,A0,G0.
  change (AZ true p) with (z (aw p)) in A0.
  change (GZ true p) with (z (gw p)) in G0. cbn [axis] in G0,A0. rewrite BandScale32.gw in G0,A0.
  rewrite BandScale32.ew1. cbn [delay]. lra.
Qed.
Lemma WW u i p r E :
  ready u i p -> ready u (S i) r -> Wait E ->
  q (WE p r)<=N u (mul L E) (S i).
Proof.
  intros HP HR W0. destruct W0 as [e W0|e W0].
  - pose proof (WE_short u i p r HP) as Y. pose proof (prepay u i p e HP W0).
    rewrite n_delay in Y|-*. cbn [delay] in *. rewrite n_plus. lra.
  - pose proof (WE_long u i p r HP HR) as Y. pose proof (prepay u i p e HP W0).
    rewrite n_delay in Y|-*. cbn [delay] in *. rewrite n_plus. lra.
Qed.
End BandFilterBill32.

Module BandFilterGood32.
(* One late row. Inputs p and r correspond to i and i+1 respectively.
   All quantities below use the common unit for i+1. *)
Import QArith ZArith Qabs Lia Lqa List Uint63.
Import Wave27 Series27 Transfer27 Low27 Cone27 Series32 Rates32 Ledger32
  MeshPowerDefs32 BandLateDefs32 BandScale32 BandFilter32
  BandFilterDefs32 BandFilterCore32.
Import BandFilterBill32.
Local Open Scope Q_scope.
Local Notation z := unbias.
Local Notation q := inject_Z.
Local Notation R := BandDue32.unit.
Definition JL (w:bool) p r :=
  if w then (z (jw r)-600)%Z else (z (jm r)-600-(ME p+20))%Z.
Definition EL (w:bool) p r := if w then WE p r else (ME p-20)%Z.
Lemma JJ u i w p r : ready u i p -> ready u (S i) r ->
  q (JL w p r)<=N u (diff (axis w)*J)%fps (S i).
Proof.
  intros HP HR. destruct (qcell _ _ _ HR) as [_ _ W0 M0 _ _].
  change (Qabs (q (z (jw r))-N u BandAux32.W (S i))<=600) in W0.
  change (Qabs (q (z (jm r))-N u BandAux32.M (S i))<=600) in M0.
  apply Qabs_Qle_condition in W0,M0.
  unfold BandAux32.W in W0. unfold BandAux32.M in M0. rewrite n_plus in M0.
  pose proof (MM HP) as D0. apply Qabs_Qle_condition in D0.
  destruct w; unfold axis,JL; cbv iota; inz;
    change (q 600) with 600; try change (q 20) with 20; lra.
Qed.
Lemma EE {u i w p r E} : ready u i p -> ready u (S i) r -> Delete (axis w) E ->
  q (EL w p r)<=N u (mul L E) (S i).
Proof.
  intros HP HR D0. assert (D:one<>a).
  { intro P. apply (f_equal (fun p=>p O)) in P. vm_compute in P. discriminate. }
  destruct w; unfold axis,EL in *; cbv iota in *; inversion D0; subst; try congruence.
  - apply WW; assumption.
  - pose proof (MM HP) as E0. apply Qabs_Qle_condition in E0.
    inz. change (q 20) with 20. lra.
Qed.
Lemma positive_cost {v e t y} : q e<=v -> Qabs (q t-y)<=56 ->
  -v<=q (-e+Z.max 0 (-2*(t-56))) /\ -v-2*y<=q (-e+Z.max 0 (-2*(t-56))).
Proof.
  intros E T0. apply Qabs_Qle_condition in T0.
  assert (P0:(0<=Z.max 0 (-2*(t-56)))%Z) by lia.
  assert (Q0:(-2*(t-56)<=Z.max 0 (-2*(t-56)))%Z) by lia.
  set (m:=(Z.max 0 (-2*(t-56)))%Z) in *.
  rewrite Zle_Qle in P0,Q0. inj Q0.
  change (q 0) with 0 in P0. change (q (-2)) with (-2) in Q0.
  change (q 56) with 56 in Q0. rewrite inject_Z_plus,inject_Z_opp. lra.
Qed.
Lemma slope u i w r : ready u i r -> G u w i<=R u i*q (GZ w r+32).
Proof.
  intro K. pose proof (GG _ _ w _ K) as A0. apply Qabs_Qle_condition in A0.
  unfold G. rewrite uq, inject_Z_plus. change (q 32) with 32.
  pose proof (uq_pos u i) as U1. apply (proj2 (Qmult_le_l _ _ _ U1)); lra.
Qed.
Lemma good u i w p r : ready u i p -> ready u (S i) r ->
  BandFeeDefs32.good u w i (charge w p r).
Proof.
  intros HP HR. pose proof (TT u i w p HP) as T1.
  pose proof (JJ u i w p r HP HR) as J1.
  pose proof (uq_pos u (S i)) as U1.
  split; [apply slope; assumption|]. split.
  - change (T u w (S i)<=R u (S i)*q (T0 w p+56)).
    unfold T. rewrite uq,inject_Z_plus. change (q 56) with 56.
    apply Qabs_Qle_condition in T1. apply (proj2 (Qmult_le_l _ _ _ U1)); lra.
  - split.
    + change (3*T u w (S i)-JG u w (S i)<=R u (S i)*q (3*(T0 w p+56)-JL w p r)).
      unfold T,JG. rewrite !uq. inz. change (q 56) with 56. change (q 3) with 3.
      apply Qabs_Qle_condition in T1.
      setoid_replace (3*(R u (S i)*N u (diff (axis w)*H)%fps (S i))-
        R u (S i)*N u (diff (axis w)*J)%fps (S i)) with
        (R u (S i)*(3*N u (diff (axis w)*H)%fps (S i)-N u (diff (axis w)*J)%fps (S i))) by ring.
      apply (proj2 (Qmult_le_l _ _ _ U1)); lra.
    + intros E D. pose proof (positive_cost (EE HP HR D) T1) as C.
      change (-pr u E i<=R u (S i)*q (-EL w p r+Z.max 0 (-2*(T0 w p-56))) /\
        -pr u E i-2*T u w (S i)<=R u (S i)*q (-EL w p r+Z.max 0 (-2*(T0 w p-56)))).
      unfold T. rewrite <-(pr_l u E i),!uq. split; nra.
Qed.
End BandFilterGood32.

Module BandMask32.
(* One-sided checks of the six low-band masks. Numerators include
   the total absolute input error after clearing the denominators. *)
Import QArith Qabs ZArith Lia Lqa Bool Uint63.
Import Series27 Transfer27 Cone27 Wave27 Series32 Rates32 MeshPowerDefs32
  BandFilterDefs32 BandScale32.
Local Open Scope uint63_scope.
Definition delta (edge:bool) := if edge then 12884902 else 0.
Definition v x := x-1099511627776.
Definition ok n := (1000000000000000000+n <=? 1000000000000000000).
Definition verify (edge:bool) (x a y m j e0 e1 er:int) :=
  let d := delta edge in
  (ok (12700*v x-12369*v a-320*v e0+291650+320*d) &&
   ok (100*v e0-47*v x+13270+100*d) &&
   ok (190-v e1-v x+d) &&
   ok (125*v m-38*v a+4380+40*d) &&
   ok (19*v a-6*v x+250+20*d) &&
   ok (3551520*v m-1827553*v a-48320*v j+1920000*v y-32000*v er+
       184212170+48320*d))%bool.

Local Open Scope Z_scope.
Local Notation val := Uint63.to_Z.
Local Notation z := unbias.
Lemma range x : fits x -> -1099511627776<=z x<=1099511627776.
Proof. unfold fits,z. pose proof (to_Z_bounded x). lia. Qed.
Lemma slack e : 0<=val (delta e)<=12884902.
Proof.
  destruct e; [change (0<=12884902<=12884902)|change (0<=0<=12884902)]; lia.
Qed.

(* A non-positive numerator may be rejected on underflow.  A positive
   numerator never wraps the offset, even for the largest mask. *)
Definition rep i n := val i=n mod wB.
Lemma val_rep i : rep i (val i).
Proof. unfold rep. symmetry. apply Z.mod_small,to_Z_bounded. Qed.
Lemma bias_rep i : rep (v i) (z i).
Proof. unfold rep,v,z. rewrite sub_spec. reflexivity. Qed.
Lemma add_rep i j x y : rep i x -> rep j y -> rep (i+j)%uint63 (x+y).
Proof. unfold rep. intros A B. rewrite add_spec,A,B,Zplus_mod_idemp_l,Zplus_mod_idemp_r. auto. Qed.
Lemma sub_rep i j x y : rep i x -> rep j y -> rep (i-j)%uint63 (x-y).
Proof. unfold rep. intros A B. rewrite sub_spec,A,B,Zminus_mod_idemp_l,Zminus_mod_idemp_r. auto. Qed.
Lemma mul_rep i j x y : rep i x -> rep j y -> rep (i*j)%uint63 (x*y).
Proof. unfold rep. intros A B. rewrite mul_spec,A,B,Zmult_mod_idemp_l,Zmult_mod_idemp_r. auto. Qed.
Lemma pass i x : ok i=true -> rep i x -> x<8223372036854775808 -> x<=0.
Proof.
  unfold ok,rep. intros A B R. apply leb_spec in A.
  rewrite add_spec,B,Zplus_mod_idemp_r in A.
  change ((1000000000000000000+x) mod 9223372036854775808<=1000000000000000000) in A.
  apply Z.nlt_ge. intro. rewrite Z.mod_small in A by lia. lia.
Qed.
Local Ltac check H :=
  eapply pass; [exact H|
  repeat first [apply bias_rep | apply add_rep | apply sub_rep | apply mul_rep | apply val_rep | reflexivity]
  |lia].

Lemma integer {d x a y m j e0 e1 er} :
  (0<=val d<=12884902) ->
  fits x -> fits a -> fits y -> fits m -> fits j -> fits e0 -> fits e1 -> fits er ->
  ok (12700*v x-12369*v a-320*v e0+291650+320*d)%uint63=true ->
  ok (100*v e0-47*v x+13270+100*d)%uint63=true ->
  ok (190-v e1-v x+d)%uint63=true ->
  ok (125*v m-38*v a+4380+40*d)%uint63=true ->
  ok (19*v a-6*v x+250+20*d)%uint63=true ->
  ok (3551520*v m-1827553*v a-48320*v j+1920000*v y-32000*v er+184212170+48320*d)%uint63=true ->
  12700*z x-12369*z a-320*z e0+291650+320*val d<=0 /\
  100*z e0-47*z x+13270+100*val d<=0 /\
  190-z e1-z x+val d<=0 /\
  125*z m-38*z a+4380+40*val d<=0 /\
  19*z a-6*z x+250+20*val d<=0 /\
  3551520*z m-1827553*z a-48320*z j+1920000*z y-32000*z er+184212170+48320*val d<=0.
Proof.
  intros D X A Y M J E F R H0 H1 H2 H3 H4 H5.
  apply range in X,A,Y,M,J,E,F,R. repeat split.
  - check H0.
  - check H1.
  - check H2.
  - check H3.
  - check H4.
  - check H5.
Qed.

Local Open Scope Q_scope.
Local Notation q := inject_Z.
Definition line (X A Y M J E F R:Q) (k:nat) :=
  match k with
  | O => (635#16)*X -(651#16)*((19#20)*A)-E
  | 1%nat => E -(47#100)*X
  | 2%nat => -F - X
  | 3%nat => (25#8)*M -(19#20)*A
  | 4%nat => (19#20)*A -(3#10)*X
  | _ => (1176#16)*M -(637#16)*((19#20)*A)-J
           +60*((100#151)*Y)-(100#151)*R
  end.

Local Ltac lift H :=
  rewrite Zle_Qle in H; unfold Z.sub in H;
  repeat first [rewrite inject_Z_mult in H | rewrite inject_Z_plus in H
                |rewrite inject_Z_opp in H];
  repeat match type of H with
    |context[q (Z.pos ?p)] => change (q (Z.pos p)) with (Qmake (Z.pos p) 1) in H
    |context[q Z0] => change (q Z0) with 0 in H
  end.

Lemma estimate edge x a y m j e0 e1 er X A Y M J E F R :
  fits x -> fits a -> fits y -> fits m -> fits j -> fits e0 -> fits e1 -> fits er ->
  Qabs (q (z x)-X)<=10 -> Qabs (q (z a)-A)<=10 -> Qabs (q (z y)-Y)<=10 ->
  Qabs (q (z m)-M)<=32 -> Qabs (q (z j)-J)<=600 ->
  Qabs (q (z e0)-E)<=128 -> Qabs (q (z e1)-F)<=180 -> Qabs (q (z er)-R)<=128 ->
  verify edge x a y m j e0 e1 er=true ->
  forall k, line X A Y M J E F R k <= -q (val (delta edge)).
Proof.
  intros B C D U V W S T X0 A0 Y0 M0 J0 E0 F0 R0.
  unfold verify. cbv zeta. rewrite !Bool.andb_true_iff.
  intros [[[[[W0 W1] W2] W3] W4] W5].
  destruct (integer (slack edge) B C D U V W S T W0 W1 W2 W3 W4 W5)
    as (I0&I1&I2&I3&I4&I5).
  apply Qabs_Qle_condition in X0,A0,Y0,M0,J0,E0,F0,R0.
  intros [|[|[|[|[|k]]]]]; cbn [line];
    [lift I0|lift I1|lift I2|lift I3|lift I4|lift I5]; lra.
Qed.

Local Notation c := constant.
Definition alt (k:nat) :=
  match k with
  | 2%nat => (c 0 - ER 1 - one)%fps
  | 5%nat => (c (1176#16)*diff a - c (637#16)*a - BandAux32.M
            + c 60*(L*one) - L*ER 0)%fps
  | _ => MeshDefs32.mask Series32.J k
  end.
Lemma normalized u i k : (k<6)%nat ->
  normal u (pr u (MeshDefs32.mask Series32.J k)) (S i) ==
  line (X u (S i)) (X (S u) (S i)) (X u i) (N u (diff a) (S i))
       (N u BandAux32.M (S i)) (N u (ER 0) (S i))
       (N u (ER 1) (S i)) (N u (ER 0) i) k.
Proof.
  intros K.
  transitivity (N u (alt k) (S i)).
  - apply n_eq. destruct k as [|[|[|[|[|[|k]]]]]]; try reflexivity; try lia;
      cbn [alt MeshDefs32.mask]; try unfold BandAux32.M; change (c 0) with zero || idtac; ring.
  - destruct k as [|[|[|[|[|[|k]]]]]]; try lia; cbn [alt MeshDefs32.mask line];
      try unfold one;
      repeat first [rewrite n_minus |rewrite n_plus |rewrite n_scale |rewrite n_a |
                    rewrite n_delay |progress cbn [delay] |rewrite n_c]; ring.
Qed.

Lemma undo edge u i p : normal u p i <= -q (val (delta edge)) ->
  p i <= if edge then -(3#1000)*mass u i else 0.
Proof.
  intros D.
  assert (A:0<mass u i) by (unfold mass;apply Qmult_lt_0_compat;apply D27.geom_strict;lra).
  assert (B:normal u p i*mass u i == 4294967296*p i) by (unfold normal;field;lra).
  pose proof (Qmult_le_compat_r _ _ _ D (Qlt_le_weak _ _ A)) as C.
  rewrite B in C. destruct edge;
    [change (q (val (delta true))) with 12884902 in C
    |change (q (val (delta false))) with 0 in C]; lra.
Qed.

Theorem masks u i edge x a y m j e0 e1 er :
  data u (S i) x a m j e0 e1 ->
  past u i y er ->
  verify edge x a y m j e0 e1 er=true ->
  forall k, (k<6)%nat ->
  pr u (MeshDefs32.mask Series32.J k) (S i) <=
    if edge then -(3#1000)*mass u (S i) else 0.
Proof.
  intros [X0 A M J E F (B&C&U&V&W&S)] (Y&R&D&T) H k K.
  apply undo. rewrite normalized by assumption.
  eapply (estimate edge x a y m j e0 e1 er); eassumption.
Qed.

End BandMask32.

Module BandQuiet32.
(* One-step interval filter for the tail of the first launch. *)
Import QArith Qabs ZArith Lia Lqa Bool Uint63.
Import Series27 Transfer27 Low27 Cone27 Wave27 Series32 Rates32 Ledger32
  MeshPowerDefs32 BandScale32 BandFilterCore32 BandLateDefs32 BandFilterBill32.
Local Open Scope uint63_scope.
Definition limit x := (1099111627776 <=? x) && (x <=? 1099911627776).
Definition good x := (1099391627808 <=? x) && (x <=? 1099446627744).
Definition shift x y :=
  let t := 95*y+60473139527680 in
  (x <=? 2199023255552) && (y <=? 2199023255552) &&
  (t <=? 150*x+6794992160) && (150*x+3020007840 <=? t).
Definition adjust j y := (475*y <=? 302*j+192329511419298).
Definition verify (prev curr:sample) :=
  (good (gw curr) && good (gm curr) &&
   shift (gw prev) (aw prev) && shift (gm prev) (am prev) &&
   (1092511628376 <=? jw curr) && adjust (jm curr) (vp prev) &&
   limit (xp prev) && limit (vp prev) && limit (zp prev) &&
   limit (xp curr) && limit (vp curr) &&
   (1099111627776 <=? e0 curr) && (1099111627776 <=? e1 curr))%bool.

Local Open Scope Z_scope.
Local Notation val := Uint63.to_Z.
Local Notation z := unbias.

Lemma good_bound x : good x=true -> -119999968<=z x<=-65000032.
Proof.
  unfold good,z. rewrite Bool.andb_true_iff,!leb_spec.
  intro H. change (1099391627808<=val x /\ val x<=1099446627744) in H. lia.
Qed.
Lemma limit_bound x : limit x=true -> -400000000<=z x<=400000000.
Proof.
  unfold limit,z. rewrite Bool.andb_true_iff,!leb_spec.
  intro H. change (1099111627776<=val x /\ val x<=1099911627776) in H. lia.
Qed.
Lemma jw_bound x : (1092511628376 <=? x)%uint63=true -> -6999999400<=z x.
Proof. unfold z. rewrite leb_spec. intro H. change (1092511628376<=val x) in H. lia. Qed.
Lemma er_bound x : (1099111627776 <=? x)%uint63=true -> -400000000<=z x.
Proof. unfold z. rewrite leb_spec. intro H. change (1099111627776<=val x) in H. lia. Qed.

Lemma shift_bound x y : shift x y=true ->
  -6794992160<=150*z x-95*z y<=-3020007840.
Proof.
  unfold shift,z. cbv zeta. rewrite !Bool.andb_true_iff,!leb_spec.
  intros [[[A B] C] D].
  change (val x<=2199023255552) in A. change (val y<=2199023255552) in B.
  pose proof (to_Z_bounded x). pose proof (to_Z_bounded y).
  rewrite !add_spec,!mul_spec in C,D.
  change (((95*val y) mod wB+60473139527680) mod wB<=
    ((150*val x) mod wB+6794992160) mod wB) in C.
  change (((150*val x) mod wB+3020007840) mod wB<=
    ((95*val y) mod wB+60473139527680) mod wB) in D.
  rewrite !Zplus_mod_idemp_l in C,D. unfold wB,size in C,D.
  rewrite !Z.mod_small in C,D by lia. lia.
Qed.
Lemma adjust_bound j y : BandFilter32.wide j -> BandFilter32.small y ->
  adjust j y=true -> -2113999814050<=302*z j-475*z y.
Proof.
  unfold BandFilter32.wide,BandFilter32.small,adjust,z.
  rewrite leb_spec,add_spec,!mul_spec. intros A B C.
  change ((475*val y) mod wB<=((302*val j) mod wB+192329511419298) mod wB) in C.
  rewrite Zplus_mod_idemp_l in C. unfold wB,size in C.
  rewrite !Z.mod_small in C by lia. lia.
Qed.

Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation s := (100#151).
Local Notation d := (19#20).
Local Notation r := BandDue32.unit.
Local Ltac rational A :=
  rewrite Zle_Qle in A; unfold Z.sub in A;
  repeat first [rewrite inject_Z_mult in A | rewrite inject_Z_plus in A |
                rewrite inject_Z_opp in A];
  repeat match type of A with
  | context[q (Z.pos ?v)] => change (q (Z.pos v)) with (Qmake (Z.pos v) 1) in A
  | context[q (Z.neg ?v)] => change (q (Z.neg v)) with (Qmake (Z.neg v) 1) in A
  end.

Lemma good_ok {x g} : good x=true -> Qabs (q (z x)-g)<=32 ->
  -120000000<=g<=-65000000.
Proof.
  intros H0 E. destruct (good_bound x H0) as [A B]. rational A. rational B.
  apply Qabs_Qle_condition in E. lra.
Qed.
Lemma shift_ok {x y g h} : shift x y=true ->
  Qabs (q (z x)-g)<=32 -> Qabs (q (z y)-h)<=32 ->
  -45000000<=s*((3#2)*g-d*h)<=-20000000.
Proof.
  intros H0 E F. destruct (shift_bound x y H0) as [A B]. rational A. rational B.
  apply Qabs_Qle_condition in E,F. lra.
Qed.
Lemma limit_ok x g : limit x=true -> Qabs (q (z x)-g)<=10 ->
  -400000010<=g<=400000010.
Proof.
  intros H0 E. destruct (limit_bound x H0) as [A B]. rational A. rational B.
  apply Qabs_Qle_condition in E. lra.
Qed.
Lemma adjust_ok {j y g v} :
  BandFilter32.wide j -> BandFilter32.small y ->
  adjust j y=true -> Qabs (q (z j)-g)<=600 -> Qabs (q (z y)-v)<=10 ->
  -7000000000<=g-s*((5#2)*(d*v)).
Proof.
  intros W S H0 E F. pose proof (adjust_bound j y W S H0) as A. rational A.
  apply Qabs_Qle_condition in E,F. lra.
Qed.

Local Notation c := constant.
Lemma ew_next u i :
  N u (EW 1) (S i) ==
    4*(d*X (S u) (S i))-3*X u (S i)+s*(3*X u i-2*(d*X (S u) i))
     -s*((3#2)*(d*X (S u) i)-d*(d*X (S (S u)) i)).
Proof.
  assert (E:same (EW 1)
    (c 4*a - c 3 + L*(c 3 - c 2*a) - L*(c (3#2)*a - a*a))%fps).
  { transitivity (- c (9#2)+ c 2*H+ c 5*a + a*C - a*H)%fps.
    - unfold EW,tau. liftq. ring.
    - assert (F:same H (L*(c (3#2)-a))%fps) by (rewrite delay_mul; reflexivity).
      rewrite BandPoly32.a_c,F. ring. }
  rewrite (n_eq _ _ _ E).
  repeat first [rewrite n_minus |rewrite n_plus |rewrite n_scale |rewrite n_a |
    rewrite n_delay |progress cbn [delay] |rewrite n_c |rewrite N_mul_a].
  ring.
Qed.

Lemma j_ok {u i p t} : ready u i p -> ready u (S i) t ->
  (1092511628376 <=? jw t)%uint63=true ->
  adjust (jm t) (vp p)=true ->
  forall w, -7000000000<=N u (diff (axis w)*Series32.J)%fps (S i).
Proof.
  intros P D B A [|].
  - pose proof (jw_bound _ B) as L0. rational L0.
    pose proof (BandAux32.jw_ok _ _ _ (qcell _ _ _ D)) as U.
    change (Qabs (q (z (jw t))-N u (diff (axis true)*Series32.J)%fps (S i))<=600) in U.
    apply Qabs_Qle_condition in U. lra.
  - assert (E:same (diff (axis false)*Series32.J)%fps (BandAux32.M - L*EM)%fps)
      by (unfold BandAux32.M,axis;ring).
    rewrite (n_eq _ _ _ E),n_minus,n_delay. cbn [delay].
    unfold EM. rewrite n_scale,n_a.
    apply (adjust_ok (pjm _ _ _ D) (sv _ _ _ P) A).
    + exact (BandAux32.jm_ok _ _ _ (qcell _ _ _ D)).
    + exact (VX P).
Qed.

Lemma fee_ok {u i p t} : ready u i p -> ready u (S i) t ->
  limit (xp p)=true -> limit (vp p)=true -> limit (zp p)=true ->
  limit (xp t)=true -> limit (vp t)=true ->
  (1099111627776 <=? e0 t)%uint63=true -> (1099111627776 <=? e1 t)%uint63=true ->
  forall b E, Delete b E -> -8000000000<=N u E (S i).
Proof.
  intros P D B C0 F U V W Y.
  pose proof (limit_ok _ _ B (XX P)) as X0.
  pose proof (limit_ok _ _ C0 (VX P)) as V0.
  pose proof (limit_ok _ (X (S (S u)) i) F (dz _ _ _ P)) as Z0.
  pose proof (limit_ok _ _ U (XX D)) as X1.
  pose proof (limit_ok _ _ V (VX D)) as V1.
  pose proof (er_bound _ W) as W0. pose proof (er_bound _ Y) as Y0.
  assert (A:(-400000000<=extra t)%Z) by (unfold extra;lia). rational A.
  intros b E [e T0|].
  - destruct T0 as [g K|g K]; pose proof (prepay _ _ _ _ D K);
      rewrite n_plus; [rewrite BandScale32.ew0;cbn [delay]|rewrite ew_next]; lra.
  - unfold EM. rewrite n_scale,n_a. lra.
Qed.

Lemma lower u i p a0 : a0<=N u p i -> a0*r u i<=pr u p i.
Proof.
  intro A. rewrite uq,(Qmult_comm (r u i)).
  apply Qmult_le_compat_r; [exact A|apply Qlt_le_weak,uq_pos].
Qed.
Lemma pair u i p a0 a1 : a0<=N u p i<=a1 ->
  a0*r u i<=pr u p i<=a1*r u i.
Proof.
  intros [A B]. split; [apply lower;assumption|].
  rewrite uq,(Qmult_comm (r u i)).
  apply Qmult_le_compat_r; [exact B|apply Qlt_le_weak,uq_pos].
Qed.

Theorem quiet {u i prev curr} :
  ready u i prev -> ready u (S i) curr -> verify prev curr=true ->
  forall w, BandLateTail32.quiet u w (S i).
Proof.
  intros P D. unfold verify. rewrite !Bool.andb_true_iff.
  intros [[[[[[[[[[[[G0 G1] T0] T1] J0] J1] X0] V0] Z0] X1] V1] E0] E1] w.
  unfold BandLateTail32.quiet,G,T,JG. cbv zeta.
  split.
  - apply pair.
    refine (good_ok _ (GG _ _ w _ D)).
    destruct w; assumption.
  - split.
    + apply pair. rewrite T_eq.
      refine (shift_ok _ (GG _ _ w _ P) (AA _ _ w _ P)).
      destruct w; assumption.
    + split.
      * apply lower. exact (j_ok P D J0 J1 w).
      * intros E L0. apply lower.
        exact (fee_ok P D X0 V0 Z0 X1 V1 E0 E1 _ E L0).
Qed.

End BandQuiet32.

Module BandFilterTail32.
(* Two linear scans: the masks start at f+24 while the quiet interval
   may start earlier or later. Each scan retains the preceding sample. *)
Import QArith ZArith Bool Lia List Uint63.
Import Rates32 MeshPowerDefs32 BandFilterDefs32 BandFilterCore32.
Local Open Scope nat_scope.
Definition test := bool -> sample -> sample -> bool.
Fixpoint scan (t:test) (n:nat) (xs:list sample) : bool :=
  match n with
  | O => true
  | S m => t (Nat.eqb m O) (hd init xs) (hd init (tl xs)) && scan t m (tl xs)
  end.
Definition run t k xs := scan t (1000-k) (skipn k xs).
Definition fitsb x := (x <=? 2199023255552)%uint63.
Definition mask (edge:bool) p r :=
  fitsb (e0 p) && fitsb (gm r) && fitsb (e0 r) && fitsb (e1 r) &&
  BandMask32.verify edge (xp r) (vp r) (xp p) (gm r) (jm r) (e0 r) (e1 r) (e0 p).
Definition first u f := if Nat.ltb u 10 then 30 else (f+22)%nat.
Definition check u f samples :=
  run mask (f+23) samples && run (fun _=>BandQuiet32.verify) (first u f) samples.

Lemma head xs n : hd init (skipn n xs)=nth n xs init.
Proof. induction n in xs|-*; destruct xs; cbn; auto. Qed.
Lemma next (xs:list sample) n : tl (skipn n xs)=skipn (S n) xs.
Proof. induction n in xs|-*; destruct xs; cbn; auto. Qed.

Lemma seen t xs n k j :
  scan t n (skipn k xs)=true -> (k<=j<k+n)%nat ->
  t (Nat.eqb (S j) (k+n)) (nth j xs init) (nth (S j) xs init)=true.
Proof.
  induction n as [|n IH] in k|-*; [lia|].
  cbn [scan]. rewrite andb_true_iff,next,!head.
  intros [A B] J. destruct (Nat.eq_dec k j) as [->|N].
  - replace (Nat.eqb (S j) (j+S n)) with (Nat.eqb n O); [exact A|].
    destruct (Nat.eqb n O) eqn:E; symmetry.
    + apply Nat.eqb_eq in E. apply Nat.eqb_eq. lia.
    + apply Nat.eqb_neq in E. apply Nat.eqb_neq. lia.
  - replace (k+S n)%nat with (S k+n)%nat by lia. apply IH; [exact B|lia].
Qed.

Lemma run_ok {t k xs} j : run t k xs=true -> (k<=j<1000)%nat ->
  t (Nat.eqb (S j) 1000) (nth j xs init) (nth (S j) xs init)=true.
Proof.
  intros R J. pose proof (seen t xs (1000-k) k j R ltac:(lia)) as A.
  replace (k+(1000-k))%nat with 1000%nat in A by lia. exact A.
Qed.

Lemma fits_ok x : fitsb x=true -> fits x.
Proof. unfold fitsb,fits. rewrite Uint63.leb_spec. auto. Qed.
Lemma small_ok x : BandFilter32.small x -> fits x.
Proof. unfold BandFilter32.small,unbias,fits. lia. Qed.
Lemma wide_ok x : BandFilter32.wide x -> fits x.
Proof. unfold BandFilter32.wide,unbias,fits. lia. Qed.

Local Open Scope Q_scope.
Lemma mask_ok {u i p r edge} :
  ready u i p -> ready u (S i) r -> mask edge p r=true ->
  forall k, (k<6)%nat -> pr u (MeshDefs32.mask Series32.J k) (S i) <=
    if edge then -(3#1000)*mass u (S i) else 0.
Proof.
  intros P R. unfold mask. rewrite !andb_true_iff. intros [[[[A B] C] D] V].
  apply fits_ok in A,B,C,D.
  pose proof (qcell _ _ _ R) as U.
  apply (BandMask32.masks u i edge (xp r) (vp r) (xp p) (gm r) (jm r)
    (e0 r) (e1 r) (e0 p)); [| |exact V].
  - constructor.
    + exact (dx _ _ _ R).
    + exact (dv _ _ _ R).
    + exact (BandAux32.gm_ok _ _ _ U).
    + exact (BandAux32.jm_ok _ _ _ U).
    + exact (BandAux32.e0_ok _ _ _ U).
    + exact (BandAux32.e1_ok _ _ _ U).
    + exact (conj (small_ok _ (sx _ _ _ R))
        (conj (small_ok _ (sv _ _ _ R))
          (conj B (conj (wide_ok _ (pjm _ _ _ R)) (conj C D))))).
  - split; [exact (dx _ _ _ P)|].
    split; [exact (BandAux32.e0_ok _ _ _ (qcell _ _ _ P))|].
    split; [exact (small_ok _ (sx _ _ _ P))|exact A].
Qed.

Theorem tail (u f:nat) samples :
  (f+25<=1000)%nat ->
  (forall i, (i<=1000)%nat -> ready u i (nth i samples init)) ->
  check u f samples=true ->
  (forall i k, (f+24<=i<=1000)%nat -> (k<6)%nat ->
    pr u (MeshDefs32.mask Series32.J k) i <=
      if Nat.eqb i 1000 then -(3#1000)*mass u i else 0) /\
  (forall i w, ((if Nat.ltb u 10 then 31 else f+23)<=i<=1000)%nat ->
    BandLateTail32.quiet u w i).
Proof.
  intros F R. unfold check. rewrite andb_true_iff. intros [M Q0]. split.
  - intros [|j] k J K; [lia|].
    pose proof (run_ok j M ltac:(lia)) as A.
    exact (mask_ok (R j ltac:(lia)) (R (S j) ltac:(lia)) A k K).
  - intros [|j] w J; [destruct (Nat.ltb u 10); lia|].
    assert (B:(first u f<=j<1000)%nat) by (unfold first; destruct (Nat.ltb u 10); lia).
    pose proof (run_ok j Q0 B) as A.
    exact (BandQuiet32.quiet (R j ltac:(lia)) (R (S j) ltac:(lia)) A w).
Qed.

End BandFilterTail32.

Module BandFilterProof32.
(* Propagation of the fixed-point approximation errors. Bounds are in
   units of 2^(-32)*(.95)^u*(1.51)^j. *)
Import QArith ZArith Qabs Lia Lqa List Uint63.
Import Series27 Transfer27 Cone27 Rates32 MeshPowerDefs32 BandScale32
  BandFilter32 BandFilterDefs32 BandFilterCore32.
Local Open Scope Q_scope.
Definition tiny x y := small x /\ Qabs (word x-y)<=10.
Definition large x y := wide x /\ Qabs (word x-y)<=600.
(* Reify the numerator directly from the implemented word operation.
   Only the biased sum has to fit, not its signed intermediate values. *)
Ltac propagate eqn :=
  repeat intros [? ?];
  match goal with
  | |- Qabs (word ?e-_)<=_ =>
    let v := eval unfold BandFilter32.g,BandFilter32.h,BandFilter32.wj,
                    BandFilter32.mj,BandFilter32.er0,BandFilter32.er1 in e in
    lazymatch v with proj ?d ?t =>
      let M := constr:(ltac:(repeat first [apply P_joint | eapply add_joint |
                  eapply sub_joint | eapply mul_joint | apply var_joint]) : joint t _) in
      let D := fresh "round" in
      pose proof (division d t _ M) as D;
      repeat match type of D with
      | context[Uint63.to_Z ?i] =>
         let a := eval vm_compute in (Uint63.to_Z i) in change (Uint63.to_Z i) with a in D
      end;
      let L := fresh in let R := fresh in
      destruct (D ltac:(lia) ltac:(unfold wB,size,small,wide,unbias in *;lia)) as [L R];
      rewrite Zle_Qle in L,R; unfold Z.sub in L,R;
      repeat first [rewrite inject_Z_mult in L | rewrite inject_Z_plus in L | rewrite inject_Z_opp in L
                   |rewrite inject_Z_mult in R | rewrite inject_Z_plus in R | rewrite inject_Z_opp in R];
      unfold word; change v with e in L,R
    end
  end;
  rewrite eqn; apply Qabs_Qle_condition;
  unfold word,inject_Z in *;
  repeat match goal with K : Qabs _ <= _ |- _ => apply Qabs_Qle_condition in K end; lra.

Lemma g_bound u i x y :
  tiny x (X u i) ->
  tiny y (delay (X u) i) ->
  Qabs (word (BandFilter32.g x y) - N u (diff one) i)<=32.
Proof. propagate BandScale32.gw. Qed.
Lemma h_bound u i x b :
  tiny x (X u i) ->
  tiny b (delay (X (S u)) i) ->
  Qabs (word (BandFilter32.h x b) - N u (diff a) i)<=32.
Proof. propagate BandScale32.gm. Qed.
Lemma wj_bound u i x y b l c j :
  tiny x (X u i) ->
  tiny y (delay (X u) i) ->
  tiny b (delay (X (S u)) i) ->
  tiny l (delay (delay (X u)) i) ->
  tiny c (delay (delay (X (S u))) i) ->
  large j (delay (N u BandAux32.W) i) ->
  Qabs (word (BandFilter32.wj x y b l c j) - N u BandAux32.W i)<=600.
Proof. propagate BandScale32.wj. Qed.
Lemma mj_bound u i x v y b c j :
  tiny x (X u i) ->
  tiny v (X (S u) i) ->
  tiny y (delay (X u) i) ->
  tiny b (delay (X (S u)) i) ->
  tiny c (delay (delay (X (S u))) i) ->
  large j (delay (N u BandAux32.M) i) ->
  Qabs (word (BandFilter32.mj x v y b c j) - N u BandAux32.M i)<=600.
Proof. propagate BandScale32.mj. Qed.
Lemma er0_bound u i x y b l c :
  tiny x (X u i) ->
  tiny y (delay (X u) i) ->
  tiny b (delay (X (S u)) i) ->
  tiny l (delay (delay (X u)) i) ->
  tiny c (delay (delay (X (S u))) i) ->
  Qabs (word (BandFilter32.er0 x y b l c) - N u (ER 0) i)<=128.
Proof. propagate BandScale32.er0. Qed.
Lemma er1_bound u i x v y l c :
  tiny x (X u i) ->
  tiny v (X (S u) i) ->
  tiny y (delay (X u) i) ->
  tiny l (delay (delay (X u)) i) ->
  tiny c (delay (delay (X (S u))) i) ->
  Qabs (word (BandFilter32.er1 x v y l c) - N u (ER 1) i)<=180.
Proof. propagate BandScale32.er1. Qed.
Record memory u i p l c : Prop := {
  y0 : tiny (xp p) (delay (X u) i);
  y1 : tiny (vp p) (delay (X (S u)) i);
  y2 : tiny (zp p) (delay (X (S (S u))) i);
  l0 : tiny l (delay (delay (X u)) i);
  l1 : tiny c (delay (delay (X (S u))) i);
  j0 : large (jw p) (delay (N u BandAux32.W) i);
  j1 : large (jm p) (delay (N u BandAux32.M) i)
}.
Lemma initial u : memory u O init B B.
Proof. constructor; vm_compute; repeat split; discriminate. Qed.
Lemma process {u i x v z p l c} :
  memory u i p l c -> input u i x -> input (S u) i v -> input (S (S u)) i z ->
  guard (feed x v z p l c)=true ->
  ready u i (feed x v z p l c) /\
  memory u (S i) (feed x v z p l c) (xp p) (vp p).
Proof.
  intros [Y V Z L0 L1 J0 J1] A0 A1 A2 H0. unfold guard in H0.
  rewrite !Bool.andb_true_iff in H0.
  destruct H0 as [[[[K0 K1] K2] U0] U1].
  apply check_ok in K0,K1,K2. apply checkJ_ok in U0,U1.
  assert (X0:tiny x (X u i)) by (split; [exact K0|exact A0]).
  assert (X1:tiny v (X (S u) i)) by (split; [exact K1|exact A1]).
  assert (X2:tiny z (X (S (S u)) i)) by (split; [exact K2|exact A2]).
  pose proof (wj_bound u i _ _ _ _ _ _ X0 Y V L0 L1 J0) as W0.
  pose proof (mj_bound u i _ _ _ _ _ _ X0 X1 Y V L1 J1) as M0.
  split.
  - constructor; try assumption.
    + constructor.
      * exact (g_bound u i _ _ X0 Y).
      * exact (h_bound u i _ _ X0 V).
      * exact W0.
      * exact M0.
      * exact (er0_bound u i _ _ _ _ _ X0 Y V L0 L1).
      * exact (er1_bound u i _ _ _ _ _ X0 X1 Y L0 L1).
    + exact (g_bound (S u) i _ _ X1 V).
    + exact (h_bound (S u) i _ _ X1 Z).
  - constructor.
    + exact X0.
    + exact X1.
    + exact X2.
    + exact Y.
    + exact V.
    + split; [exact U0|exact W0].
    + split; [exact U1|exact M0].
Qed.
End BandFilterProof32.

Module BandFilterRows32.
(* Build all 1001 samples in a single forward pass. *)
Import QArith ZArith Qabs Lia List Uint63.
Import ListNotations MeshPowerDefs32 BandFilter32 BandFilterDefs32
  BandFilterCore32 BandFilterProof32.
Local Open Scope nat_scope.
Fixpoint scan (n:nat) x y z p l c : option (list sample) :=
  match n with
  | O => Some []
  | S t =>
    let v:=feed (hd B x) (hd B y) (hd B z) p l c in
    if guard v then
      option_map (cons v) (scan t (tl x) (tl y) (tl z) v (xp p) (vp p))
    else None
  end.
Definition samples_n n p a b := scan (S n) (wq p) (wq a) (wq b) init B B.
Definition vector n u i xs :=
  forall j, j<n -> input u (i+j)%nat (nth j xs B).
Lemma head {n u i xs} : vector (S n) u i xs -> input u i (hd B xs).
Proof. intro H. specialize (H O ltac:(lia)). rewrite Nat.add_0_r in H. destruct xs; exact H. Qed.
Lemma tail {n u i xs} : vector (S n) u i xs -> vector n u (S i) (tl xs).
Proof.
  intros H j J. specialize (H (S j) ltac:(lia)).
  replace (i+S j) with (S i+j) in H by lia.
  destruct xs; [destruct j|]; exact H.
Qed.
Lemma decoded xs i : nth i (map unbias xs) 0%Z=unbias (nth i xs B).
Proof.
  change 0%Z with (unbias B). apply map_nth.
Qed.
Lemma vector_ok {p u n} : valid n u (decode p) -> vector n u O (wq p).
Proof.
  intros V j J. pose proof (qp_ok _ _ _ V j J) as H.
  cbn [decode qp] in H. rewrite decoded in H. exact H.
Qed.
Lemma scan_ok {n x y z p l c u i a} :
  vector n u i x -> vector n (S u) i y -> vector n (S (S u)) i z ->
  memory u i p l c -> scan n x y z p l c=Some a ->
  forall j, j<n -> ready u (i+j) (nth j a init).
Proof.
  induction n as [|n IH] in x,y,z,p,l,c,i,a |- *; [intros;lia|].
  intros X Y Z M. cbn [scan].
  remember (feed (hd B x) (hd B y) (hd B z) p l c) as r.
  destruct (guard r) eqn:G; [|discriminate].
  destruct (scan n _ _ _ _ _ _) as [a0|] eqn:E; [|discriminate].
  injection 1 as Eq. subst a. subst r.
  destruct (process M (head X)
    (head Y) (head Z) G) as [R M1].
  intros [|j] J.
  - rewrite Nat.add_0_r; exact R.
  - rewrite Nat.add_succ_r.
    exact (IH _ _ _ _ _ _ _ _ (tail X) (tail Y)
      (tail Z) M1 E j ltac:(lia)).
Qed.
Theorem samples_n_ok n u p a b xs :
  valid (S n) u (decode p) -> valid (S n) (S u) (decode a) ->
  valid (S n) (S (S u)) (decode b) ->
  samples_n n p a b=Some xs -> forall i, i<=n -> ready u i (nth i xs init).
Proof.
  intros X Y Z E i I. unfold samples_n in E. exact (scan_ok (vector_ok X)
    (vector_ok Y) (vector_ok Z) (initial u) E i ltac:(lia)).
Qed.
End BandFilterRows32.

Module BandEarly32.
(* A positive G at the edge of a band excludes every earlier Late
   certificate, independently of the fee used to certify that row. *)
Import Lia ZArith QArith Lqa.
Import Series27 Transfer27 Low27 Cone27 Wave27 Rates32 Ledger32 BandLateDefs32.
Local Open Scope Q_scope.

Definition before u w n := forall j, (j<n)%nat ->
  let A := pr u (diff (axis w)*a)%fps in
  0<=A j /\ 0<=mul A H j /\ 0<=mul A (one-H)%fps j.

Lemma rows u : (u<5000)%nat -> GlueTable27.row_ok u.
Proof.
  intro U. destruct (lt_dec u 4800).
  - now apply GlueMedium27.middle.
  - apply MidBridge27.rows. lia.
Qed.

Lemma past {P g E j n} : GlueSigns27.Late P g E j ->
  (j<n)%nat -> g n<=0.
Proof.
  intros (C & r & _ & _ & R & _ & Z & _) J.
  destruct n as [|k]; [lia|].
  destruct (Nat.eq_dec j k) as [->|N]; [exact Z|].
  destruct (R k ltac:(lia)) as [[B D] [F _]]. lra.
Qed.

Lemma coeff u w j :
  let A := pr u (diff (axis w)*a)%fps in
  let B := (test*power u*diff (axis w)*a)%fps in
  (0<=A j /\ 0<=mul A H j /\ 0<=mul A (one-H)%fps j) <->
  (0<=B j /\ 0<=mul B H j /\ 0<=mul B (one-H)%fps j).
Proof.
  intros A B.
  assert (E:A ≡ B) by (unfold A,B,pr; ring).
  assert (F:forall s, mul A s ≡ mul B s) by (intro s; now rewrite E).
  rewrite (E j),(F H j),(F (one-H)%fps j). reflexivity.
Qed.

Theorem start u w n : (u<5000)%nat -> 0<G u w n -> before u w n.
Proof.
  intros U P j J.
  assert (D : exists E, Delete (axis w) E).
  { destruct w; cbn [axis].
    - eexists. apply pause, early0, none.
    - exists EM. apply absorb. }
  destruct D as [E D].
  destruct (rows u U _ _ D j) as [[F _]|L].
  - apply (proj2 (coeff u w j)). exact (F j (le_n j)).
  - unfold G, pr in P. rewrite (assoc _ _ _ n) in P.
    exfalso. exact (Qlt_not_le _ _ P (past L J)).
Qed.

Theorem early {u w n} : before u w n -> safe u w n.
Proof.
  intros B j E J D. apply RootLateEarly32.early; [exact D|].
  intros i I. apply (proj1 (coeff u w i)). apply B. lia.
Qed.

End BandEarly32.

Module BandFilterStart32.
(* Extending the nonnegative prefix from two consecutive filter samples.
   The shared scale in [extra] clears a denominator of 1000. *)
Import QArith Qabs ZArith Bool Lia Lqa.
Import Series27 Transfer27 Series32 Rates32 Ledger32 MeshPowerDefs32
  BandLateDefs32 BandScale32 BandFilterCore32.
Local Open Scope Z_scope.
Definition GZ (w:bool) p := unbias (if w then gw p else gm p).
Definition AZ (w:bool) p := unbias (if w then aw p else am p).
Definition start w p := 32 <? GZ w p.
Definition extra w p r :=
  let v := 151*(19*AZ w r-15*GZ w r) in
  (200000<=?v) && (v+200000<=?950*AZ w p).

Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation d := (19#20).
Local Notation c := constant.

Lemma G_error {u i} w p : ready u i p ->
  Qabs (q (GZ w p)-N u (diff (axis w)) i)<=32.
Proof.
  intros P. destruct w; [exact (BandAux32.gw_ok _ _ _ (qcell _ _ _ P))
    |exact (BandAux32.gm_ok _ _ _ (qcell _ _ _ P))].
Qed.
Lemma A_error {u i} w p : ready u i p ->
  Qabs (q (AZ w p)-N (S u) (diff (axis w)) i)<=32.
Proof. intros P. destruct w; [exact (daw _ _ _ P)|exact (dam _ _ _ P)]. Qed.

Lemma unscale u x i : pr u x i == mass u i/4294967296*N u x i.
Proof. pose proof (positive u i). unfold N,normal. field. lra. Qed.
Lemma unit_pos u i : 0<mass u i/4294967296.
Proof. unfold Qdiv. apply Qmult_lt_0_compat; [apply positive|reflexivity]. Qed.
Lemma unscale_le u x i : 0<=N u x i -> 0<=pr u x i.
Proof.
  intro P. rewrite unscale.
  pose proof (Qmult_le_compat_r _ _ _ P (Qlt_le_weak _ _ (unit_pos u i))). lra.
Qed.

Theorem begin_row u w i p :
  (u<5000)%nat -> ready u i p -> start w p=true -> BandEarly32.before u w i.
Proof.
  intros U P. unfold start. rewrite Z.ltb_lt. intro E.
  assert (F:33<=q (GZ w p)) by exact (qle 33 (GZ w p) ltac:(lia)).
  pose proof (G_error w _ P) as D. apply Qabs_Qle_condition in D.
  apply BandEarly32.start; [exact U|]. unfold G. rewrite unscale.
  apply Qmult_lt_0_compat; [apply unit_pos|lra].
Qed.

Lemma n_times_a u x i : N u (mul x a) i == d*N (S u) x i.
Proof.
  assert (E:pr u (mul x a) ≡ pr (S u) x).
  { transitivity (pr u (mul a x)); [apply pr_eq; ring|apply pr_a]. }
  pose proof (positive u i). unfold N,normal,mass in *.
  rewrite (E i). cbn [Wave27.geom]. field; try split; nra.
Qed.

Lemma next_diff u x i :
  N u (x*a*(one-H))%fps i ==
  (151#100)*(2*d*N (S u) x (S i)-(3#2)*N u x (S i)).
Proof.
  assert (E:(L*(x*a*(one-H)) ≡ c 2*(x*a)-c (3#2)*x)%fps).
  { transitivity (L*x*a-x*(L*a*H))%fps; [ring|]. rewrite BandPoly32.la_h. ring. }
  pose proof (n_eq u _ _ E (S i)) as Q0.
  rewrite n_delay,n_minus,!n_scale,n_times_a in Q0. cbn [delay] in Q0. lra.
Qed.

Lemma extend_nonneg u x i :
  0<=N u (x*(one-H))%fps i<=N u x i ->
  0<=pr u x i /\ 0<=mul (pr u x) H i /\ 0<=mul (pr u x) (one-H)%fps i.
Proof.
  intros [A B].
  assert (E:(pr u (x*(one-H)) ≡ pr u x*(one-H))%fps) by (unfold pr; ring).
  assert (F:(pr u (x-x*(one-H)) ≡ pr u x*H)%fps) by (unfold pr; ring).
  rewrite <-(E i),<-(F i). repeat split; apply unscale_le; [lra|rewrite n_minus; lra|lra].
Qed.

(* 151*(19+15)*32 = 164288, plus 950*32 = 30400 on the left. *)
Lemma extra_ok {u w i p r} :
  ready u i p -> ready u (S i) r -> extra w p r=true ->
  0<=N u (diff (axis w)*a*(one-H))%fps i<=N u (diff (axis w)*a)%fps i.
Proof.
  intros P R. unfold extra. rewrite andb_true_iff,!Z.leb_le. intros [A B].
  rewrite Zle_Qle in A,B. unfold Z.sub in A,B.
  repeat first [rewrite inject_Z_mult in A | rewrite inject_Z_plus in A | rewrite inject_Z_opp in A].
  repeat first [rewrite inject_Z_mult in B | rewrite inject_Z_plus in B | rewrite inject_Z_opp in B].
  change (200000<=151*(19*q (AZ w r) + -(15*q (GZ w r)))) in A.
  change (151*(19*q (AZ w r) + -(15*q (GZ w r)))+200000<=950*q (AZ w p)) in B.
  pose proof (A_error w _ P) as C.
  pose proof (A_error w _ R) as D.
  pose proof (G_error w _ R) as E.
  apply Qabs_Qle_condition in C,D,E. rewrite next_diff,n_times_a. lra.
Qed.

Theorem extend u w i p r :
  ready u i p -> ready u (S i) r -> BandEarly32.before u w i ->
  extra w p r=true -> BandEarly32.before u w (S i).
Proof.
  intros P R B E j J. destruct (Nat.eq_dec j i) as [->|N0].
  - apply extend_nonneg. exact (extra_ok P R E).
  - apply B. lia.
Qed.

End BandFilterStart32.

Module BandFee32.
Import QArith ZArith Bool Lia Lqa.
Import Wave27 Series32 BandLateDefs32 BandFeeDefs32.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation amt := BandDue32.unit.

Lemma positive u i : 0 < amt u i.
Proof.
  unfold amt,Qdiv. apply Qmult_lt_0_compat; [|reflexivity].
  apply Qmult_lt_0_compat; apply D27.geom_strict; lra.
Qed.

Lemma upper u i x y : (x<=y)%Z -> amt u i*q x<=amt u i*q y.
Proof. rewrite Qmult_le_l by apply positive. apply qle. Qed.

Lemma rounded u i x : amt u i*q x<=amt u (S i)*q (back x).
Proof.
  assert (U:amt u (S i)==(151#100)*amt u i) by
    (unfold amt,Qdiv; cbn [geom]; ring).
  assert (A:(100*x<=151*back x)%Z) by (unfold back; lia).
  pose proof (qle _ _ A) as P. rewrite !inject_Z_mult in P.
  change (100*q x<=151*q (back x)) in P.
  rewrite U. pose proof (positive u i). nra.
Qed.

Lemma neg u i x : (x<=0)%Z -> amt u i*q x<=0.
Proof.
  intro A. pose proof (upper u i x 0 A) as E.
  change (q 0) with 0 in E. lra.
Qed.

Lemma ends {u w i p} : good u w i p -> endtest p=true ->
  endok u w i (amt u (S i)*q (d p)).
Proof.
  intros [G0 [T0 [_ V]]]. unfold endtest. rewrite andb_true_iff,!Z.leb_le.
  intros [A B]. split; [exact (Qle_trans _ _ _ G0 (neg _ _ _ A))|].
  split; [|exact V].
  pose proof (neg u (S i) _ B) as C. rewrite inject_Z_plus,inject_Z_mult in C.
  change (q 8) with 8 in C. lra.
Qed.

Lemma steps {u w i p} : good u w i p -> steptest p=true -> stepok u w (S i).
Proof.
  intros [G0 [T0 _]]. unfold steptest. rewrite andb_true_iff,!Z.leb_le.
  intros [A B]. split; [exact (Qle_trans _ _ _ G0 (neg _ _ _ A))|
    exact (Qle_trans _ _ _ T0 (neg _ _ _ B))].
Qed.

Lemma combine u i X Y h a e z :
  X<=amt u i*q a -> Y<=amt u i*q e ->
  (0<=h)%Z -> (h*a+e<=z)%Z -> q h*X+Y<=amt u i*q z.
Proof.
  intros A B H Z. pose proof (upper u i _ _ Z) as V.
  rewrite inject_Z_plus,inject_Z_mult in V.
  pose proof (Qmult_le_compat_r _ _ _ A (qnon _ H)). lra.
Qed.

(* The two possible predecessors use the same scale after rounding. *)
Lemma costs {u w i p} old h k :
  good u w i p -> (0<=h)%Z -> (0<=k)%Z ->
  let R := amt u (S i) in
  q k*G u w (S i)+R*q (d p)<=R*q (more p old h k) /\
  forall c, option_map (fun x=>amt u i*q x) old=Some c ->
    q h*G u w (S i)+c<=R*q (more p old h k).
Proof.
  intros [U _] H K. cbv zeta. split.
  - eapply combine; [exact U|apply Qle_refl|exact K|].
    destruct old; cbn [more]; [apply Z.le_max_l|apply Z.le_refl].
  - destruct old as [x|]; [|discriminate]. intros c E. inversion E; subst c.
    eapply combine; [exact U|apply rounded|exact H|apply Z.le_max_r].
Qed.

Theorem move u w i old p :
  prior u w i old -> good u w i p -> endtest p=true ->
  (old=None \/ steptest p=true) -> prior u w (S i) (Some (next p old)).
Proof.
  intros R A B H. unfold prior in *. cbn [option_map].
  destruct (costs old 18 18 A ltac:(lia) ltac:(lia)) as [U V].
  change (q 18) with 18 in U,V. unfold next.
  eapply push; [exact R|exact (ends A B)|lra|].
  intros c E. split; [|specialize (V c E); lra].
  destruct H as [->|H]; [discriminate|exact (steps A H)].
Qed.

Lemma sufficient {u w i} old p r h k :
  good u w i p -> good u w (S i) r -> (0<=h)%Z -> (0<=k)%Z ->
  suff u w i (option_map (fun c=>amt u i*q c) old)
    (amt u (S i)*q (d p)) (amt u (S (S i))*q (base p r old h k)) (q h) (q k).
Proof.
  intros A [_ [_ [B _]]] H K.
  destruct (costs old h k A H K) as [U V].
  pose proof (rounded u (S i) (more p old h k)) as P.
  unfold suff,base. cbv zeta. rewrite inject_Z_plus.
  split; [lra|]. intros c E. specialize (V c E). lra.
Qed.

Theorem pay u w i old p r :
  prior u w i old -> good u w i p -> good u w (S i) r ->
  endtest p=true -> (old=None \/ steptest p=true) -> steptest r=true ->
  BandDue32.valid u (S (S i)) w (Some (fee p r old)).
Proof.
  intros R A B H K F. unfold prior in R.
  eapply BandLate32.sound.
  - exact R.
  - exact (ends A H).
  - intros c E. destruct K as [->|K]; [discriminate|exact (steps A K)].
  - exact (steps B F).
  - unfold steptest in F. rewrite andb_true_iff,Z.leb_le in F. exact (proj1 F).
  - exact (proj1 B).
  - exact (sufficient old _ _ 1570 1548 A B ltac:(lia) ltac:(lia)).
  - exact (sufficient old _ _ 1000 986 A B ltac:(lia) ltac:(lia)).
Qed.

End BandFee32.

Module BandFilterFees32.
(* A positive G certifies the entire earlier prefix via #27. One extra
   step may be needed before starting the late recurrence. [seek] and
   [prices] use only a suffix of the 1001-entry sample list. *)
Import QArith ZArith Bool List Lia Lqa.
Import ListNotations BandLateDefs32 BandEarly32 BandFilterCore32 BandFilterStart32
  BandFeeDefs32 BandFee32.
Local Open Scope nat_scope.
Local Notation amt := BandDue32.unit.
Local Notation line := BandDue32.charge.
Definition by_index base (xs:list sample) :=
  let ys:=skipn base xs in fun i => nth (i-base) ys init.
Definition lo f := f-34.
Fixpoint seek w (s:nat->sample) base n :=
  let k:=base+n in
  if start w (s k) then Some k else
  match n with O => None | S j => seek w s base j end.
Definition cut w (s:nat->sample) k :=
  if BandFilterStart32.extra w (s k) (s (S k)) then S k else k.
Definition row_at w (s:nat->sample) i :=
  BandFilterBill32.charge w (s i) (s (S i)).
Definition prev_ok p (old:option Z) :=
  match old with None => true | Some _ => steptest p end.
Fixpoint prices w (s:nat->sample) n i p old
    : option (list line * option Z) :=
  match n with
  | O => Some ([],old)
  | S j =>
    let r:=row_at w s (S i) in
    if (endtest p && prev_ok p old && steptest r)%bool then
      match prices w s j (S i) r (Some (next p old)) with
      | None => None
      | Some (ls,c) => Some (Some (fee p r old)::ls,c)
      end
    else None
  end.
Definition lookup start (xs:list line) j :=
  if Nat.ltb j start then None else nth (j-start) xs None.
Definition freight (f:nat) (w:bool) (xs:list sample) :=
  let s:=by_index (lo f) xs in
  match seek w s (lo f) (f-lo f) with
  | None => None
  | Some k =>
    let e:=cut w s k in
    match prices w s (f+23-e) e (row_at w s e) None with
    | Some (ls,Some C) =>
      if Z.leb C 10000000000 then Some (lookup (e+2) ls) else None
    | _ => None
    end
  end.
Lemma indexed base xs i : base<=i ->
  by_index base xs i=nth i xs init.
Proof.
  intro I. unfold by_index. induction base as [|base IHbase] in xs,i,I |- *.
  - now rewrite Nat.sub_0_r.
  - destruct i; [lia|]. destruct xs as [|a xs].
    + cbn [skipn]. destruct (S i-S base); reflexivity.
    + cbn [skipn nth]. apply IHbase; lia.
Qed.
Lemma seek_ok {w s base n k} :
  seek w s base n=Some k -> base<=k<=base+n /\ start w (s k)=true.
Proof.
  induction n as [|n IH]; cbn [seek].
  - destruct (start w (s (base+0))) eqn:D; [inversion 1; subst; split; auto; lia|discriminate].
  - destruct (start w (s (base+S n))) eqn:D.
    + inversion 1; subst; split; auto; lia.
    + intros E. destruct (IH E). split; auto; lia.
Qed.
Lemma price_ok w s n i old ls final u :
  prior u w i old ->
  (forall j,i<=j<=i+n+1 -> ready u j (s j)) ->
  prices w s n i (row_at w s i) old=Some (ls,final) ->
  prior u w (i+n) final /\
  forall j, j<n -> BandDue32.valid u (i+2+j) w (nth j ls None).
Proof.
  induction n as [|n IH] in i,old,ls |- *.
  - intros H0 _ E. cbn [prices] in E. injection E as Eq C0. subst ls final.
    rewrite Nat.add_0_r. split; [assumption|intros;lia].
  - intros K V. cbn [prices].
    set (p:=row_at w s i). set (r:=row_at w s (S i)).
    destruct (endtest p && prev_ok p old && steptest r)%bool eqn:G; [|discriminate].
    destruct (prices w s n (S i) r (Some (next p old))) as [[ys c]|] eqn:A; [|discriminate].
    injection 1 as E C0. subst ls c.
    rewrite !Bool.andb_true_iff in G. destruct G as [[L0 M0] U0].
    assert (D:old=None \/ steptest p=true).
    { destruct old; [right; exact M0|left; reflexivity]. }
    pose proof (BandFilterGood32.good u i w _ _ (V i ltac:(lia))
      (V (S i) ltac:(lia))) as P0.
    pose proof (BandFilterGood32.good u (S i) w _ _ (V (S i) ltac:(lia))
      (V (S (S i)) ltac:(lia))) as P1.
    pose proof (move u w i old p K P0 L0 D) as K1.
    destruct (IH (S i) _ ys K1 ltac:(intros; apply V; lia) A) as [Q0 B0].
    split; [rewrite Nat.add_succ_r; exact Q0|].
    intros [|j] N.
    + replace (i+2+0) with (S (S i)) by lia.
      exact (pay u w i old p r K P0 P1 L0 D U0).
    + replace (i+2+S j) with (S i+2+j) by lia. apply B0;lia.
Qed.
Lemma free {u w n} : safe u w n ->
  forall i, i<n+2 -> BandDue32.valid u i w None.
Proof.
  intros K i I h r a k gain z E j J B C D V Z L W. left.
  eapply K; [|exact W]. destruct h; [contradiction|]. cbn [length] in J. lia.
Qed.
Theorem fees u f w xs code :
  10<=u<5000 -> f+25<=1000 ->
  (forall i,i<=1000 -> ready u i (nth i xs init)) ->
  freight f w xs=Some code ->
  (forall j,2<=j<=f+24 -> BandDue32.valid u j w (code j)) /\
  BandLateTail32.seed u w (f+23).
Proof.
  intros U0 F0 V0.
  unfold freight. cbv zeta. set (s:=by_index (lo f) xs).
  assert (V:forall i,lo f<=i<=1000 -> ready u i (s i)).
  { intros i I. unfold s. rewrite indexed by lia. apply V0;lia. }
  destruct (seek w s (lo f) (f-lo f)) as [k|] eqn:K; [|discriminate].
  destruct (seek_ok K) as [L0 K0].
  assert (K1:lo f<=k<=f) by (unfold lo in *;lia).
  pose proof (begin_row u w k _ (proj2 U0) (V k ltac:(lia)) K0) as U1.
  set (e:=cut w s k).
  assert (D:lo f<=e<=f+1 /\ before u w e).
  { unfold e,cut. destruct (BandFilterStart32.extra w (s k) (s (S k))) eqn:E; split; try lia; auto.
    exact (extend u w k _ _ (V k ltac:(lia)) (V (S k) ltac:(lia)) U1 E). }
  destruct D as [D0 D1]. pose proof (early D1) as E0.
  assert (H0:prior u w e None) by (apply clear; exact E0).
  destruct (prices w s (f+23-e) e (row_at w s e) None) as [[ls [c|]]|] eqn:X;
    try discriminate.
  destruct (Z.leb c 10000000000) eqn:C; [|discriminate].
  injection 1 as J. subst code.
  destruct (price_ok w s (f+23-e) e None ls (Some c) u H0
    ltac:(intros; apply V; lia) X) as [Q0 G0].
  split.
  - intros j J. unfold lookup. destruct (Nat.ltb j (e+2)) eqn:Y.
    + apply Nat.ltb_lt in Y. apply (free E0); exact Y.
    + apply Nat.ltb_ge in Y. specialize (G0 (j-(e+2)) ltac:(lia)).
      replace (e+2+(j-(e+2))) with j in G0 by lia. exact G0.
  - replace (e+(f+23-e)) with (f+23) in Q0 by lia.
    exists ((amt u (f+23))*inject_Z c)%Q. split; [exact Q0|].
    apply Z.leb_le in C. rewrite Zle_Qle in C. change (inject_Z c<=10000000000)%Q in C.
    rewrite Qmult_comm. apply Qmult_le_compat_r; [assumption|].
    apply Qlt_le_weak,BandFilterBill32.uq_pos.
Qed.
End BandFilterFees32.

Module BandFilterOut32.
(* Materialize only the small moving window needed for the graph.
   The extra power entry at the left is for [prev]. *)
Import QArith ZArith Qabs Lia List Bool Uint63.
Import Series27 Cone27 Rates32 MeshPowerDefs32 BandMoney32 BandFilterCore32.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation B := BandFilter32.B.
Definition low f := Nat.max 2 (f-8).
Definition size u f :=
  (Nat.leb (f+25) 1000 && (negb (Nat.eqb u 0) || Nat.eqb f 0) &&
    (negb (Nat.ltb u 10) || Nat.leb (f+24) 32))%bool.
Lemma size_ok {u f} : size u f=true ->
  (u=O -> f=O) /\ (f+25<=1000)%nat /\ ((u<10)%nat -> (f+24<=32)%nat).
Proof.
  unfold size. rewrite !andb_true_iff,!orb_true_iff,!negb_true_iff,
    !Nat.leb_le,Nat.eqb_neq,Nat.eqb_eq,Nat.ltb_ge. lia.
Qed.

Definition window {A} start count (xs:list A) default :=
  let ys:=firstn count (skipn start xs) in
  fun j => nth (j-start) ys default.
Lemma window_ok {A} start count (xs:list A) default j :
  (start<=j<start+count)%nat -> window start count xs default j=nth j xs default.
Proof.
  unfold window. induction start in j,xs |- *.
  - rewrite Nat.sub_0_r. cbn [skipn]. induction count in j,xs |- *; [lia|].
    destruct xs,j; cbn [firstn nth]; try reflexivity. intro. apply IHcount. lia.
  - destruct j; [lia|]. destruct xs.
    + intro. cbn [skipn Nat.sub]. rewrite firstn_nil. destruct (j-start)%nat; reflexivity.
    + intro. apply (IHstart xs j). lia.
Qed.

Definition line := sample -> nat -> BandDue32.charge.
Definition local_line u w : line :=
  fun p j => SmallFee32.code u j w (BandFilterBill32.GZ w p+32)%Z.
Lemma local_ok u w p j : (u<10)%nat -> (j<=32)%nat -> ready u j p ->
  BandDue32.valid u j w (local_line u w p j).
Proof. intros U K P. apply SmallDue32.valid; [exact U|exact K|apply BandFilterGood32.slope,P]. Qed.

Definition output (p:wordrow) (xs:list sample) (w m:line) :=
  let start := low (wf p) in
  let bits := window (Nat.pred start) 34 (wp p) B in
  let rows := window start 33 xs init in
  fun j =>
    let t := rows j in
    BandBook32.Input (unbias (bits j)) (unbias (bits (Nat.pred j)))
      (unbias (xp t)) (unbias (vp t)) (cell t) (w t j) (m t j).

Definition line_ok u f w xs (l:line) :=
  forall j, (2<=j<=f+24)%nat ->
    BandDue32.valid u j w (l (nth j xs init) j).
Lemma bit_ok u p j : valid 1001 u (decode p) -> (j<=1000)%nat ->
  Qabs (q (unbias (nth j (wp p) B))-ratio u j (power u j))<=10.
Proof.
  intros V K. pose proof (fp_ok _ _ _ V j ltac:(lia)) as H0.
  cbn [decode fp] in H0. change 0%Z with (unbias B) in H0.
  rewrite map_nth in H0. exact H0.
Qed.

Lemma output_ok u p xs w m :
  valid 1001 u (decode p) -> (wf p+25<=1000)%nat ->
  (forall i, (i<=1000)%nat -> ready u i (nth i xs init)) ->
  line_ok u (wf p) true xs w -> line_ok u (wf p) false xs m ->
  forall U j, (low (wf p)<=j<=wf p+24)%nat ->
    11000000<=ratio u j (pr u U j) -> BandQuote32.data U u j (output p xs w m j).
Proof.
  intros H0 F R W M U j D K. unfold output. cbv zeta.
  unfold low in *. rewrite !window_ok by lia.
  pose proof (R j ltac:(lia)) as A. constructor.
  - apply bit_ok; [assumption|lia].
  - apply bit_ok; [assumption|lia].
  - exact (dx _ _ _ A).
  - exact (dv _ _ _ A).
  - exact (qcell _ _ _ A).
  - apply W; lia.
  - apply M; lia.
  - exact K.
Qed.

Local Notation freight := BandFilterFees32.freight.
Definition pick u f w xs : option line :=
  if Nat.ltb u 10 then Some (local_line u w)
  else option_map (fun code (_:sample) => code) (freight f w xs).
Definition pack (u:nat) (p:wordrow) xs :=
  let f := wf p in
  if (size u f && BandFilterTail32.check u f xs)%bool then
    match pick u f true xs, pick u f false xs with
    | Some w, Some m => Some (output p xs w m)
    | _, _ => None
    end
  else None.
Local Opaque BandFilterFees32.freight.
Lemma pick_ok {u f w xs l} :
  (u<5000)%nat -> (f+25<=1000)%nat -> ((u<10)%nat -> (f+24<=32)%nat) ->
  (forall i, (i<=1000)%nat -> ready u i (nth i xs init)) ->
  pick u f w xs=Some l ->
  line_ok u f w xs l /\ ((10<=u)%nat -> BandLateTail32.seed u w (f+23)%nat).
Proof.
  intros U F S0 R. unfold pick. destruct (Nat.ltb u 10) eqn:K.
  - apply Nat.ltb_lt in K. inversion 1; subst. split; [|lia].
    intros j J0. apply local_ok; [assumption|lia|apply R;lia].
  - apply Nat.ltb_ge in K. destruct (freight f w xs) as [code|] eqn:W; [|discriminate].
    inversion 1; subst. destruct (BandFilterFees32.fees u f w xs code ltac:(lia) F R W) as [T P0].
    split; [exact T|auto].
Qed.

Definition complete u p (src:nat -> BandBook32.input) :=
  (u=O -> wf p=O) /\ (wf p+25<=1000)%nat /\
  (forall j,(j<wf p)%nat -> 0<=power u j) /\
  (forall U j, (Nat.max 2 (wf p-8)<=j<=wf p+24)%nat ->
    11000000<=ratio u j (pr u U j) -> BandQuote32.data U u j (src j)) /\
  TailReady32.mask u (wf p) /\
  ((u<10)%nat -> TailReady32.small u) /\
  ((10<=u)%nat -> TailReady32.regular u (wf p)).
Lemma pack_ok u p xs src : (u<5000)%nat -> valid 1001 u (decode p) ->
  (forall i, (i<=1000)%nat -> ready u i (nth i xs init)) ->
  pack u p xs=Some src -> complete u p src.
Proof.
  intros U V R. unfold pack. cbv zeta.
  destruct (size u (wf p) && BandFilterTail32.check u (wf p) xs)%bool eqn:P;
    [|discriminate].
  apply andb_true_iff in P. destruct P as [P C].
  destruct (size_ok P) as [A [F S0]].
  destruct (pick u (wf p) true xs) as [w|] eqn:W; [|discriminate].
  destruct (pick u (wf p) false xs) as [m|] eqn:M; [|discriminate].
  injection 1 as Hsrc. subst src.
  destruct (pick_ok U F S0 R W) as [Y W0].
  destruct (pick_ok U F S0 R M) as [Z M0].
  destruct (BandFilterTail32.tail _ _ _ F R C) as [Six Q0].
  split; [exact A|]. split; [exact F|]. split; [exact (cut_ok _ _ _ V)|].
  split; [exact (output_ok u p xs w m V F R Y Z)|].
  split; [exact Six|]. split.
  - intros H0 b i I0. apply Q0. rewrite (proj2 (Nat.ltb_lt _ _) H0). exact I0.
  - intros H0 b. split; [destruct b;auto|].
    intros i I0. apply Q0. rewrite (proj2 (Nat.ltb_ge _ _) H0). exact I0.
Qed.

Definition emit u (p a b:wordrow) : option (nat -> BandBook32.input) :=
  match BandFilterRows32.samples_n 1000 p a b with
  | Some xs => pack u p xs
  | None => None
  end.

Local Opaque BandFilterRows32.samples_n.
Theorem emit_ok u p a b src :
  (u<5000)%nat ->
  valid 1001 u (decode p) ->
  valid 1001 (S u) (decode a) ->
  valid 1001 (S (S u)) (decode b) ->
  emit u p a b=Some src ->
  (u=O -> wf p=O) /\ (wf p+25<=1000)%nat /\
  (forall j,(j<wf p)%nat -> 0<=power u j) /\
  (forall U j, (Nat.max 2 (wf p-8)<=j<=wf p+24)%nat ->
    11000000<=ratio u j (pr u U j) -> BandQuote32.data U u j (src j)) /\
  TailReady32.mask u (wf p) /\
  ((u<10)%nat -> TailReady32.small u) /\
  ((10<=u)%nat -> TailReady32.regular u (wf p)).
Proof.
  intros U V W X. unfold emit.
  destruct (BandFilterRows32.samples_n 1000 p a b) as [xs|] eqn:S0; [|discriminate].
  exact (pack_ok u p xs src U V
    (BandFilterRows32.samples_n_ok 1000 u p a b xs V W X S0)).
Qed.

End BandFilterOut32.

(* #32. Certificates for all omitted coefficients. *)

Module BandFar32.
Import QArith ZArith List Uint63.
Import MeshPowerDefs32.
Definition check r :=
  let z:=unbias (hd 1099511627776%uint63 (skipn 1000 (wq r))) in
  (Z.leb (-269999990) z && Z.leb z (-240000010))%bool.
End BandFar32.

Module BandFarTrack32.
Import QArith Qabs Lqa Lia.
Import Series27 Transfer27 Cone27 Wave27 Rates32 MeshPowerDefs32 HNorm27 H27.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Notation s := (100#151).
Local Notation w := (73#100).

Record weight (d:ser) : Prop := {
  initially : 1000000000000<=d O;
  positive : forall i, 1<=d i;
  step : forall i, d i<=(11#10)*d (S i);
  small : forall i, (1000<=i)%nat -> d i<=2
}.
Definition N u p i := normal u (pr u p) i.
Definition tracks d u p x k :=
  0<=k /\ -(k*d O)<=x<=k*d O /\
  forall i, x-k*d i<=N u p i<=x+k*d i.

Lemma nadd u p r i : N u (add p r) i==N u p i+N u r i.
Proof. unfold N,normal. rewrite pr_add. unfold Qdiv. ring. Qed.
Lemma nsub u p r i : N u (sub p r) i==N u p i-N u r i.
Proof.
  assert (E: pr u (sub p r) ≡ sub (pr u p) (pr u r)) by (unfold pr;ring).
  unfold N,normal. rewrite (E _). unfold sub,add,opp,Qdiv. ring.
Qed.
Lemma nc u p z i : N u (mul (c z) p) i==z*N u p i.
Proof.
  assert (E:pr u (mul (c z) p) ≡ mul (c z) (pr u p)) by (unfold pr;ring).
  unfold N,normal. rewrite (E _),(const_mul _ _ _). unfold scale,Qdiv. ring.
Qed.
Lemma nlag u p i : N u (mul L p) (S i) == s*N u p i.
Proof.
  unfold N,normal. rewrite pr_l.
  assert (E: mass u (S i)==(151#100)*mass u i) by (unfold mass;cbn [geom];ring).
  assert (F:0<mass u i).
  { clear E. unfold mass. apply Qmult_lt_0_compat.
    - induction u; cbn [geom]; lra.
    - induction i; cbn [geom]; lra. }
  rewrite E. field. lra.
Qed.
Lemma n0 u p : N u (mul L p) O==0.
Proof.
  assert (E:pr u (mul L p) ≡ mul L (pr u p)) by (unfold pr;ring).
  unfold N,normal. rewrite (E _).
  change (4294967296*(0*pr u p O)/mass u O==0). unfold Qdiv. ring.
Qed.

Section Rules.
Variables (d:ser) (u:nat).
Hypothesis D : weight d.

Lemma equiv p r x k : p ≡ r -> tracks d u p x k -> tracks d u r x k.
Proof.
  intros E (K & B & P). split; [exact K|]. split; [exact B|].
  intros i. specialize (P i). unfold N,normal in *.
  rewrite (pr_eq _ _ _ E i) in P. exact P.
Qed.

Lemma plus {p r x y k h} : tracks d u p x k -> tracks d u r y h ->
  tracks d u (add p r) (x+y) (k+h).
Proof.
  intros (K & B & P) (L & C0 & Q0). split;[lra|]. split;[split;lra|].
  intro i. rewrite nadd. specialize (P i). specialize (Q0 i). split; lra.
Qed.
Lemma minus p r x y k h : tracks d u p x k -> tracks d u r y h ->
  tracks d u (sub p r) (x-y) (k+h).
Proof.
  intros (K & B & P) (L & C0 & Q0). split;[lra|]. split;[split;lra|].
  intro i. rewrite nsub. specialize (P i). specialize (Q0 i). split; lra.
Qed.
Lemma scale_err z x y r :
  x-r<=y<=x+r -> z*x-Qabs z*r<=z*y<=z*x+Qabs z*r.
Proof.
  intro A. destruct (Qlt_le_dec z 0) as [Z|Z].
  - rewrite Qabs_neg by lra. split;nra.
  - rewrite Qabs_pos by lra. split;nra.
Qed.
Lemma times p x k z : tracks d u p x k ->
  tracks d u (mul (c z) p) (z*x) (Qabs z*k).
Proof.
  intros (K & B & P). split;[apply Qmult_le_0_compat; [apply Qabs_nonneg|assumption]|].
  split.
  - pose proof (scale_err z 0 x (k*d O) ltac:(lra)). split;lra.
  - intro i. rewrite nc. pose proof (scale_err z x _ _ (P i)). split;lra.
Qed.
Lemma lag p x k : tracks d u p x k -> tracks d u (mul L p) (s*x) (w*k).
Proof.
  intros (K & B & P). pose proof (positive _ D O).
  split; [lra|]. split; [split;nra|]. intros [|i].
  - rewrite n0. split;nra.
  - rewrite nlag. specialize (P i). pose proof (step _ D i).
    pose proof (positive _ D (S i)). split;nra.
Qed.

Lemma integrate {p x} k :
  tracks d u p x k -> tracks d u (mul (geom 1) p) ((151#51)*x) (4*k).
Proof.
  intros (K & B & P). pose proof (positive _ D O).
  split; [lra|]. split; [split;nra|].
  assert (G: (geom 1*p ≡ p+L*(geom 1*p))%fps).
  { transitivity (((one-L)*geom 1)*p+L*(geom 1*p))%fps; [ring|].
    assert (A:((one-L)*geom 1 ≡ one)%fps) by exact (geometric 1).
    rewrite A. ring. }
  set (r:=mul (geom 1) p) in *.
  assert (E : forall j, N u r j==N u p j + N u (mul L r) j).
  { intro j. rewrite <-nadd. unfold N,normal. rewrite (pr_eq _ _ _ G j). reflexivity. }
  intro i. induction i as [|i IH].
  - rewrite E, n0. specialize (P O). split;nra.
  - rewrite E,nlag. specialize (P (S i)). pose proof (step _ D i).
    pose proof (positive _ D (S i)). split;nra.
Qed.
End Rules.
End BandFarTrack32.

Module BandFarSeed32.
(* Continue the finite rows by a contraction in the 1.1-weighted
   sup norm, then integrate the first differences of each projection. *)
Import QArith Qabs ZArith Lqa Lia.
Import Series27 Transfer27 Cone27 Wave27 D27 HNorm27 Scale27 MidDefs27
  Series32 Rates32 MeshDefs32 Contract32 MeshPowerDefs32.

Import BandFarTrack32 MeshBeyond32.
Local Open Scope Q_scope.
Local Notation w := (11#10).
Local Notation h := (19#20).
Local Notation pole := GlueNorm27.pole.

Definition normalized u :=
  forall i,(i<1001)%nat ->
    Qabs (power u i)*geom w i <= (1#50000000)*geom w 1000*mass u i.

Lemma base u : (u<=5000)%nat -> normalized u ->
  forall j, Qabs (dx (pr u one) (S j)-dx (pr u one) j)*geom w (S j)<=
    3*allowance u.
Proof.
  intros U A j.
  assert (P:0<=allowance u).
  { unfold allowance. apply Qmult_le_0_compat.
    - apply Qmult_le_0_compat; [lra|apply Qlt_le_weak,geom_strict;lra].
    - apply Qlt_le_weak,geom_strict;lra. }
  pose proof (extend u _ U P (fun i N0=>pow_seed u i (A i N0))) as C0.
  assert (E:(dx (pole*test)*dx (power u))%fps ≡ dx (pole*pr u one)%fps).
  { unfold dx,pr. rewrite <-dilate_mul. apply dilate_mor. ring. }
  pose proof (conv (dx (pole*test)%fps) (dx (power u)) _ (S j)
    (fun i _ => C0 i)) as T.
  rewrite (E _) in T.
  assert (M:dx (pole*pr u one)%fps (S j)==dx (pr u one) (S j)-dx (pr u one) j).
  { unfold dx,dilate. rewrite GlueNorm27.unpole. cbn [geom]. ring. }
  rewrite M in T. eapply Qle_trans; [exact T|].
  apply Qmult_le_compat_r;[apply filtered|exact P].
Qed.

Lemma project u i :
  N u one i * geom h u == 4294967296 * dx (pr u one) i.
Proof.
  unfold N,normal,mass,dx,dilate.
  pose proof (geom_strict h u ltac:(lra)).
  pose proof (geom_strict (151#100) i ltac:(lra)).
  pose proof (inverse i).
  transitivity (4294967296*pr u one i*(geom (100#151) i*geom (151#100) i)/geom (151#100) i).
  - rewrite inverse. field;lra.
  - field;lra.
Qed.

Lemma slope u : (u<=5000)%nat -> normalized u ->
  forall i, Qabs (N u one (S i)-N u one i)*geom w (S i)<=260*geom w 1000.
Proof.
  intros U A i. pose proof (geom_strict h u ltac:(lra)) as GU.
  pose proof (geom_strict w 1000%nat ltac:(lra)).
  pose proof (base u U A i) as B0. unfold allowance in B0.
  apply (proj1 (Qmult_le_r _ _ _ GU)).
  assert (F:Qabs (N u one (S i)-N u one i)*geom h u==
    4294967296*Qabs (dx (pr u one) (S i)-dx (pr u one) i)).
  { transitivity (Qabs ((N u one (S i)-N u one i)*geom h u)).
    - rewrite Qabs_Qmult,(Qabs_pos _ (Qlt_le_weak _ _ GU)). reflexivity.
    - assert (D:(N u one (S i)-N u one i)*geom h u==
        4294967296*(dx (pr u one) (S i)-dx (pr u one) i)).
      { pose proof (project u (S i)). pose proof (project u i). lra. }
      rewrite D,Qabs_Qmult. reflexivity. }
  rewrite Qmult_comm in F.
  assert (R:0<=geom w 1000*geom h u) by (apply Qmult_le_0_compat;lra).
  eapply Qle_trans with (y:=(geom h u*Qabs (N u one (S i)-N u one i))*geom w (S i)).
  - apply Qle_lteq. right. ring.
  - rewrite F. lra.
Qed.
End BandFarSeed32.

Module BandFarA32.
Import QArith Qabs Lqa Lia.
Import Series27 Transfer27 Cone27 Wave27 Rates32 MeshPowerDefs32 HNorm27 H27 BandFarTrack32.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Notation w := (73#100).
Local Notation s := (100#151).

Lemma nm u i g p :
  N u (mul g p) i == g O*N u p i + N u (L*(tail g*p))%fps i.
Proof.
  assert (F : g ≡ (c (g O)+L*tail g)%fps).
  { rewrite delay_mul. intros [|j]; [change (g O==g O+0)|change (g (S j)==0+g (S j))]; ring. }
  assert (E : (g*p ≡ c (g O)*p+L*(tail g*p))%fps).
  { rewrite F at 1. ring. }
  rewrite <-nc,<-nadd. unfold N,normal. rewrite (pr_eq _ _ _ E i). reflexivity.
Qed.

Lemma mult {d u} i p k :
  weight d -> 0<=k -> (forall j, (j<=i)%nat -> Qabs (N u p j)<=k*d j) ->
  forall g, Qabs (N u (mul g p) i)<=norm w (S i) g*(k*d i).
Proof.
  intros D K A. induction i as [|i IH]; intro g; rewrite nm.
  - rewrite n0, Qplus_0_r,Qabs_Qmult.
    change (Qabs (g O)*Qabs (N u p O)<=(Qabs (g O)+w*0)*(k*d O)).
    pose proof (mul_le_l _ _ _ (Qabs_nonneg (g O)) (A O (le_n _))). lra.
  - rewrite nlag. eapply Qle_trans; [apply Qabs_triangle|].
    rewrite !Qabs_Qmult. change (Qabs s) with s.
    specialize (IH ltac:(intros;apply A;lia) (tail g)).
    pose proof (mul_le_l _ _ _ (Qabs_nonneg (g O)) (A (S i) (le_n _))).
    assert (U:s*(k*d i)<=w*(k*d (S i))).
    { pose proof (step _ D i). pose proof (positive _ D (S i)). nra. }
    pose proof (mul_le_l _ _ _ (norm_pos w ltac:(lra) (S i) (tail g)) U).
    change (norm w (S (S i)) g) with (Qabs (g O)+w*norm w (S i) (tail g)). lra.
Qed.

Definition B := (c (1#2) + delay (c (-11#40) + c (1#2)*a)%fps)%fps.

Lemma constant_bound n b : norm w n (c b)<=Qabs b.
Proof.
  destruct n; [apply Qabs_nonneg|].
  assert (F:norm w n (tail (c b))==0).
  { change (norm w n (fun _=>0)==0). induction n;[reflexivity|].
    change (0+w*norm w n (fun _=>0)==0). lra. }
  change (Qabs b+w*norm w n (tail (c b))<=Qabs b). lra.
Qed.
Lemma B_bound i : norm w (S i) B<=23#20.
Proof.
  assert (A:norm w i a<=6#5).
  { assert (U:forall j p, norm w j p<=norm (5#6) j p).
    { induction j as [|j IH];intro p;[apply Qle_refl|]. cbn [norm].
      specialize (IH (tail p)). pose proof (norm_pos w ltac:(lra) j (tail p)). lra. }
    eapply Qle_trans; [apply U|apply a_norm_56]. }
  unfold B. rewrite const_mul.
  eapply Qle_trans;[apply norm_add;lra|]. rewrite norm_delay.
  pose proof (norm_add w ltac:(lra) i (c (-11#40)) (scale (1#2) a)) as N0.
  rewrite norm_scale in N0. change (Qabs (1#2)) with (1#2) in N0.
  pose proof (constant_bound i (-11#40)). pose proof (constant_bound (S i) (1#2)).
  change (Qabs (-11#40)) with (11#40) in *. change (Qabs (1#2)) with (1#2) in *. lra.
Qed.

Definition residual p :=
 (c (-1#5)*p + c (19#40)*(L*p) - c (209#800)*(L*(L*p)))%fps.
Definition delta p := (a*p-c (19#20)*p)%fps.

Lemma recenter p : delta p ≡ (residual p+L*(B*delta p))%fps.
Proof.
  unfold delta,residual,B. rewrite <- delay_mul.
  transitivity (a*p-c (19#20)*p-
    (HAlg27.D*a-(c (3#4)+c (1#2)*L*L*a*a))*p)%fps.
  - rewrite HAlg27.quadratic. ring.
  - unfold HAlg27.D. ring.
Qed.

Section Approx.
Variables (d:ser) (u:nat) (p:ser) (x k:Q).
Hypothesis D:weight d.
Hypothesis P:tracks d u p x k.
Hypothesis X: -(500000000)<=x<=500000000.

Lemma residual_ok i :
  Qabs (N u (residual p) i)<=(4400+(7#10)*k)*d i.
Proof.
  pose proof (lag _ _ D _ _ _ P) as T1.
  pose proof (lag _ _ D _ _ _ T1) as T2.
  unfold residual. apply Qabs_Qle_condition.
  rewrite nsub,nadd,!nc.
  destruct P as (K & _ & L0). specialize (L0 i).
  destruct T1 as (_ & _ & L1). specialize (L1 i).
  destruct T2 as (_ & _ & L2). specialize (L2 i).
  pose proof (positive _ D i). split;nra.
Qed.

Lemma delta_ok i : Qabs (N u (delta p) i)<=(5*k+40000)*d i.
Proof.
  pose proof (proj1 P) as K.
  induction i as [i IH] using lt_wf_ind.
  assert (E : N u (delta p) i==N u (residual p) i+N u (L*(B*delta p))%fps i).
  { rewrite <-nadd. unfold N,normal. rewrite (pr_eq _ _ _ (recenter p) i). reflexivity. }
  rewrite E. eapply Qle_trans; [apply Qabs_triangle|].
  pose proof (residual_ok i). pose proof (positive _ D i).
  destruct i as [|i].
  - rewrite n0. change (Qabs 0) with 0. nra.
  - rewrite nlag,Qabs_Qmult. change (Qabs s) with s.
    pose proof (mult i _ (5*k+40000) D ltac:(lra)
      (fun j J => IH j ltac:(lia)) B) as T.
    pose proof (step _ D i).
    pose proof (positive _ D i).
    assert (R : norm w (S i) B*((5*k+40000)*d i) <= (23#20)*((5*k+40000)*d i)).
    { apply Qmult_le_compat_r; [exact (B_bound i)|nra]. }
    nra.
Qed.

Theorem times_a : tracks d u (mul a p) ((19#20)*x) (6*k+40000).
Proof.
  destruct P as (K & E & F). split;[lra|]. split.
  - pose proof (positive _ D O). split;nra.
  - intro i. specialize (F i).
    pose proof (delta_ok i) as T. apply Qabs_Qle_condition in T.
    unfold delta in T. rewrite nsub,nc in T. pose proof (positive _ D i). split;nra.
Qed.
End Approx.
End BandFarA32.

Module BandFarEval32.
Import QArith Qabs Lqa Lia.
Import Series27 Transfer27 Cone27 Low27 Wave27 Series32 Rates32 Ledger32
  BandFarTrack32 BandFarA32.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Notation w := (73#100).
Local Notation s := (100#151).

Section Eval.
Variables (d:ser) (u:nat) (x:Q).
Hypothesis D:weight d.
Hypothesis R: -270000000<=x<= -240000000.
Hypothesis T:tracks d u one x 3000.

Definition area b := tracks d u b.

Lemma Hmul {p y} k : area p y k -> -500000000<=y<=500000000 ->
  area (mul H p) (s*((3#2)*y-(19#20)*y)) (w*((3#2)*k+(6*k+40000))).
Proof.
  intros A F. eapply equiv with (p:=(L*(c (3#2)*p-a*p))%fps).
  - assert (V:(H ≡ L*(c (3#2)-a))%fps) by (rewrite delay_mul; reflexivity).
    rewrite V. ring.
  - apply lag; [exact D|]. apply minus; [apply times; exact A|apply times_a; auto].
Qed.

Lemma Gmul wait :
  exists y k, -101000000<=y<= -80000000 /\ k<=50000 /\
    area (diff (axis wait)) y k.
Proof.
  destruct wait.
  - exists (x-s*x),(3000+w*3000). split;[split;lra|]. split;[lra|].
    eapply equiv with (p:=(one-L*one)%fps).
    + unfold diff,axis. ring.
    + apply minus; [exact T|apply lag; auto].
  - exists (x-s*((19#20)*x)),(3000+w*(6*3000+40000)).
    split;[split;lra|]. split;[lra|].
    eapply equiv with (p:=(one-L*(a*one))%fps).
    + unfold diff,axis. ring.
    + apply minus; [exact T|apply lag; [exact D|apply times_a;auto;lra]].
Qed.

Lemma Jmul {p y} k : area p y k -> -101000000<=y<= -80000000 -> k<=50000 ->
  exists z h, -6500000000<=z /\ h<=100000000 /\ area (mul J p) z h.
Proof.
  intros A F K.
  pose proof (times_a _ _ _ _ _ D A ltac:(lra)) as B.
  pose proof (plus _ _ (times _ _ _ _ _ (3#2) A)
      (times _ _ _ _ _ 3 B)) as G.
  pose proof (lag _ _ D _ _ _ G) as J1.
  pose proof (lag _ _ D _ _ _ J1) as J2.
  pose proof (minus _ _ _ _ _ _ _ _ (minus _ _ _ _ _ _ _ _
      (times _ _ _ _ _ 12 A) J1) J2) as P.
  pose proof (integrate _ _ D _ (integrate _ _ D _ P)) as L0.
  change (Qabs (3#2)) with (3#2) in L0. change (Qabs 3) with 3 in L0.
  change (Qabs 12) with 12 in L0.
  eexists; eexists. split;[|split; [|eapply equiv; [|exact L0]]].
  1,2:lra.
  transitivity (geom 1*geom 1*(c 12-c (3#2)*L-c (3#2)*L*L-
                    (c 3*L+c 3*L*L)*a)*p)%fps; [ring|].
  change (c 12-c (3#2)*L-c (3#2)*L*L-(c 3*L+c 3*L*L)*a)%fps
    with Series32.Jnumer.
  rewrite <- Series32.J_num.
  assert (E:((one-L)*geom 1 ≡ one)%fps) by exact (geometric 1).
  transitivity (((one-L)*geom 1)*((one-L)*geom 1)*J*p)%fps;
    [ring|rewrite E;ring].
Qed.
End Eval.
End BandFarEval32.

Module BandFarFee32.
Import QArith Qabs Lqa Lia.
Import Series27 Transfer27 Cone27 Low27 Wave27 Series32 Rates32 Ledger32
  BandFarTrack32 BandFarA32.

Import BandFarEval32 MeshPowerDefs32.
Local Open Scope Q_scope.
Local Notation c := constant.

Definition box u i p := -300000000<=N u p i<=300000000.
Lemma upper d u p y k i : weight d -> tracks d u p y k ->
  -290000000<=y<=290000000 -> k<=5000000 ->
  (1000<=i)%nat -> box u i p.
Proof.
  intros D (A & _ & T) Y K I. specialize (T i).
  pose proof (small _ D _ I). split;nra.
Qed.

Section Fees.
Variables (d:ser) (u:nat) (x:Q).
Hypothesis D:weight d.
Hypothesis R: -270000000<=x<= -240000000.
Hypothesis T:tracks d u one x 3000.

Lemma all i : (1000<=i)%nat ->
  box u i one /\ box u i H /\ box u i a /\ box u i (mul H a) /\
  box u i (mul C a) /\ box u i V.
Proof.
  intro I. pose proof (Hmul _ _ D _ T ltac:(lra)) as HM.
  pose proof (times_a _ _ _ _ _ D T ltac:(lra)) as AM.
  assert (A:tracks d u a ((19#20)*x) (6*3000+40000))
    by (eapply equiv; [|exact AM];ring).
  pose proof (Hmul _ _ D _ A ltac:(lra)) as HA.
  pose proof (plus _ _ (minus _ _ _ _ _ _ _ _ A (lag _ _ D _ _ _ A))
      (lag _ _ D _ _ _ HA)) as CA.
  pose proof (lag _ _ D _ _ _ (minus _ _ _ _ _ _ _ _ T HM)) as VM.
  split; [eapply upper;[exact D|exact T|lra|lra|exact I]|].
  split; [eapply upper;[exact D|eapply equiv; [|exact HM];ring|lra|lra|exact I]|].
  split; [eapply upper;[exact D|exact A|lra|lra|exact I]|].
  split; [eapply upper;[exact D|exact HA|lra|lra|exact I]|].
  split.
  - assert (E:(C ≡ one-L+L*H)%fps) by (rewrite delay_mul;reflexivity).
    eapply upper; [exact D|eapply equiv;[|exact CA];rewrite E;ring|lra|lra|exact I].
  - eapply upper;[exact D|eapply equiv;[|exact VM];unfold V;ring|lra|lra|exact I].
Qed.

Lemma wait i l : (1000<=i)%nat -> l=0 \/ l=1 -> -4050000000<=N u (EW l) i.
Proof.
  intros I L0. destruct (all _ I) as (O0 & O1 & O2 & O3 & O4 & _).
  assert (R0: EW l ≡
    (c (tau l)*one+c 2*H+c (5*l)*a-c l*(H*a)-c (1-2*l)*(C*a))%fps)
    by (unfold EW;ring).
  assert (R1:forall p q, p ≡ q -> N u p i==N u q i).
  { intros p q E. unfold N,normal. rewrite (pr_eq _ _ _ E i). reflexivity. }
  rewrite (R1 _ _ R0), !nsub, !nadd, !nc.
  unfold box,tau in *. destruct L0 as [->| ->]; lra.
Qed.
Lemma prepay i e : (1000<=i)%nat -> Prepay e -> -3750000000<=N u e (S i).
Proof.
  intro I. destruct (all _ I) as (_ & _ & O2 & O3 & O4 & _).
  destruct (all (S i) ltac:(lia)) as (P0 & _ & _ & _ & _ & P5).
  assert (R1:forall p q, p ≡ q -> N u p (S i)==N u q (S i)).
  { intros p q E. unfold N,normal. rewrite (pr_eq _ _ _ E (S i)). reflexivity. }
  assert (K:forall l, l=0 \/ l=1 -> -3750000000<=N u (ER l) (S i)).
  { intros l L0.
    assert (R0 : ER l ≡ (c (tau l)*one+
      L*(c (5*l-2)*a-c l*(H*a)+c (2*l)*(C*a))+c 2*V)%fps)
      by (unfold ER;ring).
    rewrite (R1 _ _ R0), !nadd, nlag, nadd,nsub,!nc.
    unfold box,tau in *. destruct L0 as [->| ->]; lra. }
  intros [| |]; [|apply K;auto|apply K;auto].
  assert (E:zero ≡ (one-one)%fps) by ring.
  rewrite (R1 _ _ E),nsub. lra.
Qed.

Lemma fee i b E : (1000<=i)%nat -> Delete b E -> -8000000000<=N u E (S i).
Proof.
  intros I0 [e F|].
  - destruct F as [g L0|g L0]; rewrite nadd;
      pose proof (prepay i _ I0 L0);
      [pose proof (wait (S i) 0 ltac:(lia) ltac:(auto))|
       pose proof (wait (S i) 1 ltac:(lia) ltac:(auto))];lra.
  - destruct (all (S i) ltac:(lia)) as (_ & _ & B & _). unfold EM,box in *.
    rewrite nc. lra.
Qed.
End Fees.
End BandFarFee32.

Module BandFarWindow32.
Import QArith Qabs Lia Lqa.
Import Series27 Wave27 BandFarTrack32.
Local Open Scope Q_scope.
Local Notation w := (11#10).
Definition d m i := 1+geom w m/geom w i.
Lemma strict i : 0<geom w i.
Proof. induction i;cbn [geom];lra. Qed.
Lemma grow {i j} : (i<=j)%nat -> geom w i<=geom w j.
Proof. induction 1;[apply Qle_refl|]. pose proof (strict m). cbn [geom]. lra. Qed.
Lemma d_pos m i : 1<=d m i.
Proof.
  pose proof (strict i). pose proof (strict m).
  unfold d,Qdiv. pose proof (Qinv_lt_0_compat _ H0). nra.
Qed.
Lemma d_step m i : d m i <= w*d m (S i).
Proof.
  pose proof (strict i). unfold d. cbn [geom].
  assert (E:geom w m/geom w i==w*(geom w m/(w*geom w i))) by (field;lra). lra.
Qed.
Lemma d_small m i : (m<=i)%nat -> d m i<=2.
Proof.
  intro J. assert (geom w m/geom w i<=1).
  { apply Qle_shift_div_r; [apply strict|pose proof (grow J);lra]. }
  unfold d. lra.
Qed.
Lemma d_weight : weight (d 1000%nat).
Proof.
  constructor.
  - vm_compute. discriminate.
  - apply d_pos.
  - apply d_step.
  - exact (d_small _).
Qed.

Section Difference.
Variables (p:ser) (m:nat).
Hypothesis inc : forall i,Qabs (p (S i)-p i)*geom w (S i)<=260*geom w m.
Definition dev i := (p i-p m)*geom w i.
Lemma next i : -(260*geom w m)<=dev (S i)-w*dev i<=260*geom w m.
Proof.
  pose proof (inc i) as inc0. rewrite <- (Qabs_pos (geom w (S i)) (Qlt_le_weak _ _ (strict _))) in inc0 at 1.
  rewrite <- Qabs_Qmult in inc0. apply Qabs_Qle_condition in inc0.
  unfold dev. cbn [geom] in *. split;lra.
Qed.
Lemma before i : (i<=m)%nat ->
  Qabs (dev i)<=3000*(geom w m-geom w i).
Proof.
  intro I. remember (m-i)%nat as k. induction k as [|k IHI] in i,I,Heqk |- *.
  - replace i with m by lia. unfold dev. setoid_replace (p m-p m) with 0 by ring.
    rewrite Qmult_0_l. change (Qabs 0) with 0. lra.
  - specialize (IHI (S i) ltac:(lia) ltac:(lia)). apply Qabs_Qle_condition in IHI. apply Qabs_Qle_condition.
    pose proof (next i). cbn [geom] in IHI. pose proof (strict m). split;lra.
Qed.
Lemma after i : (m<=i)%nat ->
  Qabs (dev i)<=3000*(geom w i-geom w m).
Proof.
  induction 1 as [|i I IH].
  - unfold dev. setoid_replace (p m-p m) with 0 by ring.
    rewrite Qmult_0_l. change (Qabs 0) with 0. lra.
  - apply Qabs_Qle_condition in IH. apply Qabs_Qle_condition.
    pose proof (next i). cbn [geom]. pose proof (strict m). split;lra.
Qed.
Lemma bound i :
  p m-3000*d m i<=p i<=p m+3000*d m i.
Proof.
  pose proof (strict i) as I. pose proof (strict m).
  assert (A : Qabs (dev i)<=3000*(geom w i+geom w m)).
  { destruct (le_dec i m).
    - pose proof (before i ltac:(lia)); lra.
    - pose proof (after i ltac:(lia)); lra. }
  apply Qabs_Qle_condition in A. unfold dev in A.
  assert (D:d m i*geom w i==geom w i+geom w m) by (unfold d;field;lra).
  split;apply (proj1 (Qmult_le_r _ _ _ I));lra.
Qed.
End Difference.
End BandFarWindow32.

Module BandFarProof32.
Import QArith Qabs ZArith List Lia Lqa Uint63.
Import Series27 Cone27 Transfer27 Wave27 Rates32 Series32 Ledger32
  MeshPowerDefs32 BandLateDefs32 BandLateTail32 BandFarTrack32
  BandFarEval32 BandFarFee32 BandFarWindow32.
Local Open Scope Q_scope.
Local Notation q := inject_Z.

Lemma get i l :
  unbias (hd 1099511627776%uint63 (skipn i l))=nth i (map unbias l) 0%Z.
Proof. induction i as [|i IH] in l|-*; destruct l; try reflexivity. apply IH. Qed.

Lemma anchor u r : valid 1001 u (decode r) -> BandFar32.check r = true ->
  -270000000<=N u one 1000%nat<= -240000000.
Proof.
  intros V K. unfold BandFar32.check in K. rewrite get in K.
  apply Bool.andb_true_iff in K. destruct K as [B C0].
  apply Z.leb_le in B. apply Z.leb_le in C0. rewrite Zle_Qle in B,C0.
  pose proof (qp_ok _ _ _ V 1000%nat ltac:(lia)) as X. apply Qabs_Qle_condition in X.
  change (q (-269999990)) with (-269999990) in B.
  change (q (-240000010)) with (-240000010) in C0.
  assert (E : pr u one ≡ mul test (power u)) by (unfold pr;ring).
  assert (F : N u one 1000%nat == normal u (mul test (power u)) 1000%nat).
  { unfold N,normal. rewrite (E _). reflexivity. }
  change (map unbias (wq r)) with (qp (decode r)) in B,C0.
  rewrite F. split;lra.
Qed.

Lemma factor u i p :
  pr u p i == N u p i * BandDue32.unit u i.
Proof.
  unfold N,normal. change (BandDue32.unit u i) with (mass u i/4294967296).
  assert (P:0<mass u i).
  { unfold mass. apply Qmult_lt_0_compat.
    - induction u;cbn [geom];lra.
    - induction i;cbn [geom];lra. }
  field;lra.
Qed.
Lemma unit_pos u i : 0<=BandDue32.unit u i.
Proof.
  unfold BandDue32.unit. apply Qle_shift_div_l; [lra|].
  rewrite Qmult_0_l. apply Qmult_le_0_compat.
  - induction u;cbn [geom];lra.
  - induction i;cbn [geom];lra.
Qed.

Lemma ready {d u x} : weight d -> -270000000<=x<= -240000000 ->
  tracks d u one x 3000 -> forall w i, (1000<i)%nat -> quiet u w i.
Proof.
  intros D X T0 w [|i] I;[lia|].
  destruct (Gmul d u x D X T0 w) as (y & k & Y & K & G0).
  pose proof (Hmul _ _ D _ G0 ltac:(lra)) as H0.
  destruct (Jmul _ _ D _ G0 Y K) as (z & h & Z & L0 & A0).
  unfold quiet,G,T,JG. cbv zeta.
  pose proof (small _ D (S i) ltac:(lia)) as DS.
  pose proof (positive _ D (S i)) as DP.
  pose proof (unit_pos u (S i)) as UP.
  destruct G0 as (R0 & _ & G1).
  destruct H0 as (R1 & _ & H1).
  destruct A0 as (R2 & _ & A1).
  specialize (G1 (S i)). specialize (H1 (S i)). specialize (A1 (S i)).
  split.
  - rewrite factor. split;apply Qmult_le_compat_r;nra.
  - split.
    + rewrite (pr_eq _ _ _ (comm _ _) _),factor. split;apply Qmult_le_compat_r;nra.
    + split.
      * rewrite (pr_eq _ _ _ (comm _ _) _),factor. apply Qmult_le_compat_r;nra.
      * intros E A2. rewrite factor. apply Qmult_le_compat_r;[|auto].
        exact (fee d u x D X T0 i _ _ ltac:(lia) A2).
Qed.

Theorem far u r : (u<=5000)%nat -> valid 1001 u (decode r) ->
  BandFar32.check r=true -> BandFarSeed32.normalized u ->
  forall w i, (1000<i)%nat -> quiet u w i.
Proof.
  intros U R C0 A. pose proof (anchor u r R C0) as T0.
  apply (ready d_weight T0). split; [lra|]. split.
  - pose proof (initially _ d_weight). split;lra.
  - exact (bound (N u one) 1000%nat (BandFarSeed32.slope u U A)).
Qed.

End BandFarProof32.

Module BandSource32.
Import QArith ZArith Lia List.
Import Series27 Cone27 MeshPowerDefs32 BandGraphDefs32 BandRows32.
Local Open Scope nat_scope.
Local Notation U := HRoot27.U.
Local Notation p := MeshMasks32.qx.

Definition source : BandSourcePack32.driver :=
  BandSourcePack32.pack BandFilterOut32.emit BandFar32.check.

Theorem source_ok g u r a b src :
  good g p -> Pass U -> u<5000 ->
  valid 1001 u (decode r) ->
  valid 1001 (S u) (decode a) ->
  valid 1001 (S (S u)) (decode b) ->
  source u r a b=Some src -> BandWalk32.source_ok g p U u (wf r) src.
Proof.
  exact (BandSourcePack32.pack_ok BandFilterOut32.emit BandFar32.check
           BandFilterOut32.emit_ok BandFarProof32.far g u r a b src).
Qed.
End BandSource32.
