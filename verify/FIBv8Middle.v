(* Interval interpolation from 4800 to ten million. *)
From Coq Require QArith ZArith Qabs List Lqa Lia Uint63 Qround.
From BusyCoq Require Helper.
From BusyCoq Require Import FIBv8Scan FIBv8Root FIBv8Large.

Module MidDefs27.
Import QArith ZArith Qabs List.
Import Series27 Transfer27 Cone27 Wave27 D27 Angular27 Energy27 Cases27.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Open Scope fps_scope.

(* sqrt(1/(1-tL)), with central-binomial recurrence. *)
Fixpoint bin (t:Q) (j:nat) : Q :=
  match j with
  | O => 1
  | S i => (t*(2*qn i+1)/(2*qn (S i))*bin t i)%Q
  end.
Definition root t := (one-c t*L)*bin t.
Definition dx := dilate (100#151).
Definition b6 k := Nat.eqb k 6.
Definition special (k:nat) (p:ser) := if b6 k then p else one.
Definition R k := bin (3#2) * special k
  ((one-L)*(one-c (6#5)*L)*geom (247#200)).
Definition Qinv k := root (150#151) * special k
  (geom (100#151)*geom (120#151)*(one-c (247#302)*L)).
Definition source b k := dx (test*D0 b k)*Qinv k.
Definition disk x := c x*L*geom x.
Definition adj k := if b6 k then disk (247#300)-disk (2#3)-disk (4#5) else zero.
Definition W k := dilate (150#151) (c (1#2)*disk 1+adj k).
Definition force u k := one+form (c (qn u)*Angular27.v-c (1#2)*disk 1+adj k).
Local Close Scope fps_scope.

(* Targets for MidBase27. *)
Definition log_R := forall k, theta (dx (R k)) ≡ mul (W k) (dx (R k)).
Definition src := forall b k, mul (dx (R k)) (source b k) ≡ dx (mul test (D0 b k)).
Definition fire := forall u k, strong (force u k) -> pos (mul (power u) (R k)).
(* Target for MidEnergy27. *)
Definition energy := forall u k, (4000<=u)%nat -> strong (force u k).
(* Target for MidTail27. *)
Definition tails := forall b k, b=one \/ b=a -> (k<8)%nat ->
  forall j, (200<=j)%nat -> -(1#200)<=source b k j<= -(3#4000).
(* Target for MidTable27. *)
Definition near (zs:list Z) (p:ser) := forall j, (j<200)%nat ->
  Qabs (inject_Z (nth j zs 0%Z)-100000000000000000000*p j)<=2.
Definition table (zs:bool->nat->list Z) := forall (t:bool) k, (k<8)%nat ->
  near (zs t k) (source (if t then a else one) k).
End MidDefs27.

Module MidInt27.
Import QArith ZArith Qabs List.
Import Series27 D27 HNorm27 HRational27 Range27 Cases27 MidDefs27.
Local Open Scope Q_scope.

Definition cap (k:nat):Q :=
  match k with 0%nat | 7%nat => 1#800 | _ => 3#4000 end.
Definition side (h:Q) k (A:ser) :=
  (forall i, 0<=A i<=100) /\
  if late k then
    ((forall i, (30<=i)%nat -> A i==0) /\ h*norm 1 130 A<=6*cap k) \/
    ((forall i, (130<=i)%nat -> A i==0) /\ h*norm 1 130 A<=3*cap k)
  else forall i, (130<=i)%nat -> A i==100.

Definition residual (h c:Q) k (A S0:ser) j :=
  0<=sg (late k)*((lam0+h*(c-qn j))*A j - mul V A j - h*mul (W k) A j - S0 j).

Definition beyond := forall (h c:Q) k (A S0:ser),
  0<h -> c<=8 -> side h k A ->
  (forall j, (200<=j)%nat -> -(1#200)<=S0 j<= -cap k) ->
  forall j, (200<=j)%nat -> residual h c k A S0 j.
End MidInt27.

Module HMiddle27.
(* Uniform tail of the interpolated dual; the first 70 coefficients of
   V see only the flat part of A once the requested index reaches 200. *)
Import QArith Qabs ZArith Lqa Lia List.
Import Series27 Wave27 D27 Cone27 Lift27 Aim27 IntPoly27 Range27
  Gauge27 HNorm27 Cases27 MidDefs27.
Local Open Scope Q_scope.

Definition vr := read (1#100000000000000000000000000000000) (firstn 70 vz).
Lemma rem : N (sub V vr) (3#1000000000000000000).
Proof.
  assert (B:N (sub v0 vr) (25#10000000000000000000)).
  { assert (R:sub v0 vr ≡
       read (1#100000000000000000000000000000000) (subtr vz (firstn 70 vz))).
    { unfold v0, vr, read. rewrite <- !const_mul,raw_diff. ring. }
    rewrite R. unfold N. apply bound;[lra|vm_compute;discriminate]. }
  assert (E:sub V vr ≡ add (sub V v0) (sub v0 vr)) by ring.
  rewrite E. eapply weaken;[apply (n_sum _ _ _ _ v_err B)|lra].
Qed.

Lemma abs_product p A j b :
  (forall i, 0<=A i<=b) ->
  Qabs (mul p A j) <= b*norm 1 (S j) p.
Proof.
  intro U. induction j in p|-*.
  - specialize (U O). cbn [mul norm].
    rewrite Qabs_Qmult,(Qabs_pos (A O)) by lra. pose proof (Qabs_nonneg (p O)). nra.
  - specialize (IHj (tail p)). specialize (U (S j)).
    cbn [mul]. eapply Qle_trans;[apply Qabs_triangle|].
    rewrite Qabs_Qmult,(Qabs_pos (A (S j))) by lra. pose proof (Qabs_nonneg (p O)).
    cbn [norm] in IHj|-*. nra.
Qed.

Fixpoint total (p:vec):Z :=
  match p with nil=>0%Z | x::t=>(x+total t)%Z end.
Lemma flat_mul p (A:ser) j b :
  (forall i, (130<=i)%nat -> A i==b) ->
  (130+length p<=j)%nat -> mul (raw p) A j==inject_Z (total p)*b.
Proof.
  intros U J. induction p as [|x t IH] in j,J|-*.
  - rewrite (mul_respects _ _ raw_empty _ _ (reflexivity _) j).
    assert (E:mul zero A≡zero) by ring. rewrite (E j).
    destruct j; change (0==0*b); ring.
  - cbn [length] in J. destruct j as [|j]; [lia|]. cbn [mul total].
    change (inject_Z x*A (S j)+mul (raw t) A j==inject_Z (x+total t)*b).
    rewrite (U (S j) ltac:(lia)), (IH j ltac:(lia)),inject_Z_plus. ring.
Qed.
Lemma V_flat {A j b} :
  (forall i, 0<=A i<=100000000) ->
  (forall i, (130<=i)%nat -> A i==b) ->
  (200<=j)%nat ->
  Qabs (mul V A j-
    ((1#100000000000000000000000000000000)*inject_Z (total (firstn 70 vz)))*b)
   <=3#10000000000.
Proof.
  intros U X J.
  assert (E:mul V A ≡ add (mul (sub V vr) A) (mul vr A)) by ring.
  assert (F:mul vr A j==(1#100000000000000000000000000000000)*
      (inject_Z (total (firstn 70 vz))*b)).
  { unfold vr,read. rewrite (scaled j). unfold scale.
    rewrite (flat_mul _ A _ b X) by (rewrite length_firstn;lia). reflexivity. }
  rewrite (E j). unfold add. rewrite F.
  pose proof (abs_product (sub V vr) A j _ U) as R. pose proof (rem (S j)) as N0.
  apply Qabs_Qle_condition in R. apply Qabs_Qle_condition. lra.
Qed.
Lemma V_early {A j} :
  (forall i, 0<=A i<=100000000) ->
  (forall i, (130<=i)%nat -> A i==100) ->
  (200<=j)%nat -> 154#10<=mul V A j.
Proof.
  intros U X J. pose proof (V_flat U X J) as D.
  apply Qabs_Qle_condition in D.
  assert ((1541#10000)<=(1#100000000000000000000000000000000)*
     inject_Z (total (firstn 70 vz))) by (vm_compute;discriminate).
  lra.
Qed.
Lemma V_late {A j} :
  (forall i, 0<=A i<=100000000) ->
  (forall i, (130<=i)%nat -> A i==0) ->
  (200<=j)%nat -> mul V A j<=3#10000000000.
Proof.
  intros U X J. pose proof (V_flat U X J) as D.
  apply Qabs_Qle_condition in D. lra.
Qed.
End HMiddle27.

Module MidBeyond27.
(* Tail of the two-sided dual inequalities on the middle-power intervals. *)
Import QArith Qabs ZArith Lqa Lia List.
Import Series27 Wave27 D27 Cone27 Range27 HNorm27 HRational27
  Cases27 MidDefs27 MidInt27 HMiddle27.
Local Open Scope Q_scope.

Lemma disk_eq x j : disk x (S j)==geom x (S j).
Proof.
  unfold disk.
  rewrite <- (assoc _ _ _ (S j)), (const_mul _ _ (S j)).
  unfold scale. rewrite (delay_mul _ (S j)). reflexivity.
Qed.
Lemma down x j i : 0<=x<=1 -> (i<=j)%nat -> geom x j<=geom x i.
Proof.
  intros X Y. induction Y as [|m Y IH]; [apply Qle_refl|].
  change (x*geom x m<=geom x i).
  assert (P:forall n,0<=geom x n).
  { intro n. induction n;cbn [geom];[lra|apply Qmult_le_0_compat;lra]. }
  specialize (P m). nra.
Qed.
Lemma general k j : (70<=j)%nat ->
  W k j<=(50001#100000)*geom (150#151) j.
Proof.
  intro J. destruct j as [|j];[lia|]. unfold W,dilate,add,adj.
  rewrite (const_mul _ _ (S j)). unfold scale. rewrite !disk_eq.
  pose proof (geom_strict (150#151) (S j) ltac:(lra)) as G.
  rewrite (Qmult_comm (50001#100000) (geom _ _)).
  apply mul_le_l; [lra|].
  assert (E:forall i,geom 1 i==1) by (induction i; cbn [geom]; [reflexivity|lra]).
  rewrite E. destruct (b6 k).
  - unfold sub,add,opp. rewrite !disk_eq.
    pose proof (geom_strict (2#3) (S j) ltac:(lra)).
    pose proof (geom_strict (4#5) (S j) ltac:(lra)).
    assert (geom (247#300) (S j)<=1#100000).
    { eapply Qle_trans; [apply (down (247#300) _ _ ltac:(lra) J)|vm_compute;discriminate]. }
    lra.
  - change ((1#2)*1+0<=50001#100000). lra.
Qed.
Lemma W70 k j : (70<=j)%nat -> W k j<=32#100.
Proof.
  intro J. eapply Qle_trans; [apply (general _ _ J)|].
  eapply Qle_trans; [apply mul_le_l; [lra|apply (down (150#151) _ _ ltac:(lra) J)]|vm_compute;discriminate].
Qed.
Lemma W170 k j : (170<=j)%nat -> W k j<=163#1000.
Proof.
  intro J. eapply Qle_trans; [apply general;lia|].
  eapply Qle_trans; [apply mul_le_l; [lra|apply (down (150#151) _ _ ltac:(lra) J)]|vm_compute;discriminate].
Qed.
Lemma W_early k : late k=false -> pos (W k).
Proof.
  intro L0. assert (F:b6 k=false).
  { unfold b6. apply Nat.eqb_neq. intro U. subst k;discriminate. }
  intros [|j].
  - unfold W,adj. rewrite F. change (0<=1*((1#2)*0*1+0));lra.
  - unfold W,adj,dilate,add. rewrite F, (const_mul _ _ (S j)). unfold scale. rewrite disk_eq.
    apply Qmult_le_0_compat; [pose proof (geom_strict (150#151) (S j) ltac:(lra));lra|].
    change (0<=(1#2)*geom 1 (S j)+0). pose proof (geom_strict 1 (S j) ltac:(lra));lra.
Qed.

Lemma trunc_mul (A p:ser) n k j u :
  pos A -> (forall l, (n<=l)%nat -> A l==0) ->
  (forall i, (k<=i)%nat -> p i<=u) ->
  (n+k<=j)%nat -> mul A p j<=u*norm 1 n A.
Proof.
  intros P U T J. induction n in A,j,P,U,J|-*.
  - assert (E:A≡zero).
    { intros [|i];apply U;lia. }
    rewrite (mul_respects _ _ E _ _ (reflexivity _) j).
    assert (R:mul zero p ≡ zero) by ring. rewrite (R j).
    destruct j; change (0<=u*0);lra.
  - destruct j as [|j]; [lia|].
    cbn [mul norm]. specialize (IHn (tail A) j (pos_tail _ P)
      ltac:(intros l H0;apply U;lia) ltac:(lia)).
    rewrite Qabs_pos by apply P. pose proof (P O). pose proof (T (S j) ltac:(lia)). nra.
Qed.

Lemma late_bound {h k A j} :
  0<h -> pos A -> (200<=j)%nat ->
  (((forall i, (30<=i)%nat -> A i==0) /\ h*norm 1 130 A<=6*cap k) \/
   ((forall i, (130<=i)%nat -> A i==0) /\ h*norm 1 130 A<=3*cap k)) ->
  (forall i, (130<=i)%nat -> A i==0) /\ h*mul (W k) A j<=(98#100)*cap k.
Proof.
  intros H0 P J E. rewrite (comm _ _ j).
  assert (C:3#4000<=cap k) by (destruct k as [|[|[|[|[|[|[|[|k]]]]]]]];
    cbn [cap];lra).
  destruct E as [[T G]|[T G]]; split.
  - intros i I0. apply T;lia.
  - pose proof (trunc_mul _ _ _ _ j _ P T (W170 k) ltac:(lia)) as Z.
    assert (N:norm 1 30 A<=norm 1 130 A).
    { assert (T0:forall i, (30<=i)%nat -> norm 1 30 A<=norm 1 i A).
      { intros i I0. induction I0; [apply Qle_refl|].
        eapply Qle_trans;[eassumption|apply norm_mono;lra]. }
      apply T0;lia. }
    nra.
  - exact T.
  - pose proof (trunc_mul _ _ _ _ j _ P T (W70 k) ltac:(lia)). nra.
Qed.

Theorem beyond : MidInt27.beyond.
Proof.
  intros h c k A S0 HH C [P F] U j J.
  specialize (U j J). unfold residual.
  assert (B:forall i, 0<=A i<=100000000) by (intro i;specialize (P i);lra).
  assert (Y:pos A) by (intro i;apply P).
  destruct (late k) eqn:K; unfold sg.
  - destruct (late_bound HH Y J F) as [Z G].
    pose proof (V_late B Z J). rewrite (Z j ltac:(lia)).
    assert (D:3#4000<=cap k) by (destruct k as [|[|[|[|[|[|[|[|k]]]]]]]];
        cbn [cap]; lra).
    lra.
  - pose proof (V_early B F J).
    pose proof (mul_pos _ _ (W_early _ K) Y j).
    rewrite (F j ltac:(lia)).
    assert (lam0<=152#1000) by (vm_compute;discriminate).
    assert (200<=qn j).
    { change (qn 200<=qn j). unfold qn. rewrite <- Zle_Qle. lia. }
    nra.
Qed.
End MidBeyond27.

Module MidInter27.
Import QArith Qabs Lqa Lia.
Import Series27 D27 Cone27 Range27 HNorm27 HRational27 Cases27 MidDefs27 MidInt27.
Local Open Scope Q_scope.

Definition branch (short:bool) (h:Q) k (A:ser) :=
  (forall i, 0<=A i<=100) /\
  if late k then
    if short then (forall i, (30<=i)%nat -> A i==0) /\ h*norm 1 130 A<=6*cap k
    else (forall i, (130<=i)%nat -> A i==0) /\ h*norm 1 130 A<=3*cap k
  else forall i, (130<=i)%nat -> A i==100.

Definition signed (h c:Q) k (A S0:ser) j :=
  sg (late k)*((lam0+h*(c-qn j))*A j - mul V A j - h*mul (W k) A j - S0 j).
Definition cross ha hb c k x y S0 j :=
  0<=signed ha c k y S0 j + signed hb c k x S0 j.

Definition blend p q x y := add (scale p x) (scale q y).

Lemma mix_weights {ha hb h} : hb<=h -> h<=ha ->
  exists p q, 0<=p /\ 0<=q /\ p+q==1 /\ h==p*ha+q*hb.
Proof.
  intros A B. destruct (Qlt_le_dec hb ha) as [D|D].
  - exists ((h-hb)/(ha-hb)),((ha-h)/(ha-hb)).
    repeat split; first [apply Qle_shift_div_l; lra|field; lra].
  - exists 1,0. repeat split; lra.
Qed.

Lemma mix_norm {p q x y h ha b} :
  0<=p -> 0<=q -> p+q==1 -> 0<h -> h<=ha ->
  ha*norm 1 130 x<=b -> ha*norm 1 130 y<=b ->
  h*norm 1 130 (blend p q x y)<=b.
Proof.
  intros P Q0 U H0 G X Y.
  pose proof (norm_add 1 ltac:(lra) 130 (scale p x) (scale q y)) as N.
  rewrite !norm_scale, (Qabs_pos p P), (Qabs_pos q Q0) in N.
  assert (K: ha*norm 1 130 (blend p q x y)<=b).
  { unfold blend. eapply Qle_trans; [apply mul_le_l; [lra|exact N]|].
    pose proof (mul_le_l _ _ _ P X). pose proof (mul_le_l _ _ _ Q0 Y).
    assert (p*b+q*b==b) by (rewrite <-Qmult_plus_distr_l,U;ring). lra. }
  pose proof (norm_pos 1 ltac:(lra) 130 (blend p q x y)). nra.
Qed.

Lemma mix_side short p q x y h ha k :
  0<=p -> 0<=q -> p+q==1 -> 0<h -> h<=ha ->
  branch short ha k x -> branch short ha k y ->
  side h k (blend p q x y).
Proof.
  intros P Q0 U H0 G [X A] [Y B]. split.
  - intro i. specialize (X i). specialize (Y i). unfold blend,add,scale. nra.
  - destruct (late k).
    + destruct short; destruct A as [A D]; destruct B as [B E].
      * left. split.
        -- intros i I0. unfold blend,add,scale. rewrite (A i I0), (B i I0). ring.
        -- exact (mix_norm P Q0 U H0 G D E).
      * right. split.
        -- intros i I0. unfold blend,add,scale. rewrite (A i I0), (B i I0). ring.
        -- exact (mix_norm P Q0 U H0 G D E).
    + intros i I0. unfold blend,add,scale. rewrite (A i I0), (B i I0). lra.
Qed.

Lemma mix_mul r p q x y j :
  mul r (blend p q x y) j==p*mul r x j+q*mul r y j.
Proof.
  unfold blend. rewrite (comm r _ j), (dist_r _ _ _ j).
  unfold add. rewrite !(scaled j). unfold scale.
  rewrite (comm r x j), (comm r y j). reflexivity.
Qed.

Lemma quadratic {p q ha hb h c k x y S0 j} :
  p+q==1 -> h==p*ha+q*hb ->
  signed h c k (blend p q x y) S0 j ==
    (p*p)*signed ha c k x S0 j + (q*q)*signed hb c k y S0 j +
    (p*q)*(signed ha c k y S0 j+signed hb c k x S0 j).
Proof.
  intros U F. unfold signed. rewrite !mix_mul.
  unfold blend,add,scale.
  transitivity (sg (late k)*
    (((p+q)*lam0+(p*ha+q*hb)*(c-qn j))*(p*x j+q*y j)
     -(p+q)*(p*mul V x j+q*mul V y j)
     -(p*ha+q*hb)*(p*mul (W k) x j+q*mul (W k) y j)-(p+q)*(p+q)*S0 j)).
  - rewrite U,F. ring.
  - ring.
Qed.

Theorem interpolate {short ha hb h c k x y S0} :
  0<hb -> hb<=h -> h<=ha -> c<=8 ->
  branch short ha k x -> branch short ha k y ->
  (forall j, (j<200)%nat -> residual ha c k x S0 j) ->
  (forall j, (j<200)%nat -> residual hb c k y S0 j) ->
  (forall j, (j<200)%nat -> cross ha hb c k x y S0 j) ->
  (forall j, (200<=j)%nat -> -(1#200)<=S0 j<= -cap k) ->
  answer (late k) h lam0 c V (W k) S0.
Proof.
  intros H0 I0 I1 C X Y DX DY R T.
  destruct (mix_weights I0 I1) as (p & q & P & Q0 & U & F).
  pose proof (mix_side short p q x y h ha k P Q0 U ltac:(lra) I1 X Y) as M.
  exists (blend p q x y). split; [intro i; apply (proj1 M i)|].
  intro j. destruct (Nat.lt_ge_cases j 200) as [J|J].
  - change (0<=signed h c k (blend p q x y) S0 j).
    rewrite (quadratic U F).
    apply qplus; [apply qplus|].
    + apply Qmult_le_0_compat; [nra|exact (DX j J)].
    + apply Qmult_le_0_compat; [nra|exact (DY j J)].
    + apply Qmult_le_0_compat; [nra|exact (R j J)].
  - exact (MidBeyond27.beyond h c k _ _ ltac:(lra) C M T j J).
Qed.
End MidInter27.

Module MidFix27.
Import QArith ZArith Qabs Lqa Lia List.
Import Series27 D27 HNorm27 Cases27 ListNotations.
Local Open Scope Z_scope.
Definition X := 10000000000000000.
Definition T := 10000000000000000000.
Definition E := 10000000.
Definition pad k := if late k then 0 else 100*X.
Definition good z := (0 <=? z) && (z <=? 100*X).
Definition tab k (xs:list Z) i := nth i xs (pad k).
Fixpoint total (xs:list Z) := match xs with []=>0|x::t=>x+total t end.
Definition plate (short:bool) (a:Z) k (xs:list Z) :=
  forallb good xs && Nat.leb (length xs) (if short then 30 else 130) &&
  (if late k then
    (4000*total xs <=? a*(if short then 6 else 3)*
      (match k with 0%nat|7%nat=>5|_=>3 end)*X)
   else true).
Fixpoint inner (xs ys:list Z): Z :=
  match xs,ys with x::p,y::q=>x*y+inner p q|_,_=>0 end.
Fixpoint front (f:nat->Z) j :=
  match j with O=>[f O]|S i=>f O::front (fun k=>f (S k)) i end.
Lemma front_s f j : front f (S j)=front f j++[f (S j)].
Proof.
  induction j as [|j IH] in f|-*;[reflexivity|].
  change (f O::front (fun k=>f (S k)) (S j)=front f (S j)++[f (S (S j))]).
  rewrite (IH (fun k=>f (S k))). reflexivity.
Qed.
Lemma bound_tab k xs : forallb good xs=true ->
  forall i, 0<=tab k xs i<=100*X.
Proof.
  intro G. rewrite forallb_forall in G. unfold tab. intro i.
  destruct (lt_dec i (length xs)) as [I|I].
  - pose proof (G _ (nth_In xs (pad k) I)) as B. unfold good in B.
    apply andb_prop in B. rewrite !Z.leb_le in B. exact B.
  - rewrite nth_overflow by lia. unfold pad,X. destruct late;lia.
Qed.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Local Notation inv := (1#10000000000000000).
Definition val f : ser := fun i=>inv*q (f i).
Definition data k xs := val (tab k xs).
Lemma unit z : (0<=z<=100*X)%Z -> 0<=inv*q z<=100.
Proof.
  intros [L R]. rewrite Zle_Qle in L,R. change (q 0) with 0 in L.
  change (q (100*X)) with 1000000000000000000 in R. lra.
Qed.
Lemma bounds k xs : forallb good xs=true -> forall i,0<=data k xs i<=100.
Proof. intros G i;apply unit,bound_tab; exact G. Qed.
Lemma data_ok k xs i : q (tab k xs i)==q X*data k xs i.
Proof. unfold data,val. change (q X) with 10000000000000000. ring. Qed.
Lemma partial k xs n : late k=true -> forallb good xs=true ->
  (length xs<=n)%nat -> q X*norm 1 n (data k xs)==q (total xs).
Proof.
  induction n as [|n IH] in xs|-*; intros K G L.
  - destruct xs;[reflexivity|cbn in L;lia].
  - assert (D:tail (data k xs)≡data k (tl xs)).
    { intro i. unfold tail,data,val,tab. destruct xs;destruct i;reflexivity. }
    assert (A:total xs=(tab k xs O+total (tl xs))%Z).
    { destruct xs;[unfold tab,pad;rewrite K|];reflexivity. }
    cbn [norm]. rewrite D,A,inject_Z_plus,data_ok,(Qabs_pos _ (proj1 (bounds _ _ G O))).
    rewrite <- IH.
    + ring.
    + assumption.
    + destruct xs;[reflexivity|apply andb_prop in G; exact (proj2 G)].
    + destruct xs;cbn in *;lia.
Qed.
End MidFix27.

Module MidBound27.
Import ZArith QArith Qabs Lia Lqa List.
Import Series27 D27 HNorm27 Cases27 MidDefs27 MidInt27 MidInter27 MidFix27 ListNotations.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Definition rounded xs (p:ser) n := forall i, (i<n)%nat ->
  Qabs (q (nth i xs 0%Z)-q T*p i)<=1.
Definition res k xs vs j p :=
  q (inner (rev (front (tab k xs) j)) vs)-q X*(q T*mul p (data k xs) j).
Lemma error k xs vs j p : forallb good xs=true -> rounded vs p (S j) ->
  Qabs (res k xs vs j p)<=q X*(100*qn (S j)).
Proof.
  intros G R. induction j as [|j IH] in vs,p,R|-*.
  - specialize (R O ltac:(lia)). pose proof (bounds k _ G O) as A.
    assert (L:res k xs vs O p==q X*data k xs O*(q (nth O vs 0%Z)-q T*p O)).
    { unfold res. change (rev (front (tab k xs) O)) with [tab k xs O].
      assert (E0:inner [tab k xs O] vs=(tab k xs O*nth O vs 0)%Z).
      { destruct vs;cbn [inner nth];ring. }
      rewrite E0,inject_Z_mult,data_ok. cbn [mul]. ring. }
    rewrite L. change (qn (S O)) with 1. change (q X) with 10000000000000000.
    apply Qabs_Qle_condition in R. apply Qabs_Qle_condition. nra.
  - assert (K:rounded (tl vs) (tail p) (S j)).
    { intros i I. specialize (R (S i) ltac:(lia)). unfold tail.
      assert (F:nth i (tl vs) 0%Z=nth (S i) vs 0%Z) by (destruct vs,i;reflexivity).
      rewrite F. exact R. }
    specialize (IH _ _ K). specialize (R O ltac:(lia)).
    assert (L:res k xs vs (S j) p==
       q X*data k xs (S j)*(q (nth O vs 0%Z)-q T*p O)+res k xs (tl vs) j (tail p)).
    { unfold res. rewrite front_s,rev_app_distr. cbn [rev app].
      assert (F:forall t,inner (tab k xs (S j)::t) vs=
          (tab k xs (S j)*nth O vs 0+inner t (tl vs))%Z).
      { intros t. destruct vs;[destruct t|];cbn [inner nth tl];ring. }
      rewrite F,inject_Z_plus,inject_Z_mult,data_ok. cbn [mul]. ring. }
    rewrite L,(qnS (S j)). pose proof (bounds k _ G (S j)).
    change (q X) with 10000000000000000 in *.
    apply Qabs_Qle_condition in R,IH. apply Qabs_Qle_condition. nra.
Qed.
Lemma err200 k xs vs j p : forallb good xs=true -> rounded vs p 200 ->
  (j<200)%nat -> Qabs (res k xs vs j p)<=q X*20000.
Proof.
  intros G R J. eapply Qle_trans;[apply error;[exact G|intros i I;apply R;lia]|].
  assert (F:qn (S j)<=200).
  { change (qn (S j)<=q 200). unfold qn. rewrite <-Zle_Qle. lia. }
  change (q X) with 10000000000000000. lra.
Qed.
Definition lim (k:nat):Z := match k with 0%nat|7%nat=>5|_=>3 end.
Lemma lim_cap k : q (lim k)==4000*cap k.
Proof. destruct k as [|[|[|[|[|[|[|[|k]]]]]]]];reflexivity. Qed.
Definition ratio a := /q a.
Lemma qpos a : (0<a)%Z -> 1<=q a.
Proof. intro A. change (q 1<=q a). rewrite <-Zle_Qle. lia. Qed.
Lemma plate_good {short a k xs} : plate short a k xs=true -> forallb good xs=true.
Proof. unfold plate. intros H0;apply andb_prop in H0 as [H0 _];apply andb_prop in H0;tauto. Qed.
Lemma plate_branch {short a k xs} : (0<a)%Z -> plate short a k xs=true ->
  branch short (ratio a) k (data k xs).
Proof.
  intros A P. unfold plate in P. apply andb_prop in P as [P R].
  apply andb_prop in P as [G L]. apply Nat.leb_le in L.
  split;[exact (bounds _ _ G)|]. destruct (late k) eqn:K.
  - apply Z.leb_le in R. change (4000*total xs<=a*(if short then 6 else 3)*lim k*X)%Z in R.
    rewrite Zle_Qle,!inject_Z_mult,lim_cap in R.
    rewrite <- (partial k xs 130 K G ltac:(destruct short;lia)) in R.
    change (q 4000) with 4000 in R. change (q X) with 10000000000000000 in R.
    assert (D:forall i,(length xs<=i)%nat -> data k xs i==0).
    { intros i I. unfold data,val,tab,pad. rewrite K,nth_overflow by lia. reflexivity. }
    pose proof (qpos _ A).
    destruct short; split; try (intros;apply D;lia).
    + change (q 6) with 6 in R. unfold ratio. rewrite Qmult_comm. apply Qle_shift_div_r; [lra|nra].
    + change (q 3) with 3 in R. unfold ratio. rewrite Qmult_comm. apply Qle_shift_div_r; [lra|nra].
  - intros i I. unfold data,val,tab,pad. rewrite K,nth_overflow by (destruct short;lia). reflexivity.
Qed.
End MidBound27.

Module MidGrid27.
(* Middle-range integer grid.  The W columns are checked by a linear scan
   with a single common power of 302 as denominator. *)
Import ZArith QArith Qabs Lqa Lia List.
Import Series27 Wave27 D27 Lift27 Aim27 Range27 Gauge27 ListNotations.
Local Open Scope Z_scope.
Definition round (z:Z) := (z+5000000000000)/10000000000000.
Definition LV := round Aim27.lz.
Definition VV := map round Aim27.vz.
Local Open Scope Q_scope.
Local Notation M := 10000000000000000000.
Local Notation z := inject_Z.

Lemma l_close : Qabs (z LV-M*Range27.lam0)<=1.
Proof. vm_compute;discriminate. Qed.
Lemma v_close j : (j<200)%nat ->
  Qabs (z (nth j VV 0%Z)-M*Cases27.V j)<=1.
Proof.
  assert (G:forallb (fun i=>Qle_bool (Qabs (z (nth i VV 0%Z)-M*v0 i)) (3#4))
    (seq 0 200)=true) by (vm_compute;reflexivity).
  intro J. rewrite forallb_forall in G. specialize (G j ltac:(apply in_seq;lia)).
  apply Qle_bool_iff in G. apply Qabs_Qle_condition in G.
  pose proof (single v_err j) as A. apply Qabs_Qle_condition in A.
  unfold sub,add,opp in A. apply Qabs_Qle_condition. lra.
Qed.

Local Open Scope Z_scope.
Fixpoint pow (m:Z) (j:nat) : Z :=
  match j with O=>1|S i=>m*pow m i end.
Definition num (s:bool) (a b c d:Z) := a + if s then 2*(b-c-d) else 0.
Definition price (s:bool) j := num s (pow 300 j) (pow 247 j) (pow 200 j) (pow 240 j).
Definition price_ok s x a b c d u :=
  (Z.abs (x*(2*u)-10000000000000000000*num s a b c d) <=? 2*u)%Z.
Fixpoint check (s:bool) (t:list Z) a b c d u :=
  match t with []=>true
  | x::l=>andb (price_ok s x a b c d u)
    (check s l (300*a) (247*b) (200*c) (240*d) (302*u))
  end.
Lemma at_index {s j l} i :
  check s l (pow 300 i) (pow 247 i) (pow 200 i) (pow 240 i) (pow 302 i)=true ->
  (j<length l)%nat ->
  Z.abs (nth j l 0*(2*pow 302 (i+j))-10000000000000000000*price s (i+j))<=2*pow 302 (i+j).
Proof.
  induction j as [|j IH] in i,l|-*; destruct l as [|x l]; cbn [length]; try lia.
  - rewrite Nat.add_0_r. intros G _. apply andb_prop in G as [G _].
    apply Z.leb_le. exact G.
  - intros G N. apply andb_prop in G as [_ G].
    replace (i+S j)%nat with (S i+j)%nat by lia.
    apply (IH l (S i)); [exact G|lia].
Qed.

Local Open Scope Q_scope.
Lemma pow_scaled m r : 302*(150#151)*r==z m -> forall j,
  z (pow 302 j)*geom (150#151) j*geom r j==z (pow m j).
Proof.
  intros H0 j. induction j as [|j IH];[reflexivity|].
  cbn [pow geom]. rewrite !inject_Z_mult.
  transitivity ((302*(150#151)*r)*(z (pow 302 j)*geom (150#151) j*geom r j)).
  - change (z 302) with 302. ring.
  - rewrite H0,IH. reflexivity.
Qed.

Lemma disk_at r j : MidDefs27.disk r (S j)==geom r (S j).
Proof.
  assert (P: MidDefs27.disk r ≡ scale r (delay (geom r))).
  { unfold MidDefs27.disk. rewrite <-assoc,const_mul.
    intro i. unfold scale. rewrite (delay_mul _ i). reflexivity. }
  rewrite (P (S j)). reflexivity.
Qed.

Lemma sub_z a b : z (a-b)==z a-z b.
Proof. unfold Z.sub. rewrite inject_Z_plus,inject_Z_opp. reflexivity. Qed.

Lemma exact_w k j : z (2*pow 302 (S j))*MidDefs27.W k (S j) ==
  z (price (MidDefs27.b6 k) (S j)).
Proof.
  unfold MidDefs27.W,dilate,add,MidDefs27.adj,price,num.
  rewrite (const_mul _ _ _),inject_Z_mult. change (z 2) with 2.
  unfold scale. rewrite disk_at.
  pose proof (pow_scaled 300 1 ltac:(reflexivity) (S j)) as A.
  assert (G:forall n,geom 1 n==1) by
    (induction n; [reflexivity|cbn [geom];rewrite IHn;ring]).
  rewrite G in A|-*.
  destruct (MidDefs27.b6 k).
  - unfold sub,add,opp. rewrite !disk_at,inject_Z_plus,inject_Z_mult,!sub_z.
    rewrite <-A, <-(pow_scaled 247 (247#300) ltac:(reflexivity)),
     <-(pow_scaled 200 (2#3) ltac:(reflexivity)), <-(pow_scaled 240 (4#5) ltac:(reflexivity)).
    change (z 2) with 2. ring.
  - rewrite Z.add_0_r,<-A. unfold zero. cbn [constant]. ring.
Qed.

(* Round 10^19 * price(s,j)/(2*302^j), j=1,...,199. *)
Definition make_grid (s:bool) := map (fun j =>
  Factors27.near (5000000000000000000*price s j)%Z (pow 302 j)) (seq 1 199).
Definition grids := Eval vm_compute in (make_grid true,make_grid false).
Definition grid (s:bool) := if s then fst grids else snd grids.
Definition WW k := 0%Z::grid (MidDefs27.b6 k).

Lemma grid_ok s : check s (grid s) 300 247 200 240 302=true.
Proof. destruct s; vm_compute; reflexivity. Qed.

Lemma rescale {n d a y} :
  (0<d)%Z -> z d*y==z n ->
  (Z.abs (a*d-10000000000000000000*n)<=d)%Z ->
  Qabs (z a-M*y)<=1.
Proof.
  intros P E I.
  assert (R:z (a*d-10000000000000000000*n)==(z a-M*y)*z d).
  { rewrite sub_z,!inject_Z_mult,<-E.
    change (z 10000000000000000000) with M. ring. }
  apply Z.abs_le in I. destruct I as [U V].
  rewrite Zle_Qle,R,inject_Z_opp in U. rewrite Zle_Qle,R in V.
  assert (B:0<z d) by (change (z 0<z d);rewrite <-Zlt_Qlt;assumption).
  apply Qabs_Qle_condition. nra.
Qed.

Lemma w_close k j : (j<200)%nat ->
  Qabs (z (nth j (WW k) 0%Z)-M*MidDefs27.W k j)<=1.
Proof.
  destruct j as [|j].
  - intro J. unfold WW,MidDefs27.W,MidDefs27.adj.
    destruct (MidDefs27.b6 k); vm_compute; discriminate.
  - intro J. refine (rescale _ (exact_w k j) _).
    + assert (U:forall i, (0<pow 302 i)%Z).
      { induction i;[vm_compute;reflexivity|]. cbn [pow]. lia. }
      specialize (U (S j)). lia.
    + pose proof (grid_ok (MidDefs27.b6 k)) as V.
      assert (T:(j<length (grid (MidDefs27.b6 k)))%nat).
      { assert (U:length (grid (MidDefs27.b6 k))=199%nat)
          by (destruct (MidDefs27.b6 k);reflexivity). lia. }
      exact (at_index 1 V T).
Qed.

End MidGrid27.

Module MidLine27.
Import ZArith QArith Qabs Lia Lqa List.
Import Series27 D27 Range27 HRational27 Cases27 MidDefs27 MidInt27 MidInter27
  MidFix27 MidBound27 MidGrid27.
Local Open Scope Z_scope.
Definition zj k := if late k then 1 else -1.
Definition line k (n c s j x vx wx:Z) :=
  zj k*((100*n*LV+(c-100*j)*T)*x-100*n*vx-100*wx-10*n*X*s)-n*E*X.
Local Open Scope Q_scope.
Local Notation q := inject_Z.
Definition center c := (1#100)*q c.
Definition amount n := 100*q n*q T*q X.
Lemma amt_pos n : (0<n)%Z -> 0<amount n.
Proof.
  intro P. unfold amount. change (q T) with 10000000000000000000.
  change (q X) with 10000000000000000. pose proof (qpos _ P). lra.
Qed.
Lemma penalty (e a l u v w s:Q) :
  1<=a -> 0<=l<=100 -> Qabs u<=1 ->
  Qabs v<=q X*20000 -> Qabs w<=q X*20000 -> Qabs s<=2 ->
  (e==1 \/ e== -1) ->
  e*(100*a*q X*u*l-100*a*v-100*w-10*a*q X*s) <= a*q E*q X.
Proof.
  change (q X) with 10000000000000000.
  change (q E) with 10000000.
  intros A L U P R S0 D. apply Qabs_Qle_condition in U,P,R,S0.
  assert (M:-100<=u*l<=100) by nra.
  assert (K:-100*a<=a*(u*l)<=100*a) by nra.
  destruct D as [G|G];rewrite G;nra.
Qed.
Lemma zj_sg k : q (zj k)==sg (late k).
Proof. unfold zj,sg. destruct late;reflexivity. Qed.
Lemma signed_pm k : sg (late k)==1 \/ sg (late k)== -1.
Proof. unfold sg. destruct late;[left|right];reflexivity. Qed.
Definition calc k n c s j xs :=
  let f:=tab k xs in let r:=rev (front f j) in
  line k n c s (Z.of_nat j) (f j) (inner r VV) (inner r (WW k)).
Lemma inject_Z_minus x y : q (x-y)==q x-q y.
Proof. unfold Z.sub. rewrite inject_Z_plus,inject_Z_opp. reflexivity. Qed.
Lemma correct k n c s j xs (S0:ser) :
  (0<n)%Z -> (j<200)%nat -> forallb good xs=true ->
  Qabs (q s - 10*q T*S0 j)<=2 ->
  q (calc k n c s j xs) <=
  amount n * signed (ratio n) (center c) k (data k xs) S0 j.
Proof.
  intros A J G S0'.
  pose proof (qpos _ A) as B.
  assert (V0 : rounded VV V 200) by exact v_close.
  assert (W0 : rounded (WW k) (W k) 200) by exact (w_close k).
  pose proof (penalty _ _ _ _ _ _ _ B (bounds k _ G j) l_close
    (err200 k _ _ _ _ G V0 J) (err200 k _ _ _ _ G W0 J) S0' (signed_pm k)) as P.
  set (F:=sg (late k)*(100*q n*q X*(q LV-q T*lam0)*data k xs j
    -100*q n*res k xs VV j V-100*res k xs (WW k) j (W k)
    -10*q n*q X*(q s-10*q T*S0 j))-q n*q E*q X).
  assert (M:F<=0).
  { unfold F. change (q T) with 10000000000000000000 in P|-*. lra. }
  set (r:=amount n*signed (ratio n) (center c) k (data k xs) S0 j).
  assert (L:q (calc k n c s j xs)==r+F).
  { unfold calc,line,r,F,amount,signed,ratio,center,res,qn.
    repeat first [rewrite inject_Z_plus|rewrite inject_Z_minus|rewrite inject_Z_mult].
    rewrite zj_sg,data_ok. change (q 100) with 100. change (q 10) with 10.
    field. lra. }
  rewrite L. lra.
Qed.
End MidLine27.

Module MidDot27.
(* Exact dot products for the middle certificates. Each ordinary term
   uses one native 63x63 product and two carry-aware additions or
   subtractions. The signed excess beyond the two low limbs is a Z:
   it changes only on a carry or borrow and is not subject to overflow. *)
Import ZArith List Lia Uint63.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation val := Uint63.to_Z.

Fixpoint slow (a b:list Z) : Z :=
  match a,b with
  | x::l,y::t => x*y+slow l t
  | _,_ => 0
  end.

Inductive A :=
| Zero
| Pos (x:int)
| Neg (x:int)
| Wide (x:Z).

Definition atom (z:Z) :=
  match z with
  | Z0 => Zero
  | Zpos p => if Zpos p <? wB then Pos (of_Z (Zpos p)) else Wide z
  | Zneg p => if Zpos p <? wB then Neg (of_Z (Zpos p)) else Wide z
  end.

Definition value a :=
  match a with
  | Zero => 0
  | Pos x => val x
  | Neg x => -val x
  | Wide z => z
  end.

Definition pack := map atom.
Definition unpack := map value.

Lemma value_atom x : value (atom x) = x.
Proof.
  destruct x as [|p|p]; [reflexivity| |]; cbn [atom];
    destruct (Z.ltb_spec (Zpos p) wB); cbn [value]; try reflexivity;
    rewrite of_Z_spec,Z.mod_small; lia.
Qed.

Lemma unpack_pack x : unpack (pack x) = x.
Proof.
  induction x; cbn [pack unpack map] in *; [reflexivity|].
  now rewrite value_atom,IHx.
Qed.

Inductive acc := Pair (l h:int) (carry:Z).

Definition total s :=
  match s with Pair l h z => val l+wB*(val h+wB*z) end.

Definition plus (s:acc) (x y:int) : acc :=
  let 'Pair l h z := s in
  let '(hi,lo) := mulc x y in
  match addc l lo with
  | C0 l' => match addc h hi with
             | C0 h' => Pair l' h' z | C1 h' => Pair l' h' (Z.succ z) end
  | C1 l' => match addcarryc h hi with
             | C0 h' => Pair l' h' z | C1 h' => Pair l' h' (Z.succ z) end
  end.

Definition minus (s:acc) (x y:int) : acc :=
  let 'Pair l h z := s in
  let '(hi,lo) := mulc x y in
  match subc l lo with
  | C0 l' => match subc h hi with
             | C0 h' => Pair l' h' z | C1 h' => Pair l' h' (Z.pred z) end
  | C1 l' => match subcarryc h hi with
             | C0 h' => Pair l' h' z | C1 h' => Pair l' h' (Z.pred z) end
  end.

Lemma plus_ok s x y : total (plus s x y) = total s+val x*val y.
Proof.
  destruct s as [l h z]. unfold plus.
  pose proof (mulc_spec x y). destruct (mulc x y) as [hi lo].
  pose proof (addc_spec l lo). destruct (addc l lo).
  - pose proof (addc_spec h hi). destruct (addc h hi);
      cbn [interp_carry fst snd total] in *; unfold wB,size in *; lia.
  - pose proof (addcarryc_spec h hi). destruct (addcarryc h hi);
      cbn [interp_carry fst snd total] in *; unfold wB,size in *; lia.
Qed.

Lemma minus_ok s x y : total (minus s x y) = total s-val x*val y.
Proof.
  destruct s as [l h z]. unfold minus.
  pose proof (mulc_spec x y). destruct (mulc x y) as [hi lo].
  pose proof (subc_spec l lo). destruct (subc l lo).
  - pose proof (subc_spec h hi). destruct (subc h hi);
      cbn [interp_carry fst snd total] in *; unfold wB,size in *; lia.
  - pose proof (subcarryc_spec h hi). destruct (subcarryc h hi);
      cbn [interp_carry fst snd total] in *; unfold wB,size in *; lia.
Qed.

(* Only unusually large individual factors need the unbounded fallback.
   A large intermediate sum never forces a restart. *)
Fixpoint loop (a b:list A) (s:acc) : Z :=
  match a,b with
  | x::l,y::t =>
    match x,y with
    | Zero,_ | _,Zero => loop l t s
    | Pos i,Pos j | Neg i,Neg j => loop l t (plus s i j)
    | Pos i,Neg j | Neg i,Pos j => loop l t (minus s i j)
    | _,_ => total s + slow (unpack a) (unpack b)
    end
  | _,_ => total s
  end.

Definition exec a b := loop a b (Pair 0%uint63 0%uint63 0).
Definition fast x y := exec (pack x) (pack y).

Lemma loop_ok x y s : loop x y s=total s+slow (unpack x) (unpack y).
Proof.
  unfold unpack. induction x as [|a x IH] in y,s|-*; destruct y as [|b y];
    cbn [loop map slow]; try ring.
  destruct a,b; cbn [loop unpack value map slow];
    rewrite ?IH,?plus_ok,?minus_ok; first [reflexivity|ring].
Qed.

Lemma exec_ok x y : exec x y = slow (unpack x) (unpack y).
Proof.
  unfold exec. rewrite loop_ok. cbn [total]. rewrite to_Z_0. ring.
Qed.

Theorem fast_ok x y : fast x y = slow x y.
Proof. unfold fast. now rewrite exec_ok,!unpack_pack. Qed.

End MidDot27.

Module MidScan27.
Import ZArith QArith Qabs Lia Lqa List.
Import Series27 D27 Range27 HRational27 Cases27 MidDefs27 MidInt27 MidInter27
  MidFix27 MidBound27 MidGrid27 MidLine27 MidDot27 ListNotations.
Local Open Scope Z_scope.
Definition rows k a b c j s x y (rx ry vv ww:list A) :=
  let xv:=exec rx vv in let xw:=exec rx ww in
  let yv:=exec ry vv in let yw:=exec ry ww in
  let F n z v w := line k n c s j z v w in
  (0<=?F a x xv xw) && (0<=?F b y yv yw) &&
  (0<=? b*F a y yv yw + a*F b x xv xw).

Fixpoint loop n j k a b c (xs ys ss:list Z) rx ry vv ww :=
  match n with
  | O => true
  | S n =>
    let x:=tab k xs j in let y:=tab k ys j in
    let rx':=atom x::rx in let ry':=atom y::ry in
    rows k a b c (Z.of_nat j) (nth j ss 0) x y rx' ry' vv ww &&
    loop n (S j) k a b c xs ys ss rx' ry' vv ww
  end.
Definition ok (short:bool) k (a b c:Z) xs ys ss :=
  plate short a k xs && plate short a k ys &&
  loop 200 O k a b c xs ys ss [] [] (pack VV) (pack (WW k)).
Lemma execute p q : exec (pack p) (pack q)=inner p q.
Proof.
  change (fast p q=inner p q). rewrite fast_ok.
  induction p as [|x p IH] in q|-*; destruct q; cbn [inner slow];auto.
Qed.
Lemma rev_s {k xs j} : atom (tab k xs (S j)) :: pack (rev (front (tab k xs) j)) =
  pack (rev (front (tab k xs) (S j))).
Proof. rewrite front_s,rev_app_distr. reflexivity. Qed.
Definition check k a b c xs ys ss i :=
  let s:=nth i ss 0 in
  0<=calc k a c s i xs /\ 0<=calc k b c s i ys /\
  0<=b*calc k a c s i ys + a*calc k b c s i xs.
Lemma scanned n j k a b c xs ys ss rx ry :
  atom (tab k xs j)::rx = pack (rev (front (tab k xs) j)) ->
  atom (tab k ys j)::ry = pack (rev (front (tab k ys) j)) ->
  loop n j k a b c xs ys ss rx ry (pack VV) (pack (WW k)) = true ->
  forall i,(j<=i<j+n)%nat -> check k a b c xs ys ss i.
Proof.
  induction n as [|n IH] in j,rx,ry|-*; [intros;lia|].
  intros R S0 H0 i I. cbn [loop] in H0.
  rewrite R,S0 in H0. apply andb_prop in H0 as [U D].
  destruct (Nat.eq_dec i j) as [->|N].
  - unfold rows in U. rewrite !execute in U.
    rewrite !andb_true_iff,!Z.leb_le in U. unfold check,calc. tauto.
  - exact (IH (S j) _ _ (rev_s) (rev_s) D i ltac:(lia)).
Qed.
Local Open Scope Q_scope.
Local Notation q := inject_Z.

Lemma signs k a b c x y ss (p:ser) i :
  (0<a)%Z -> (0<b)%Z -> forallb good x=true -> forallb good y=true ->
  near ss p -> (i<200)%nat -> check k a b c x y ss i ->
  residual (ratio a) (center c) k (data k x) p i /\
  residual (ratio b) (center c) k (data k y) p i /\
  cross (ratio a) (ratio b) (center c) k (data k x) (data k y) p i.
Proof.
  intros A0 B0 G K U I (X0 & Y0 & Z0).
  set (s:=nth i ss 0%Z) in *.
  assert (E0:Qabs (q s - 10*q T*p i)<=2).
  { assert (F:10*q T==100000000000000000000) by reflexivity. rewrite F. apply U. exact I. }
  pose proof (correct k _ c _ _ _ _ A0 I G E0) as H1.
  pose proof (correct k _ c _ _ _ _ B0 I K E0) as H2.
  pose proof (correct k _ c _ _ _ _ A0 I K E0) as H3.
  pose proof (correct k _ c _ _ _ _ B0 I G E0) as H4.
  rewrite Zle_Qle in X0,Y0,Z0. change (q 0) with 0 in X0,Y0,Z0.
  pose proof (amt_pos _ A0). pose proof (amt_pos _ B0).
  split; [unfold signed in H1;unfold residual;nra|].
  split; [unfold signed in H2;unfold residual;nra|].
  rewrite inject_Z_plus,!inject_Z_mult in Z0.
  assert (A:0<q a) by (pose proof (qpos _ A0);lra).
  assert (B:0<q b) by (pose proof (qpos _ B0);lra).
  pose proof (HNorm27.mul_le_l _ _ _ (Qlt_le_weak _ _ A) H4) as U4.
  pose proof (HNorm27.mul_le_l _ _ _ (Qlt_le_weak _ _ B) H3) as U3.
  assert (D:0<q a*amount b) by (apply Qmult_lt_0_compat;auto).
  assert (R:q a*amount b==q b*amount a) by (unfold amount;ring).
  rewrite Qmult_assoc in U4,U3. rewrite <-R in U3. unfold cross. nra.
Qed.
Lemma certified short k a b c x y ss (p:ser) h :
  (0<a)%Z -> (0<b)%Z -> ratio b<=h -> h<=ratio a -> center c<=8 ->
  near ss p -> ok short k a b c x y ss=true ->
  (forall j,(200<=j)%nat -> -(1#200)<=p j<= -cap k) ->
  answer (late k) h lam0 (center c) V (W k) p.
Proof.
  intros A B H1 H2 C U Z0 Y. unfold ok in Z0. apply andb_prop in Z0 as [Q0 D].
  apply andb_prop in Q0 as [F G].
  assert (M:forall i, (i<200)%nat -> check k a b c x y ss i).
  { intros i I. eapply scanned;[| |exact D|lia];reflexivity. }
  assert (L:0<ratio b) by (unfold ratio;apply Qinv_lt_0_compat;pose proof (qpos _ B);lra).
  refine (interpolate L H1 H2 C (plate_branch A F)
    (plate_branch A G) _ _ _ Y).
  all: intros j J; pose proof (signs _ _ _ _ _ _ _ _ _ A B (plate_good F)
    (plate_good G) U J (M j J));tauto.
Qed.
End MidScan27.

Module MidOps27.
Import QArith Qabs ZArith Lia List Lqa Uint63.
Import Series27 Wave27 D27 GlueWord27 GlueArray27 ListNotations.
Local Open Scope Z_scope.
Fixpoint natprod (u v:digits) : digits :=
  match u with
  | [] => []
  | x::xs => plus_nat (scale_nat x 0 v) (digit 0 (natprod xs v)) false
  end.
Definition prod (u v:big) : big :=
  (plus_nat (natprod (fst u) (fst v)) (natprod (snd u) (snd v)) false,
   plus_nat (natprod (fst u) (snd v)) (natprod (snd u) (fst v)) false).
Lemma natprod_ok u v : value (natprod u v)=value u*value v.
Proof.
  induction u; cbn [natprod value]; [ring|].
  rewrite plus_ok,scale_ok,digit_ok,to_Z_0,IHu. cbn [bitZ]. ring.
Qed.
Lemma prod_ok u v : read (prod u v)=read u*read v.
Proof.
  unfold prod,read. cbn [fst snd]. rewrite !plus_ok,!natprod_ok. cbn [bitZ]. ring.
Qed.

(* Convert an integer to at most two words, with an explicit range guard. *)
Definition pairpos z := [of_Z z;of_Z (z/wB)].
Definition embed z : big :=
  if z <? 0 then ([],pairpos (-z)) else (pairpos z,[]).
Lemma pairpos_ok z : 0<=z<wB*wB -> value (pairpos z)=z.
Proof.
  intros [A B]. cbn [pairpos value]. rewrite !of_Z_spec.
  assert (K : 0<wB) by (unfold wB,size; reflexivity).
  rewrite (Z.mod_small (z/wB)).
  - pose proof (Z.div_mod z wB ltac:(lia)). lia.
  - split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; lia].
Qed.
Lemma embed_ok z : -wB*wB<z<wB*wB -> read (embed z)=z.
Proof.
  intro R. unfold embed,read. destruct (z <? 0) eqn:K; cbn [fst snd].
  - apply Z.ltb_lt in K. rewrite pairpos_ok by lia. cbn [value]. lia.
  - apply Z.ltb_ge in K. rewrite pairpos_ok by lia. cbn [value]. lia.
Qed.
Local Open Scope Q_scope.
Lemma prod_num x y : num (prod x y)==num x*num y.
Proof. unfold num. rewrite prod_ok,inject_Z_mult. reflexivity. Qed.
Definition plusA := GlueVec27.both plus.
Definition minusA := GlueVec27.both minus.
Definition scaleA (u:int) (A:arr) := map (times u) A.
Definition shift (A:arr) := i0::A.
Definition unit (x:int) := [natword x].
Fixpoint coeff (i:nat) (A B:arr) : big :=
  match i with
  | O => prod (get A 0) (get B 0)
  | S j => plus (prod (get A 0) (get B (S j))) (coeff j (tl A) B)
  end.
Definition seqA (f:nat->big) := map f (seq 0 200).
Definition mulA (A B:arr) := seqA (fun i=>coeff i A B).
Definition rep (A:arr) (p:ser) := forall i, (i<200)%nat -> atn A i == p i.
Lemma rep_eq A p q : rep A p -> p ≡ q -> rep A q.
Proof. intros M E i K. rewrite <- (E i). auto. Qed.
Lemma at_seq f i : (i<200)%nat -> atn (seqA f) i == num (f i).
Proof.
  intro K. unfold atn,get,seqA. rewrite nth_indep with (d':=f O)
    by (rewrite length_map,length_seq; lia). rewrite map_nth,seq_nth by lia.
  reflexivity.
Qed.
Lemma coeff_ok i A B (p q:ser) :
  (forall j, (j<=i)%nat -> atn A j==p j) ->
  (forall j, (j<=i)%nat -> atn B j==q j) ->
  num (coeff i A B)==mul p q i.
Proof.
  induction i as [|i IH] in A,p|-*; intros P U; cbn [coeff mul].
  - rewrite prod_num, <-(P O ltac:(lia)), <-(U O ltac:(lia)). reflexivity.
  - rewrite plus_num, prod_num, (IH (tl A) (tail p)).
    + rewrite <-(P O ltac:(lia)), <-(U (S i) ltac:(lia)). reflexivity.
    + intros j K. unfold tail. rewrite <- (P (S j) ltac:(lia)). destruct A,j; reflexivity.
    + intros j K. apply U. lia.
Qed.
Lemma rep_mul A B p q : rep A p -> rep B q -> rep (mulA A B) (mul p q).
Proof.
  intros P Q0 i N. unfold mulA. rewrite at_seq by assumption.
  apply coeff_ok; intros j K; [apply P|apply Q0]; lia.
Qed.
Lemma rep_minus A B p q : rep A p -> rep B q -> rep (minusA A B) (sub p q).
Proof.
  intros P Q0 i N. unfold minusA. rewrite GlueVec27.both_at by reflexivity.
  rewrite minus_num. unfold sub,add,opp. rewrite <-(P i N),<-(Q0 i N). reflexivity.
Qed.
Lemma rep_scale A p k : rep A p ->
  rep (scaleA k A) (mul (constant (inject_Z (to_Z k))) p).
Proof.
  intros P i N. unfold scaleA. rewrite GlueVec27.map_at by reflexivity.
  rewrite times_num,(const_mul _ _ i). unfold scale. rewrite <-(P i N). reflexivity.
Qed.
Lemma rep_shift A p : rep A p -> rep (shift A) (mul L p).
Proof.
  intros P [|i] N; rewrite (delay_mul _ _); [reflexivity|apply P; lia].
Qed.
Lemma rep_unit k : rep (unit k) (constant (inject_Z (to_Z k))).
Proof.
  intros [|[|i]] N; [apply nat_num|reflexivity|reflexivity].
Qed.

End MidOps27.

Module MidAtoms27.
Import QArith Qabs ZArith Lia List Lqa Uint63.
Import Series27 Transfer27 Cone27 Wave27 D27 GlueWord27 GlueArray27
  ListNotations Cases27 MidDefs27 MidOps27.
Local Open Scope Q_scope.
Fixpoint powers (k:int) (i:nat) :=
  match i with O=>natword 1%uint63 | S j=>times k (powers k j) end.
Lemma powers_ok k i : num (powers k i)==geom (inject_Z (to_Z k)) i.
Proof.
  induction i; cbn [powers geom]; [reflexivity|].
  rewrite times_num,IHi. reflexivity.
Qed.
Lemma geo_ok k : rep (seqA (powers k)) (geom (inject_Z (to_Z k))).
Proof. intros j N. rewrite at_seq by exact N. apply powers_ok. Qed.

Definition doubleF A :=
  seqA (fun i=>prod (powers 2%uint63 i) (get A i)).
Definition Fword := match GlueGen27.initial 196 with
  | None=>[] | Some A=>doubleF A end.
Lemma mag i : geom 2 i*magnitude i==geom 200 i.
Proof.
  induction i; [reflexivity|]. cbn [geom magnitude]. rewrite <-IHi. ring.
Qed.
Lemma Fword_ok : rep Fword (dilate 200 GlueSeed27.F).
Proof.
  assert (T : match GlueGen27.initial 196 with Some _=>true|_=>false end=true)
    by (vm_compute; reflexivity).
  unfold Fword. destruct (GlueGen27.initial 196) as [A|] eqn:G; [|discriminate].
  intros i N. unfold doubleF,dilate. rewrite at_seq by exact N.
  rewrite prod_num,powers_ok. change (inject_Z (to_Z 2%uint63)) with 2.
  fold (atn A i).
  rewrite (GlueGen27.initial_ok 196 A ltac:(lia) G i ltac:(lia)).
  rewrite <- (mag i). ring.
Qed.

Fixpoint high_weight (j:nat) : big :=
  match j with
  | O=>natword 132480000000000%uint63
  | S n=>times (if Nat.ltb n 6 then 254%uint63 else 302%uint63) (high_weight n)
  end.
Lemma high_ok j : num (high_weight j)==geom 200 (6+j)%nat*((23#25)*rise j).
Proof.
  induction j as [|j IH]; [vm_compute; reflexivity|].
  replace (6+S j)%nat with (S (6+j)) by lia.
  change (num (times (if Nat.ltb j 6 then 254%uint63 else 302%uint63) (high_weight j))==
    200*geom 200 (6+j)%nat*((23#25)*((if Nat.ltb j 6 then 127#100 else 151#100)*rise j))).
  rewrite times_num,IH. destruct (Nat.ltb j 6);
    [change (inject_Z (to_Z 254%uint63)) with 254|
     change (inject_Z (to_Z 302%uint63)) with 302]; ring.
Qed.
Definition test_i i :=
  match i with
  | O => natword 1%uint63
  | 1%nat=>i0
  | 2%nat=>minus i0 (natword 23000%uint63)
  | 3%nat=>minus i0 (natword 7595520%uint63)
  | 4%nat=>minus i0 (natword 2134400000%uint63)
  | 5%nat=>minus i0 (natword 544640000000%uint63)
  | S (S (S (S (S (S j)))))=>minus i0 (high_weight j)
  end.
Lemma test_ok : rep (seqA test_i) (dilate 200 test).
Proof.
  intros i N. rewrite at_seq by exact N.
  do 6 (destruct i as [|i]; [vm_compute; reflexivity|]).
  unfold dilate,test,sub,add,opp. rewrite (delay_mul weights _).
  change (num (minus i0 (high_weight i))==
    geom 200 (6+i)%nat*(0+ - ((23#25)*rise i))).
  rewrite minus_num,zero_num,high_ok. ring.
Qed.
Definition bn_step i x :=
  quotient (GlueGen27.mul i 2) (times 300%uint63 (times (GlueGen27.mul i 1) x)).
Fixpoint bn_list n i x : option arr :=
  match n with
  | O => Some [x]
  | S m => match bn_step i x with
    | None=>None
    | Some y=>option_map (cons x) (bn_list m (S i) y)
    end
  end.
Definition Bword := match bn_list 199 O (natword 1%uint63) with
  | Some z=>z | None=>[] end.
Lemma bn_step_ok i x y : (i<200)%nat ->
  bn_step i x=Some y -> num x==bin 300 i -> num y==bin 300 (S i).
Proof.
  intros I E X. unfold bn_step in E.
  assert (P:(0<to_Z (GlueGen27.mul i 2))%Z).
  { unfold GlueGen27.mul. rewrite of_Z_spec,Z.mod_small; unfold wB,size; lia. }
  pose proof (quotient_num _ _ _ P E) as Q0.
  rewrite !times_num,X,!GlueGen27.modulus in Q0 by lia.
  change (inject_Z (to_Z 300%uint63)) with 300 in Q0.
  change (inject_Z 1) with 1 in Q0. change (inject_Z 2) with 2 in Q0.
  cbn [bin]. rewrite qnS. pose proof (qn_nneg i).
  apply (Qmult_inj_l _ _ (2*qn i+2)); [lra|].
  rewrite Q0. field. lra.
Qed.
Lemma bn_list_ok n i x A : (i+n<200)%nat ->
  bn_list n i x=Some A -> num x==bin 300 i ->
  forall j, (j<=n)%nat -> atn A j==bin 300 (j+i).
Proof.
  induction n as [|n IH] in i,x,A|-*; intros K E X [|j] N.
  - inversion E; subst A. exact X.
  - lia.
  - cbn [bn_list] in E. destruct (bn_step i x) as [y|]; [|discriminate].
    destruct (bn_list n _ _) as [B|]; [|discriminate]. inversion E. exact X.
  - cbn [bn_list] in E. destruct (bn_step i x) as [y|] eqn:F; [|discriminate].
    destruct (bn_list n _ _) as [B|] eqn:G; [|discriminate]. inversion E; subst A.
    replace (S j+i)%nat with (j+S i)%nat by lia.
    exact (IH (S i) y B ltac:(lia) G (bn_step_ok i x y ltac:(lia) F X) j ltac:(lia)).
Qed.
Lemma Bword_ok : rep Bword (bin 300).
Proof.
  assert (T : match bn_list 199 O (natword 1%uint63) with
    | Some _=>true|_=>false end=true) by (vm_compute; reflexivity).
  unfold Bword. destruct (bn_list 199 O (natword 1%uint63)) as [A|] eqn:G; [|discriminate].
  intros i N. pose proof (bn_list_ok 199 O _ A ltac:(lia) G ltac:(reflexivity) i ltac:(lia)) as P.
  now rewrite Nat.add_0_r in P.
Qed.
End MidAtoms27.

Module MidRows27.
Import QArith Qabs ZArith Lia List Lqa Uint63.
Import Series27 Transfer27 Cone27 Wave27 D27 GlueWord27 GlueArray27
  ListNotations Cases27 MidDefs27 MidOps27.

Import MidAtoms27.
Local Open Scope Q_scope.
Local Notation c := constant.
Lemma geom_pair r s t j : r*s==t -> geom r j*geom s j==geom t j.
Proof.
  intro E. induction j; [reflexivity|]. cbn [geom]. rewrite <-IHj.
  transitivity ((r*s)*(geom r j*geom s j)); [ring|rewrite E; reflexivity].
Qed.
Lemma dx302 p : dilate 302 (dx p) ≡ dilate 200 p.
Proof.
  intro j. unfold dx,dilate. rewrite Qmult_assoc.
  rewrite (geom_pair 302 (100#151) 200 j ltac:(reflexivity)). reflexivity.
Qed.
Lemma bin302 : dilate 302 (bin (150#151)) ≡ bin 300.
Proof.
  intro j. unfold dilate. induction j as [|j IH]; [reflexivity|].
  cbn [geom bin]. rewrite <-IH. unfold Qdiv. ring.
Qed.
Lemma geo302 s t : 302*s==t -> dilate 302 (geom s) ≡ geom t.
Proof. intros H0 j. apply geom_pair. assumption. Qed.
Definition a4 := scaleA 3%uint63 Fword.
Definition h4 := minusA (unit 6%uint63) a4.
Definition lineA (k:int) := minusA (unit 1%uint63) (shift (unit k)).
Definition geoA k := seqA (powers k).
Definition rootA := minusA Bword (scaleA 300%uint63 (shift Bword)).
Definition baseA := mulA (seqA test_i) rootA.
Definition dpA (t:bool) := minusA (unit 1%uint63)
  (scaleA 50%uint63 (shift (if t then a4 else unit 4%uint63))).
Definition factorA k :=
  match k with
  | 1%nat=>scaleA 4%uint63 h4
  | 2%nat=>scaleA 4%uint63 a4
  | 3%nat=>mulA a4 h4
  | 4%nat=>mulA (scaleA 4%uint63 a4)
      (minusA (unit 1%uint63) (scaleA 50%uint63 (shift h4)))
  | 6%nat=>scaleA 16%uint63 (mulA (lineA 230%uint63)
      (mulA (geoA 200%uint63) (mulA (geoA 240%uint63) (lineA 247%uint63))))
  | 7%nat=>minusA (unit 16%uint63)
      (minusA (unit 0%uint63) (scaleA 128%uint63 (shift (geoA 200%uint63))))
  | _=>unit 16%uint63
  end.
Definition rowA t k := mulA (mulA baseA (dpA t)) (factorA k).

Local Open Scope fps_scope.
Ltac derive :=
  match goal with
  | |- rep (mulA _ _) _ => eapply rep_mul; derive
  | |- rep (minusA _ _) _ => eapply rep_minus; derive
  | |- rep (scaleA _ _) _ => eapply rep_scale; derive
  | |- rep (shift _) _ => eapply rep_shift; derive
  | |- rep (unit _) _ => apply rep_unit
  | |- rep Fword _ => apply Fword_ok
  | |- rep Bword _ => apply Bword_ok
  | |- rep (seqA test_i) _ => apply test_ok
  | |- rep (geoA _) _ => apply geo_ok
  end.
Ltac constants :=
  repeat match goal with
  | |- context [inject_Z (to_Z ?x)] =>
    let z:=eval vm_compute in (inject_Z (to_Z x)) in
    change (inject_Z (to_Z x)) with z
  end.
Ltac distribute :=
  repeat first [rewrite dilate_mul | rewrite dilate_sub | rewrite dilate_sum |
     rewrite dilate_L | rewrite dilate_c | rewrite dilate_one].

Lemma base_ok : rep baseA (dilate 200 test * dilate 302 (root (150#151))).
Proof.
  unfold baseA,rootA. eapply rep_eq; [derive|]. constants.
  unfold root. distribute. rewrite bin302. ring.
Qed.
Lemma dp_ok t : rep (dpA t) (dilate 200 (diff (if t then a else one))).
Proof.
  destruct t; unfold dpA,a4; eapply rep_eq; [derive| |derive|];
  constants; unfold diff; try unfold GlueSeed27.F; distribute; ring.
Qed.
Definition extra k := special k (geom (100#151)*geom (120#151)*(one - c (247#302)*L)).
Lemma factor_ok k : (k<8)%nat ->
  rep (factorA k) (c 16*dilate 200 (mask k)*dilate 302 (extra k)).
Proof.
  intro K. do 8 (destruct k as [|k]; [shelve|]). lia.
  Unshelve. all: unfold factorA,mask,extra,special,b6;
    cbn [Nat.eqb]; unfold lineA,h4,a4;
    eapply rep_eq; [derive|]; constants.
  all: unfold GlueSeed27.F,h0,H,H_of; try rewrite <-delay_mul;
    distribute; try rewrite (geo302 (100#151) 200 ltac:(reflexivity));
    try rewrite (geo302 (120#151) 240 ltac:(reflexivity)); try ring.
  assert (E : dilate 200 (geom 1) ≡ geom 200).
  { intro i. apply geom_pair. reflexivity. }
  rewrite E. ring.
Qed.
Lemma row_ok t k : (k<8)%nat ->
  rep (rowA t k) (c 16*dilate 302 (source (if t then a else one) k)).
Proof.
  intro K. eapply rep_eq; [exact (rep_mul _ _ _ _
    (rep_mul _ _ _ _ base_ok (dp_ok t)) (factor_ok k K))|].
  unfold source,D0,Qinv,extra. rewrite dilate_mul,dx302,!dilate_mul. ring.
Qed.
End MidRows27.

Module MidData27.
(* Generate the candidate rows at build time.  No external table or
   decimal arithmetic is needed.  This file uses the same module and
   interface as FractalMid27Data.v; the existing verifier still checks
   every rounded value against the full, untruncated integer. *)
Import List ZArith Uint63.
Import ListNotations GlueWord27 GlueArray27.
Local Open Scope Z_scope.

Definition divisor i := times 16%uint63 (MidAtoms27.powers 302%uint63 i).

(* The arrays store positive and negative contributions separately in
   little-endian base 2^63. Discard the same number of low limbs from
   all three magnitudes to keep the VM's Z division small. *)
Definition rounded (v d:big) :=
  let omit := (length (fst d) - 3)%nat in
  let top l := value (skipn omit l) in
  let u := 100000000000000000000 * (top (fst v) - top (snd v)) in
  let m := top (fst d) in
  (u + m/2)/m.

Definition row t k :=
  let a := MidRows27.rowA t k in
  map (fun i=>rounded (get a i) (divisor i)) (seq 0 200).

(* Materialize each row just once. Masks 0 and 5 are identical. *)
Definition r00 := Eval vm_compute in row false 0.
Definition r01 := Eval vm_compute in row false 1.
Definition r02 := Eval vm_compute in row false 2.
Definition r03 := Eval vm_compute in row false 3.
Definition r04 := Eval vm_compute in row false 4.
Definition r06 := Eval vm_compute in row false 6.
Definition r07 := Eval vm_compute in row false 7.
Definition r10 := Eval vm_compute in row true 0.
Definition r11 := Eval vm_compute in row true 1.
Definition r12 := Eval vm_compute in row true 2.
Definition r13 := Eval vm_compute in row true 3.
Definition r14 := Eval vm_compute in row true 4.
Definition r16 := Eval vm_compute in row true 6.
Definition r17 := Eval vm_compute in row true 7.

Definition zs (b:bool) (k:nat) : list Z :=
  match b,k with
  | false, 0%nat => r00
  | false, 1%nat => r01
  | false, 2%nat => r02
  | false, 3%nat => r03
  | false, 4%nat => r04
  | false, 5%nat => r00
  | false, 6%nat => r06
  | false, 7%nat => r07
  | true, 0%nat => r10
  | true, 1%nat => r11
  | true, 2%nat => r12
  | true, 3%nat => r13
  | true, 4%nat => r14
  | true, 5%nat => r10
  | true, 6%nat => r16
  | true, 7%nat => r17
  | _,_ => []
  end.
End MidData27.

Module MidBatch27.
Import ZArith QArith Qabs Lqa Lia List.
Import Series27 D27 Range27 HRational27 Cases27 MidDefs27 MidInt27 MidFix27
  MidBound27 MidLine27 MidScan27 MidData27.
Local Open Scope Z_scope.
Record pair := Pair { short:bool; x:list Z; y:list Z }.
Definition row := bool->nat->pair.
Definition off k := match k with 0%nat|1%nat|7%nat=>0|3%nat=>199|_=>99 end.
Definition check1 a b c (r:row) t k :=
  let p:=r t k in
  ok (short p) k a b (c-off k) (x p) (y p) (zs t k).
Definition batch a b c r :=
  (0 <? a) && (0 <? b) && (c <=? 800) &&
  forallb (fun k=>check1 a b c r false k && check1 a b c r true k) (seq 0 8).
Definition solved a b := exists c r,batch a b c r=true.

Local Open Scope Q_scope.
Definition tail := forall (t:bool) k, (k<8)%nat -> forall j, (200<=j)%nat ->
  -(1#200)<=source (if t then Series27.a else one) k j<= -cap k.
Definition answers h := exists d,forall (t:bool) k, (k<8)%nat ->
  answer (late k) h lam0 (d-offset k) V (W k)
    (source (if t then Series27.a else one) k).

Lemma batch_ok {a b h} : table zs -> tail -> solved a b ->
  ratio b<=h -> h<=ratio a -> answers h.
Proof.
  intros T0 U (c & r & X0) L N. unfold batch in X0.
  apply andb_prop in X0 as [X0 F]. apply andb_prop in X0 as [X0 C].
  apply andb_prop in X0 as [A B]. apply Z.ltb_lt in A,B. apply Z.leb_le in C.
  exists (center c). intros t k K. rewrite forallb_forall in F.
  specialize (F k ltac:(apply in_seq;lia)). apply andb_prop in F.
  assert (G:check1 a b c r t k=true) by (destruct t;tauto).
  assert (D:center (c-off k)==center c-offset k).
  { unfold center. rewrite inject_Z_minus.
    assert ((1#100)*inject_Z (off k)==offset k).
    { destruct k as [|[|[|[|[|[|[|[|k]]]]]]]];reflexivity. }
    rewrite <-H0. ring. }
  assert (D1:center (c-off k)<=8).
  { unfold center. assert ((c-off k<=800)%Z).
    { unfold off. destruct k as [|[|[|[|[|[|[|[|k]]]]]]]];lia. }
    rewrite Zle_Qle in H0. change (inject_Z 800) with 800 in H0. lra. }
  pose proof (certified _ _ _ _ _ _ _ _ _ _ A B L N D1 (T0 t k K) G (U t k K))
    as R.
  unfold answer in *. destruct R as [p P]. exists p. split;[exact (proj1 P)|].
  intro i. rewrite <-D. apply (proj2 P).
Qed.
End MidBatch27.

Module MidBase27.
(* The central-binomial series supplies the common square-root factor.
   We work first in the y=(3/2)L variable of the energy identity, and
   then scale to the x=(151/100)L variable of the source certificates. *)
Import QArith ZArith Lqa Lia.
Import Series27 Transfer27 Cone27 Wave27 D27 Angular27 Energy27 Cases27 MidDefs27.
Local Open Scope Q_scope.
Local Notation c := constant.
Local Open Scope fps_scope.

Definition lin t := one-c t*L.
Lemma lin1 : one-L ≡ lin 1.
Proof. unfold lin. ring. Qed.
Lemma lin_geom t : lin t*geom t ≡ one.
Proof. unfold lin. rewrite (comm (c t) L),delay_mul. apply geometric. Qed.

Lemma lin_log t : theta (lin t) ≡ -disk t*lin t.
Proof.
  transitivity (-(c t*L)).
  - unfold lin. rewrite theta_d,d_sub,d_product,d_one,d_c,d_L. ring.
  - transitivity (-(c t*L)*(lin t*geom t)); [rewrite lin_geom|unfold disk]; ring.
Qed.

Lemma geom_log t : theta (geom t) ≡ disk t*geom t.
Proof.
  pose proof (theta_mor _ _ (lin_geom t)) as A.
  rewrite th_product,lin_log,th_one in A.
  transitivity ((lin t*geom t)*theta (geom t)); [rewrite lin_geom; ring|].
  transitivity (geom t*(-disk t*lin t*geom t + lin t*theta (geom t))+
    disk t*(lin t*geom t)*geom t); [ring|rewrite A,lin_geom; ring].
Qed.

Lemma bin_step t : lin t*theta (bin t) ≡ c (1#2)*c t*L*bin t.
Proof.
  transitivity (c t*L*(c (1#2)*bin t+theta (bin t))-c t*L*theta (bin t));
    [|ring].
  unfold lin.
  assert (F : theta (bin t) ≡ L*(c t*(c (1#2)*bin t+theta (bin t)))).
  { rewrite delay_mul,!const_mul. intros [|n]; [reflexivity|].
    unfold theta. cbn [delay]. unfold scale,add,theta. cbn [bin].
    rewrite (const_mul _ _ n). unfold scale. pose proof (qn_pos n). field. lra. }
  transitivity (theta (bin t)-c t*L*theta (bin t)); [ring|].
  rewrite F at 1. ring.
Qed.

Lemma bin_log t : theta (bin t) ≡ c (1#2)*disk t*bin t.
Proof.
  transitivity (geom t*(lin t*theta (bin t))).
  - rewrite assoc, (comm (geom t)),lin_geom. ring.
  - rewrite bin_step. unfold disk. ring.
Qed.

Lemma bin_root t : bin t*root t ≡ one.
Proof.
  assert (A : theta (bin t*root t) ≡ zero).
  { change (theta (bin t*(lin t*bin t)) ≡ zero).
    rewrite !th_product,lin_log,bin_log. ring. }
  intros [|n].
  { unfold root,sub,add,opp,one,L. cbn [mul constant bin delay]. ring. }
  specialize (A (S n)). unfold theta,zero in A. cbn [constant] in A.
  unfold one. cbn [constant]. pose proof (qn_pos n). nra.
Qed.

Lemma scale_lin x t y : (x*t==y)%Q -> dilate x (lin t) ≡ lin y.
Proof.
  intro A. unfold lin. rewrite dilate_sub,dilate_mul,dilate_c,dilate_L,dilate_one.
  rewrite <- A,times_c. ring.
Qed.

Lemma scale_geom x t y : (x*t==y)%Q -> dilate x (geom t) ≡ geom y.
Proof.
  intros E n. unfold dilate. induction n as [|n IH]; [reflexivity|].
  cbn [geom]. rewrite <- IH,<- E. ring.
Qed.

Lemma scale_bin {x t} y : (x*t==y)%Q -> dilate x (bin t) ≡ bin y.
Proof.
  intros E n. unfold dilate. induction n as [|n IH]; [reflexivity|].
  cbn [geom bin]. rewrite <- IH,<- E. unfold Qdiv. ring.
Qed.

Definition norm_R k := bin 1 * special k
   (lin (2#3)*lin (4#5)*geom (247#300)).

Lemma norm_R_eq k : normed (R k) ≡ norm_R k.
Proof.
  unfold normed,R,norm_R,special.
  rewrite dilate_mul, (scale_bin 1) by reflexivity.
  destruct (b6 k); [|rewrite dilate_one; reflexivity].
  rewrite lin1.
  change (bin 1*dilate (2#3) (lin 1*lin (6#5)*geom (247#200)) ≡
          bin 1*(lin (2#3)*lin (4#5)*geom (247#300))).
  rewrite !dilate_mul,(scale_lin _ 1 (2#3)),(scale_lin _ (6#5) (4#5)),
    (scale_geom _ _ (247#300)) by reflexivity. reflexivity.
Qed.

Lemma norm_log k : theta (normed (R k)) ≡
  (c (1#2)*disk 1+adj k)*normed (R k).
Proof.
  rewrite norm_R_eq. unfold norm_R,special,adj. destruct (b6 k).
  - rewrite !th_product,bin_log,!lin_log,geom_log. ring.
  - rewrite th_product,bin_log,th_one. ring.
Qed.

Lemma combine f : dilate (150#151) (normed f) ≡ dx f.
Proof.
  intros j. unfold normed,dx,dilate. rewrite Qmult_assoc.
  pose proof (scale_geom (150#151) (2#3) (100#151) ltac:(reflexivity) j) as S.
  unfold dilate in S. rewrite S.
  reflexivity.
Qed.

Theorem log_R : MidDefs27.log_R.
Proof.
  intro k. rewrite <-combine,th_dilate,norm_log,dilate_mul. reflexivity.
Qed.

Lemma dx_inv k : dx (R k)*Qinv k ≡ one.
Proof.
  unfold R,dx,Qinv,special.
  rewrite dilate_mul,(scale_bin (150#151)) by reflexivity.
  destruct (b6 k).
  - rewrite lin1.
    change (bin (150#151)*dilate (100#151) (lin 1*lin (6#5)*geom (247#200))*
            (root (150#151)*(geom (100#151)*geom (120#151)*lin (247#302))) ≡ one).
    rewrite !dilate_mul,(scale_lin _ 1 (100#151)),(scale_lin _ (6#5) (120#151)),
      (scale_geom _ _ (247#302)) by reflexivity.
    transitivity ((bin (150#151)*root (150#151))*
      (lin (100#151)*geom (100#151))*(lin (120#151)*geom (120#151))*
      (lin (247#302)*geom (247#302))); [ring|rewrite bin_root,!lin_geom; ring].
  - rewrite dilate_one. transitivity (bin (150#151)*root (150#151));
      [ring|apply bin_root].
Qed.

Theorem src : MidDefs27.src.
Proof.
  intros b k. unfold source. transitivity (dx (R k)*Qinv k*dx (test*D0 b k)).
  - ring.
  - rewrite dx_inv. ring.
Qed.

(* The extra (1-L) in Energy27.launch changes +1/2 to -1/2. *)
Definition drift u k := c (qn u)*Angular27.v-c (1#2)*disk 1+adj k.

Lemma drift_0 u k : drift u k O==0.
Proof.
  assert (V0 : Angular27.v O==0) by reflexivity.
  assert (A0 : adj k O==0) by (unfold adj; destruct (b6 k); reflexivity).
  assert (D0 : disk 1 O==0) by reflexivity.
  unfold drift,sub,add,opp. cbn [mul constant]. rewrite V0,A0,D0. ring.
Qed.

Lemma norm_power u : theta (normed (power u)) ≡ c (qn u)*Angular27.v*normed (power u).
Proof.
  induction u; cbn [power].
  - unfold normed. rewrite dilate_one,th_one,qn0. ring.
  - rewrite Pulse27.normed_mul,th_product,Pulse27.step1,IHu,qnS,plus_c. ring.
Qed.

Lemma log_launch u k :
  theta ((one-L)*normed (power u*R k)) ≡
    drift u k*((one-L)*normed (power u*R k)).
Proof.
  rewrite lin1,Pulse27.normed_mul,!th_product,lin_log,norm_power,norm_log.
  unfold drift. ring.
Qed.

Lemma initial u k : (0<normed (mul (power u) (R k)) O)%Q.
Proof.
  assert (R0 : R k O==1) by (unfold R,special; destruct (b6 k); reflexivity).
  assert (A0 : a O==3#4) by reflexivity.
  unfold normed,dilate. cbn [geom mul]. rewrite R0.
  induction u as [|u IH]; [vm_compute; reflexivity|].
  cbn [power mul]. rewrite A0. lra.
Qed.

Theorem fire : MidDefs27.fire.
Proof.
  intros u k S. apply (dilate_pos (2#3) _ ltac:(lra)).
  exact (launch (drift_0 u k) (log_launch u k) (initial u k) S).
Qed.

End MidBase27.

Module MidEnergyBase27.
(* Multiplying a real symbol by |1-z|^2 is equivalent to taking an
   ordinary first difference of its input, including the last endpoint. *)
Import QArith ZArith Qabs Lqa Lia List.
Import Series27 Wave27 D27 Energy27 Cov27 Gram27 Perturb27 HNorm27.
Local Open Scope Q_scope.
Local Notation c := constant.

Definition lap (q:ser) := sub (sub (sub (add q q) (delay q)) (tail q)) (scale (q O) L).

Lemma ip_next n p q : ip (S n) (delay p) q == ip n p (tail q).
Proof. unfold ip. rewrite sum_head. cbn [delay]. unfold tail. cbn [delay]. ring. Qed.

Lemma lower n p : short n p -> ip n p (tail p) == ip n p (delay p).
Proof.
  intro A. rewrite <-ip_next,ip_sym. apply ip_wide; [assumption|lia].
Qed.

Lemma lap_energy n f p : short n p ->
  energy n (lap f) p == energy (S n) f (dev p 1).
Proof.
  intro A. unfold lap. rewrite !en_diff,en_sum,en_scale.
  assert (K: mul f (dev p 1) ≡ sub (mul f p) (delay (mul f p))).
  { unfold dev. cbn [shift]. rewrite <- !delay_mul. ring. }
  assert (B: mul (delay f) p ≡ delay (mul f p)) by (rewrite <- !delay_mul;ring).
  unfold energy. rewrite (ip_eq _ _ _ _ _ (reflexivity _) K).
  unfold dev. cbn [shift]. rewrite ip_left_sub,!ip_sub,ip_move.
  rewrite (ip_next n p (mul f p)),!(ip_wide n (S n) p _ A ltac:(lia)).
  rewrite (ip_eq _ _ _ _ _ (reflexivity _) B),
     (ip_eq _ _ _ _ _ (reflexivity _) (prod_tail f p)),ip_sum,
     (ip_eq _ _ _ _ _ (reflexivity _) (const_mul _ _)),ip_scale,(lower n p A),
     (ip_eq _ _ _ _ _ (reflexivity _) (delay_mul p)). ring.
Qed.

Lemma lap_scale x q : lap (scale x q) ≡ scale x (lap q).
Proof.
  intros [|i]; unfold lap,scale,sub,add,opp,tail;cbn [delay];unfold scale;ring.
Qed.

Lemma half : add one (form (scale (-(1#2)) (MidDefs27.disk 1))) ≡ lap (c (1#4)).
Proof.
  assert (A : forall j, geom 1 j==1).
  { induction j; [reflexivity|cbn [geom];rewrite IHj;ring]. }
  assert (B:MidDefs27.disk 1 ≡ delay (geom 1)).
  { unfold MidDefs27.disk. rewrite <-delay_mul. ring. }
  unfold form. rewrite <-const_mul,B,const_mul. intros [|[|j]]; try reflexivity.
  unfold lap,tail,scale,sub,opp,add,L,one. cbn [constant delay].
  unfold scale. cbn [delay]. rewrite !A. ring.
Qed.

(* For x in (0,1), this is the quotient of form(disk x). *)
Definition kernel (x:Q) := add (c (x/(1-x))) (scale ((1+x)/(1-x)) (MidDefs27.disk x)).

Lemma dk x : MidDefs27.disk x ≡ scale x (delay (geom x)).
Proof. unfold MidDefs27.disk. rewrite <-const_mul,<-delay_mul. ring. Qed.

Lemma disk_lap x : x<1 -> form (MidDefs27.disk x) ≡ lap (kernel x).
Proof.
  intro P. unfold form,lap,kernel.
  intros [|[|j]]; unfold tail,sub,add,opp,scale,L,one;cbn [constant delay];
    unfold scale,sub,add,opp; repeat rewrite (dk x _); unfold scale;cbn [delay geom];
    field; lra.
Qed.
End MidEnergyBase27.

Module MidEnergyCert27.
(* The integer list is proposed by fibdec_mid27energy.py. All arithmetic
   needed for its acceptance, including the change of variable in the
   angular factor, is checked below. *)
Import QArith ZArith Qabs Lqa Lia List.
Import Series27 Wave27 D27 Energy27 Cov27 Gram27 Perturb27 HNorm27
  IntPoly27 Factors27 MidEnergyBase27 ListNotations.
Local Open Scope Z_scope.

Definition candidate : vec := [
  1863876824;20111403;-1554500624;313654049;-189984131;-257849536;
  -2979900;-37092098;-49782671;-6404415;-5332161;-8001321;
  -652754;466836;-221825;843926;1059740;794859;
  838231;794845;655211;577244;505097;422752;
  358569;304821;255411;214371;180191;150732;
  126022;105403;88001;73418;61243;51045;
  42520;35407;29468;24515;20386;16947;
  14082;11698;9714;8064;6692;5552;
  4605;3819;3166;2624;2174;1801;
  1492;1235;1023;847;701;580;
  480;397;328;271;224;186;
  153;127;105;87;72;59;
  49;40;33;27;23;19;
  15;13;11;9;7;6;
  5;4;3;3;2;2]%Z.

Fixpoint sums (k:Z) (a:vec) : vec :=
  match a with []=>[] | x::l => (k+x)::sums (k+x) l end.
Definition reduced := sqr (sums 0 pp).
Definition liftz (a:vec) :=
  subtr (subtr (subtr (plus a a) (0::a)) (zv a)) [0;hd 0 a].

Definition za := [300;-247].
Definition zb := [3;-2].
Definition zc := [5;-4].
Definition weight := 100000000000000000000000000000000.
Definition base := subtr (plus [12500000000000000000000000000000]
  (amps 4000 reduced)) (amps 10000000000000000 (sqr candidate)).
Definition rhs := subtr (subtr (amps 74100 (prod zb zc))
   (amps 318 (prod za zc))) (amps 1060 (prod za zb)).
Definition residue := plus (amps 53 (prod (prod (prod za zb) zc) base))
  (amps weight (prod [1;1] rhs)).

Lemma lap_vec : raw (liftz reduced) ≡ raw (sqr pp).
Proof. apply raw_eq. vm_compute. reflexivity. Qed.

Local Open Scope Q_scope.
Local Notation c := constant.
Local Notation eta := (1#100000000000000000000000000000000).
Local Notation eps := (1#10000000000000000).
Local Notation gamma := (1#23850000000000000000000000000000000000).

Lemma numeric n : norm 1 n (read gamma residue) <= 1#1000.
Proof. apply bound; [lra|vm_compute; discriminate]. Qed.

Lemma lap_raw a : raw (liftz a) ≡ lap (raw a).
Proof.
  unfold liftz,lap. rewrite !raw_diff,raw_plus,raw_delay,raw_zv,raw_delay.
  assert (E:raw [hd 0%Z a] ≡ c (raw a O)).
  { rewrite Launch27.raw_const. destruct a;reflexivity. }
  rewrite E, <-const_mul,<- !delay_mul. ring.
Qed.

Definition g := read eta reduced.
Definition squareQ := read eps (sqr candidate).
Lemma f_lap : Launch27.f ≡ lap g.
Proof.
  unfold Launch27.f,g,read. rewrite lap_scale. intro i. unfold scale.
  rewrite <-(lap_vec i),(lap_raw _ i). reflexivity.
Qed.

Local Open Scope fps_scope.
Definition den (r:Q) := one-c r*L.
Definition wide := den (247#300)*den (2#3)*den (4#5).
Definition target := c (1#8)+c 4000*g-squareQ +
     (kernel (247#300)-kernel (2#3)-kernel (4#5)).
Lemma den_inv r : den r*geom r ≡ one.
Proof. unfold den. rewrite (comm (c r) L),delay_mul. apply geometric. Qed.
Lemma den_kernel r : (r<1)%Q -> den r*kernel r ≡ c (r/(1-r))*(one+L).
Proof.
  intro R. unfold kernel,MidDefs27.disk. rewrite <-const_mul.
  transitivity (den r*c (r/(1-r)) + c ((1+r)/(1-r))*c r*L*(den r*geom r)); [ring|].
  rewrite den_inv. unfold den.
  assert (E : c ((1+r)/(1-r))*c r-c r*c (r/(1-r)) ≡ c (r/(1-r))).
  { rewrite <- !Transfer27.times_c,<-Transfer27.minus_c.
    apply const_respects. field; lra. }
  transitivity (c (r/(1-r))+L*(c ((1+r)/(1-r))*c r-c r*c (r/(1-r))));
    [ring|rewrite E;ring].
Qed.

Lemma expanded :
  wide * target ≡ wide*(c (1#8)+c 4000*g-squareQ) +
    (one+L)*(c (247#53)*den (2#3)*den (4#5) -
      c 2*den (247#300)*den (4#5) - c 4*den (247#300)*den (2#3)).
Proof.
  assert (A:den (247#300)*kernel (247#300) ≡ c (247#53)*(one+L)).
  { rewrite den_kernel by lra. apply mul_respects; [apply const_respects|]; reflexivity. }
  assert (B:den (2#3)*kernel (2#3) ≡ c 2*(one+L)).
  { rewrite den_kernel by lra. apply mul_respects; [apply const_respects|]; reflexivity. }
  assert (C:den (4#5)*kernel (4#5) ≡ c 4*(one+L)).
  { rewrite den_kernel by lra. apply mul_respects; [apply const_respects|]; reflexivity. }
  transitivity (wide*(c (1#8)+c 4000*g-squareQ) +
    ((den (247#300)*kernel (247#300))*den (2#3)*den (4#5) -
     (den (2#3)*kernel (2#3))*den (247#300)*den (4#5) -
     (den (4#5)*kernel (4#5))*den (247#300)*den (2#3))).
  - unfold wide,target. ring.
  - rewrite A,B,C. ring.
Qed.

Lemma cleared : read gamma residue ≡ wide*target.
Proof.
  assert (A:raw za ≡ c 300*den (247#300)) by (unfold za,den;Launch27.finite).
  assert (B:raw zb ≡ c 3*den (2#3)) by (unfold zb,den;Launch27.finite).
  assert (C:raw zc ≡ c 5*den (4#5)) by (unfold zc,den;Launch27.finite).
  assert (P:raw [1;1]%Z ≡ one+L) by Launch27.finite.
  rewrite expanded. unfold wide,residue,base,rhs,weight,g,squareQ,read.
  Launch27.expand. rewrite A,B,C,P. ring.
Qed.

End MidEnergyCert27.

Module MidEnergy27.
(* Positivity of both middle-range logarithmic derivative kernels. *)
Import QArith ZArith Qabs Lqa Lia List.
Import Series27 Wave27 D27 Energy27 Cov27 Gram27 Perturb27 HNorm27
  IntPoly27 Numeric27 MidEnergyBase27 MidEnergyCert27.
Local Open Scope Q_scope.
Local Notation c := constant.

Lemma geom_norm x y : 0<=x -> 0<=y -> 1+x*y<=y ->
  forall n, norm 1 n (geom x)<=y.
Proof.
  intros X Y U. induction n; [exact Y|].
  change (1+1*norm 1 n (scale x (geom x))<=y).
  rewrite norm_scale,Qabs_pos by exact X. nra.
Qed.

Lemma residual n : norm 1 n target<=1#10.
Proof.
  pose proof (numeric n) as N. rewrite cleared in N.
  assert (A:norm 1 n (geom (247#300))<=6) by (apply geom_norm;lra).
  assert (B:norm 1 n (geom (2#3))<=3) by (apply geom_norm;lra).
  assert (C:norm 1 n (geom (4#5))<=5) by (apply geom_norm;lra).
  pose proof (H27.product _ _ _ _ _ A (H27.product _ _ _ _ _ B
    (H27.product _ _ _ _ _ C N))) as F.
  assert (K:(geom (247#300)*(geom (2#3)*(geom (4#5)*(wide*target))))%fps ≡ target).
  { transitivity ((den (247#300)*geom (247#300))*(den (2#3)*geom (2#3))*
      (den (4#5)*geom (4#5))*target)%fps;
      [unfold wide;ring|rewrite !den_inv;ring]. }
  rewrite K in F. lra.
Qed.

Lemma angular {n p} : short n p ->
  0<=energy n Launch27.f p<=energy n (form Angular27.v) p.
Proof.
  intro A. split; [apply sqr_nonnegative; lra|].
  apply (Strong27.first Launch27.pv Launch27.pb Launch27.f).
  - exact Launch27.at_v.
  - reflexivity.
  - exact Launch27.at_dv.
  - apply (HAng27.approx Launch27.pc Launch27.pb).
    + intro i. rewrite <-Launch27.at_d. apply small_d.
    + intro i. rewrite <-Launch27.at_c. apply small_c.
    + exact small_b.
    + intro i. rewrite <-Launch27.at_p. apply small_p.
  - exact A.
Qed.

Lemma constant_en x n p : energy n (c x) p == x*energy n one p.
Proof.
  assert (E:c x ≡ scale x one) by (rewrite <-const_mul;ring).
  rewrite (en_eq E),en_scale. reflexivity.
Qed.

Lemma budget n p : short (S n) p -> 0<p O ->
  let E := fun f => energy (S n) f p in
  0 < E (c (1#4)) + 4000*E g +
       (E (kernel (247#300)) - E (kernel (2#3)) - E (kernel (4#5))).
Proof.
  intros A P. cbv zeta.
  pose proof (en_abs (S n) target p A) as B.
  apply Qabs_Qle_condition in B.
  pose proof (residual (S n)) as R.
  pose proof (one_strict n p P) as M.
  assert (K:-(1#10)*energy (S n) one p <= energy (S n) target p) by nra.
  assert (Y:0<=energy (S n) squareQ p) by (apply sqr_nonnegative;lra).
  unfold target in K. rewrite !en_sum,!en_diff,!en_sum,
     (en_eq (const_mul 4000 g)),en_scale,constant_en in K.
  rewrite constant_en. lra.
Qed.

Lemma lower_bound k n p : short (S n) p -> 0<p O ->
  0 < energy (S n) (lap (c (1#4))) p + 4000*energy (S n) Launch27.f p
      + energy (S n) (form (MidDefs27.adj k)) p.
Proof.
  intros A P.
  assert (G:0<dev p 1 O).
  { change (0<p O + -0). lra. }
  rewrite lap_energy by exact A. unfold MidDefs27.adj. destruct (MidDefs27.b6 k).
  - pose proof (budget (S n) (dev p 1) (dev_short _ _ 1 A) G) as V.
    rewrite (en_eq f_lap),
      (en_eq (form_diff _ _)),en_diff,
      (en_eq (form_diff _ _)),en_diff.
    rewrite (en_eq (disk_lap (247#300) ltac:(lra))),
      (en_eq (disk_lap (2#3) ltac:(lra))),
      (en_eq (disk_lap (4#5) ltac:(lra))).
    rewrite !lap_energy by exact A. exact V.
  - assert (F:form zero ≡ scale 0 one).
    { intros [|[|i]]; reflexivity. }
    pose proof (one_strict (S n) _ G). pose proof (angular A).
    rewrite (en_eq F),en_scale,constant_en. lra.
Qed.

Theorem energy : MidDefs27.energy.
Proof.
  intros u k U n h H0. rewrite use_take. set (p:=take (S n) h).
  assert (A:short (S n) p) by apply take_short.
  assert (G:4000<=qn u).
  { change (inject_Z 4000<=inject_Z (Z.of_nat u)). rewrite <-Zle_Qle; lia. }
  pose proof (lower_bound k n p A H0) as B.
  pose proof (angular A) as F.
  assert (K : MidDefs27.force u k ≡
    (lap (c (1#4))+scale (qn u) (form Angular27.v)+form (MidDefs27.adj k))%fps).
  { unfold MidDefs27.force.
    rewrite !const_mul,form_add,form_diff,!form_scale,<-half,form_scale.
    rewrite <- !const_mul. change (-(1#2))%Q with (-1#2)%Q. ring. }
  rewrite (en_eq K),!en_sum,en_scale. nra.
Qed.
End MidEnergy27.

Module MidTau27.
(* Bounds for sqrt(1-(150/151)x)/(1-x), with a weighted bound on
   its first differences valid at every index, including index zero. *)
Import QArith Qabs Qround ZArith Lqa Lia.
Import Series27 Wave27 D27 HNorm27 MidDefs27.
Local Open Scope Q_scope.
Local Notation t := (150#151).
Definition rho := 53#50.
Definition K n := (27#1000000)*geom rho (200-n)%nat.
Definition sq := root t.
Definition tau := mul (geom 1) sq.
Definition fee n := -(sq (S n)).
Definition ratio n := t*(2*qn n+1)/(2*qn n+4).

Lemma geo1 n : 1<=geom rho n.
Proof. induction n; [apply Qle_refl|]. cbn [geom]. unfold rho in *. lra. Qed.
Lemma K_min n : 27#1000000<=K n.
Proof. unfold K. pose proof (geo1 (200-n)%nat). lra. Qed.
Lemma K_last n : (200<=n)%nat -> K n==27#1000000.
Proof. intro N. unfold K. replace (200-n)%nat with O by lia. reflexivity. Qed.
Lemma K_step n : (n<200)%nat -> K n==rho*K (S n).
Proof.
  intro N. unfold K. replace (200-n)%nat with (S (200-S n)) by lia.
  cbn [geom]. ring.
Qed.
Lemma K_shift n : K n<=rho*K (S n).
Proof.
  destruct (lt_dec n 200).
  - rewrite K_step by assumption. apply Qle_refl.
  - rewrite !K_last by lia. unfold rho. lra.
Qed.

Lemma fee_bin n : fee n == t/(2*qn (S n))*bin t n.
Proof.
  assert (A : sq ≡ (bin t - L*(constant t*bin t))%fps) by (unfold sq,root; ring).
  rewrite delay_mul,const_mul in A.
  unfold fee. rewrite (A (S n)). unfold sub,add,opp. cbn [delay bin].
  unfold scale. rewrite qnS. pose proof (qn_nneg n). field. lra.
Qed.

Lemma fee_step n : fee (S n) == ratio n*fee n.
Proof.
  rewrite !fee_bin. cbn [bin]. unfold ratio. rewrite !qnS.
  pose proof (qn_nneg n). field; lra.
Qed.
Lemma ratio_eq n : ratio n*(2*qn n+4) == t*(2*qn n+1).
Proof. unfold ratio. pose proof (qn_nneg n). field; lra. Qed.
Lemma ratio_pos n : 0<=ratio n<=t.
Proof. pose proof (ratio_eq n). pose proof (qn_nneg n). split; nra. Qed.
Lemma fee_pos n : 0<=fee n.
Proof.
  induction n as [|n IH]; [change (0<=75#151); lra|].
  rewrite fee_step. apply Qmult_le_0_compat; [apply ratio_pos|assumption].
Qed.

Lemma tau_step n : tau (S n) == tau n - fee n.
Proof.
  assert (A : same (tail (geom 1)) (geom 1)).
  { intro k. change (1*geom 1 k == geom 1 k). ring. }
  change (1*sq (S n) + mul (tail (geom 1)) sq n == tau n - fee n).
  rewrite (mul_respects _ _ A _ _ (reflexivity sq) n). unfold tau,fee. ring.
Qed.

(* Integer rounding only in the finite certificate. *)
Local Notation z := inject_Z.
Local Notation scale0 := (1000000000000:Q).
Fixpoint sample n : Z*Z :=
  match n with
  | O => (Qfloor (scale0*(75#151)),1000000000000%Z)
  | S m => let '(u,v) := sample m in (Qfloor (ratio m*z u),(v-u)%Z)
  end.

Lemma sample_ok n :
  let '(u,v) := sample n in
  z u<=scale0*fee n<=z u+qn (S n) /\
  z v-qn n*qn (S n)<=scale0*tau n<=z v.
Proof.
  induction n as [|n IH].
  - change (z (Qfloor (scale0*(75#151)))<=scale0*(75#151)<=
            z (Qfloor (scale0*(75#151)))+1 /\
            scale0-0*1<=scale0*1<=scale0). split; split; vm_compute; discriminate.
  - cbn [sample]. destruct (sample n) as [u v].
    unfold Z.sub. rewrite fee_step, tau_step, inject_Z_plus, inject_Z_opp.
    pose proof (Qfloor_le (ratio n*z u)).
    pose proof (Qlt_floor (ratio n*z u)) as T. rewrite inject_Z_plus in T.
    change (z 1) with 1 in T.
    pose proof (ratio_pos n). pose proof (qn_nneg n).
    destruct IH as [[A B] [C D]].
    pose proof (mul_le_l _ _ _ (proj1 (ratio_pos n)) A).
    pose proof (mul_le_l _ _ _ (proj1 (ratio_pos n)) B).
    pose proof (Qmult_le_compat_r _ _ _ (proj2 (ratio_pos n)) (Qlt_le_weak _ _ (qn_pos n))).
    rewrite !qnS in *. repeat split; lra.
Qed.

Lemma at199 : fee 199<=27#1000000 /\
  79#1000<=tau 199-151*fee 199 /\ tau 199<=9#100.
Proof.
  pose proof (sample_ok 199) as H.
  let p := eval vm_compute in (sample 199) in
    change (z (fst p)<=scale0*fee 199<=z (fst p)+200 /\
            z (snd p)-199*200<=scale0*tau 199<=z (snd p)) in H.
  cbv [fst snd inject_Z] in H. repeat split; lra.
Qed.

Lemma fee_decay n : fee (S n)<=t*fee n.
Proof. rewrite fee_step. apply Qmult_le_compat_r; [apply ratio_pos|apply fee_pos]. Qed.

Lemma after199 n : (199<=n)%nat ->
  fee n<=27#1000000 /\ 79#1000<=tau n-151*fee n /\ tau n<=9#100.
Proof.
  intro N. induction N; [exact at199|].
  rewrite tau_step. pose proof (fee_decay m). pose proof (fee_pos m).
  repeat split; lra.
Qed.

Lemma tau_bound n : (200<=n)%nat -> 79#1000<=tau n<=9#100.
Proof.
  intro N. pose proof (after199 n ltac:(lia)). pose proof (fee_pos n). split; lra.
Qed.
Lemma tau_all n : 0<=tau n<=1.
Proof.
  assert (A : tau (n+200)%nat<=tau n).
  { generalize 200%nat. intro m. induction m; [rewrite Nat.add_0_r; apply Qle_refl|].
    rewrite Nat.add_succ_r,tau_step. pose proof (fee_pos (n+m)%nat). lra. }
  split; [pose proof (tau_bound (n+200)%nat ltac:(lia)); lra|].
  clear A. induction n as [|n IH]; [apply Qle_lteq;right;reflexivity|].
  rewrite tau_step. pose proof (fee_pos n). lra.
Qed.

Lemma qn_order i j : (i<=j)%nat -> qn i<=qn j.
Proof. intro E. induction E; [apply Qle_refl|rewrite qnS; lra]. Qed.
Lemma ratio_low n : (n<28)%nat -> rho*ratio n<=1.
Proof.
  intro N. pose proof (qn_order n 27 ltac:(lia)) as A. change (qn n<=27) in A.
  assert (rho*ratio n*(2*qn n+4)<=2*qn n+4).
  { rewrite <-Qmult_assoc,ratio_eq. unfold rho. lra. }
  pose proof (qn_nneg n). nra.
Qed.
Lemma ratio_high n : (28<=n)%nat -> 1<=rho*ratio n.
Proof.
  intro N. pose proof (qn_order _ _ N) as A. change (28<=qn n) in A.
  assert (2*qn n+4<=rho*ratio n*(2*qn n+4))
    by (rewrite <-Qmult_assoc,ratio_eq; unfold rho; lra).
  pose proof (qn_nneg n). nra.
Qed.

Lemma large_geom n : geom 3 n <= geom rho (20*n)%nat.
Proof.
  induction n as [|n IH]; [apply Qle_refl|].
  rewrite Nat.mul_succ_r, Nat.add_comm, geom_plus.
  change (3*geom 3 n<=geom rho 20*geom rho (20*n)%nat).
  eapply Qle_trans; [apply mul_le_l; [lra|exact IH]|].
  apply Qmult_le_compat_r.
  - vm_compute; discriminate.
  - pose proof (geo1 (20*n)%nat). lra.
Qed.
Lemma first_K : 1<=K O.
Proof.
  pose proof (large_geom 10) as A.
  assert (B : 59049<=geom 3 10) by (vm_compute;discriminate).
  pose proof (Qle_trans _ _ _ B A) as D.
  change (59049<=geom rho 200) in D.
  change (1<=(27#1000000)*geom rho 200). clear A B. lra.
Qed.
Lemma start_fee : fee O<=K (S O).
Proof.
  pose proof first_K as A. rewrite K_step in A by lia. unfold rho in A.
  assert (F : fee O==75#151) by reflexivity. rewrite F. lra.
Qed.
Lemma start_root : Qabs (sq O)<=K O.
Proof. assert (F : Qabs (sq O)==1) by reflexivity. rewrite F. exact first_K. Qed.
Local Opaque K fee ratio tau.
Lemma fee_K n : fee n<=K (S n).
Proof.
  destruct (le_dec n 28) as [N|N].
  - induction n as [|n IH].
    + exact start_fee.
    + specialize (IH ltac:(lia)). rewrite K_step in IH by lia.
      rewrite fee_step. eapply Qle_trans.
      * apply mul_le_l; [apply ratio_pos|exact IH].
      * rewrite Qmult_assoc,(Qmult_comm (ratio n)).
        assert (P : 0<=K (S (S n))) by (pose proof (K_min (S (S n))); lra).
        pose proof (Qmult_le_compat_r _ _ _ (ratio_low n ltac:(lia)) P). lra.
  - destruct (le_dec 199 n) as [B|B].
    + pose proof (after199 _ B). pose proof (K_min (S n)). lra.
    + remember (199-n)%nat as m. revert n N B Heqm.
      induction m as [|m IH]; intros n N B E; [lia|].
      assert (A : fee (S n)<=K (S (S n))).
      { destruct (le_dec 199 (S n)) as [C|C].
        - pose proof (after199 _ C). pose proof (K_min (S (S n))). lra.
        - apply IH; lia. }
      rewrite K_step by lia.
      pose proof (Qmult_le_compat_r _ _ _ (ratio_high n ltac:(lia)) (fee_pos n)) as Z.
      rewrite <-Qmult_assoc, <-fee_step in Z. unfold rho in *. lra.
Qed.
Lemma root_K j : Qabs (sq j)<=K j.
Proof.
  destruct j as [|n]; [exact start_root|].
  assert (F : -(sq (S n))==fee n) by reflexivity.
  pose proof (fee_K n). pose proof (fee_pos n). apply Qabs_Qle_condition. lra.
Qed.

End MidTau27.

Module MidTrack27.
(* Convolution error bookkeeping for the middle-order tail. The value
   at x=1 is only an approximation; its defect is included in the error. *)
Import QArith Qabs Lqa Lia List.
Import Series27 Transfer27 Wave27 D27 HNorm27 MidTau27 ListNotations.
Local Open Scope Q_scope.
Local Notation c := constant.

Definition small f v := forall n, norm rho n f<=v.
Definition fits (f:ser) w := forall n, Qabs (f n)<=w*K n.
Definition near f x w := fits ((f-c x)*tau)%fps w.

Lemma rp : 0<=rho. Proof. unfold rho. lra. Qed.
Lemma kp n : 0<=K n. Proof. pose proof (K_min n). lra. Qed.
Lemma fsame f g w : f ≡ g -> fits g w -> fits f w.
Proof. intros E F n. rewrite (E n). apply F. Qed.
Lemma nsame f g x w : f ≡ g -> near g x w -> near f x w.
Proof. intros E A. unfold near in *. eapply fsame; [|exact A]. rewrite E. reflexivity. Qed.
Lemma ssame f g w : f ≡ g -> small g w -> small f w.
Proof. intros E F n. rewrite E. apply F. Qed.
Lemma fweak f w v : fits f w -> w<=v -> fits f v.
Proof.
  intros A B n. eapply Qle_trans; [apply A|apply Qmult_le_compat_r; [exact B|apply kp]].
Qed.
Lemma nweak f x w v : near f x w -> w<=v -> near f x v.
Proof. apply fweak. Qed.
Lemma sweak f w v : small f w -> w<=v -> small f v.
Proof. intros A B n. eapply Qle_trans; [apply A|exact B]. Qed.
Lemma spos {f w} : small f w -> 0<=w.
Proof. intro S. exact (S O). Qed.
Lemma fpos {f w} : fits f w -> 0<=w.
Proof. intro B. specialize (B O). pose proof (K_min O). pose proof (Qabs_nonneg (f O)). nra. Qed.

Lemma sadd f g u v : small f u -> small g v -> small (add f g) (u+v).
Proof.
  intros A B n. eapply Qle_trans; [apply norm_add,rp|apply Qplus_le_compat; auto].
Qed.
Lemma fadd {f g u v} : fits f u -> fits g v -> fits (add f g) (u+v).
Proof.
  intros A B n. unfold add. rewrite Qmult_plus_distr_l.
  eapply Qle_trans; [apply Qabs_triangle|apply Qplus_le_compat; auto].
Qed.
Lemma smul f g u v : small f u -> small g v -> small (mul f g) (u*v).
Proof.
  intros A B n. eapply Qle_trans; [apply norm_mul,rp|].
  apply Qmult_le_compat_nonneg; split; auto; apply norm_pos,rp.
Qed.

Lemma weight f g w n : 0<=w ->
  (forall j, (j<=n)%nat -> Qabs (g j)<=w*K j) ->
  Qabs (mul f g n) <= norm rho (S n) f * (w*K n).
Proof.
  intro W. revert f. induction n as [|n IH]; intros f G.
  - cbn [mul norm]. rewrite Qabs_Qmult.
    pose proof (mul_le_l _ _ _ (Qabs_nonneg (f O)) (G O ltac:(lia))). lra.
  - change (Qabs (f O*g (S n) + mul (tail f) g n) <=
      (Qabs (f O)+rho*norm rho (S n) (tail f))*(w*K (S n))).
    eapply Qle_trans; [apply Qabs_triangle|]. rewrite Qabs_Qmult, Qmult_plus_distr_l.
    apply Qplus_le_compat; [apply mul_le_l; [apply Qabs_nonneg|apply G;lia]|].
    eapply Qle_trans; [apply IH; intros; apply G; lia|].
    pose proof (mul_le_l _ _ _ W (K_shift n)) as A.
    pose proof (mul_le_l _ _ _ (norm_pos _ rp (S n) (tail f)) A). lra.
Qed.

Lemma fmul {f g u v} : small f u -> fits g v -> fits (mul f g) (u*v).
Proof.
  intros A B n. pose proof (fpos B) as V.
  eapply Qle_trans; [apply (weight f g v n); [exact V|intros;apply B]|].
  rewrite <-(Qmult_assoc u v (K n)). apply Qmult_le_compat_r; [apply A|].
  apply Qmult_le_0_compat; [exact V|apply kp].
Qed.

Lemma sc x : small (c x) (Qabs x).
Proof.
  intro n. eapply Qle_trans; [|apply Qle_refl].
  rewrite <-psingle. eapply Qle_trans; [apply poly_bound,rp|].
  cbn [pnorm]. lra.
Qed.
Lemma son : small one 1.
Proof. exact (sc 1). Qed.
Lemma sl : small L rho.
Proof.
  assert (E : L ≡ poly [0;1]) by (intros [|[|[|n]]];reflexivity).
  intro n. rewrite E. eapply Qle_trans; [apply poly_bound,rp|].
  vm_compute; discriminate.
Qed.
Lemma fzero : fits zero 0.
Proof. intros [|n]; [change (0<=0*K O)|change (0<=0*K (S n))]; lra. Qed.
Lemma nc x : near (c x) x 0.
Proof. unfold near. eapply fsame; [|apply fzero]. ring. Qed.
Lemma non : near one 1 0.
Proof. exact (nc 1). Qed.
Lemma nL : near L 1 1.
Proof.
  assert (A : ((one-L)*geom 1 ≡ one)%fps).
  { transitivity ((one-delay (constant 1))*geom 1)%fps; [reflexivity|apply geometric]. }
  assert (B : ((L-c 1)*tau ≡ -sq)%fps).
  { unfold tau. transitivity (-((one-L)*geom 1)*sq)%fps; [change (c 1) with one;ring|rewrite A;ring]. }
  intro n. rewrite (B n). unfold opp. rewrite Qabs_opp. pose proof (root_K n). lra.
Qed.
Lemma ssub {f g u v} : small f u -> small g v -> small (sub f g) (u+v).
Proof.
  intros A B. apply sadd; [exact A|].
  assert (E : opp g ≡ scale (-1) g) by (intro i; unfold scale,opp; ring).
  intro n. rewrite E,norm_scale. change (Qabs (-1)) with 1. specialize (B n). lra.
Qed.
Lemma nadd {f g x y u v} : near f x u -> near g y v -> near (add f g) (x+y) (u+v).
Proof.
  intros A B. unfold near in *. eapply fsame; [|exact (fadd A B)]. rewrite plus_c. ring.
Qed.
Lemma nsub {f g x y u v} : near f x u -> near g y v -> near (sub f g) (x-y) (u+v).
Proof.
  intros A B.
  assert (C : fits (opp ((g-c y)*tau)%fps) v).
  { intro n. unfold opp. rewrite Qabs_opp. apply B. }
  unfold near in *. eapply fsame; [|exact (fadd A C)]. rewrite minus_c. ring.
Qed.
Lemma nmul f g x y u v b :
  near f x u -> near g y v -> small g b ->
  near (mul f g) (x*y) (b*u+Qabs x*v).
Proof.
  intros A B P. unfold near in *.
  eapply fsame; [|exact (fadd (fmul P A) (fmul (sc x) B))].
  rewrite times_c. ring.
Qed.
Lemma nlin {f g x y u v b} :
  near f x u -> near g y v -> small f b ->
  near (mul f g) (x*y) (Qabs y*u+b*v).
Proof.
  intros A B P. unfold near in *.
  eapply fsame; [|exact (fadd (fmul (sc y) A) (fmul P B))].
  rewrite times_c. ring.
Qed.

Lemma nvalue f x y u : near f x u -> x==y -> near f y u.
Proof.
  intros A E. unfold near in *. eapply fsame; [|exact A]. rewrite E. reflexivity.
Qed.
Lemma nerror {f x w} n : near f x w ->
  Qabs (mul f tau n - x*tau n)<=w*K n.
Proof.
  intro A. specialize (A n).
  assert (E : ((f-c x)*tau ≡ f*tau-c x*tau)%fps) by ring.
  rewrite (E n) in A. unfold sub,add,opp in A. rewrite (const_mul _ _ n) in A. exact A.
Qed.

(* A guarded equation z = e + L p z yields the same estimate even if
   we only know the norm bound p for finite prefixes. *)
Lemma guarded_fit z e p u v w :
  z ≡ (e+L*(p*z))%fps -> fits e u -> small p v ->
  0<=w -> u+rho*v*w<=w -> fits z w.
Proof.
  intros E A B W P. rewrite delay_mul in E. intro n. induction n using lt_wf_ind.
  rewrite (E n). unfold add. eapply Qle_trans; [apply Qabs_triangle|].
  eapply Qle_trans with (y:=u*K n + (rho*v*w)*K n).
  - apply Qplus_le_compat; [apply A|]. destruct n as [|n].
    + change (0<=rho*v*w*K O).
      exact (Qmult_le_0_compat _ _ (Qmult_le_0_compat _ _
        (Qmult_le_0_compat _ _ rp (spos B)) W) (kp O)).
    + cbn [delay]. eapply Qle_trans.
      * apply (weight p z w n W). intros j J. apply H0. lia.
      * eapply Qle_trans with (y:=v*(w*(rho*K (S n)))).
        -- apply Qmult_le_compat_nonneg.
           ++ split; [apply norm_pos,rp|apply B].
           ++ split; [apply Qmult_le_0_compat; [exact W|apply kp]|apply mul_le_l; [exact W|apply K_shift]].
        -- apply Qle_lteq; right; ring.
  - pose proof (Qmult_le_compat_r _ _ _ P (kp n)). lra.
Qed.

Lemma sgeom t u : 0<=t -> 0<=u -> 1+rho*t*u<=u -> small (geom t) u.
Proof.
  intros T U A n. induction n as [|n IH]; [exact U|].
  change (1+rho*norm rho n (scale t (geom t))<=u).
  rewrite norm_scale,Qabs_pos by exact T.
  pose proof (mul_le_l _ _ _ rp (mul_le_l _ _ _ T IH)). lra.
Qed.

Lemma ngeom t y u : t*y==y-1 -> small (geom t) u ->
  near (geom t) y (u*Qabs (t*y)).
Proof.
  intros E B.
  assert (A : ((one-c t*L)*geom t ≡ one)%fps).
  { rewrite (comm (c t) L),delay_mul. apply geometric. }
  unfold near. eapply fsame.
  2: { eapply fweak; [exact (fmul B (fmul (sc (t*y)) nL))|lra]. }
  transitivity ((geom t - c y*((one-c t*L)*geom t))*tau)%fps; [rewrite A;ring|].
  transitivity (geom t*((c (t*y)*L - c (y-1))*tau))%fps.
  - rewrite times_c,minus_c. change (c 1) with one. ring.
  - rewrite <-E. change (c 1) with one. ring.
Qed.

(* Horner budgets for a finite polynomial. *)
Fixpoint val (p:list Q) :=
  match p with nil=>0 | a::xs=>a+val xs end.
Fixpoint cost (p:list Q) :=
  match p with nil=>0 | a::xs=>Qabs (val xs)+rho*cost xs end.
Lemma n_poly p : near (poly p) (val p) (cost p).
Proof.
  induction p as [|x p IH].
  - eapply nsame; [apply pnil|exact (nc 0)].
  - eapply nsame with (g:=(c x+L*poly p)%fps); [rewrite delay_mul;apply pcons|].
    cbn [val cost]. eapply nweak.
    + eapply nvalue; [exact (nadd (nc x) (nlin nL IH sl))|ring].
    + lra.
Qed.
End MidTrack27.

Module MidResid27.
(* One small rational residual controls the algebraic factor a. *)
Import QArith Qabs Lqa Lia List.
Import Series27 Transfer27 Wave27 D27 HNorm27 MidDefs27
  MidTau27 MidTrack27 ListNotations.
Local Open Scope Q_scope.
Local Notation c := constant.
Definition h := 100#151.
Definition C0 := 189997#200000.
Definition F := dx a.
Definition M := sub F (c (3#4)).
Definition h0 := sub (c (3#2)) F.

Lemma dilated n p : norm rho n (dx p) <= norm (5#6) n p.
Proof.
  induction n as [|n IH] in p|-*; [apply Qle_refl|].
  cbn [norm].
  assert (E : same (tail (dx p)) (scale (100#151) (dx (tail p)))).
  { intro i. unfold dx,tail,dilate,scale. cbn [geom]. ring. }
  assert (U : dx p O == p O) by (unfold dx,dilate; cbn [geom]; ring).
  rewrite E, norm_scale, U. change (Qabs (100#151)) with (100#151).
  pose proof (norm_pos (5#6) ltac:(lra) n (tail p)).
  specialize (IH (tail p)). unfold rho in *. lra.
Qed.
Lemma f_norm : small F (6#5).
Proof. intro n. eapply Qle_trans; [apply dilated|apply H27.a_norm_56]. Qed.

Lemma m_norm : small M (9#20).
Proof.
  intros [|n]; [cbn [norm];lra|].
  pose proof (f_norm (S n)) as A. cbn [norm] in A |- *.
  assert (E : tail M ≡ tail F).
  { intro i. change (F (S i)+ -0 == F (S i)). ring. }
  rewrite E. assert (U:Qabs (M O)==0) by reflexivity.
  assert (V:Qabs (F O)==3#4) by reflexivity. lra.
Qed.
Lemma h_norm : small h0 (6#5).
Proof.
  eapply ssame with (g:=(c (3#4)-M)%fps); [unfold h0,M;ring|].
  eapply sweak; [exact (ssub (sc _) m_norm)|vm_compute;discriminate].
Qed.

Definition residual := [(3#4)-C0; (1#2)*h*C0; ((1#2)*C0-(3#4))*h*h*C0].
Definition feedback :=
  (c ((1#2)*h)%Q + c ((1#2)*h*h)%Q*L*(M+c (C0-(3#4))%Q))%fps.

Lemma feedback_norm : small feedback (1#2).
Proof.
  unfold feedback. eapply sweak.
  - exact (sadd _ _ _ _ (sc _) (smul _ _ _ _ (smul _ _ _ _ (sc _) sl)
      (sadd _ _ _ _ m_norm (sc _)))).
  - vm_compute; discriminate.
Qed.

Lemma residual_fit : fits (mul (poly residual) tau) (1#3).
Proof.
  intro n. pose proof (nerror n (n_poly residual)) as E.
  apply Qabs_Qle_condition in E. pose proof (tau_all n).
  assert (A : cost residual<=13#40) by (vm_compute;discriminate).
  assert (B : -(1#10000000)<=val residual<=0) by (split;vm_compute;discriminate).
  pose proof (K_min n). pose proof (Qmult_le_compat_r _ _ _ A (kp n)).
  assert (-(1#10000000)<=val residual*tau n<=0) by nra.
  apply Qabs_Qle_condition. lra.
Qed.

Lemma f_near : near F C0 (3#4).
Proof.
  assert (E : (F-c C0 ≡ poly residual + L*(feedback*(F-c C0)))%fps).
  { pose proof HAlg27.quadratic as Q.
    assert (R : (dx (HAlg27.D*a) ≡ dx (c (3#4)+c (1#2)*L*L*a*a))%fps)
      by (intro i;unfold dx,dilate;rewrite (Q i);reflexivity).
    unfold dx,HAlg27.D in R.
    rewrite !dilate_mul,!dilate_sum,!dilate_sub,!dilate_mul,
      !dilate_L,!dilate_c,dilate_one in R.
    unfold feedback,M,F,dx,residual,C0,h.
    rewrite pcons,pcons,psingle,<- !delay_mul.
    transitivity ((dilate (100#151) a-c (189997#200000)) -
      ((one-c (1#2)*(c (100#151)*L)+c (3#4)*(c (100#151)*L)*(c (100#151)*L))*
       dilate (100#151) a)+
      (c (3#4)+c (1#2)*(c (100#151)*L)*(c (100#151)*L)*dilate (100#151) a*dilate (100#151) a))%fps.
    - rewrite R. ring.
    - repeat first [rewrite times_c | rewrite minus_c]. ring. }
  unfold near. eapply guarded_fit.
  2: exact residual_fit.
  2: exact feedback_norm.
  - rewrite E at 1. ring.
  - lra.
  - unfold rho. lra.
Qed.
Lemma h_near : near h0 ((3#2)-C0) (3#4).
Proof.
  unfold h0. eapply nweak; [exact (nsub (nc _) f_near)|lra].
Qed.
Lemma pair_norm : small (mul F h0) (77#100).
Proof.
  eapply ssame with (g:=(c (9#16)-M*M)%fps); [unfold h0,M;ring|].
  eapply sweak; [exact (ssub (sc _) (smul _ _ _ _ m_norm m_norm))|vm_compute;discriminate].
Qed.
End MidResid27.

Module MidFactors27.
Import QArith Qabs ZArith Lqa Lia List.
Import Series27 Transfer27 Cone27 Wave27 D27 HNorm27
  MidDefs27 MidTau27 MidTrack27 MidResid27 ListNotations.
Local Open Scope Q_scope.
Local Notation c := constant.

(* Numerator of the test series in the x variable. *)
Definition testN := ((one-delay (c (151#100)))*test)%fps.
Lemma testN_tail i : (13<=i)%nat -> testN i==0.
Proof.
  intro N.
  assert (A : testN ≡ (test-delay (c (151#100)*test))%fps)
    by (unfold testN; rewrite <- !delay_mul; ring).
  unfold test in A. rewrite delay_mul,const_mul in A.
  replace i with (13+(i-13))%nat by lia.
  rewrite (A _). generalize (i-13)%nat. intro j.
  change (0 + -((23#25)*((151#100)*Cone27.rise (6+j)%nat)) +
    -((151#100)*(0 + -((23#25)*Cone27.rise (6+j)%nat))) == 0). ring.
Qed.
Fixpoint taps (d:positive) (p:list Z) :=
  match p with nil=>[] | x::xs => (x#d)::taps (151*d)%positive xs end.
Definition tp := taps 1
  ([1; -151; -5750; -81190; 9965440; 3123400000; 500020000000;
    49680000000000; 6309360000000000; 801288720000000000;
    101763667440000000000; 12923985764880000000000; 1641346192139760000000000]%Z).
Definition tv := -(8685456933406230000000000#140515219945627518837736801).
Lemma tap_eq : dx testN ≡ poly tp.
Proof.
  intro i. destruct (lt_dec i 13) as [I0|I0].
  - do 13 (destruct i as [|i]; [vm_compute;reflexivity|]). lia.
  - unfold dx,dilate,poly. rewrite testN_tail by lia.
    rewrite nth_overflow by (change (13<=i)%nat;lia). ring.
Qed.
Lemma test_near : near (dx testN) tv (103#40).
Proof.
  eapply nsame; [apply tap_eq|].
  eapply nweak; [eapply nvalue; [exact (n_poly tp)|vm_compute;reflexivity]|].
  vm_compute; discriminate.
Qed.

Definition pack f x v w := small f v /\ near f x w.
Lemma tighten f x v w y a b :
  pack f x v w -> x==y -> v<=a -> w<=b -> pack f y a b.
Proof.
  intros [S0 N] A B C. split.
  - exact (sweak _ _ _ S0 B).
  - eapply nweak; [eapply nvalue; [exact N|exact A]|exact C].
Qed.
Lemma mul_pack {f x v w g y r u} :
  pack f x v w -> pack g y r u ->
  pack (mul f g) (x*y) (v*r) (r*w+Qabs x*u).
Proof.
  intros [S1 N1] [S2 N2]. split; [eapply smul|eapply nmul];eassumption.
Qed.
Lemma one_pack : pack one 1 1 0.
Proof. split; [exact son|exact non]. Qed.
Lemma F_pack : pack F C0 (6#5) (3#4).
Proof. split; [exact f_norm|exact f_near]. Qed.
Lemma H_pack : pack h0 ((3#2)-C0) (6#5) (3#4).
Proof. split; [exact h_norm|exact h_near]. Qed.
Lemma G_pack t y u : t*y==y-1 -> 0<=t -> 0<=u -> 1+rho*t*u<=u ->
  pack (geom t) y u (u*Qabs (t*y)).
Proof. intros E T U B. split; [|apply ngeom; [exact E|]]; apply sgeom;auto. Qed.

Definition lin z f := (one-c z*(L*f))%fps.
Lemma lin_pack z f x v w : pack f x v w ->
  pack (lin z f) (1-z*x) (1+Qabs z*(rho*v)) (Qabs z*(Qabs x+rho*w)).
Proof.
  intros [S1 N]. unfold lin. split.
  - exact (ssub son (smul _ _ _ _ (sc z) (smul _ _ _ _ sl S1))).
  - eapply nweak.
    + eapply nvalue.
      * exact (nsub non (nlin (nc z)
          (nlin nL N sl) (sc z))).
      * ring.
    + lra.
Qed.

Definition base b := mul (dx testN) (dx (diff b)).
Definition good x := -(23#1000)<=x<= -(5219#250000).
Lemma base_bound b : b=one \/ b=a ->
  exists x, good x /\ near (base b) x (193#40).
Proof.
  intro B.
  assert (E: dx (diff b) ≡ lin h (dx b)).
  { unfold diff,dx,lin,h. rewrite dilate_sub,dilate_mul,dilate_one,dilate_L. ring. }
  assert (T: forall f x v w, pack f x v w ->
    good (tv*(1-h*x)) ->
    (1+Qabs h*(rho*v))*(103#40)+Qabs tv*(Qabs h*(Qabs x+rho*w))<=193#40 ->
    exists y, good y /\ near (mul (dx testN) (lin h f)) y (193#40)).
  { intros f x v w P X U. exists (tv*(1-h*x)). split; [exact X|].
    destruct (lin_pack h _ _ _ _ P) as [S0 N0].
    eapply nweak; [exact (nmul _ _ _ _ _ _ _ test_near N0 S0)|exact U]. }
  assert (A:exists y, good y /\ near (mul (dx testN) (lin h (dx b))) y (193#40)).
  { destruct B as [->| ->].
    - apply (T _ 1 1 0).
      + split; [eapply ssame; [apply dilate_one|apply son]|eapply nsame;[apply dilate_one|apply non]].
      + split;vm_compute;discriminate.
      + vm_compute;discriminate.
    - eapply T; [exact F_pack|split;vm_compute;discriminate|vm_compute;discriminate]. }
  destruct A as [x [X N]]. exists x. split; [exact X|].
  unfold base. eapply nsame; [|exact N]. rewrite E. reflexivity.
Qed.

Lemma test_split : dx test ≡ (dx testN*geom 1)%fps.
Proof.
  assert (E : dx testN ≡ ((one-L)*dx test)%fps).
  { unfold dx,testN. rewrite <-delay_mul,dilate_mul,dilate_sub,dilate_one,
      dilate_mul,dilate_L,dilate_c.
    transitivity ((one-constant ((100#151)*(151#100))%Q*L)*dilate (100#151) test)%fps.
    - rewrite times_c. ring.
    - assert (A:(100#151)*(151#100)==1) by reflexivity. rewrite A.
      change (constant 1) with one. ring. }
  assert (A: ((one-L)*geom 1 ≡ one)%fps) by (exact (geometric 1)).
  rewrite E. transitivity (((one-L)*geom 1)*dx test)%fps;[rewrite A|];ring.
Qed.
End MidFactors27.

Module MidTail27.
(* Uniform source coefficients for the sixteen middle-order cases.
   Nothing beyond coefficient 199 is supplied by a table. *)
Import QArith Qabs Lqa Lia.
Import Series27 Transfer27 Cone27 Wave27 D27 HNorm27 MidDefs27
  MidTau27 MidTrack27 MidResid27 MidFactors27.
Local Open Scope Q_scope.
Local Notation c := constant.

Definition denom k := (dx (Cases27.mask k)*special k
  (geom (100#151)*geom (120#151)*(one-c (247#302)*L)))%fps.
Lemma src_eq b k : source b k ≡ (base b*denom k*tau)%fps.
Proof.
  unfold source, Cases27.D0, Qinv.
  assert (A:dx (test*(diff b*Cases27.mask k))%fps ≡
    (dx test*(dx (diff b)*dx (Cases27.mask k)))%fps).
  { unfold dx. rewrite !dilate_mul. reflexivity. }
  rewrite A,test_split. unfold base,denom,tau,sq. ring.
Qed.

Definition bound k := match k with 0%nat|7%nat=>1#800 | _=>3#4000 end.
Definition ok k f := forall p x, good x -> near p x (193#40) ->
  forall n,(200<=n)%nat ->
  -(1#200)<=mul (mul p f) tau n<= -bound k.

Lemma ok_same k f g : f ≡ g -> ok k g -> ok k f.
Proof.
  intros E B p x X A n N. specialize (B p x X A n N).
  assert (R : (p*f*tau ≡ p*g*tau)%fps) by (rewrite E; reflexivity).
  rewrite (R n). exact B.
Qed.
Lemma ok_by k f y v w :
  pack f y v w -> 0<=y -> 0<=w ->
  (23#1000)*y*(9#100)+(v*(193#40)+(23#1000)*w)*(27#1000000)<=1#200 ->
  bound k+(v*(193#40)+(23#1000)*w)*(27#1000000)<=(5219#250000)*y*(79#1000) ->
  ok k f.
Proof.
  intros [A B] Y W Lo Hi p x X P n N.
  pose proof (nerror n (nmul _ _ _ _ _ _ _ P B A)) as E.
  rewrite K_last in E by assumption. apply Qabs_Qle_condition in E.
  unfold good in X.
  assert (Qabs x<=23#1000) by (apply Qabs_Qle_condition;lra).
  pose proof (Qmult_le_compat_r _ _ _ H0 W) as Q.
  pose proof (tau_bound n N) as T.
  assert (D:(5219#250000)*y*(79#1000)<= -x*y*tau n<= (23#1000)*y*(9#100)).
  { assert ((5219#250000)*y<= -x*y<= (23#1000)*y) by
      (split;apply Qmult_le_compat_r;lra).
    split; apply Qmult_le_compat_nonneg; split; try lra; nra. }
  split; lra.
Qed.

Lemma mask0 : ok O one.
Proof. eapply ok_by; [exact one_pack|..];vm_compute;discriminate. Qed.
Lemma mask1 : ok 1 h0.
Proof. eapply ok_by; [exact H_pack|..];vm_compute;discriminate. Qed.
Lemma mask2 : ok 2 F.
Proof. eapply ok_by; [exact F_pack|..];vm_compute;discriminate. Qed.

Lemma pair_pack : pack (mul F h0) (C0*((3#2)-C0)) (77#100) 2.
Proof.
  split; [exact pair_norm|].
  eapply nweak; [exact (proj2 (mul_pack F_pack H_pack))|].
  vm_compute;discriminate.
Qed.
Lemma mask3 : ok 3 (mul F h0).
Proof. eapply ok_by; [exact pair_pack|..];vm_compute;discriminate. Qed.

Lemma mask4 : ok 4 (F-c h*(L*(F*h0)))%fps.
Proof.
  assert (D: pack (F-c h*(L*(F*h0)))%fps (C0-h*(C0*((3#2)-C0))) (7#4) 4).
  { split.
    - eapply sweak; [exact (ssub f_norm
         (smul _ _ _ _ (sc _) (smul _ _ _ _ sl pair_norm)))|].
      vm_compute;discriminate.
    - eapply nweak.
      + eapply nvalue.
        * exact (nsub f_near (nlin (nc h)
            (nlin nL (proj2 pair_pack) sl) (sc h))).
        * ring.
      + vm_compute;discriminate. }
  eapply ok_by; [exact D|..];vm_compute;discriminate.
Qed.

Lemma geomA : pack (geom h) (151#51) (17#5) 9.
Proof.
  eapply tighten; [apply (G_pack h (151#51) (17#5))|..];
    first [reflexivity|vm_compute;discriminate].
Qed.
Lemma geomB : pack (geom (120#151)) (151#31) (13#2) 26.
Proof.
  eapply tighten; [apply (G_pack (120#151) (151#31) (13#2))|..];
    first [reflexivity|vm_compute;discriminate].
Qed.
Definition sixth := (lin (15#151) (geom h)*lin (7#302) (geom (120#151)))%fps.
Lemma mask6 : ok 6 sixth.
Proof.
  unfold sixth. eapply ok_by.
  { exact (mul_pack
      (lin_pack (15#151) _ _ _ _ geomA) (lin_pack (7#302) _ _ _ _ geomB)). }
  all: vm_compute;discriminate.
Qed.
Lemma mask7 : ok 7 (lin (-(4#151)) (geom h)).
Proof.
  eapply ok_by; [exact (lin_pack (-(4#151)) _ _ _ _ geomA)|..];vm_compute;discriminate.
Qed.
Lemma mask5 : ok 5 one.
Proof. eapply ok_by; [exact one_pack|..];vm_compute;discriminate. Qed.

Lemma six_eq : denom 6 ≡ sixth.
Proof.
  assert (G : forall u, ((one-c u*L)*geom u ≡ one)%fps).
  { intro u. rewrite (comm (c u) L),delay_mul. apply geometric. }
  unfold denom. cbn [special b6 Nat.eqb Cases27.mask].
  unfold dx,sixth,h,lin.
  rewrite dilate_sub,dilate_one,dilate_mul,dilate_L,dilate_c.
  transitivity
    ((((one-c (100#151)*L)*geom (100#151))-c (15#151)*(L*geom (100#151)))*
      (((one-c (120#151)*L)*geom (120#151))-c (7#302)*(L*geom (120#151))))%fps.
  - ring.
  - rewrite !G. ring.
Qed.

Lemma H_eq : dx H ≡ (c h*L*h0)%fps.
Proof.
  change (dilate (100#151) (delay (c (3#2)-a))%fps ≡ (c h*L*h0)%fps).
  rewrite <-delay_mul,dilate_mul,dilate_L,dilate_sub,dilate_c. reflexivity.
Qed.

Lemma seven_eq : denom 7 ≡ lin (-(4#151)) (geom h).
Proof.
  assert (A:dx (geom 1) ≡ geom h).
  { intro n. unfold dx,h,dilate. induction n as [|n IH]; [reflexivity|].
    cbn [geom]. transitivity ((100#151)*(geom (100#151) n*geom 1 n)); [ring|rewrite IH;reflexivity]. }
  unfold denom. cbn [special b6 Nat.eqb Cases27.mask].
  unfold dx,lin,h in *. rewrite dilate_sum,dilate_one,!dilate_mul,dilate_c,dilate_L,A.
  change (-(4#151)) with (-4#151). ring.
Qed.

Lemma masks k : (k<8)%nat -> ok k (denom k).
Proof.
  intros N. destruct k as [|[|[|[|[|[|[|[|k]]]]]]]]; [| | | | | | | |lia].
  - eapply ok_same; [|exact mask0]. unfold denom. cbn [special b6 Nat.eqb Cases27.mask].
    unfold dx. rewrite dilate_one. ring.
  - eapply ok_same; [|exact mask1]. unfold denom. cbn [special b6 Nat.eqb Cases27.mask].
    unfold dx,Cases27.h0,h0,F. unfold dx. rewrite dilate_sub,dilate_c. ring.
  - eapply ok_same; [|exact mask2]. unfold denom. cbn [special b6 Nat.eqb Cases27.mask].
    unfold F. ring.
  - eapply ok_same; [|exact mask3]. unfold denom. cbn [special b6 Nat.eqb Cases27.mask].
    unfold Cases27.h0,h0,F,dx. rewrite dilate_mul,dilate_sub,dilate_c. ring.
  - eapply ok_same; [|exact mask4]. unfold denom. cbn [special b6 Nat.eqb Cases27.mask].
    pose proof H_eq as A. unfold F,dx in *. rewrite dilate_mul,dilate_sub,dilate_one,A. ring.
  - eapply ok_same; [|exact mask5]. unfold denom. cbn [special b6 Nat.eqb Cases27.mask].
    unfold dx. rewrite dilate_one. ring.
  - eapply ok_same; [apply six_eq|exact mask6].
  - eapply ok_same; [apply seven_eq|exact mask7].
Qed.

Lemma all_bounds b k : b=one \/ b=a -> (k<8)%nat ->
  forall j,(200<=j)%nat -> -(1#200)<=source b k j<= -bound k.
Proof.
  intros B K0 j N. destruct (base_bound b B) as [x [X A]].
  rewrite (src_eq b k j). exact (masks k K0 (base b) x X A j N).
Qed.
Theorem tails : MidDefs27.tails.
Proof.
  intros b k B K0 j N. pose proof (all_bounds _ _ B K0 j N) as A.
  assert (3#4000<=bound k) by
    (destruct k as [|[|[|[|[|[|[|[|k]]]]]]]];vm_compute;discriminate).
  split;lra.
Qed.
Theorem strong : forall b k, b=one \/ b=a -> (k=0%nat \/ k=7%nat) ->
  forall j,(200<=j)%nat -> source b k j<= -(1#800).
Proof.
  intros b k B [-> | ->] j N.
  - exact (proj2 (all_bounds b O B ltac:(lia) j N)).
  - exact (proj2 (all_bounds b 7 B ltac:(lia) j N)).
Qed.
End MidTail27.

(* Only proposals. MidBatch27 independently checks all residuals and tails. *)
Import ZArith List.
Import ListNotations MidGrid27 MidFix27 MidData27 MidBatch27.

Module MidGen27.
Local Open Scope Z_scope.
Definition endpts a b c k s j (x y v w:list MidDot27.A) :=
  let u := Cases27.late k in
  let sg := if u then 1 else -1 in
  let d n := 100*n*LV+(c-100*j)*T in
  let rhs z := (10*X*s+100*MidDot27.exec z v+sg*100000000*X,
                100*MidDot27.exec z w) in
  let '(p,q) := rhs x in let '(r,t) := rhs y in
  let bound n i h :=
    let z := (n*i+h)/d n in if u then Z.max 0 (z+1) else Z.min (100*X) z in
  let ex := bound a p q in let ey := bound b r t in
  let deficit := sg*(b*(a*r+t-d a*ey)+a*(b*p+q-d b*ex)) in
  let add := if 0 <? deficit then sg*(deficit/(b*d a+a*d b)+1) else 0 in
  (ex+add,ey+add).

Fixpoint generate n (ss:list Z) a b c k v w j x y : list Z*list Z :=
  match n,ss with
  | S m,s::tail =>
    let '(ex,ey):=endpts a b c k s j x y v w in
    let '(xs,ys):=generate m tail a b c k v w (j+1)
       (MidDot27.atom ex::x) (MidDot27.atom ey::y) in
    (ex::xs,ey::ys)
  | _,_ => ([],[])
  end.
Definition auto_pair a b c t k :=
  let '(xs,ys):=generate 130 (zs t k) a b (c-off k) k
    (MidDot27.pack (tl VV)) (MidDot27.pack (tl (WW k))) 0 [] [] in
  let ends l := forallb (Z.eqb (pad k)) (skipn 30 l) in
  if (ends xs && ends ys)%bool then Pair true (firstn 30 xs) (firstn 30 ys)
  else Pair false xs ys.

(* At the first interval the k=6 mask has two exceptional solutions. *)
Definition first_pair t (k:nat) :=
  match t,k with
  | false,6%nat => Pair true [
    65420751332320928;57950255418844400;32650829605762180;8602299924878258;1080402849048019;
    326515802412843;26501627479862;88496832017246;124218481479355;46365678953066;
    0;172613481449141;596543507478873;619710939762390;408784668351242;
    114246988817857;0;0;10929091330953;26896063635604;
    30665758132885;29079630153874;22846802604842;16559800585409;11749403194230;
    8065481967391;5165591701201;2877420808623;1033539516227;195471690569] [
    65438624356107456;58002227329031736;32743510553943732;8733329903462671;1246029643965416;
    524931296492338;257815818498083;66537775495563;58565128809931;0;
    0;180184375622272;593030172471245;601296458643554;371811904180509;
    60513402912664;0;0;0;0;
    0;0;0;0;0;
    0;0;0;0;0]
  | true,6%nat => Pair true [
    65419987434816568;68793662798174544;38688646496518832;10280048010703718;570893696170721;
    0;207094883128464;341847052270652;296345486095896;124253240152119;
    0;128237804482575;533176638799345;554928928728265;252675071614564;
    23265032892254;0;23788634693178;49509227589896;49757601404964;
    43849748581173;34467749051107;25564388202643;18704328663117;13443147022291;
    9270965476097;5969100022980;3337580691546;1197485542257;225577299570] [
    65437860249916328;68848008484580312;38787562359094432;10447204016452756;668700528520961;
    0;112290618665050;22209662948339;48501552969981;4156235884766;
    0;189989323758272;636998227792667;701330858563069;443963715413761;
    77539292835492;0;0;0;0;
    0;0;0;0;0;
    0;0;0;0;0]
  | _,_ => auto_pair 4800 5000 600 t k
  end.
End MidGen27.

Local Open Scope Z_scope.
Module MidCheck27.
Import Lia.
Definition intervals := [(5000,600);(6000,600);(7500,608);(10000,617);
  (15000,632);(25000,650);(50000,670);(100000,680);(300000,691);
  (1000000,695);(3000000,695);(10000000,695)].
Definition proposal a b c :=
  if a =? 4800 then MidGen27.first_pair else MidGen27.auto_pair a b c.
Fixpoint check a (l:list (Z*Z)) :=
  match l with
  | (b,c)::r => (0 <? a) && batch a b c (proposal a b c) && check b r
  | [] => 10000000 <=? a
  end%bool.

Lemma sound {n l a} : check a l=true -> a<10000000 -> a<=n<=10000000 ->
  exists x y, solved x y /\ 0<x /\ x<=n<=y.
Proof.
  revert a. induction l as [|[b c] l IH]; intros a; cbn [check].
  - rewrite Z.leb_le. lia.
  - rewrite !Bool.andb_true_iff, Z.ltb_lt.
    intros [[P K] E] A N. destruct (Z_le_dec n b).
    + exists a,b. split; [eexists;eexists;exact K|lia].
    + apply (IH b E); lia.
Qed.

Lemma passes : check 4800 intervals=true.
Proof. Helper.native_check_eq. Qed.
End MidCheck27.

Module MidVerify27.
Import QArith Qabs ZArith Lia List Lqa Uint63.
Import Series27 Transfer27 Cone27 Wave27 D27 GlueWord27 GlueArray27
  ListNotations Cases27 MidDefs27 MidOps27.

Import MidAtoms27.
Import MidRows27.
Local Open Scope Q_scope.
(* Reuse for #32. Keep the two precision factors separate, since
   their product 10^20 need not fit in a machine word. *)
Section Precision.
Variables d lo hi:int.
Local Notation val := (fun x => inject_Z (to_Z x)).
Definition den i := times d (powers 302%uint63 i).
Definition delta (v:big) z i :=
  minus (prod (embed z) (den i))
    (times hi (times lo v)).
Definition check_item (v:big) z i :=
  ((-wB*wB <? z)%Z && (z <? wB*wB)%Z &&
    le (delta v z i) (den i) &&
    le (minus i0 (delta v z i)) (den i))%bool.
Definition verify A zs :=
  forallb (fun i=>check_item (get A i) (nth i zs 0%Z) i) (seq 0 200).
Lemma den_ok i : num (den i)==val d*geom 302 i.
Proof. unfold den. rewrite times_num,powers_ok. reflexivity. Qed.
Lemma delta_ok {i v z p} : (-wB*wB<z<wB*wB)%Z ->
  num v==val d*geom 302 i*p ->
  num (delta v z i)==num (den i)*(inject_Z z-val hi*val lo*p).
Proof.
  intros K R. unfold delta. rewrite minus_num,prod_num,!times_num,R,den_ok.
  unfold num. rewrite embed_ok by exact K. ring.
Qed.
Lemma check_ok i v z p : 0<val d ->
  num v==val d*geom 302 i*p -> check_item v z i=true ->
  Qabs (inject_Z z-val hi*val lo*p)<=1.
Proof.
  intros D0 R E. unfold check_item in E.
  rewrite !Bool.andb_true_iff,!Z.ltb_lt,!le_num,minus_num,zero_num in E.
  destruct E as [[[A B] F] G]. rewrite (delta_ok (conj A B) R) in F,G.
  assert (D:0<num (den i)).
  { rewrite den_ok. apply Qmult_lt_0_compat; [exact D0|apply geom_strict; lra]. }
  apply Qabs_Qle_condition. split;
    apply (Qmult_le_l _ _ (num (den i)) D); lra.
Qed.
Lemma from_rep {A p t} : 0<val d ->
  rep A (mul (constant (val d)) (dilate 302 p)) ->
  verify A t=true -> forall j, (j<200)%nat ->
  Qabs (inject_Z (nth j t 0%Z)-val hi*val lo*p j)<=1.
Proof.
  intros U R E j N. unfold verify in E. apply forallb_forall with (x:=j) in E.
  - eapply check_ok; [exact U| |exact E].
    specialize (R j N). rewrite (const_mul _ _ j) in R.
    unfold atn,scale,dilate in R. rewrite R. ring.
  - apply in_seq. lia.
Qed.
End Precision.
Definition check t k :=
  verify 16%uint63 10000000000%uint63 10000000000%uint63 (rowA t k) (MidData27.zs t k).
Theorem verified t k : (k<8)%nat -> check t k=true ->
  near (MidData27.zs t k) (source (if t then a else one) k).
Proof.
  intros K E j N. unfold check in E.
  pose proof (from_rep 16%uint63 10000000000%uint63 10000000000%uint63 ltac:(reflexivity) (row_ok t k K) E j N) as W.
  eapply Qle_trans; [exact W|lra].
Qed.
End MidVerify27.

Module MidTable27.
Import List ZArith Lia.
Definition zs := MidData27.zs.
Import MidVerify27.
Lemma checked : forallb (fun i=>check false i && check true i)%bool (seq 0 8)=true.
Proof. Helper.native_check_eq. Qed.
Theorem table : MidDefs27.table zs.
Proof.
  intros t k K. apply verified; [exact K|].
  pose proof checked as B. apply forallb_forall with (x:=k) in B; [|apply in_seq; lia].
  rewrite Bool.andb_true_iff in B. destruct t; tauto.
Qed.
End MidTable27.

Module MidBridge27.
Import QArith ZArith Lqa Lia.
Import Series27 D27 Range27 Cases27 MidDefs27 MidInt27 MidBound27 MidBatch27.
Local Open Scope Q_scope.
Lemma source_tail : MidBatch27.tail.
Proof.
  intros t k K j J. assert (B:(if t then Series27.a else one)=one \/
    (if t then Series27.a else one)=Series27.a) by (destruct t;auto).
  destruct (MidTail27.tails _ _ B K _ J) as [U Y]. split; [exact U|].
  destruct k as [|[|[|[|[|[|[|[|k]]]]]]]];try exact Y.
  all: eapply MidTail27.strong; [exact B|auto|exact J].
Qed.
Lemma inv_order a b : (0<a<=b)%Z -> ratio b<=ratio a.
Proof.
  intros [P Q]. rewrite Zle_Qle in Q. pose proof (qpos _ P).
  unfold ratio. set (x:=inject_Z a) in *. set (y:=inject_Z b) in *.
  assert (M:0< /(x*y)) by (apply Qinv_lt_0_compat; nra).
  assert (A:x*/(x*y)==/y) by (field;lra).
  assert (B:y*/(x*y)==/x) by (field;lra).
  rewrite <-A,<-B. apply Qmult_le_compat_r; lra.
Qed.

Lemma cover n : (4800<=n<=10000000)%Z -> exists a b, solved a b /\ (0<a /\ a<=n<=b)%Z.
Proof.
  apply (MidCheck27.sound MidCheck27.passes). lia.
Qed.

Lemma tests u : (4800<=Z.of_nat u<=10000000)%Z ->
  answers (/qn u).
Proof.
  intro R. destruct (cover _ R) as (a & b & Z0 & A & F & G).
  apply (batch_ok MidTable27.table source_tail Z0).
  - exact (inv_order (Z.of_nat u) b ltac:(lia)).
  - exact (inv_order _ _ (conj A F)).
Qed.
Import Transfer27 Cone27 Wave2_27.
(* The same t must work for both b=1 and b=a: #32 combines their
   two certificates when it pays for W. *)
Theorem signs u : (4800<=u)%nat ->
  exists t, forall b, b=one \/ b=a ->
    Apply27.tests (test*power u*diff b)%fps t.
Proof.
  intro N.
  assert (U:0<qn u).
  { change (inject_Z 0<inject_Z (Z.of_nat u)). rewrite <- Zlt_Qlt. lia. }
  assert (P:0< /qn u) by (apply Qinv_lt_0_compat; lra).
  assert (I:/qn u*qn u==1) by (field;lra).
  destruct (Z_le_dec (Z.of_nat u) 10000000) as [K0|K0].
  - destruct (tests u ltac:(lia)) as (d & Y).
    exists (qn u*lam0+d). intros b B k K.
    apply (Apply27.tested u b _ _ _ k I P).
    exists (R k),(MidDefs27.W k),(MidDefs27.source b k),1.
    split; [apply MidBase27.fire,MidEnergy27.energy;lia|].
    split; [apply MidBase27.log_R|].
    split.
    + destruct B as [->| ->]; [exact (Y false k K)|exact (Y true k K)].
    + split; [lra|].
      transitivity (dx (mul Cone27.test (D0 b k))); [apply MidBase27.src|unfold dx;ring].
  - assert (U1:10000000<=qn u).
    { change (inject_Z 10000000<=inject_Z (Z.of_nat u)). rewrite <- Zle_Qle. lia. }
    assert (J : / qn u <= 1#10000000) by nra.
    destruct (HHigh27.high _ (conj P J)) as [l F].
    exists (qn u*l+(695#100)). intros b B k K.
    apply (Apply27.tested u b _ _ _ k I P).
    destruct (F b k B K) as (sigma & S & A).
    exists packet, Cases27.W, (HShape27.factors b k sigma Range27.g), sigma.
    split; [apply Launch27.enhanced_high;lia|].
    split; [apply Scale27.W_packet|].
    split; [exact A|]. split; [exact S|apply Peak27.equation].
Qed.

Theorem rows u : (4800<=u)%nat -> GlueTable27.row_ok u.
Proof.
  intros N b E D. destruct (signs u N) as [t T].
  apply (Apply27.split_at t D),T. destruct D; auto.
Qed.
End MidBridge27.
